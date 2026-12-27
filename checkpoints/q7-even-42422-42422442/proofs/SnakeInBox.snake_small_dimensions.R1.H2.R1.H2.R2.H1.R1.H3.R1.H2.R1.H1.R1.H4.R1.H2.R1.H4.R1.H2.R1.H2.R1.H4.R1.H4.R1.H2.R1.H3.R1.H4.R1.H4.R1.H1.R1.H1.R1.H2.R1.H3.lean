import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 13825065000) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 9298086860234290741312) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 8781713103371979554824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3440975) (lf 1138699) (lf 1138699)) (node (lf 11289920815357025861650) (lf 138554572243056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297806) (lf 950352990869733412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090799) (lf 8707628904894762926116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 8264979101420431556638) (lf 12953526425) (lf 12953526425)) (node (lf 1630359) (lf 1071979318806954034) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 1098969576328626214) (lf 2007157) (lf 2007157))) (node (node (lf 15369281669) (lf 1135014319085289502) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 1080987063388209192) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8781388844198808289288) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 9445669811227397324848) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 11677974574) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443769540) (lf 9298239987019668127816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 792711603769704462) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961448981879698046982) (lf 3408225) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16443187349) (lf 1134990677302902808) (lf 16443187349) (lf 16443187349)) (node (lf 123709085573325) (lf 1098994318561935396) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 8560118002699601379364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 828746454143238280) (lf 12214362166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001260109995) (lf 927828393113272350) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 129756532932668) (lf 15101272217) (lf 15101272217)) (node (lf 2007253) (lf 8707655929791062081578) (lf 2007253) (lf 2007253))) (node (node (lf 8486322024707295297670) (lf 107215269642304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 70922862534705) (lf 837765196658720814) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876163) (lf 765686707470549000) (lf 1876163) (lf 1876163)) (node (lf 70927023726655) (lf 1153022668267028536) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1613957) (lf 3424567) (lf 1613957) (lf 1613957)) (node (lf 105015105872015) (lf 109964048269376) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 1004380791356112904) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 9445471637450629873684) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 8855446045267516456984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 1004399485335765034) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 9445615761434799013924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627467) (lf 14228676692) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 1008901980485435432) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 1062972121565462608) (lf 2056415) (lf 2056415)) (node (lf 17248985321) (lf 1062942977796046890) (lf 17248985321) (lf 17248985321))) (node (node (lf 57727112224777) (lf 10200875032) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 1135002772065714222) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 7674647250169005228040) (lf 7047258181) (lf 7047258181)) (node (lf 70926084087873) (lf 1071964470836232252) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 4362477609) (lf 116561923440716) (lf 4362477609) (lf 4362477609)) (node (lf 15906480325) (lf 950349690858405902) (lf 15906480325) (lf 15906480325)) (node (lf 1135039063399416012) (lf 6272640672762163413028) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14295441557) (lf 3309941) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 6715398556030482104350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 1071979318270083114) (lf 729159) (lf 729159)) (node (lf 141303419314353) (lf 792724797909237798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6509813785) (lf 878301993096364056) (lf 6509813785) (lf 6509813785)) (node (lf 96114251527134608856825886) (lf 954868679756480552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305037) (lf 6051198663690790535176) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 8560118009296671146032) (lf 2056315) (lf 2056315))) (node (node (lf 4094042155) (lf 102265185058846) (lf 4094042155) (lf 4094042155)) (node (lf 8412670170696942895236) (lf 8855446063959214129210) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 7231979435594699227144) (lf 16443547813) (lf 16443547813)) (node (lf 3252619) (lf 8707746012778725933118) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 16912449576) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 954868682575216704) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 6125057700878335901710) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1400971) (lf 3375445) (lf 1400971) (lf 1400971)) (node (lf 12550824083) (lf 6715326495137909162008) (lf 12550824083) (lf 12550824083)) (node (lf 44535523156041) (lf 950360687451242532) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 792723698397610020) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1253401) (lf 10939990040) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8265006123018195828766) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1062965522885083192) (lf 6510288981) (lf 6510288981)) (node (lf 1675403390463279188) (lf 8560226090190170095654) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88858040197222780681601030) (lf 109962102112296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 70922862583869) (lf 131949851967528) (lf 70922862583869) (lf 70922862583869)) (node (lf 1013431976714764496) (lf 6494001586253917896712) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 114852675792886373586534460) (lf 9445795912016963928112) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155303) (lf 113261912113206) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769480) (lf 1008918475173527628) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 8707691943194918322190) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 3162467) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152768077972) (lf 7084387477402337886232) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353743) (lf 950352991003951142) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186217) (lf 855774093315112996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 972878684850667656) (lf 13087752250) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998013082) (lf 9298167906335885885470) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 130856849883196) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 8707664936990316838954) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727112241189) (lf 927853686511222860) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389105) (lf 8265042160611307880494) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547)) (node (lf 115457138711701987074490430) (lf 9445777902016500924472) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1105927) (lf 3178809) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285802504266) (lf 1004403881100640264) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8389501005) (lf 765693304540315668) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1080947481909264408) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 116009885728810) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8707908128071660404772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 837769590141796392) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 1071986468652433516) (lf 1728667) (lf 1728667)) (node (lf 16443580601) (lf 8707718980185845383210) (lf 16443580601) (lf 16443580601))) (node (node (lf 57728185999369) (lf 105563317338136) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 8560117987306438590472) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 1071971067906097212) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9740061028098481635332) (lf 3260741) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124835161333678120) (lf 13691240524) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 44535523106831) (lf 1004396184921784334) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 7010510435711887654948) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (node (lf 31339772715033) (lf 8264925058224903012382) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 1004403883784994864) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014896) (lf 801731997163995174) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 158336117375006) (lf 1008913529116033048) (lf 158336117375006) (lf 158336117375006)) (node (lf 106115691372719) (lf 105561572507688) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980353237) (lf 8707529810309797806088) (lf 16980353237) (lf 16980353237)) (node (lf 8523833403) (lf 882802288551755824) (lf 8523833403) (lf 8523833403))) (node (node (lf 7315365931) (lf 113260301500446) (lf 7315365931) (lf 7315365931)) (node (lf 6912860231) (lf 1080966173606936634) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 8707908152260916215888) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 105564793733166) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614601) (lf 9298239982621621616704) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 8560027918612425900046) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 12416606373) (lf 711652312464211992) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434569) (lf 1004407181514620964) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317645164718) (lf 8707655926492527198244) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3825410057) (lf 10603749406) (lf 3825410057) (lf 3825410057)) (node (lf 34638576115755) (lf 7822320294045380313118) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 122608297689148) (lf 6510288921) (lf 6510288921)) (node (lf 16443662549) (lf 8781713119864653971494) (lf 16443662549) (lf 16443662549))) (node (node (lf 88859811120685952352403462) (lf 1008913530592428078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592305) (lf 7822239238048180518958) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 7231871349203642138632) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 1062947375842558002) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 138550679928886) (lf 131404458762415) (lf 131404458762415)) (node (lf 7181295691) (lf 9298167936022699835476) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 1062927584633257998) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198697607) (lf 3342691) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638441930803) (lf 7600959361861928157208) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353737) (lf 116009617293350) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186161) (lf 1062939679261163556) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1302683) (lf 13087801408) (lf 1302683) (lf 1302683)) (node (lf 8389107771) (lf 1134993975972691998) (lf 8389107771) (lf 8389107771)) (node (lf 1007691) (lf 140751649374268) (lf 1007691) (lf 1007691)) (node (lf 2023607) (lf 8560118005998136262698) (lf 2023607) (lf 2023607))) (node (node (lf 31338833174537) (lf 116561319805012) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624272048) (lf 918829989951537198) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 6789194527430081380360) (lf 1925283) (lf 1925283)) (node (lf 70927023841377) (lf 1044939574134423612) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597689991) (lf 3309881) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 112163608428616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 936823494854443016) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 828743699323617300) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981044251920580612) (lf 3408241) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 837756396002148382) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 950367284923760682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 9445795905419894161444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 105014032031887) (lf 16912449603) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 1080963973643681832) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 1153055659991761012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248755897) (lf 8707908131370195288106) (lf 17248755897) (lf 17248755897))) (node (node (lf 102816082649227) (lf 116558433779736) (lf 102816082649227) (lf 102816082649227)) (node (lf 97926681115941660810297348) (lf 9298167919530025418806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 855758700152324104) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 1071984262045827132) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 16107577518) (lf 138552290541646) (lf 16107577518) (lf 16107577518)) (node (lf 100949364644900102929465358) (lf 1004407180038225934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61029808201775) (lf 8781397866791225835556) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 3691192343) (lf 3473789) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937331224) (lf 6863008537417445982238) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777815) (lf 950373882396278832) (lf 1777815) (lf 1777815)) (node (lf 9445818463007429755056) (lf 8707691956389057855526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 417827) (lf 819744752982736926) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 1135017065582231592) (lf 105015911309471) (lf 105015911309471)) (node (lf 2072797) (lf 6567779555349635563528) (lf 2072797) (lf 2072797)) (node (lf 16846315707) (lf 1071953475719888944) (lf 16846315707) (lf 16846315707))) (node (node (lf 7315365925) (lf 138549069316126) (lf 7315365925) (lf 7315365925)) (node (lf 15503843527) (lf 8265042170506912530496) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 116559910174766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 9298077857433082495048) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 8707610878401625505806) (lf 16175145161) (lf 16175145161))) (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (node (lf 16443138213) (lf 918817891967893528) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192781) (lf 1062965521542905892) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202605) (lf 828752495416639524) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 101715094462601) (lf 11678277678) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001528610995) (lf 9298077834343338311710) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777877) (lf 122609505796156) (lf 1777877) (lf 1777877)) (node (lf 16980549845) (lf 792726996932493354) (lf 16980549845) (lf 16980549845))) (node (node (lf 819750800901554310) (lf 1008908582051905594) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 70922862567481) (lf 7600896323561772761134) (lf 70922862567481) (lf 70922862567481)) (node (lf 106994141370981130044981282) (lf 8781397851398063046664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975708) (lf 882806686598266936) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 123157785346106) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772278987) (lf 9298240000213807661152) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 6125057704176870785044) (lf 1941613) (lf 1941613))) (node (node (lf 927837190347636870) (lf 3309929) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 65424767508519) (lf 8265060162915189489688) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898670280) (lf 1062965521677123622) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926083956785) (lf 8560145024297365651492) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671579283) (lf 13825761358) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244527) (lf 900815587817930792) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810635) (lf 1044957721847988286) (lf 1810635) (lf 1810635)) (node (lf 16577896681) (lf 855777391849996330) (lf 16577896681) (lf 16577896681))) (node (node (lf 26940786647049) (lf 123158389571680) (lf 26940786647049) (lf 26940786647049)) (node (lf 140750441873584) (lf 9298167915131978907694) (lf 140750441873584) (lf 140750441873584)) (node (lf 8929278100447367282850) (lf 8560081958509419560968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70927023611969) (lf 1153025966801928252) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3277119) (lf 10134610055) (lf 10134610055)) (node (lf 7583703087) (lf 131954818023496) (lf 7583703087) (lf 7583703087)) (node (lf 14832771277) (lf 1044957718224109576) (lf 14832771277) (lf 14832771277)) (node (lf 139104127590605) (lf 1044916484390223892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268876947) (lf 3391859) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 954849988058611742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 1044957720505810986) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 765703200144965670) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552459918) (lf 1597566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672799) (lf 102263037575208) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 6789041405042750504968) (lf 6241820749) (lf 6241820749)) (node (lf 1153056760913395896) (lf 801737494722134064) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1053937981793255562) (lf 10201579544) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 125908377247941) (lf 8265006138411358617658) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1062924286098374664) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 1099008059235991612) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109960357789828) (lf 3457357) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 14228111444) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 950352989795991572) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567638062) (lf 765702100633337892) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 1515703) (lf 8855256897381701435422) (lf 1515703) (lf 1515703)) (node (lf 1827015) (lf 1062972119417978928) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 936839987327369254) (lf 16846332147) (lf 16846332147))) (node (node (lf 1466531) (lf 1008895937332641822) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 112158642372648) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 7231862342004387381256) (lf 778271) (lf 778271)) (node (lf 70926889558125) (lf 8707718983484380266544) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1433647) (lf 12482723880) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 8855355995265201438784) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9445669789237164769288) (lf 16577781927) (lf 16577781927)) (lf 3260687))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 14227767336) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745221) (lf 927847084810944576) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 9003074032256896827400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 12550856883) (lf 16107159664) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125265038) (lf 1004396186398179364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 8781415881189735350308) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282224791) (lf 3539327) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 8855274911780210950174) (lf 1581241) (lf 1581241)) (node (lf 2023575) (lf 122607895019576) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 1153012772662378534) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125355399856260) (lf 107212987940894) (lf 125355399856260) (lf 125355399856260)) (node (lf 35738356260921) (lf 1135030259721961512) (lf 35738356260921) (lf 35738356260921)) (node (lf 8657838161) (lf 9002749773083725561864) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658419772) (lf 8707908134668730171440) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 105015240155307) (lf 102266795671606) (lf 105015240155307) (lf 105015240155307)) (node (lf 7969930299079227113608) (lf 1135017065716875336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 8707655914397899292686) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593105863866925062) (lf 3473761) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443023509) (lf 83571339755544) (lf 16443023509) (lf 16443023509)) (node (lf 132505178595533) (lf 1099000915631702052) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202577) (lf 8707691955289546227748) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 972861642219094152) (lf 13087719478) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855786745484361882) (lf 8265096195010743402526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777865) (lf 129749620613180) (lf 1777865) (lf 1777865)) (node (lf 16980549861) (lf 8781442906086034505770) (lf 16980549861) (lf 16980549861))) (node (node (lf 26940786663461) (lf 918844288233209928) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657575993) (lf 8265006131814288850990) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 7010528434717234380808) (lf 1876131) (lf 1876131)) (node (lf 115457138711704186634747998) (lf 8707718987882426777656) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 112163071557696) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 1004392885984198664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 747678906030800916) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9298167903037351002136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 950357389318963242) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 8560226089090658467876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269909) (lf 15033720928) (lf 1269909) (lf 1269909)) (node (lf 35738356146207) (lf 1080959575597105192) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 1062977069569114216) (lf 1826971) (lf 1826971)) (node (lf 17248985305) (lf 1071950177185005610) (lf 17248985305) (lf 17248985305))) (node (node (lf 31339370061833) (lf 95667712540696) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 7084387493895012302902) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 828737102253850632) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 1153029265336860732) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703081) (lf 123158993305676) (lf 7583703081) (lf 7583703081)) (node (lf 15906611405) (lf 1004392886386851854) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930598604) (lf 6494001601647080685604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268876933) (lf 3252619) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 6862972508620426952734) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 1098994318964588586) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 8560081975002093977638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6510092319) (lf 900827138058944536) (lf 6510092319) (lf 6510092319)) (node (lf 106115691405495) (lf 1008911876090232872) (lf 106115691405495) (lf 106115691405495)) (node (lf 16980386013) (lf 6272559592575707807752) (lf 16980386013) (lf 16980386013)) (node (lf 8523849851) (lf 8707691961886615994416) (lf 8523849851) (lf 8523849851))) (node (node (lf 7315267627) (lf 105563719991326) (lf 7315267627) (lf 7315267627)) (node (lf 8412670172895966150788) (lf 9298167921729048674362) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7674701293364533772296) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 9445615775728450175038) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 1032232) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877828) (lf 8855446067257749012544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960348811304) (lf 6272631653468280750094) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1663115) (lf 3391829) (lf 1663115) (lf 1663115)) (node (lf 16308986035) (lf 6862900447727854010392) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412365) (lf 1004403882979688484) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 7010555471708161441828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677893641) (lf 10201096216) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399027) (lf 8855301933377975222302) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 1062972119954849848) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 8707800042780114944038) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88859811120685952419553314) (lf 123156241842216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356228145) (lf 138546921832488) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214564942040) (lf 6789149491433807593480) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224768237) (lf 9445804919216218685488) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 116560447045686) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 1135019264740130892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 855761998687207438) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198697611) (lf 3195235) (lf 113811198697611) (lf 113811198697611)) (node (lf 134152365310100) (lf 8264979098121896673304) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085556937) (lf 1004396186532397094) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 882795691481989156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850651272) (lf 12885426211) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126002723126591642) (lf 1008893186406088734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 134154579509308) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 828755793951522858) (lf 8523800631) (lf 8523800631))) (node (node (lf 31339370061863) (lf 1135020364117164099) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197744825) (lf 9298059828740921819182) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 8707628889501600137224) (lf 1892515) (lf 1892515)) (node (lf 115457101795695841518534718) (lf 9445795916415010439224) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 131954281152576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285802504260) (lf 116007604027400) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016824881924623630630988) (lf 792714902304587796) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091751) (lf 1134990677437808664) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 122606955495466) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 8781695104366632828964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595983) (lf 16107044931) (lf 2080595983) (lf 2080595983)) (node (lf 34638576148511) (lf 864791188308672552) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 1099008066416705644) (lf 2056395) (lf 2056395)) (node (lf 16443449529) (lf 9445588743135569625130) (lf 16443449529) (lf 16443449529))) (node (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 864791192469504054) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 8707691939896383438856) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 1098992666072973372) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607919) (lf 116562057658446) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028331806735) (lf 1004403881503293454) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 7674593222366639472676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1745045) (lf 3375485) (lf 1745045) (lf 1745045)) (node (lf 35737953443865) (lf 8855220868584682405918) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 116010288382000) (lf 1827033) (lf 1827033)) (node (lf 8892402629997261095088) (lf 8707664934791293583398) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 1080971123154092056) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 918844280247222312) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 6125057697579801018376) (lf 1810645) (lf 1810645)) (node (lf 16980599027) (lf 936845484885508144) (lf 16980599027) (lf 16980599027))) (node (node (lf 4094042149) (lf 116558836432926) (lf 4094042149) (lf 4094042149)) (node (lf 13893181639) (lf 1135009369135480890) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 8560172030501967134728) (lf 7047274535) (lf 7047274535)) (node (lf 3449251) (lf 9445804936808404729936) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 61027123585063) (lf 109962840309806) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 1080969472141819968) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8707601871202370748430) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 12416606357) (lf 783709901133512728) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192783) (lf 950373881590972452) (lf 62128917192783) (lf 62128917192783)) (node (lf 1076488969238724782) (lf 8781442902787499622436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5973155865) (lf 13087522846) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 8265042151815214858270) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 116011630624828) (lf 5973286937) (lf 5973286937)) (node (lf 2007283) (lf 9445795906519405789222) (lf 2007283) (lf 2007283))) (node (node (lf 100617059360903) (lf 1135002774548742190) (lf 100617059360903) (lf 100617059360903)) (node (lf 70922862583857) (lf 8264961095818015064110) (lf 70922862583857) (lf 70922862583857)) (node (lf 876647) (lf 7674593206973476683784) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 1153019369732145202) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 12214845494) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893214411) (lf 1008922873220038740) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 1071934784022216718) (lf 16846250155) (lf 16846250155))) (node (node (lf 113811198828687) (lf 3178857) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322191048) (lf 122606687060006) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084153425) (lf 1071946878650122276) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1269907) (lf 13423370312) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 819750793317302312) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 140746079068220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 8707691958588081111082) (lf 16577880247) (lf 16577880247))) (node (node (lf 57728185999399) (lf 1080987066810892384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231119024) (lf 8265096203806836424750) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 792708305234821128) (lf 1990851) (lf 1990851)) (node (lf 70927023841345) (lf 1062953972912341052) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 113263120072776) (lf 1450033) (lf 1450033)) (node (lf 13758980293) (lf 950373879711924232) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091621) (lf 8707691946493453205524) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802102669479) (lf 864777994169024542) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 950373881993625642) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 9445804912619148918820) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 105014031999119) (lf 16913031292) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 1135007169977434152) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 6051171642093026263048) (lf 6510321749) (lf 6510321749)) (node (lf 15638143161) (lf 9445777894319919530026) (lf 15638143161) (lf 15638143161))) (node (node (lf 129205167055019) (lf 123155503644696) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115943859833552900) (lf 1008906380545622070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 882780298319200264) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 1099005860212703292) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 110511187370117) (lf 3490121) (lf 110511187370117) (lf 110511187370117)) (node (lf 131954281685166) (lf 123159530176596) (lf 131954281685166) (lf 131954281685166)) (node (lf 100949364644900102929432590) (lf 1044957718626762766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 9445480653445977653284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691241495) (lf 3506557) (lf 3691241495) (lf 3691241495)) (node (lf 1405158271937216536) (lf 7084369466302363254814) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1728711) (lf 1004417077924724784) (lf 1728711) (lf 1728711)) (node (lf 8255348851) (lf 9445561719338782097446) (lf 8255348851) (lf 8255348851))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 105015911243935) (lf 109959619084328) (lf 105015911243935) (lf 105015911243935)) (node (lf 794719) (lf 6789140484234552836104) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 1098975073886765104) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351139265060618276) (lf 10604232734) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 13893165191) (lf 9298059838636526469184) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863)) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 123156980039726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311039013001) (lf 918844283602698312) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 6494019603950962294798) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13691338884) (lf 3391835) (lf 13691338884) (lf 13691338884)) (node (lf 16443138197) (lf 927825091356852248) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192777) (lf 1062972118612672548) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 7010591500505180471332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094446217) (lf 11677491246) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 8265069173412979130398) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 127557509644348) (lf 14564368537) (lf 14564368537)) (node (lf 2072821) (lf 7010555475006696325162) (lf 2072821) (lf 2072821))) (node (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362575921) (lf 7822257252446690033710) (lf 4362575921) (lf 4362575921)) (node (lf 1892581) (lf 9445480638052814864392) (lf 1892581) (lf 1892581)) (node (lf 1153060609606910172) (lf 936849882932019256) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 13221568645) (lf 13221568645)) (node (lf 105015105904783) (lf 131953878499386) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 1080987064327864416) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930667) (lf 6272631656766815633428) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927837191354310794) (lf 3342697) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34638307680295) (lf 8855355973274968883224) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898653896) (lf 1071979318001647654) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 111225898279995991999184944) (lf 8707718976887310499876) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10671579275) (lf 13825065027) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 918829986595848232) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 1062972120357503038) (lf 2056413) (lf 2056413)) (node (lf 17249001705) (lf 882798990016872490) (lf 17249001705) (lf 17249001705))) (node (node (lf 57727649128485) (lf 131954482593904) (lf 57727649128485) (lf 57727649128485)) (node (lf 1597507) (lf 1008901982499110958) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8707655911099364409352) (lf 1876069) (lf 1876069)) (node (lf 70926889525345) (lf 936856480001851452) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 138551887888456) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906513101) (lf 1062972116733624328) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 1062930883168141332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220755) (lf 3178869) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 1008893184392364062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 1062965521945559082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347121) (lf 8560054953404329705510) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581552427150) (lf 878288798956634136) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216607263) (lf 900825483422728232) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369941) (lf 639585917903945736) (lf 8389369941) (lf 8389369941)) (node (lf 1108019664322756792) (lf 8707664940288851722288) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1053944578863022218) (lf 10603528222) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670172896167502018) (lf 864793391492759610) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1071931485487333384) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 1153051255569743932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900803497552822404) (lf 3490125) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289668611578869858322) (lf 131956428636256) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967695) (lf 950356288330924052) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332299202606) (lf 7010528450110397169700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282175639) (lf 3408255) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 819742002056183838) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023647) (lf 1098994319367241776) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 1044926379994873894) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 1008913529518686238) (lf 1351717) (lf 1351717)) (node (lf 864796144299262110) (lf 1080977167783411752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843423) (lf 7674584199774221926408) (lf 1843423) (lf 1843423)) (node (lf 70926889558077) (lf 9002866888664269963312) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 26941189349415) (lf 12885426216) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 9298077853035035983936) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8707908112678497615880) (lf 15503777959) (lf 15503777959)) (lf 3293455))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 61026184060943) (lf 15033172008) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166948361) (lf 8265096213702441074752) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 9445795890026731372552) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171595) (lf 3244369) (lf 1171595) (lf 1171595)) (node (lf 12282388627) (lf 16912466044) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092016033906830) (lf 950356289404665892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058031) (lf 9445498667844487168036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159239) (lf 1335363) (lf 12282159239) (lf 12282159239)) (node (lf 1515673) (lf 837756400565698590) (lf 1515673) (lf 1515673)) (node (lf 9076798002143725928598) (lf 1004407182856798264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 8560145025396877279270) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368103) (lf 100066497314856) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 123153758814248) (lf 35738356260913) (lf 35738356260913)) (node (lf 106390194929471084095537232) (lf 9445471630853560107016) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672658288700) (lf 9445777897618454413360) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 105565330604086) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 8855446073854818779212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8781442890692871716878) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044522893318) (lf 3490145) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101167016476820) (lf 9297942723055982067736) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573321) (lf 1153037514090479652) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202545) (lf 8781478931584518651940) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 972878684850667668) (lf 12483584058) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004372998078634) (lf 954849990877544478) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564270233) (lf 129757338239036) (lf 14564270233) (lf 14564270233)) (node (lf 16980549845) (lf 9002803834970951778346) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338833174565) (lf 927851487487967304) (lf 31338833174565) (lf 31338833174565)) (node (lf 8657575985) (lf 9298023799943902789678) (lf 8657575985) (lf 8657575985)) (node (lf 1925351) (lf 7231889363602151653384) (lf 1925351) (lf 1925351)) (node (lf 115457138711704186634616894) (lf 8707800052675719594040) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 113262583201856) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458500) (lf 950352988990685192) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584194637) (lf 6494019607249497178132) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3211631) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1008889887871205400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990867) (lf 950360687853895722) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 8707800041680603316260) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1810581) (lf 15033172035) (lf 1810581) (lf 1810581)) (node (lf 69823350956079) (lf 1135002771930857512) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 1071984269629177960) (lf 1728715) (lf 1728715)) (node (lf 17248985273) (lf 1153014971685634090) (lf 17248985273) (lf 17248985273))) (node (node (lf 57728186064937) (lf 100065759117336) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630403) (lf 8264979114614571089974) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 7010591485112017682440) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 1044949469739221052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 7583834161) (lf 131955086458956) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132676) (lf 1004393985898496014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399366860) (lf 6789149506826970382372) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14295441557) (lf 3449251) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558569) (lf 7084333437505344225310) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 1153037514493132842) (lf 974919) (lf 974919)) (node (lf 141303419117745) (lf 8707655927592038826022) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6510092313) (lf 918841536568459288) (lf 6510092313) (lf 6510092313)) (node (lf 106115691405487) (lf 1080969471201902632) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843421) (lf 666607515668217864) (lf 1843421) (lf 1843421)) (node (lf 8389615731) (lf 9445561724836340236336) (lf 8389615731) (lf 8389615731))) (node (node (lf 4093992997) (lf 109961766567966) (lf 4093992997) (lf 4093992997)) (node (lf 1630279) (lf 1008908579568877626) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 8560145008904202862600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 9445795919713545322558) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 34637770743823) (lf 100067235512366) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485877768) (lf 9298167925027583557696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960214593576) (lf 6789140487533087719438) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403045515) (lf 3473749) (lf 10403045515) (lf 10403045515)) (node (lf 133603213631667) (lf 8264852997332330070040) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 116009483075620) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 7674638258362913259556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3825410069) (lf 13087473688) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399019) (lf 9298023791147809767454) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 1071979319209607224) (lf 5973385241) (lf 5973385241)) (node (lf 1675407238955302996) (lf 8707908129171172032550) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 88859811084653856798556166) (lf 138551552344104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592313) (lf 6863008546213539004462) (lf 4362592313) (lf 4362592313)) (node (lf 1153045214564942032) (lf 747672308961034248) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139105067245805) (lf 8707691962986127622194) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 123157516910646) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 1008919574685155406) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 882783596854083598) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 3228003) (lf 96217938911367) (lf 96217938911367)) (node (lf 134152767963284) (lf 9298023787849274884120) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178579145) (lf 1004399485067329574) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 936838887815741476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 9298239963929923944478) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 134155384815676) (lf 761883) (lf 761883)) (node (lf 2023667) (lf 7231952432688632627242) (lf 2023667) (lf 2023667))) (node (node (lf 26940786663433) (lf 1080980471888609364) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744817) (lf 8265060175009817395246) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 8781415865796572561416) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 882809985133166652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3227961) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 138551351017536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 122604673794056) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 7010555462912068419604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46730922074117) (lf 3342703) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091735) (lf 783713199668396062) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 950363986388828202) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 9445777891021384646692) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4228112399) (lf 16107724912) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705591) (lf 927841584031383592) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1153051261945249900) (lf 1663131) (lf 1663131)) (node (lf 17248887001) (lf 8707800044979138199594) (lf 17248887001) (lf 17248887001))) (node (node (lf 3959808043) (lf 112160387203096) (lf 3959808043) (lf 3959808043)) (node (lf 55531042054213) (lf 8265060179407863906358) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564517) (lf 8781478916191355863048) (lf 7852564517) (lf 7852564517)) (node (lf 141304224555201) (lf 1153035862406725692) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740205152082650513412) (lf 3342661) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12886352046) (lf 123159127523406) (lf 12886352046) (lf 12886352046)) (node (lf 100949364644900102929465414) (lf 116008006680590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 8560036937906308562980) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617518104) (lf 9297942726354516951070) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777863) (lf 122607358148656) (lf 1777863) (lf 1777863)) (node (lf 9445818464107209818288) (lf 828753594928267302) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 319523) (lf 1135014318682636312) (lf 319523) (lf 319523)) (node (lf 106115691307167) (lf 1008916274136809512) (lf 106115691307167) (lf 106115691307167)) (node (lf 16980353229) (lf 6272631650169745866760) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 1044931877553012784) (lf 16980599019) (lf 16980599019))) (node (node (lf 7315267621) (lf 123155906297886) (lf 7315267621) (lf 7315267621)) (node (lf 15503794375) (lf 7527172407557188288576) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 8781532959386884407304) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 9003074085033454960744) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 1135012667670364224) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 9445471634152094990350) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 16443187379) (lf 864774695634141208) (lf 16443187379) (lf 16443187379)) (node (lf 53331750395977) (lf 1004417077119418404) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 9445525689442251440164) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252196339615170568) (lf 1335336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 8265060166213724373022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 122608700391484) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 6567833617236861780010) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005875364007) (lf 1135014320159031342) (lf 127005875364007) (lf 127005875364007)) (node (lf 8657575999) (lf 819750798149206062) (lf 8657575999) (lf 8657575999)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 8707718984583891894322) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 105015105904807) (lf 105565599039546) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772262603) (lf 9298239993616737894484) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1152999578522845198) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206178758790) (lf 3211625) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638441930791) (lf 8265042148516679974936) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 1004407181648838694) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084153393) (lf 1098968476816998436) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1269899) (lf 13690830915) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 837765192095219752) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 140752454680636) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 8781478934883053535274) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441922744) (lf 9298113871936450363438) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 7231916385199915925512) (lf 1990819) (lf 1990819)) (node (lf 70927023743073) (lf 1071961172301299772) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 3288719401) (lf 116561655005256) (lf 3288719401) (lf 3288719401)) (node (lf 15906480331) (lf 936823495659749384) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823949) (lf 855765297222090772) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243039678253408260) (lf 3482023) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015642841255) (lf 918821190502776862) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 1004417077522071594) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 6494019617145101828134) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999886538786652302) (lf 1335422) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638307647519) (lf 100064014286888) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321741) (lf 6124958618387998687240) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913527000) (lf 8781713122063677227050) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 837765199679471754) (lf 131951596797976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 125907840344261) (lf 1080963974583681078) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 936823494652952584) (lf 15638241477) (lf 15638241477)) (node (lf 141303419248833) (lf 1153049056546455612) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 83572078723204) (lf 3375437) (lf 83572078723204) (lf 83572078723204)) (node (lf 131954281685166) (lf 131955623329876) (lf 131954281685166) (lf 131954281685166)) (node (lf 131405666967755) (lf 1062972117136277518) (lf 131405666967755) (lf 131405666967755)) (node (lf 110621361578709332567834670) (lf 6494019616045590200356) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268893331) (lf 3539325) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 7600878300367170224158) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 1044957720908464176) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 855775192826740774) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368227) (lf 864780749256523806) (lf 1368227) (lf 1368227)) (node (lf 105015642808479) (lf 1008918473160097832) (lf 105015642808479) (lf 105015642808479)) (node (lf 778319) (lf 738665109706276872) (lf 778319) (lf 778319)) (node (lf 1135045111048913082) (lf 1153018270220517424) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1351139265865973802) (lf 11677319208) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 15503777927) (lf 900825487046672448) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831)) (lf 3326217)))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 131953073193006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 9298167929425630068808) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 765690006005432334) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 12416491669) (lf 954846689523728408) (lf 12416491669) (lf 12416491669)) (node (lf 12396716465226540220488) (lf 1071972720797663268) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 70926084202601) (lf 7231952429390097743908) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 119309428007061) (lf 13087653934) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001528610987) (lf 8855364983772758523934) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 127558314950716) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 7674638261661448142890) (lf 16443547861) (lf 16443547861))) (node (node (lf 1035923583015338118) (lf 1080971125838446656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8657575997) (lf 8264979110216524578862) (lf 8657575997) (lf 8657575997)) (node (lf 1925349) (lf 6494019600652427411464) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 1044936275599523896) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1220741) (lf 3227955) (lf 1220741) (lf 1220741)) (node (lf 131404458746027) (lf 138550948364346) (lf 131404458746027) (lf 131404458746027)) (node (lf 8634004080183119200394) (lf 1135030259856408672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501035) (lf 6493992585651732906004) (lf 8389501035) (lf 8389501035))) (node (node (lf 927837191354310790) (lf 3178861) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34638307581975) (lf 9298077831044803428376) (lf 34638307581975) (lf 34638307581975)) (node (lf 696403) (lf 1153044111294464038) (lf 696403) (lf 696403)) (node (lf 111225898279995991998988336) (lf 9445588739837034741796) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12550660251) (lf 13826023502) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 927837185984806952) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 1071979319612260414) (lf 1810587) (lf 1810587)) (node (lf 17249001657) (lf 936842186350624810) (lf 17249001657) (lf 17249001657))) (node (node (lf 31338833158153) (lf 138551552360572) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 9298239972726016966702) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 9445525674049088651272) (lf 7315726437) (lf 7315726437)) (node (lf 70926889525313) (lf 1044942872669356092) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 13422805064) (lf 62125695688745) (lf 62125695688745)) (node (lf 130306960629957) (lf 1071979315988381704) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416036) (lf 1153002877057728532) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268876933) (lf 3195253) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 1080950779504033822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1062972119015325738) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 8707628905994274553894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140077751713934) (lf 89620398538776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96111964126363120197550110) (lf 918839882200645672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8389369933) (lf 7674485120582419595272) (lf 8389369933) (lf 8389369933)) (node (lf 1153056760108089528) (lf 828759092486406192) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8633913991695749628042) (lf 95668115193886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7822338331541218279556) (lf 8265042167208377647162) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1098953083654209544) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1153052355081388092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109961364447366) (lf 3359055) (lf 109961364447366) (lf 109961364447366)) (node (lf 11289920815357227327522) (lf 138553498501216) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297862) (lf 116008409333780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361574202983892762670) (lf 7674611236765148987428) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 7084387480700872769566) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 1153037514895786032) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 1062940778772791334) (lf 16846315699) (lf 16846315699))) (node (node (lf 2751766533) (lf 1080971123556745246) (lf 2751766533) (lf 2751766533)) (node (lf 864796144030826654) (lf 1135020364117164072) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (node (lf 70926889492541) (lf 8707746005082144538672) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 26941189349391) (lf 13422362664) (lf 26941189349391) (lf 26941189349391)) (node (lf 40136939708425) (lf 918839885556187200) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3490079) (lf 548883) (lf 548883)) (node (lf 34637770743847) (lf 16107044904) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259970569) (lf 9298113881832055013440) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 9445831918823750402056) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269899) (lf 3342673) (lf 1269899) (lf 1269899)) (node (lf 16308953267) (lf 711652306692849688) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1004399484933111844) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 6789194542823244169252) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6715326495144419672198) (lf 107212584542232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 7600923336363444011038) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 1044957721445335096) (lf 1777753) (lf 1777753)) (node (lf 1675407238955417700) (lf 8707718977986822127654) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 30239724216359) (lf 105564055535656) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592317) (lf 1135039055815114792) (lf 4362592317) (lf 4362592317)) (node (lf 9445746397716005191888) (lf 6272640657369000624136) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 114852675792889672121417788) (lf 9003074054247129382960) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 131403519221931) (lf 112162400469046) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 9298167931624653324364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 828740400788733966) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938911371) (lf 3514795) (lf 96217938911371) (lf 96217938911371)) (node (lf 134152768077988) (lf 8264961083723387158552) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178595529) (lf 1153044111160246308) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 9445561718239270469668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822186296669536392) (lf 12482797626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 8855446048566051340318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777817) (lf 130856044576828) (lf 1777817) (lf 1777817)) (node (lf 8523800691) (lf 9445525692740786323498) (lf 8523800691) (lf 8523800691))) (node (node (lf 22542605918217) (lf 1135017070347386952) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241712) (lf 864786794422992942) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887)) (node (lf 115457138711704186097745982) (lf 8707908139066776682552) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 116561118134336) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124497688531386436) (lf 1004396184519131144) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 6789167512429386874900) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 9298239960631389061144) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 1004403883382341674) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 9445669804630327558180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14765211796) (lf 15033983072) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 95665967710248) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 1153049062921994344) (lf 2056403) (lf 2056403)) (node (lf 16443580633) (lf 8560145027595900534826) (lf 16443580633) (lf 16443580633))) (node (node (lf 57727649128457) (lf 102264782405656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 837769594705231926) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 7674674271766769500168) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 1062963868517138492) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446953) (lf 138552156323916) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 950352989393338382) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 747687702123823140) (lf 1957999) (lf 1957999))) (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 35737953558553) (lf 7600842271570151194654) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1153044111562899498) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014928) (lf 9445525690541763067942) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 158336117096472) (lf 954870333587488792) (lf 158336117096472) (lf 158336117096472)) (node (lf 106115691405471) (lf 1135012667535654952) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 7674512142180183867400) (lf 14832804045) (lf 14832804045)) (node (lf 8389615675) (lf 855780690384879664) (lf 8389615675) (lf 8389615675))) (node (node (lf 7315218469) (lf 112160789856286) (lf 7315218469) (lf 7315218469)) (node (lf 5302198343) (lf 9298239979323086733370) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 8707718961494147710984) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8707908145663846449220) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 61027123585067) (lf 102266258800686) (lf 61027123585067) (lf 61027123585067)) (node (lf 110514274869385) (lf 1008911878103760960) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 738668408241160206) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3490133) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 8855148807692109463576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 122606552842276) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913600174) (lf 8560081973902582349860) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 31337759285257) (lf 10940039198) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 864777998329970718) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 1153044112502423608) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 8781695105466144456742) (lf 16980549875) (lf 16980549875))) (node (node (lf 88859811120682653817520134) (lf 10939777064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862583865) (lf 7084369475098456277038) (lf 70922862583865) (lf 70922862583865)) (node (lf 1153045214564909264) (lf 7010510420318724866056) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304224719085) (lf 1044932977064640562) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 131953610063926) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 1135020364251758670) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1044913185855340558) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 3309923) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 7527172385566955733016) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 1004403883113906214) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186193) (lf 1044925280483246116) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3959676955) (lf 12885450816) (lf 3959676955) (lf 3959676955)) (node (lf 68723839311931) (lf 1080950780444147742) (lf 68723839311931) (lf 68723839311931)) (node (lf 680011) (lf 140746078969916) (lf 680011) (lf 680011)) (node (lf 2023655) (lf 7674674290458467172394) (lf 2023655) (lf 2023655))) (node (node (lf 57727649128487) (lf 1135023667417153620) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197695665) (lf 9298077843139431333934) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 9445498652451324379144) (lf 1925315) (lf 1925315)) (node (lf 70927023841393) (lf 936853181466918972) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 12885934144) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432139) (lf 1004407179635572744) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873101) (lf 8707655917696434176020) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243006692703223812) (lf 3375473) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505339063) (lf 819741997224230942) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 1004407181917274154) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 8781713118765142343716) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572064459407374) (lf 16912769148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 1008906378532012072) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 1153052361456877678) (lf 2056347) (lf 2056347)) (node (lf 17248886969) (lf 9445669807928862441514) (lf 17248886969) (lf 17248886969))) (node (node (lf 90068884532267569981440010) (lf 113259898847256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681079912863791333380) (lf 9298077847537477845046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9445561702846107680776) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 1062977062656868412) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760605869319544422404) (lf 3375433) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131954281685166) (lf 131955220676686) (lf 131954281685166) (lf 131954281685166)) (node (lf 100948774286038799349235726) (lf 122605076447246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 8707610890496253411364) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 1405158271937331240) (lf 783713205037154334) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2023641) (lf 950367285326413872) (lf 2023641) (lf 2023641)) (node (lf 9445818464106941382832) (lf 8560118003799113007142) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 352291) (lf 107212585287704) (lf 352291) (lf 352291)) (node (lf 105015911309487) (lf 1080973869248479272) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810637) (lf 6493992579054663139336) (lf 1810637) (lf 1810637)) (node (lf 16980598971) (lf 1062946276330930224) (lf 16980598971) (lf 16980598971))) (node (node (lf 7315365937) (lf 131951999451166) (lf 7315365937) (lf 7315365937)) (node (lf 13490512007) (lf 7600959383852160712768) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 9445615746041636225032) (lf 16040927463) (lf 16040927463)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 61027123585039) (lf 113261375242286) (lf 61027123585039) (lf 61027123585039)) (node (lf 119310502109321) (lf 8265060189303468556360) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 747675607495917582) (lf 15638241481) (lf 15638241481))) (node (node (lf 1679499) (lf 3490135) (lf 1679499) (lf 1679499)) (node (lf 12013838485) (lf 900803493189976088) (lf 12013838485) (lf 12013838485)) (node (lf 62127843418185) (lf 1044957720103157796) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 801730897652367396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462613) (lf 1597480) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276715) (lf 8855355976573503766558) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 116012436029500) (lf 14564368585) (lf 14564368585)) (node (lf 16980549861) (lf 6789194546121779052586) (lf 16980549861) (lf 16980549861))) (node (node (lf 127005338427527) (lf 1135014320695902262) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362575929) (lf 7084387489496965791790) (lf 4362575929) (lf 4362575929)) (node (lf 942187) (lf 8707610875103090622472) (lf 942187) (lf 942187)) (node (lf 1153060609606975724) (lf 855785088431390776) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 116560715481146) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 1135023662786642004) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 8781713106670514438158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394254614662) (lf 3228009) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772698647) (lf 7600977376260437671960) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080987069898670284) (lf 1044957720237375526) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129454063665) (lf 1153011673150750756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1532059) (lf 13691805772) (lf 1532059) (lf 1532059)) (node (lf 35738356244535) (lf 864786790262095912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 1004417078864248894) (lf 1810643) (lf 1810643)) (node (lf 17249001717) (lf 9445561721537805353002) (lf 17249001717) (lf 17249001717))) (node (node (lf 31339370061861) (lf 1135030264486920288) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441922736) (lf 8855446057362144362542) (lf 140750441922736) (lf 140750441922736)) (node (lf 1597603) (lf 7674638242969750470664) (lf 1597603) (lf 1597603)) (node (lf 70927023743041) (lf 1098982770468175932) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355786375) (lf 3244351) (lf 13355786375) (lf 13355786375)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 14027432133) (lf 1004417075240370184) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091597) (lf 936830091722719252) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268876947) (lf 3506545) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 927828389891735582) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1044951123436044330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 6789167522324991524902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552459926) (lf 1032259) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672815) (lf 1008908577555300392) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389402717) (lf 6272532570977943535624) (lf 8389402717) (lf 8389402717)) (node (lf 1153056760913526968) (lf 9445795908718429044778) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 117111478853765) (lf 1135007170112225334) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1044909887320457224) (lf 15638241445) (lf 15638241445)) (node (lf 1157563658807279808) (lf 1071986461069115452) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 900803497552822404) (lf 3391821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107700401) (lf 138552693194836) (lf 16107700401) (lf 16107700401)) (node (lf 114912858300559) (lf 1071979316391034894) (lf 114912858300559) (lf 114912858300559)) (node (lf 110620845065368920025317422) (lf 6789167521225479897124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 8264961087021922041886) (lf 12416639129) (lf 12416639129)) (node (lf 1728663) (lf 1062965522348212272) (lf 1728663) (lf 1728663)) (node (lf 111830139851395719213236274) (lf 882796790993616934) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1400995) (lf 878307491057238046) (lf 1400995) (lf 1400995)) (node (lf 864796144299327662) (lf 1080976068271767592) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1040479) (lf 7010501413119470108680) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 7231979457584931782704) (lf 2072701) (lf 2072701))) (node (node (lf 1351139265865973796) (lf 12214255656) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9002947931467330224136) (lf 16040911015) (lf 16040911015)) (lf 3162383)))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122137102) (lf 138550143057966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906121) (lf 1008916276150272072) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8707628892800135020558) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187365) (lf 1008889885857480728) (lf 16443187365) (lf 16443187365)) (node (lf 114912858317001) (lf 1071979317867429924) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 7674674287159932289060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007049) (lf 12215148598) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816351084699) (lf 9298086841542593069086) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 129749620514876) (lf 1843417) (lf 1843417)) (node (lf 2007269) (lf 8560081977201117233194) (lf 2007269) (lf 2007269))) (node (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 8855274920576303972398) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 6789167505832317108232) (lf 1990885) (lf 1990885)) (node (lf 1153060609204256988) (lf 1062950674377441336) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1351813) (lf 3277107) (lf 1351813) (lf 1351813)) (node (lf 131403384971407) (lf 12483280954) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1135039055949430896) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 738671706776043540) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 8265069170114444247064) (lf 65425170161703) (lf 65425170161703)) (node (lf 680003) (lf 950356289807319082) (lf 680003) (lf 680003)) (node (lf 111225898279994892218925104) (lf 7674728330355460833316) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12550627475) (lf 14228414548) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 954858784151683112) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 1062965524495695952) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 1044928579018129450) (lf 16577798329) (lf 16577798329))) (node (node (lf 57728185999397) (lf 86871619387416) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 1080959576537169966) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 801715504489578504) (lf 7852597349) (lf 7852597349)) (node (lf 70926889394241) (lf 1062957271447273532) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446959) (lf 113263388508236) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832738501) (lf 1153044109281198088) (lf 14832738501) (lf 14832738501)) (node (lf 1080994218402152652) (lf 8707908119275567382548) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1253525) (lf 3277173) (lf 1253525) (lf 1253525)) (node (lf 9076626847213796245654) (lf 86869874638878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1071972721200316458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 6789194543922755797030) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362330137) (lf 878297595049787416) (lf 4362330137) (lf 4362330137)) (node (lf 96114251527134608856891438) (lf 927847081589604392) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15101305045) (lf 8559928836122088685576) (lf 15101305045) (lf 15101305045)) (node (lf 1153055660596461752) (lf 7010591507102250238000) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 3288686629) (lf 100066161770526) (lf 3288686629) (lf 3288686629)) (node (lf 8412634141899923931268) (lf 9298086856935755857978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1152996279987961864) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 1153055653616320572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 109961364447364) (lf 3408207) (lf 109961364447364) (lf 109961364447364)) (node (lf 11289920813158002606098) (lf 15033417824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191291231262545068174) (lf 1004393987374891044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 8560054952304818077732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 7600896314765679738910) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 1153044111965552688) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1071947978161750054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348921001831055364) (lf 1134996726899245086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860289795624386718) (lf 113258154016808) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975)) (node (lf 68727329366077) (lf 9445615768031868780592) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 61026184060971) (lf 13690830888) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874309) (lf 8265069192104676802624) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 9445777875628221857800) (lf 1908841) (lf 1908841)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p32105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41360d48d92a09715c40a350498f423052823c4530aa1410e3d08674a07b05e41378d7b1baa07940f88da71be63fc6044862b03b536962f885b887a30ef426583d09acf05e42d285ad0342005c14743e3802a00740d085a7051d009e2ec826f1af6009c019802f1bd2359c1e184d507c531566db826f1af631460f58dd491c31d246e348df8d82186a3afc061033d1d5e3ab84ef0ebd22de47188b691bb189432e4141828204fc01248db8ada1e62458c6231be921462d6868a909708dc02d81d90b4a068241cc5dd0cb9054e0a980b48fcb18cc2a8467d8cfa09a23cfc3c307c711841f1445d877a172c26583d288a31174228855084df05cc820826f1b6e17746f981ef1ba91c2e473883881a71c2c06987e511c11e5e3cb853b0f3d209602e850490070f0c1f147ff8bde186a3f5c8691192237a3f4c05b03391f860cc819b002a16940ee47dd91ce205a3edc7e110351f662cc87e911611c1e31386290aa11bce312868a8cfb205c47388348b8b23a4412426f84de1bcc6f1822902e641042e28d670bc237dc13790330bae109438385bb0b361ff46d387eb1bd200c41de817303360674024805b1aba020c33e87dd1bc60b546e080c10dea002438487db0fb119f615785c51ace17846fb826f2066175c21287070b761fac3798de305aa19f23fec17304421f8c0c1859b0b3a40f23f5c17302de05c46d38dc104421f8c0c1859b0b3a066c141870c8fc7002c006819d0b4a07623eec30d1ba91c3611081d68de717148198de9056e37dc3fe8173007e060c2ee8df30de61c346ea467d9b821bd433e870910721f6e47388da8e1b359c26585cb1b8e0e0c3bf870d11ba1f744258ff105e11bce2ee8df30b3609bc0b982af033608846d381e91ba919f6060827a87f704dc19342b982e6060a137c26f1bee0ade2f0827f82e64102137cd9302e609bc13f90431be109fe3fe8dc7056a378c6ea816d0bd606cc13f87770efe1dec6f98df90bba0eb436d865d0c3a18943158df51b4e082c15b8d5d010602f440c87dd104a0cc40e742b7845e09ca13fc7fd1b8e06cc2f585bf0b8a359c13f860907ee1c1c38688db0fb6205c3fe8dc70b7e17146b381b30bd609fc30483f70e0e1c3446f87e310d2181415c82b7056a1c043ff840307f637a2201c3c3008e178c1ef43fb8b8a359c1fb87070ffa371c0d985bf18aa31441de83c90062100c1fd83d309ce22543f5888111fa19f43228df28cfb230c45486950bd616fc0b68c550bba197c30e86250c5616646fa8da71b4a1bcc34e80bd0f4a19f4217846e8fff17146b3843f0ffe37a41de803107a51ffe2e28c530786011c2f183e10ace146426d47078992132c6f483c3008e178c1f0427f8ffa371c2df82b51bc609fc6e085c51ace05cc45a87dd117e237438687070992132c2cb8de90786011c2f183e3087e37542308df30c9607a434b8da71bea022418b82230d2109be6c985c51ace1ff46e390331bd20ef42e58031099641146f885eb0366411c386877704de205c3ed886311660f4c302843f0d2a19043308df284df371c0d985eb02da359c0c5842b03f2001413786950c0a22d43ee87ff1fe20342137cd671b8e09bc1c082ef1fe2214406887e58fca200a823c1b30bd605b446d88dd0fb61f7440b884b116a062c177860503f20e0434a826ea08b05cc821c5d7208300fc0c1482391ce208a13fc16d0b8a359c3fe8dc701821bd4159827f10721f6c46d90331bd2172c26587088b8b05cc02185c51be617740c1503f903223a441d45c580861ff46e38173052e0a8c6ea8dc11bee1dfc0b886f50b8a060c2cd859d0bae37c438388db0fb6205c41c903f1b26410413e8309061e369c04481daa0830abc158819b0452378a81fc17103660acc215800504fd40f60ce801503b140ee27882e0a073145c81ac56b09b5219e47188668ffb05cc8198de9206a003401380431ace0a4414f8dc11bee37540b880c10dea132c06987fd0fb620e41408309061e0c2c6d38de3206f088c0ea5035a06637a40b98183053a0a4414f859d0b7617746b38dc11bee37546f980c1099605c437a877f0e16236c3ed883905020c24187830b1b4e378c11181d6a06705cc02385e30305203e471880ea06318d404a81da8ccb18c40ec46618cc2167433240bd82de013c104818c817702ec00a80bca05f40c48178497091229ba818d02f14b21234529502f94be29942488a50a05b01342f5818ca05702542a85029811e18ac0ee4da59b4a082c6fa83ff1bd936966d383ff1b49409e3728274a04b06bc0d18d7ca04715ec28f87cf0b1540860988154a03f15f4804501d82da05ac0b78e60a03718cc0ec50198c5e1a2280bc7730ee216e27fecffd02ba405609d8024885717ac0c74425885613b421250138786115c2f180eb07c518be317862d0aa1404609981350049403e29281288c1b23bc445460b8c1a1644305500d88761212805c57d07d610cc24f847ea0130fac241500787d615ec252847ea00b1dbc3ce500388661192348c63103b91a3e34885a50d1d400617f852702510c9640388a7120104ae0ea81d9026e18cc31a8550824304ac278812086470c942a783229fff17a431186769ffb03f409c815c9ff709140d04ff98ca219642dc4ff7827a055a7fac69f0d363f3a7f9c13102ad3fc66b3810d1b8d3fbe043808b0aa1) (ReplayFast.packedGroup 6 0x1404091488f914e223a87ec57b21f714842c54d999bfa36040d48d9890fb23e443e50f98ede43de38d8798a1eb1dbc845507d82ee41f2879c7c9219543a61ab90e8a143130485048d391aa234a878c4f10a061d62877c72f0c1e1d52876c7230f3943ae3cb90eb0eb1428638c90a09fef15fc7fb50eb8ca6193484f50e9830e0b0a873c4a7203d439647f883391aa20ca871c0db20f143862bf8103027a057286fc50109fe0b72866c26b07654106260856b01d6433216dd0410552178415242d985b2140c16d50dd8a7614f41934c538afe314a86dc52121b303ec17b90aea073130481c50d78a4a0492429c8ef10a543563b18dc69bc715ac6f150d38542051a868c1372095433e06d8024912323e444884e6a06b130481a50cd8a36136a865c57b096214742c3485f90c2217a864c0df2095431e47f888391aa220a862c3010241430e18083b8a1831f342b1858a9b83405c6e050878aee0d6c84350bf86c60ec285ec131210942ee06f8120a173143c24d8584a16f13142a84dc186de0c9c194828d1b8142d62fa861aa1673fbc01250b18a4e1d6428190af81be0492856c60f0f2a42ae3b587989b4f15ec28f8da6a1531cc43ac50a78ac212bc2c347958c2a16e4326876d0f29428e2bf90a2a14b014403c50a386ce3fda850c56909b521064728840900b2394402509f8e5e1cb42dc509d8ae2426e3b78798907b20f447b50998ba2186a84bc2111ee1159e260856709b5425626084da914b174432e44d78982135a03fc8a7114901f603e800b00fd237e2f785d111bd424e389871f0b7142461418322a11f0c0c1da508d8ae21e6a845c283064d42262938124a10f19ac3d350858afe0dac0818156a107149c45850818aca051a820d0410549211e4308846a0ff148c30c875c9abb15ec28f8d5ca0fb18ac0ec505991f223da82ac28305b9414e3b7903f8ada195c3cd503d85060be416e4df78aee1cac1a087a49beb037c0a34df3876e1d141d84de381c2051a6e3c5770e560d643d24dc183a616e23c2c72b06821e126dbc0dd01ae009241fc57b107d369e2b2858a9b270fac21448ed91de23b26aec5650fa6162a445c88b11de21c262bc527060e2382629c37102063fda3c2c5770ec61ecc3c287a518a323b447788fa907f147c41f48e181ee0492458c0fb024922b638787170b71201e4538806907f158c3e2858a907b23e442e47858f661d8c3c2483b8276055a414c5170ad61362332c08904721992413c06d102f205c47387ec903717ec2fc85048ebf18c434545978b7e1812215c1750bf61d7a013c5b10b4a01540ce400384de35ec0018c50800f174432f40039b6e378c62a8dc1207a31546e080271bee1bd41378d7b0b9a36dc6f181f902d6314c62b85971b4e000c6c98175045a08ac2158df51aba020c0e7882711c620f4456827d05020abc15880071b8e16642f385e9033e37c4030805f0e7e1d4c28240038b2e369c62a8dc1004e37dc37a826f1af636dc6f181f902d60aec13e883f11922074414881b1aba08cc6fa86230bda000a40dc083009e41640e7459798aa37040138df70dea09bc6bd8db71bc607e40b582250442089c6ae8d931bea0aec02785ed04fa40fc0c8402784de35ec2cb80270b76173c2e485c31bd237cc6f886d720aa18ac230865e8b2f165c6fa822720a9165e62a8dc11b6e378c81e81f904de35ec0b5842b1b26164c62a8dc11b6e378c15d86231b4e08946ae804f03222064474883b0b2e09f2215c221045a22c46d340279b6e378c62a8dc1004e10ac15d82b11b26371c1168df50bd21d246f8442b9b6e378c0fc8c551b8209bc6bd816b085637d4113822d0466369c6c98d5d062217ac02780831be2073c41388e3103606240d288e0885716546db8de303f231546e0826f1af605ac2f68d93044208ac6d38d5d0622020c0e7882711c620f413e4027804e10ac6f9503d86163752215c26f207a35ea013c02720a637c42158dd4a0f71e8434e867482ff05ac0bf505b90361e8447188c70ce910ae6db8de318aa37041378d7b02d607946d38225044235746c9804f057606a4215905702fd414e6db8de303f231546e0826f1af605ac36b8dd5061607946d38225044235746c9804f0576064440d88e310ae414c13b40038322000c0e74db79baa36dc82d8da69b6f09bc6bd822318a331446db5079807a0092836c5f520d941de0498550a06f022481b43e382f20f8a83ac00b013541ce363868aa0e317643cc50538702414a837c5230a091c36315870ca0db016c0d0506b8a06049a424c16b1092213c47388c9102e20440c581890b2200040bf5069845617d43f45067816a01642825065940e28143dd8a08a0c7281c50287b5141541862f7868aa0bf1b3c1d682749bf3023c6fc505d8ae21e6282dc26f03ca35ea82cc5930321414e0a6835c98ab09bc6bd8c551be640f60f88dd498ab40f4829813718a9414e81e826f1af60c848294c5598a6315c8278c5490d722744354df9844a076262ac17920aa18ac62a808903b1315681e8dd50c560c5c62a826f1af605ac0fc8221044e08946c98df51aba17b40278df90cbe16ec2ed85d11bd237c401981a902fe063482bc7dd101537e66fa8de304de35ec36b86db04d637c46fc81a907121e845b4505584de35ec829cda703ca3752828c293028d413e22a84630aa1)) (q (ReplayFast.packedGroup 6 0x47761b190f5826e43d28edc5d90c4a16e28ecc89910d60f3a8ebc22d0d1947564368814a3a714848e551d18bb60f7a8e7c13b015205528e6c09d02a9472e2b29110899b1334446844a90f721ec48051c98ece14ca8e3c8750891471607990d523871cac47ac4e711f9215642a88f4a38303e403c51bf808213628dec3eb08f946ee07d8128a3731cb437f51b78bca46d602083dca367177c1f051b182ba46be05380ad004909f602d827ca35b15bc8088146a007128c801428d851a1bfa8d5c72b229546a62f18802a34f03dc81051a58a6e051a8d1c5030251468644188a2a33f03dc094519d8082200a8c9c0df2325466e2988448a28703e48a1519987d612da8cbd05910fa1d8c33487a309ca11ca8cac6250cbd464e1828120a323199c3d1518f80820f7a447c88f0f0146362bb80f10e56224c48087a2a31711b486387a2a31302bc8105187810a026a8c2c4a722c9460e2b2851d0b1146060819020a2ff00ec03b517d813a05728bbc1370ede45da8bdc05100ed45e688f8550a2ef1e6c3cc85510bb218a432f51018e0244028bac66b0f4d45ce27f875ca2e3152c232804107c145be29887a2a2db0744194516b9fde026a8b4c4390cfe11f2874c7731bf103fe07f90e8a2cf00d404d801500ed45961f5847ea2c743bc8b0d11f0f31457e29185010a0610843ad85df100545761f3846ea2b7176432e5159886a15428abc50108fd235628f87cf0b1d041608288d4a2ab147c3e28586a2a721dc22451518796133c221888d90f222328a7d0c70f4d102e2ac83cb0816133a8a6c0fd0049452e3b187a4a293055409e837691f323e421350e9850a031a856c43308f941ee1f38472a0bf147c816c5650b11409630684cea02717541ef4ffd885e11b27fdc28305b123e627f875a91df19ac1ab87a891d31d8c84348e78e621d6a472c0570a09238e2ec85db0eaa236627f842091ab03fc01248cd888611b443e88748f2b183c3ca48c98f8642b2461c57f1ff904ae0bb812a917f1cac87448bb8bd241ea457c03f20251c360ba870c8fc305dc3f0484b82ee212a455c23120bd229e0d6902490c306d481647e382ee1f8a0c4c16d031109f60ba8ffa82e305c413e428182e20a0213dc17104f506360b6818c832305b40c8418b82da062a0e7c16f039d0f3e1de83ce87a70ef41e9446f8aea11ba268c4bd09a1133625e84cc8b0b15cc2c247a58aee1e920a7c579029d1e9e2bb87a68f4715dc3d147ab8aee1eaa239c57508e511b62ba846c88e315d4238485590c22152449c8a7112521ce45388728fbf238c3ef47f191c61fc2426c8e31099225e474889690cb23a4432480d91d22032454c8e9117d21e646a887889cf239427346f791de1bda44ac8ef112921de4778876905f23bc417453391f214ca42dc85b1199227642d88ba910f216c443486d90b621b2404c89d10111fee44e87fa8fe722743f9485991922162427c8c9109d200646488008b33239c2cc489b91ce230a3fbc8e70fed1bde46c86f68b3322a42cc4899915e166244bc8ab0b3114ce44c8532912b226c29944e7912a139a449c89709cd1f9e44984e680131f9c00447df8fbe00228a3c5eb031f05b40c750b98ae642e28a2c131222f03dc0ab47a98aee1ea2870c527222d40262539008907715fc41d508385fe420a414c4c1105143062bd90c088bb00c422e506d82ea41b26fcc1771bf11fa60ba87e88ccb05dc33250218afe4082814c1772051406e0bb901aa01b15f4806469182ee1a421edc3c307b50f861e183e08dff131437f40c7898e031a0cfc175033d06860ba81a083ab05dc0ea458d8af616322c4c57b0b11161e2bd8586833b05d40ce419b82ea066a0ccc1750331137e26084de89b3130426c44dd8982137221ec3c708790f761e183dc87bf0f0c1ef447f8afa11fa2c7c57b0b1d07760bb81dc83af05dc0eb41db82ee076a0ecc17703b112062be848088fb15f423e44838afa120a242c57d090935ee1378d7a851f05e4147500181f640020adc57f02b505562bf815482af15fc0ab44ab8a3a12aa1b8c37121c13fc60bb8ff0a0d305d4834503182ee40c28a1c0251b6e03d4091458b8aca15ec28e858aa28315ec28f858aa27f014403a800d016d44f601d8074a27704c489cc10306ea05762bf815ca15b15c438d90ad0ead3fce2bf8ff289b7146426d46178ae2148c38d87590eae1e643978617223d136e2b584c101d6136a89bc53b028d44d61f6850489b71c8426d51338a461f0c30c8754a26304f41b981598afe0562897c03500e944b62818124a25715f41f58504a25306d473351278826141267dc37102060b72479c4cb19f512ae2bd84aa90f7229c43d488f911e23ca853c57b214d449607d81269117061c781440b9116102a255c56109561622891c71b0eb1448641e83a6a23f1db43b585b8a23b14f42a7879ca1d71c6c87550f38ac643ca804c687201123de47c857711ee1e9288dc7310e360be43ac51198ed215dc1a6872b0f49445e39882ff0eb9445638d9113860a1d5a87dc57b21f540262bf80b32011133e25e84cea1f7158c87d51118af6162a887c3e70819428628c90a0a1d70c14875510d82e60a9a885c75d0be61412884c3cb081543ae3e190ea83070a9c0c182a8a20f17442dc510585060a9a881c1c91b09440625e80c909a1060e0218182a1ff) (ReplayFast.packedGroup 6 0x1f9e2bf8b8d15de1f9c5ca532b88d63ffa994c14d15dd4c9e3df87b31775422e2a1854121154c965d187b1174d31666478ced034632ca621cc43039206f464b4c4398b206fc6215323806e01e2990c5f526194c7698e8ca698b7316c626531f80aa0672685cd0b1a054c76647877d19354c6e0cd81990bea015462c4d5180aa066262dcc5b0efa317a6a5c0551a5b17d40ce4cf599ea34b469a87791a49342e685877d1a1d33d66a8877d0ef6352a656ccad19ea31fc0dd8cb699eb06bc0d18c96995b321c67a81a919592d0e1878d00967b19ac3348b3c96672d0c3398b7a959b012c03643558afe0d5498d8acd06b22cca1aac57f15be2d1c1aa8b54a6370d6c1ab8acea6332b345a0816115254bae975931906b60d3c5ac53198afe2b7c1a88ad0a62f0c0c8915057a0ae4bca98ac57b170a1ecc5c153138cd2353a988c57f26222bc61a38341067a2bc2988c57f26222f1c19d8afaa62315fc19b833f16094c3e2a1854109f613f42bf832705be0df2986c19d003616e2985c359069a2bf25cbc57f172e2b941a98ba6a6130134971530786962f6a982c34f06a22c3a981c5f703394c061bd837904520b7a61ec7c10f6e1ef461e52ff8afe0d141a1833916094bf62a0857b0a6a1f5c38d879ca5f715f42bf808525994be62be857f01754bde35092f58bd2181a979c04f042a4b8a96bc57f25ae0df2978c055004933a61cb8ce88fcf0d2c5d046f78dee1f9a977c359147d4bb61a98acea5d715fc59acb35168e0d4c56652e98bde15f431286c10d114b9e0888068a5cb0bdc09452e38bda063296bd2d706f52e362bf8b8ca5c3021405b52df8afa18c42fb8692a5bb0bd417052db811e1a4296bc5430a824b5a96cc75d0eb2183c84952d785060caa96acb6316be122c5ae52d3831a4b4630392cf913a2082966c051016d4b2e18090aea593276c963ca0502c22702962c5430a6a051a961c297028d4b062fb87e8a57f149c3ae4db1837607046d8407b8a46149c03d52bd811e08dc0ec52bb80c2016c23f52b98c5637e295bc23f03b14ad6036886d0fe9448e3e39122a56719cc3d3437181660dc2958c5190ad21c6426b52af8d060fc423e51798ada45e2956c4190baa00ec1f048f98a4623e2955c5010826048a266c50b09994aa62e885d90ea94a9e287848f0b094a962ab8584a3c31da48f052a382060dac0ad52a1892619a427087a309c613942c291a108d9138647f8901110601fc23684e10b09488e9118c3aa53f089c0ec529d81c2136294dcdc91d4239b40d88d7c9b9337240d281bd1b2937266e481a71ddd4a6646988a2a52f15a42b68802a4ff176c2ef87969b1336240dd81af038e35aa6c4d27f038206a46c4527fa4fe35ba78fcf1f1e7e3abc0ef8f6c9e3f3c7c0f081eb1cfd3c7e74781e51e3d4a5631891f6a5270fdc1e75291855a4a3e062828ea51b17743cb528b9ea607947665289835206bc744528782c225aa7bcc45b096d3a2e7458f791d7607bc7544f7983d607b47d94e8b9d163de40f88f66a50b177415c52839472271c0b089e0a503089c31881d6a4ff06d4731427d8bee09f293ec55f0a2a444293dc9d509322732874c13d064e0c8c8748158a4e3140407e810124e211fa93cc5550b0949de2aa84990b0949d62aa84950b0949ce057927181520092937c56b09ad454e8a988a0a4db14c4236487b885e19a4224887b0f4549ae29d853d065149a61f9847ea4cf10ec012526589061204280854d02b9145e28b8428a37f00f48df4e459b3a042c7225015a49e056c0ac81012029498e04280b8a4c305fc303889d1029497e098856f028d49761b383b6a4b71da447b52598a96119292bc367027a0c9a92ac13d02b1494e2788501084d49463e5903ea49f04e407e8156a49b03f4851524b8ae249260988146a48f181c03692458fe622e2921c47b096d49062178470a47f1dbc193514d8202453291ec36d02b520a62b08828a4771d9c3208786a47302cc0ac52378b5a197a91ac133028d48ce09b8146899b15641e584cc9e9707347a552318c921e1a917c1df03da07ac7a0522d83ca079c7b74b8da45a2e341ad835115e12e365708353171948b6915834d06b22b8a915c35506920d5c5825229808a200a913c55909a148962f985f10a0922362ac8449111a1342911cac902c22cba901c5d3240548860f281eb1e4d487e32b809aa43b1cac47bc8f70b0935466a6877f1aa1486e1e584ce9fc319241e58fe0a4330c9c80d8322908f211c4814829895e16321ebc3eb094e10a2074c3d701d220a28f7c619060647ac3ab84ff0e3e10a48f78420a2e31c8c3cb50f3a1e6158c257865722e240fa90bc6572005485617e873123d523de47b889ea427183c3ab52118ada195c232520f8a461864210520d86061d5a905c00d00ed42a617e90a8a2a3142c8a8400990da0022904c66b0f51481e04780249097023c42552058e361d5a901c5d10f2d48062ff82530d7d47fe2cc8862907318ac41c51df8e620bf48ef82830eb647f615482a70086175c15c51fb8dba161a8fcc7cb0e360ecc8f8d1f10f2d47de04481d8a3eb1a1c2518480a3e7015489751f18dae1d5a8f7c03b100547b61e38550a3d71f4483f51e984d60d941d951e789da11f28f2c3cb1f75478e0e88193004947861a8917485b70bf414182daa3bf13c4277836320a9))) (q (q (ReplayFast.packedGroup 6 0x48ac1a78bc693230d544c8899325f231a24c9c991132a285c4c992f9154a2ab436b8270955b13ec275875c954b31bc0f48c74932b26444ca8a17a5f231c24c8c3550a8615044c8899506524d74688499586aa0ea496b4991813a0d5427c84fb09d626444ca8a1718b608445ed8ccf25ae2a9466e875d22464aa436b85f50cba198430d802708c2116c2114aa5813a0d5462d8bdb0422332c27d84eb03e2320c556875c942f26444ca857d09f613ac63f868e932b0d544c98ccf154a15f4367868e93270d541d692d693230d546518c731322285c2358a210cd2287436d86e51a8233540f48d1893230d544c88d3519ce322c0f29285194d26462a08535132243dc4c9857b17724bfc5e049938af62b945dd87bb177d26461aa8ca30a8214fc27d857b09d61d643ae860f0ba61c6c38986d7262a18dc5108993263a1ec40b989910b71264e4c989950b71328e2be84fb09d61a3c3678c7f8d961d72639c35518b7338469481e503d2327c9428d48972b1ed49894aad8bea175c15c800b03392a961088d3c952b1e84994435598920d545568a95211d0d5654a85430a8214d40a3808903aa0c9c14b83551a2234ec0f88c9086ab2a5455685350a86051c2a0808903aa0c9c14b829b0f3a422c97c929501be0ebc62d8aa5172a0d5262dc57f18ea352410b814d13b92a960f88c63193e328c10b877f15492c362bf87e724562e3457d4aef852e0c9a556ca950a86150429a808920fa07541938aad18fe051c149829b269d2ab639185430a8215ec2bf85350f36051c06f829b19ea3034586816115592a566248a95075a09b254acd070ffa14d42a0879b15de4c740bb872309fa13ac044903703b233fc0138363059604a462d8d0b037a044454a4aef9a0e4b7c3fe81770e46022481b8cff06c60b2c5778b6718e6327a683c177206e0c5c97c8d07075a433a683c08903b216740bb9037062e41f429f84fb0a6a13ac86783a903061d743909045054a00f468392ad04e2026c37184649a0f13e427e8d06a19f15fc1be82f9261d341e0318177011200f40ec85af219d3126044907c950f1b6c13b4723950e31246748723070209dc13686db1a0e4b149a4533d82f205dc1955315a62a332c0f38d24a62b07940f88cdca5fb069464750518c6e16e2430c16d10c132b66268c8f034e32ca543ca870e46351c6564d078a8615046834d4d8a8615041488d069a8f150c2a08535028e0a4c683c32704460caa656ca87070209b2543ca870e460e042a1853520a232b267fc19b196f16940ec4cad8a8615042bf832706560b2c9a84c9799fe329c0f58d34950f325c54385430a6a1d3c656829d028d2a1e182857b0afe2a1c56d815f153d2a1e2bf816302ca2a1a62fcca718be4d4c6a34a8b83be323a391c57f07022a2c1bc82f90e45325e64b839b073a33fa64bcced074a34d2624cc49073a0e5c6874c499a060e8c69a47238e4633a2562cd2519da07b46474723958a15fc1c08a8b06f6150429a82230e46312463f879b262a322a63fc6e125f93126391838126791c8e2bf8381151631241bd8223158a31fc3918c9726824c54657cd3519ce07946534c978a8214d464b92c50f31325e27d84eb0f1e1d6a391c4fb151615fc1c0837b045213e411885fd06f23124143817904462b142a0853f0a6a18dc9a78caf0f361c8c97e85b90dca325a657ca8b0afe0e041bd82230a7e150411886370a6a4c5464593432126325e01080130786119404d4c8b9a6a339c0f48d4c98ff13ec2758c8a958b15fc1c08a8b06f613ec2758ce9189208a463f8ac519170a643ad4c7f95160e046748c490a8613ec29a84eb04ee051c370829b0eb12b165628c7f192e069465b4c7f836606fc63f4ac5995e341c0d48c8a95172a2c562935da6ba34ec7f88ccf03ca3244942c03f25094d760f481f1199e324404481db26b700fc9acc59d05712b161c38a8b870234449888a8b1a220e346814a9181120752545c2f70af64d645458163068e2b12545c57f15160cf454853598af615fc0b2815f16020cf4595535785964d562fa819a85031bd41405315a62a1ee43df8b8aa6a7175c9805351846a0df29a7c4fb09d61d6a980c0390571312627d84fd0afe4c02621cc431892322a9a6c89b1165312662481c11a0d4d2e2d2865ea693150429a879d268f13ec2bd84eb0fae1b843ad53458dc609da9a1c57b0dca1f5a9a0c57b267f1b6c3eb533d8dae09da61fcc3f0f7230e299dc46b14dd4ce662681b9191d4cde2fb819ea66b0da41d852c585364b12999c05500e94cc62fa819e99d34cc41cd8ce8a66333b41cf8d02a65b27cc19d8a3ea62315fc988932d26164cbe9838b0ea65b4c442bf8af317962f0e1a98bc2a63717d4982c055033d4bfe3da8bbc954b15ec2bf8bb915da05845524b959a06323c0d281bf037a4c6c6594aef8afa2e9460a867318012b862bf8aef172a4c1457052dd8bee066a639cd0d037e06f46a28d4b18b931066358c63037e06f46398d4b18812f6e5ed8215041631a25edcc65042232aa5dbccbb1a1a069464f4ba789f613f496e4b9780b606625cacb9515df4bfc5774b958afe2b8457e835b17b52b862bf8ba7172e422c5704b8f95ca2efa50bc57d142d2b963d887af176d2b865c78ae506822b825c7c34706b22e3a577c57f15de2e841a38ae295df15fc19d833d15dd) (ReplayFast.packedGroup 6 0x2e3628c84d896ab149c26183c50e6203ec2824b51860e42225a6ca2906552d2e4a385b896930d941db4b4383ce3cac586c08903b52bf62848584911f156c44784d095f30a641914af58abe1362572c4d507c12b863d98df695af1c6484e47898bde18b42dc47838f0614ac3c44ac58c861af2556c08f0c624ada552ca29076127a601389910e462a2c51489e907612a2e5528a8b199607ac6414a8b83c22a2a552cced190e07946604a29811241f41b28ff093d30c0c4c847e7a67233b23cfc00b002a026a391cac50e4607ac0f88cf88e47321c0f78c9a8a6b2da4569835916950d5602085db0f3d083634286810b71009e106802706aa08c43f38d290a6a27a4118822319c21c8c2bf83a91a9a0a445a18afc93d308a41188cbb0afe34345a689da8a6b009c1aa822904621f9c65d822319c234a4106857b09fa13ac29a8365075234345a689f9258e0c3c09282971a011f9e01383550fce15f427e84eb132209ac1d489e9145205845528669215e273a552c4fd09d642bc4ea4a298fce009c4c8826b0af628a43348a7a945315f42bd8a6c93d32644013826b0fce15f42bf8a290cd227a2514c57f13dd2646391857f13c614d639185430af614d45248161028e037c4e4420d804e0d5411882230fce150c2bd8535145209ac1068991028e037c9638aa4841b0d5451483a9075a009c1358231045e088c11487e7176e2b5c2a08535041a32bc5708aad142e1e6c98a8a810d32326a570c57d0af611ac2c18a6c955b2ab464a4ad78af632bc3d887af14f52aa61989282945309dc013835504462aa498a823113221b7436d8caf14522ab666a81e51a3128a60138355044608bc106846b145108361068c6894531c8c2be857b14512aa60138355044608c43918991045e15f42bd8c83191e318c0f48c9b04ee1b7436d8c95195e11ac514c58317fd265667381e51a6926466948ce103ca327a1aac723145215f4522899106aa009c5148995044a31c41138d3d08d634dc36e827693230d544c88d051a22009c69d81f126ba353464849918e4628a41aa8027132a088465a899113f528a6013826b06aa34443f38995044e088469e8cb526ba28a44c88d471a0928a62be8a010cd2281a4cacd110a861504194935c8fcf1f9c2bf8a29132a27ca514c4fd09d64b2a4cac57b14fe264e0b089d8932306cc0d281b11a7232449a98c4e8fcf1c8c52743558e46264c527899313220cd401387230afa150c2a0857f132a08b41158221065231a467083550f421f9c1a98ce7160e1b942358cd4932b264c39189950afe278a4cac993066a1c8c27d857b09fa0d4c4ca908b05c22f6417b8161155126561ac8a249327264419a8027132628a456b8aad174e26541a983591445265619a8aad174e09ac2be857f15c2089c4ca8acf15ea2be45728669075e32ec5a68d0c932b15f42bf834d132a2bfa572c57d0afe2bd45ca8af895c30cd45d38cab0afe277c2bd857f069a0ad49418301198d2ab6135857f045a08ac1108ce1155a31a256bca29004e26442bf8ad704560884634814d13e52b5e19a8ba715ae28fc1a58a32945315fc51489f31452009c2a18541066a0ca4110822521162b841d78a33029a2c32570ca29004e150c2a0833506520884845899304d6351c27d84eb15c22f545a487bb22462f5a570cae115c92c3663282b518d528a601385430a820cd41948221044a089c845899304d615f4586835916a228a43348a2e96a3053463b4b4d836206940d98c5d193e4d4c6a24b49997a343c4fb81b1034a06cc62f4b0d8afa15fc4f4857f13be26562bf899513dd2b9668782b5197926563da86691a9e32ec1d782b51a19264e013826b13220cd42be85430a8215ec2bf899321160ca41138221132a2b945938b1b15ee19a465d82b506063432572c57b06b228b24cac57b14fd264e2bd8a7f04d60cd42be857b0afe264c5808b2716360d343348af7174e08b41108ce0932715ec1a98a389323150c2a0833503960ca44c9830d132a4bbc4c84a178afa15ec7bc49918a86150419a81cb065226440138993061a26540a6820d144608ac5d349958afe27824c9c993142e31bc6818995029a2b5a570c4fb09d62a0c3dd912315092b5e2bf89f2932b285c6378027132209ac2a18541066a072c194857f132a08b46948aad829a2ab433489ee955b15f42bf89e8954b15f42bf8add0cd22b5a4cac3350afe2e9c65982b5132a4bb45a44a17804e264413583350afa08cc1158d29174e32cc4c98d03056a26545a88b550cd22d324cac1b1034a06cc6268c8f26a634724c9c3031323150c2a0833503960ca427d84fd2622264417c82e093231c8c01385430a820cd40e583290afa15fc116822b041a0d541868d2904ee293c1a987a1160e34d423586e51a311f9e2be857f06a62c1c3348b0a86ab15fc0a68afc841b31bc0f281e918c64a1463a40279322150c2a08355066a0ca457087e705ea2e9c97c817509f613f416e828725d6264c620820d198e320c0de9315037e311c66c80270ba24c82106c5430a820cd419492eb041a328c4ca8055033a17d450b830d141d285e6818d1d037e323a4cacc43132a079462681bd1a0526562be8c8f193e07a41868c9b17422e6436b8669173d264e4c885430a820d5419a832915c21f9c17a84fb09fa0b7429a92c28fcf15fc5c687e7161a)) (q (ReplayFast.packedGroup 6 0x4d76090812501f2431a1edc5db07b54d4613083a6a69f20f469d52318aba0ccc9185349a1ca08729a1c42d11293e0e1328f82a213125c88444a58a3a12942c353418d0e120299cc63508794ca62728ffc9a1f1dbc09b8d0f0506312419543c987921c04627532183be3ada815d02b02554c7640080cea4831574920433f868e0cfc5e94343868e0d0c5dd4bc997920d64607525b8ece157492d43f587ea17f25ecd31d17b20d1c5f2531d86760d4c60753159036067a989cec91f4e06947864c438b6616bc1e38c4288770f1c21d8db697af16a41e285af078e2f5a988c085261f014405a51a9808e46a2986d27f07b54c2e3e683b8a5234a4415352ff810a02d2961c59d0b3e1dd281cc56b09be40e4961918ea5f306640cd805f103548de0a18550a027177c8c74e538b3e48da294c1eb1da1112e31581da888f111c294844a9ad335a47294415882a404a23bc4770aa14bbe37c8774a5db014403a52eb9f4e3a8c0e08dca9ad304340888d68a5cb043472d52dfa4d648ca0fac1cd03e94b5e01a91e2a33b177c8ce52cb8ece1d8c5f252c589d61542961c5d90bb6137a729ce530216372a6d8c49714ad2aae1988aaa8af315e46d852b7885e122c33984e10f514aae31581d6a543122c93c4b4d85362d3419351e38112026a4c6c177168a26348f1529fa53e0d4c1ad8b9ca53f2f941a78bbaa53b3d1479381eb1d094a3e1f98484a50f15ac2a8453181620092222c8a10a6221dc222526f892a272a936c5390a9a051a69ec4a71a79499e1f685fca4b7490419881cd24b549063b39240a07713bc81d40ff826603fa92dc855062949061989230a4770a0c19182a5245b022401f809aa45709ac1db4dfd894e37f290dc0df18ad4846075856b2491483e8c39020a3f304c48fc8ff2a3fb122c3398feaa3f3056404280c2a333109c8cc8424a3931d8c47b50c581be43128dfc525233700d4170919780aa01e28aac481090a0fac25d514382e60a9252cc49514b143fe87f89eea25b073418a512386a6496a87fca7b02c22752578caf115f62c127dbc00b001a02d27cac26713811e9646788d120b221dc3d2852b23353e467488cbb1e410c3e7cf8f33061e3e32709ce311c26079470f4f299e523d247ca830f1f653ca67c88f4106163ca27c8c311061a3e427c2c3c5098614127c1c6450d791b7e36f8f850daa3e2236fc6df0db23e0a7d6c4f122850a26111822105c1031e14480f5018d3dee277912c9eef05e40ba82de98d303ec63481289c9b39341c883871cab3da47b984cb1c95393672a839b1ef639342658f769cab39547d684cb1f6d43d67d98fad08823eba879c4ed21fd3d967b28397073e3dd27b2cf6507363e827afcf5f072e0e341cf8f669ebf43cc7af839b1f2d43ce1c883871eb92bee19d8afaa1c710a421185d51005433e02890c7806a01e26a7cba70ad6146c6a750af826605e414785b32021425653e816313e1422e4f5816314e540de24c848d14d93de625e855911293c3e07d92e49bfb1a1c8de4db98cd21ea486392409b6304bc8e44d99855a0a9437d828e92e702ac806497192e225cc0124d9586760cfc511497f92fe26040124d8981f201c40914d4f9a9e177c8df83de9a9f038481a4d4d86e63fda6a4d0e32095351e2b581371a8b03ac0a34d3d8d0e407a69dc32d1a7309941d34d378a3a12942c44d1183a2026a687c36f21e9342e38085651a15343627685889a17145407590949a0f040c1ba8ff29a0b156490d40c38202030c0124afb866e0cf457d4d01937e058c4e94cff82ea4c3267cc175264133d63da92a099cf157491d4ce18f9243ca66ec7af232d102e285840a91c717444714cd98c56197a667c3412615332e0df8db091df1cac4774cc781fa055265ec4ed255532ee0ef922c996b0c0c8fc48e98f5e23a257ec55315f92b962ef8ae495c31d8c5704caf8c624a7a655c177206d328e07b90a295eb145457a4c9f8ac6455264dc66924da1e9a648c48309020fcc9334c8ba172126c45188d30d7d233621788cc990f04f42bf876f0ada154263fc13d02a931de197923a98eb091c3454c738f8e31c638d879698d7140c3ad4c6989de0b7a632c51924dd318e06f908298bf004c010809a98bb15bc04d487b891a21ea5d3c56b174d316e1b4824e989f14542af84d6988f08c41da49b9937236640da81c11ce1310e3ba85509883037c9194bdb8afa26a25ebc68b09092f5600985a105712e864a3816112192e662a7879a937337f478781a71d95229e6c48ba1114e39b40dc8d948ec320fc3e385af0b420c0c38d83b9076a1e5c82e875704a61b5c19a86390ec2153c32f904b08b6037c4dc9287136926e63e383030e361d5c2ff883f078e16bc2d985b7078a16a42d08b4b13722f5482c8b990f4d2f562d785b70b6616a42d08b4b078e0f1446786bb1733199c334847d127926e63e385af0b6616dc2d485a1173226e218dc31b0aa12f1e1b483b6977f28a41db4bb78ede1e6a4d4c571078e130c4d2c1370ede15424d1c487173e2edc4d1848b092a26924d1c9a9091e268a5dbc3c3078e48425d3c51b25392e866c48db91d1e069c7714b9f87860f149074b4b8f5a16e45a587bb0f821ed44de89a1173316e4181871b0eae42745cc8983249642f494791fc97331c6c2b887990a9e058482580df12dd2e5628c856b09b1) (ReplayFast.packedGroup 6 0x5949d64df786e60c9a645d34f223112be38d83050ae212bc9e5879c895f20fc29384af14ea030c523826514f215c44a0893f0c7219642f8878b19163fe4262883f0186291c845857f0262413a645ca730a4e1edc397875b0bfe184c52a849b19161afc29588cf20b237dc515908b0206420c800902101ba42922f8c7990eae1d642f8911e8187030c2b88941127e02648ee85430a9e04cc0a190b316a1477686480c2a18303e4038900e8187250449f89d1018628dc3b78137284a27ac0b08a730af61f348608bb709d2413a061c9d1018627ac41ec1611aba29ca061ca790ed220f42578a75128224fc85e924b012e026451591f901861cac1b690211432027433581cd04b24d243d5483d94f2477451b834d06a620f28eeca79128224fca1289eb06b247745155427a09e2edaa12d24b06ce02648fc483d93d642f451547c9907a4462257c6570ae212bc539871b0f3a1e5c2a787cb0f91508e7ed8eb72843079c7a247c98f92291a9d6c83f14e533868e9815f13a11f260b290c913a112be25786570f92158c3cd879719c2152c9d6541f8946400c8b492af283b19542dc541b8e3e17443ab54198206055a8ecc3bd23b1505e0ec836503b55056119847b0d1d165e3548596a827015420e807d2646422407d931aa0a3091c3474c0d846e17d43f44c0b898613142a2854720a12b2e5658c0b181e1ebc606541193a2280c0338a54a81f17541f047eb888210041e7470989960f443f58708893b1a6c235849ca81b13c4168940b8856067c02f8504a0af415c0bf5149a2920df2a04c015001a01e2a03c015001a01d2a02c5831491500e9768051228a02daa00c11f083e01f22e6c5cd005e05fa415c0a30ff620aa9ffc5c302fd4ff60d2817ea7f71ecc3c3523986da48e260ad05910fa19a4238814d18294fe60289262a7ef04c486453f5816644ea8e0c125238204826dcc48d1b71279e52189e702c6298a9f9c1a703723b9a8ccd3ed233212ea680cd0113914fc66ef84071f854fbe1f68426803f007c008809aa7db148c28f84baa7d700cc4328645079d10e621c8484a7d3005c00e80b8a7cf10ac0cf85f5084d4f9604781dca7c7023c0ea53e18b7a17ac20486ab0c0d4f7e2e0886127bb0f3c9edc86510314f662e7938a9a8b15ac6a253d78aca49229eac63303b54f4e38d91f0a7a3492c07b80dd241d4f3e3d693cd8ae21c6c3cc93cb8a9e43229d2c1210252037427b84fd01f24e928f6c57f026247b29e4cd4b06fd11c643e905908e14f1e17a83b4843f061c10f5329a0b221f433993290f454f1628f858ea78718ac3138328a78311f424083f301694efe2938758a77b013c100818ca7773a1c75081af1cc94ee6098815885871cac16152098c66075a5dbc571176d45be39587b911ed11ce1a2920888e311cc23884e522dd42be20383ce8d230c5c3484d95860e4afa6a5c3070a4e03ec80090830e624384854829b1a960b7a61bc63503b1302609b8097243102c6058928e980f03ec39882ff1eed2fd65fa87b90f7e30da5facc070f6230225f9cbf30f621efc5fa4d898aae1eec83c4d67826e42ba578cd9515e131de3de8c7691c7148c471428d8e660a32682c50b1a09331e2928d88827304e466343e385aa08d418b83e31ace07728f7c52323dd45de2b891768f2b1f0c3ca51c58aee471263bc55d18ed4ede28c93b6a3230f94272919109094ede3e38719215145ce2769172a76b0bf4866c3692199428685087b90f822a0a850ca4f0f6a292a611c0e121412fce5f987b918454ece3008c8aa763184c3ae47878ec61e1a928c76f24a1326e38d909c982b1ea42728c9a9827183c2dc4acb959630543dd8c1295971ed43d88c1095934ec456487bb15954ec63da87b1158d22fe17488bea75f402c11990b6a51f10cc9474899966e027c5af45678a32159a382c7030e0a22629d6c5df08c94d963b9867f26c94eae00d8021078a02d423f53a98fa20c0c1d953658afa10cc251936521594ca62459328a7330dbc9cc8dc0a3db130c8f653a78aae1e1a9d2d0110aa14e8e2478a44a28705e48a153a188661202434c80110d14dfe26384c5051d41e63b3864326fd07460e89078a3eb10cc8fa539f813e29c29ced04f0f3914c622d845508f902ae0558530a7374ad41e75399832a093a9cbc865116949e644f927881ff036c07f50b78866127c8de50398b72405c85b4f098e4a03ac81c87969be337c476181a71e1142ce27b80f921654e561f88504864b0c940a752b78aaa4ada8d1c4ef234545b60a0916d00494e4e1ad8ba2a723176c401533d826e4cf2983cbc3260e2f2a9c7c02b0b9205fa572c04515c94e3642d8820818f0364063538b901a05fa54dc1ad26112a4e549809f15354e260bc817706454e1e02d819ea70b074412853838b4a197242ac12f0ece0d3c0e683310c860c5442a8786a70316c432e537f86621e1a9bec1111b414dee0288024a6f308440e74bb5805605fa5d5cbab07962ed209fca7714b60f2c53340c7827e031a9bbca1f04be2a029bac0e30241401e29c9006a6e715bc620537184c2099450348b185ee22c29b7c56518814db62b29232a6d7016c05a43c988860f243c053699386097c4ea5367826e378a9b2c4f30aa134362b084a11a1a42b29b1c4a10b114d862dc864f086a074c31b535f84ca2b125e1c3591785)))) (q (q (q (ReplayFast.packedGroup 6 0x511e1169302a88b14141699314a87f17aca1f54438bd2181c45987dd04162182a20c5eb036a50fe30392cf0179411e020904722d501ae025802d0b8e100403587eaa87b226c33b543b9ef64afa86bc05523e6067c03c80fb21ad4b460da92d0a86b00d404290cf046650d485b809aa5a317ac203802d0b8e4f7c430864525a10f4601883d0a873117401884cb01a950de029811900e950d61179402a5a706a42f5804f25a550ce9568419208201f2140c0c10501001e36b8006a7b34f6445a48698bd64c5a06ac86901a950c6330865f0ae21db47f740d3899600c406086f501a5230e8d788c2a85f40cc26e512d865a44b2a16c22b26d550ae01a8076a64747e49915429a29a141290ecbb7010a487a238c47115f93c263b4921c8e4b15ac070924889bf15c439280eb09be3c242308796a1f3158c87c45678e42159aa13c6730f5545063e99140a84b149c1828126a47b03dc91e53d18f720d1495b503581d640d2895c523225513862aa848b09c14f2e78c83ad1e894f267d6812896b30d4433987690f5510a6291842895a32b441a7835115bd2b46568835b16b14eb65038a0b0f5e1ed4504883f14094e0e0bc817505b14dc610987a1168d42be2e090ae8b2b16540c7522589f213b428084f3244a104c30d53639e7e3bec1048e2e9cd74d8c73581b51be14d8e0bd81c11be14c5e0c692cf0c094b7e27f84ed060a1d7275fc1c1080e3afa938cfdd1e8a082c781508994921ec452740d981ea0364844525b81f24622900c7c718e61d5c1dc8639240149361e58446a45703dc0aa4977a6e227ec1318a4a80d721b43fa806a92eb04c44bb8975202147e607c88e4a37f023409880b69a9f353c1ee519b833e046440d51758b364e0a8b8c17502ee092a859c0f521652c7658e8b210cda2cba58ec6730cd62c7223bc15108ed43663e791d2a0df186c398906e9feb43647fa8fc50d2e3f1a86ccfc91fa21aac7eb4cbba1b248bc65d8f18a1b33a2475881e31cf113be07d830121b2431427791be969b2d3486850eb9f423adc0d28f02a0f7477407a828e99f70a6c8684a7981be0adc1524a77801e0a3a53ac1bd0362399a539cef9034a3ab2535c50323b929863299170948f046c01b92ec946f080c33b4a2b81ee31fa4f5c87d20b23ff44e8c4e50f4524fe17e873105b915862b0936291071ff41d8483d86c60a0c19182f51ff608841d840c38186220c5238303127e0d8c1418731205a33ec07d89eb107a274250cc363211d24fe4418a470606030c51b8a73145641ec4e8893f21d625061b383b4927f030c09b8a3714e628ac83d89d10a22220c5238a790e56250449f87ad0fa21f1c53a8a770ec6155c8ba8a1906ae23dc0b084870932124c4f58a6114d60d9c0ab925f0866039c9385175945641ec4e88883148e0c0c0618a3714e6250449f8365076205844f593b9249a46bc11280e725bd41ee0618883148e41ec88ac5270606037c86288e107723dec01a8365238247ac138507ba0f6220c52383030e82037c82282aca0f7220c52380c3194627ac2938303146e29cc53c907b14ee1d8c2ab87b121aa23ec47691dd0a0636543ad87d10e0229d43c0864126e6298283dc7c722292d3609b87c70ede2edc5a6909ca07b0db491540c3818629cc51bc8831aba291a501c8fb10a640f2061c0c314f1238618083b49193039c8fc40c39106291c4a0893f01861ec43da8a7714ea0c0c46440c391c229d451b907b14564464480807f11f623b44418a47140627ac0b089d10602037c7bd9175018629828baca371106291c93b8507262e29dc1988ce6940728dc0618a6124ee14449a789d08187030c6c48a7691c3220c52383031106291c4708a1904d61f441dc48e1946e41ec515911911fa21041a688e113a203c445f8a02a0f7220c523907b01f6220c52382f5146e42f406f90c521b227ac7bd852506a6466c4708369143141ee83d89d0a1d705844f5507b82c242f44f5483d910620f452348e19106291c862803501be0c0483d8a77146e250449f852723ba238402989eb235a04bc92d8a60a0f7220c52381f9060e1f1c83d93c9076941ee06193d0a07b1d9c198912c9a771d8c8ba44e18ce610bc27092b299c3149c8754883910629cc0b293ad13a1220e69d87ad110633844f54d3ba0f640f444189eb1a76147c0af90d913a1422e2b29022a07b28dc44189eb02be4dbc4e84f83a2b216e269cc8d31f05220e4418a371a72314c515502d8e6240f269cc51f205a20fc53b833314f20d0441f8a770f6646ac481885f211627441738d38a117220c9b78a369107220c83dc83f14ed40b653a87cf23952956030819c910729e43d98d3b02060cf428f8da70f9e29d481688fb11fe23b44418c7714c2159481085891a0e12ac04e84870942286452a8a6b0cd641ea816c7690f4e47843348a1927ea29aa69dd02d14560cdc53c91ab1206217c84589d105ce15948118d3b14e9422e515833714f246ac47f88d311f623b481691d30a421f3c2438a7518ee29842508a6b0cd24d7a816d02d14e6155c51583370ece0c241c0908b02ca274407b914501be049481085070a4a29541bb80b314f229ac247916ea05b29cc0b2830513a11486290902ca75b1604845934f81ee477606f9089860a4222238c471113d42960818ff2895f1dbc09b94268187030c52384af13a2) (ReplayFast.packedGroup 6 0x48744a948a3867624a449b846f129a0f344ac87d1127a122c2c083c312261d845d08953174e1ec43b18b4901862bf448e9329113d0f3649883cd067624a42bf84711352254a237c93d126e11bc4a989590b6f1554217876319e911be49e8937091616041e192b10186256423785b70f8e24c22dbc5b30b6e16842c085af0b522d2c2458afd0cd234e4451491792c625a448b895312c61d84489491792c6245c4b4c3cd1261245e4b1891312d6160449e8959122e248c5d0893386c603ec81649178f62155c1e190d5120201fc0b092a7121a24cc4b48ba7122e2bf4061496392d60f1c2618c8712a611c6010801b12c6155c49e80210036241c48689310a220d9c4ac92550f62027405c8471122e25342c28cdd113d1e8e334872b0f4525ae19d892892d312b45cf49678c02443a270c4e10f721efc4de44e189c2267a4b2c4cb1cb5258e5159473017125867a18f2303d63a0a4afcf3d1e3a07ac73e495b8ae2434a48bc4931299241e0b2890c917f3194061487d9e8a3dd40f18fda8e530ce4896457595ea0a8c627446f927a16bc2d985b70b52168434a8b4b0cd21a2425b8fea8677256419d89310e5215d4489891d08de11c63e8903c88df1ca42ba887d122620a49dc809d08de24f42d785b30b6e16a42d0894d1696124c3348471117b136c061487d88de251a394c5750e52244a2bac46f0aea2e82394d0bd0aea243449e892301e21cac5ac88fd108222fc48b45758e520c1c18480230b6615d4157828f0026168406f82b905491d9e0cf82508e530cec49845759246004c2d08b55057227a22afc7d1060e149c3989083219a519c85444e18f622682237c33b07773574498433b86760eec41f89528677260448683bb067615ec5aa892286770eec2bd8b550e5213841c08309127a16bc2d4855f23a61f3c1bc868922fa0cec197846f12b1157e3b3812f0aea10bc2ae855f097a3de42bc88fb11d62b8463b91d30f9e26ea2afc32f0786157c8e987cf174e15744d894751359157e3d680c30abe43f21ddc3bb128d1ca61dd898106124d3c4b4857f09861594098883f18851c9e1728267074d13861dd897b107e0eec4bd898112b643640118013003600842bd8b5512e20cdc184897f065e25f41c0893d0b5e16a44c1868906f211be3348fb487770eec1e6c16312250eee4d38981061224f42d785b307761ddc3b385570eea4d3c4b7833d026247b42b5856f12ce2594284848b085e1384950916f11ee257c44f896109ca0dd443e846e8777269c2bf8981077626f44b68b55132e4464480807f127a0f3424989a315010f361e18afd174e26ba1ddc9a7130224f41e183bb25624d3c483896f12ce1da419e85090aa6523457e916f11ee227c4b087290e4e41646c494850f4e4acc291896b0cde257c4b187c306ea3f8c1e583cd12ca166432b88bd0c963f92a46c93d0926268c4b549a78f7225624d1c93d091e121c4d18b9f134d45f649b89b7129926064c090a782be244a4dbc51f0f9e429a4c0c5b3061216bc4c087770eea47b42b2948c93030c242d785b302be523c4c0877523da15944db446f88de040c8be548f907e52360b28946a38703c48e19118a90b1da433487a6a4230f0c1e3856f08c926de0b289b6a40304dc1bc4d898e6215fc0818f84973318ac95e467b8a7a2e6233ccbbb06722f922c9c6790b2619ea6a7c22b0fd12e6e38388a4972316fc20383d09233115c6a748e380860ae2414c36b06da28341b68367141e0db4510833511c652143d891ab11f623b4a4288e310520db46c48a1c91c74844414836d143a0db4510836d290a287c3da836706d60db44718b9b24022e42471c4870932126c48e8919142a284c3e3830318e61c6c2b6852311c617c25cdc7b5291a44645cd920195fa0c0c38d88a311a64802a46c8ff11a6522e181871b240152166ae9484a9131f1ca405487853e1d52414d4870faa20a42b291cb09e2514283ac08520ea498aa43d485290e0db47778a1ea90f1f441b3836b06da28345108a0f13ea1ec49a789c305d20c0c1988fa0a2c7458c1e192b09ddf1f441818eeea90b0db450d51638a32458a946c29f251a0ae20c1d10d0305517e180945e8fb305b42f687d8a90735d40d68e66a9030c0c1dc4e51a90239440888d64a90304340858dc2a8ff124c3348470a56f0d5c95b547d81660ddaa3dc369278d3d860d28f60a2db4cf48b654798aa2113c8b551bb85f646eaa3bc41d0eb551d624686410ec64fec33489eb11d551ce07b8d4ca38f1904217866913d6471aa38c0b3226151be1198231277151b611293e2a8d71cc42825469883a12ea90bc56d242d519e07d829b05bd519606f8f7aa19b03ec09490cd263d518e397860f0eb947c61b4931ea3b71cbc39686f123b61bba857c0f1117d236e3b588db1ca53bbe38d91f10771373601690ae9ab337346cf82111ab13b7e77781bb1dbd518653a8d8ca8bf037c8a1545d9dc238841048f18a8b7090c96e54598d824652a2bc2cb25b9458e95887190ad249fc8b15455a1a2492c1bf4b4984d62d22a29c4a723795146098920fa41e513e01e8146a89b1744360865c8143082402780bd0142207e3fd881ea89717041ff869f079e4e5c30154498c4a1b1c8ad41518c4a1b1c32f408d82a202349e0d3c10175105622b84148bab17548c7482b81060844235882b039d)) (q (ReplayFast.packedGroup 6 0x1514279866702ae052413d830b0706409c23e80ba87070c2c0ab8667031e33240008ca90a8a13cc633848507ba335c2fa931f188a06f41c143dd89e61514333848518ce0c2c0ab818f199206fc1c1c39711310c2e13d81570292000465483ad199a05341858c6684f7055c333818f000232a4171854509e613dc2748ce507061e84666827b0b2a41a44cf8c67090a311409481bd02222a4a0abc667000232a4171854509e613d427483dd090a41a43ae8001195213cc2a2866707ba12148348cd7037e11f40ab818f0a922e5c813908515bd0f760ab818f07060f7462281bd16fe2d1c338866d171216443708cd687bb055c1c1818f000232a402a931f0bea335c0df8b7f168e19b45c486e519a611ac9318c668707063c0008ca905c613d42748383263e17d43ae4383988a06f4505415782ae199c0c7854509e609ec6728383204e11f21c1c15704f633940c78cc90706335c0df83dd072e2cda2c8c5c30b210f761c18cd70ce60f722c8cc4500564ffc40a889d0c090f760df8a008707063c0008ca90bea1b8498f8c45037a2cf4599427b831e33240008ca9073209ec1c185f5263e31140de8b370ce62d7a1c1c7ad0b2909ee3d68667000232a4171854509e613d4274838282af199c0008ca905c6151427984f509d2055c66683ad04f60e0e24290690eb909ee0c780011952152427b827b02aa42145cb427b82ae33342748537075a4444672818f19920b8c13d8673163a2c6c2c18cd30dba3c4213dc4e90a6e0eb48888ce509ea286c2c187b519a62bac371875c82af199c0c78cc90a92151c27b83350f420ca4672815704f60d441c18ae70cd22bac36d8f1087070004654854509e61214185c085285909ee333854509e62b8c339866b15fe2c0c372847c831f000465485490a8e151427984f7045a08ac114848518ce33340ae8329031e053457f827b1609063e0008ca9045208ac6668c67029a000465484c50a92151c1148329098e3324666830b19860a3c0c9818f09ee08ac0ae84f30a8a08b42428cdf07062c8419887a1163e1f1c672438389ee0004654822b0a9208a40ae8c67045a337c2358cd304f62b7c0df81bd19ae3114177c41d218d09ee0008ca9045a337c1158c6708d6334c0c7826b09ee1524114815d05c619a456e81bf037a335ca098c44831f33240008ca9045233341c1854909ee08ac0ae8c6709e61514116848519be05345698b07161e06fc3d0866919ae33943708b0a82e305344df40018982063c0b888130fe609ec668803305de0acc661817900023d84622804d07b900060d2817104f633440198c6720ae337c00082ef055e33242c8860983d632fa2c8c4f70b2233942ca86cb2759165617184f509d21d722c8c231075a45221eec1a525cd0bbe66481711022213c0d2839705dd09ee40a889d10261fcc0d284c100820f74669827b19ae4ab4a078c4507ee00ac026811100dd0f7602084c1082a115c66b83dd0bd60fdc304427b89820d5466d85eb0d5618120b8c4c102e213040c74001898200040c7c5cf0b9233441aa8cda8003000440c880d098205c69fe803319a20d54002cf111991000666682b5034a1304002870b101600048a3818f19ae16449fe8033005633449568c44800306942608001009a4ff49ff8c450b9e335c9568cd0800b332466682b509ea0b8c27b818505c206942a48547098a131c194828f19860c2c13d8171000a16527b0c0350986131c042937a9e3b3c4464c81e919013c460f881e519b53b8e27492c49dbf069c747488588822212747c5ed25e64e3433b4e6d8b3616743454e3789824a1a6d2c01b004202d269dca510932295a69cc73106f90c6e18e831a910b1fac2008867110a1272399c7331b4933d650d825f14f533769cf8a1e990f20a48a24c4f8dae1982621c6d1248530de281940c97af0c148584bc3805a4f7a5cfc5cf27d5172e3e1916281a7172c06947eb8b8e1faa239c7b708e50f4e2e783d28f8b1f1487c4b598486515a5a1c62528990f462e583d08d2308f434849a3878e268a57acbd70675025604a93389457025461b47e9846e1fa42d292bc937b45c49cc49b183e22d0a4d7c7d123dd26b63de935e9353130c62149a78ab245424d1d3ab067526861a38bc287a700cc1e9499f8bea47c498d49978e5e17d495f428d8ee20a324c1c56f0ad6200a4c0c055288d25fe1bb882906fd145e020835508c2145c8e84245848a4b024becea1036a39924b8cf8d05763e8a384c5cb0e1125be4b8896f277606ac0d98e8e92e325c476f81b7037e3b8a4b8ce651cc60714736496f834606a47b0496d891629ba4b5d27b13a525a693789d292c714940398122927b24f478882051c3124f610182011c6d24a65058a050f622822424c23f25b50bb642482ec8b1b1ef41a28d3a8b0b13fc2144563860e149c8cf44d98ac6163226bc6db0dba163a1e6c4d7054613621ddd15325410cee19d83bb12250cee2c28565067624c48a0858486770cec494858526de057c48643bb879a251c1dd883f0a3e362449e892312a625644b1908b1299258e57088ff11a61ef433485650b12121c9af43bb877616161e6894689c7122c2aa84e309ca16148d08ffc922f227c57e43cd922e0f32451c7c3193511c6291842088df148c21343cd867624a4237894d079a1f444518367067624a4009847124aa) (ReplayFast.packedGroup 6 0x1d6a619cbf518652f360eb8cba96eb2eb45e6818716e947ee23f833a92e325c47784b4f85ce0bac5a751f18c1e1bba142c2f9050947be383865ca0ab415415351e787423e5a8e8d09f25b146c6398851f0f9e1d62574c345068e2ba28d2c341068e2bda880c341067a2f1284bc34506822832803cfc51d5a06a477c47958f86153c3b581550f2a230e27885030ea90dd61a2833d17390b7652a82de850b0dd416e82e1050a064c46144a5a00e129282ad10105492956282881b14a91c9e3e487269f330dd4a0c4c3d83960c8a61dcc3d187530fe398836f01f60bfc82a4c3b987e1efc3d98c3a87173ee41c58fa0801b076400682b89c4f388484b8f1880d7370c7cf8f991f3601ac71351a1889e11642a8518d8bd2512a553d18d154d467e4838946a31b0b9454f518b837a3a22133c2671409259e2488966a313473c0578024a2fb31448f0517187da1a4a3d2c7a50d7930d63248645186945be39592b6a2c7455425b51538a96153419351518a72152c3cc4325825e1da41a98324927f0da449f455f8fa2157a8a4c2ff0e624efa2afc3070a4e518c2af51478c9e5072346c5d70d1944b66248fea996b121419d4a9985ea1f1c38d90f11531320684f850495330bd43e38731223632d438d8c730eae0b84291941b21690a2607d82ff051107461b782f901fe320491d81d1212116162568584952f2a6454b49eb8352362a1e6c403079914be8c5852f23190f2633487630aba190421789eb10ea23ac1e449678a26019c4b3512982e605d44538914a21f44a46ba510783523bb287ecddf1d6e07047ea50f9915a1e5a602cbf518093ff65b487b116c5263e4c787b913153a3672381a3034e42c229ec53d0655257e4af8e8d03ca3ff2746ce8d1d5919b60d782010cfa19b286cc02b219b01342f59246a16336cc0f28d9c9c93392c0ef8e48a0c33d0c1028e1ca0a31dbc195502d8ed60a3a746c95f03c23a327fecf3d03be3daa7f5d29d1fd64c847ba4feba442078474a4f91878a0f1c23e833a92b719ec3cb895b077139d665d8f911cea07840f78e809ceb3a440f48e749f2332ec91781f11f213f8e0448ff127aa1e6a308c6850c221bba304c60908413e3618192049ef30224a0b4f11a55648243cd4e878066173c82b47158e2a3a6479581df1eb91c5638a8f1703d639da38ac1e503c23a1a2b4c5690ed61c543cc4e639cc2398c0f08e669c8f391c76c81df1dc1391e0f581e51da920ae311882a90af1f6c42b4d678d0e0cec1064ce399c64a7c57483511655358e38d92129a03080476c4ce5833e01548d14ce3a53e2c0266fd1af2029336e84f875899af125c9264cd399a6042c0868d9e99a7358c0888e46812707549f1809302a9334631286c120c133360e18ea29993183c4564cc5824a03d46cc440da322103209dc051017602e409d9117280d0bb615a82ec9987206c98f4cbf854a36640a380171acd2cd6054900c90a3169c4284ad1940e12644ff4a9d95a22cd254cca9907962a72654c30100f93206141819305b11bfe14586fe8f57147c2c4432588fa11fc333809d064a1eaa2c2d1eb0c32161263cc34122dd319e2b89004988b040c1ba91b097db04c48a691891a912f6e4568bc3a23e41725bfc4a911a92d7e6808b5f02ca057c4f64b5f949205844f14b3d811e02e2599c47b09692c86034881726112c7e2cd934a963b2fb460b87b91835054e02c81529637148c2114b0fa3ce1622585cddd1bbe1de46ec4b079f723e4c1888f44960b17ac2e1931695bf2b7c6c645d389e2174c8784b03801e01e257fc5bd0c3e18149a6867495d7013c2f58201262d174e2e9875c95bf2b7c77d427d84fa3c0a573c20904223bfa571cdb3036a3db256fc1c11ccd2b765ed833a95670dcc8d84a9b84764f8a093c2f7024d2a4e37587d6950f08dc9f144c382ee1314261862b220d267e0d7866c913318942ec878f0cb9213e23d86cd20a1202e1658241172d06862fb824303411bce9cb86068ce313dc27481288003000464082b719c619c40008c81008613d4274829d0572175c3ad467180023204338904519ad19c663c8001190240cc66884cb0ce213dc274812309e613a433885ff084e311466884070982042c55946718ce2000464084f509d24c049a9868d8bc21d6a338c00119020a7c671829d18f24c0481985dd0522334466d8cc919861dfc069466d8bd64ef2304c03b272116562e181a90bd6181a0c7c549234900161018a9a800300040c7800504ed0e0e40c830b901a4ffa002c0050706063c29b84e90dca1622002c005070600041858701031e151c29b8a870f3900160c7800107064cfc0024383870633222c8c1a720ad161e2038bc2870700041858701031e151c29b84e91e221e641c182f30b0e0f7622d86608707151c29b879919ca0e7427a84e915961b5c3aa400180020c0c662430b99c6000466285490a6e434a179c53709d21b6c8fd418f997e07ac66440019992000430441578bee1bca000c001195205d426284c302ae337c2fb8981188a00ac0de818f0702001431285b90b7605fc408884f02220bca0c7ccc9072e0004654815719be17dc0ba82e3098a130c27a84e9031e18942dc85d10bb21d6a0c7c18f000232a40ab8cdf130231140de830b0d9e09d2185ccdb1992151c29b8ce50f361df45b3427b8d8e18943464157831e))) (q (q (ReplayFast.packedGroup 6 0x4c82077c4cb2821029e0778131014e472c2b284f1241d029e077827d1a0e09f4077813104ea34bc699851d1eea059c1208b011f720dd405380b3015a08ec19d8f45073e298c51c8943145a29fc4e98a6d0ed2446439580f1085e23ec47e88411a920b0453e83130aba22521bac241160207e471a8a39145a29fc4e9911901e20b9c47e8841058611dc4e98a2d05ce0dd47d04241a07a29220b3c0ef04fa04c40a48109228a469c6f18241014e02cc056824704763c0c19d8fdd1e8a05b42f686230a5e25145318943145a29fc06181670ab236dc40492490ae229f438287848a5f03bc13e81f9190e292228ec26b0a3a08bc7dc8b011491147613581f91c6a469c5248b01154e3ee47d082291e060dd423bc9d300fa25e46ef43758d2a0fdc30c8fd524423adc819829f053a0a447e18fdf1cba3e4c37a870884fb09d4077827d0a5e3dd423b851d06ea3ee47b282cb14363c0c10181fb25a514be077827504fa286c28e83751f7228e453f852f13a626cc3b48fb904a628141758fa1074e0b2c42e8f0320b2082c3d3452f9a6234d440f451d84fa42f45244515806a4bb223bd18104fb14bc28e8f75076e20a413e8f450a2a40a442486e91fba41b423b45159c6a1454810451d8a5e14749f18b971e8a3c0c9508a1a8a3b34c469a8e3520424ee4278882925f23c0c10489b28a2b040410282011fba068478144b5945a2e5c4458a0488f72eb45d483cb176511de1018f0284eb03bc698813108f6472c9e2856509e2145428e8ff302aa46d47e184b5166602cc23b8fdd0e4e3d143b08b2304e92c9e07f8024964707fc50a80c30796284a3b0d0bd10522e5c93847278c664f9223dc76101de29ec39393f508f6292467a827584ea3dd258acb1514c51c9e23d8a49026214bc0598726962b125c69d4b01a2022c045f2472782b20cd451c8a7f145a1c9c5024b01866e2f4a297c3771f720dd41a4852f174526ce6558f4488f711ec3b0ca7b096e3f3481b8a6288f704c491c847b1f9a29ec5318a7f092e251c51c8943143634ec8f088fb11da0c0c30b8ce714f911ee25d847b136626d41818617264111ee0989239217a29fc23d8fb90a5e1d8223dc47b10511d865ce834d17250d265f28bd306922eea23dc66b1fba11ec71a815502020684781820904023d149408f74821b069c78140ef81de04343b04a8d9386027c4e74761a1161d844bdcd311a6a207c5af476198621d84584481f8a4e1cc4870908320021864991455f81be2d7a086c0ef12f604346ae8ce31f720dfc90a855f103d0436086897b84d65202086cd5d19c63ee41bf82fd242a157c1dc810d151925e652b80671409207e963807d1bbe274c0338a56821b0ea408640ef986a2f64077883f16bd1d861bc93071f71044e40f80a481df30d441f80ee821b3e84088921281df2f6461a8a7b250603bca3d810d14fe1d845318a2d223223fc46989430606185c6d8948a821b2c045938b1516562bdc4bc897b223223fc46983030c2e522c24b8b1281df338c7dc837f276e0bf47d083b91436043453f928314f61da433591e1025e3f7447d890110a6201c18a89d301de04440a78ddf04122604781410d951a2c045938b1516562c8c086811323c223ec30692271a0a1c045898523215109f60fd81fd03fe09f25eccc3521f64ce461a852713da2f647dc911b06f14ce661a8d311a6a15c486490c50a9e00d48b544b5a05e12d47e6532b867a2782994c55d0f0d30d69908c21984219847ed4c21a4fa162c8da8fc32652299461a83cb0c923082994c643027d4c863308c251fb530e67d08eb721d606f44c08dde984b309461c8645184d4c5e2cf85ad0cb92746319877490ff10bc334848d0aee225443f88fb13a211b296dd0050f3a4f5473a5153886a40c4a0b915288a3176c22892daa277089489d4c258c8619246124d4b835a39ca608c3ad1a952b1e62891aa957b0d5c8d54abb957a2b1c3248aba957b190c3228abc97f32fe4321864517f52fe6608864917f14b6e383865ea5b327ec0338a40a5a73d144248fdc8a5f0d441ab8bc48a271244289872b0a5d0f2624683c88a5f19a41f3852e84bb097410f52c587560eb47ae4ae988123daa1a1c34315d22caa13ecfdd04fa38d2960cdb31ed610047b44ab3827a2aca95bc25713e94a9e0c6938d0ce94a860e68bc5030e2d5a94fca1b04b628123ecc7d91041283e1a2833d141d4a762e7817ea243451c232425f84be11cc1a29120a45f097c239866b26911e9633587a49233010448c521d8aba48ba53cc30114f128de2f68a368e1300c43844c919f223242144c7310511358e3e18d62910b00b44424c3b8d3e487261bc4f7186d2b2e61d8acaa50f06d49f046ff8ee21bfa44cc6c31131174e28185d28fd700b43f544158082105286bc03521ad49be3689414a49b10cca0f5247a712232291dc02f27b148be3d99474a16706d4a21467989fa42ca23bc57d08ed0dd61ba86788143020c05052218b864b4a46dc8db0f2d4876108932a9d7f1f0c9e9408d8a9a0232735c0651cd532d62048ebe841b405c1069360986711ac10a8e8e824f03ec09347358afa1cd49ca4b4f878a0f1c65a45678ace463c26e4aa7969e2a9a618c37915e23ee25facc3317ea1ecc618521380fa377a7c1d0171f054566397909f202e4562271c67309c64f42902c73105f2) (ReplayFast.packedGroup 6 0x3561c68fcd1bbe03546988d350dae17446278007286215c438381431cba042c2c0833f013625ac0208525197a108a1c6cddf1d6e00ac06a82530c7216046988d35090e1b742ba84bb096e198458f83f707d60e342b88f4508963f542e184770cce310c31281511c6a49fc7e184270a0e1a2c0fc822d1e0651042c386bd253249da23bcddf00560fdc1f58d351a620e34330857108963f5423b85d924fe3f7c3cc8fc30a964554042809b007a39742e691d5172111de33085711a6234d4a18865f01361c1c01e80410262494c4b192c8889734c469a85d128b2001c7ee87070872050c8348e5d1e0649c4085804d2612205c03740d5a50a035213ec02d0b822b3492292f681ab377c7ba8eb7037200ac6988d3501aa3f3413e8fd50d6e10242e190cd1e0605d42258425078601041aa85db0a2e15ac1f683ef20221c1c2dc85690cc5112e7ea8f751bbe3f3475b81b905bb10244fe427d8ba23fac8f180890c56112c01e90d10cc503566ef8f751d6e06e4015858101aa3f542e1827d07ee05fc2e181b90056204c40a87f3113a2b3497b8e3508ee3f7213eceb70b86377c7ba81b9005612ec3628fdd05ba4fc497b88b311721f743f98acd1fd638d45cc80051e0503562e886d504f9002600480350a3a0adc04d90331fbe5024a038fc307ee042406f8e5d09960f4401880d48a3b147475b475f85ee4c52208c0351a6234d424e8fd5037e06a420842d385a6141228ecfdb006a478ca10449d8dc651a2208cf031f420154201d43700f2104420d9444850717dc11c875e81833f6c7ba81ed1d6d00260538ddf093a00fc41390451faa0a0c0da81c9056e40cc15c8f031f423f7c7e1859b0ffa0a4414e83bd005a353c7a28f931cba38d40b7808301822e4402580088507377c2c08fdb05060fdc8228fd50b7a00fc8f1809b1e8a021471a84031e06510410492d11f8614743558fcc8a3b178c01f8983013604d44578146880700fc04d801523c63f6c8228fd50b7a34c469a82b720660ae47ef87971f86166c2ce859f033e0674114822d21223f743ba852f22d622d40a2886507a23972141c4031f8641147ea85bd007e478c04d8f45010a188471a804b0a3a0a0c7e6451d897612cc34a86d10a3a119c7ee88b30bd20844a1e4827893a00fc8f1887c8fd715c45db8fe28507100c1418fc3005a4ad43f5481f92da29923f6c04d104e00123c2c005271a28da24ecfdb014e3adc24e81ed1ee9127675b8ddf1fb634c469a81e71e8a022424e90fd034e06f47818fa10bea08849ab8a910256066c384c2c921b912767ed8eb703ce3d140448caf1fba17246ef85810e120fdc24e8fcd23c600f40208e5d1f861e147ea923b0a5d1e168f180411f860fdc0448caf1fba1b8c25b846704e2187c0fc8225044238d47818edf25e62e7c40c449d87ee079c7a28089195e3f740158d311a6a121c3c28e35203e012c235806d0fda1fd43ee888725e61274781864904422df42b8812a8f0b02246578df9044a18d48de90748e133f6c2e485810e123f348f184bb007a010472e8fc3247614723b0c80d271d1c263848fc30e4f01048f1470985063f6c2208b6a8aeb3adc6ef8d311a6a43f40d381bd0dc63c0c7d084b7097617d43a98c3707d6156639f85048a5f1a5c97a451d8d2a1b8c3688fd51fba101c97a44b58bba4c0223bc6c524850e36330917725024aac4b9844a86870ffc1e7433f867e126452c433f94ca126c52842dd8bb6463a141c40908023f542ea8fc284fb197c3158fea84eb377c75b90fd034e174485a8f0282cf1cfca0540a782ce029c13e828305ba09d49428feb026e1594a278d1084eb3f6c7ba827510f90b7616e86dd27890b768e98565219601f46ef8fdb176e0b7419f8f03045208841918f45068640cc57c8fc30aea3f7ca0884cb06eb0a5c72e434383ce3ada19fc1a7036a3adc189d0451fa90b766ef82dd1e8a079c75b904520663f549f88b710c922daa16ec1f90d2a088411282271e0638d47ee861f25e63a3c40c846b101a3f343718fd525a23f0c819938f1d6d0a0e0b3856505060b0462492851fd50b066988d3510fa022409542839aba09b213ecd311a6a45dc610427583da3adc01f8d1082cf09d40538c5302ce09d4053827d207a29241b98fb914fe0d04516427d82ce09d4053827d06ce250492e8ca3277211dc8748293246614e49359075010a32bca29427d94924a7c1368f7484eb029c0b381371a6a09d413e8b5f05060dbc9c482ff0a4e43845aa94630c2a3702141c27d16be28b45248a0505ca0c147d042759a6234d413e8b5f04ea0df407d8d3905fe149c14182dc84fb520409b8d311a6a0b041358b5f06260d0c7dc938904fa03ec144873105fe149c8708b55067d0d0e0fc8695061208bc1188223045238d47ee8f451e06020c31185ed039e20b442d867708d6298c7e686dd1fb62edc3248a7c867f0ca48858615202d0c4e160826b16122cac56d831306de3ee45af838d05ee3e82189c253026e2bdc8d282e51f723e841d3822310ba41645708b29213a0a5482842c1858225ec160837d04e90b0650c8a1b13da0b0425a8e34858334c469a814d1f72281451683a9030e3e8478182e925f2149c4e9416782ce029a133ca7b04ce292213ec33f179109d67dc827506864e4c607427586862c22120cb1514f5059e6988d3522ee)) (q (ReplayFast.packedGroup 6 0x3f3494388b510ca373420843d382da3d1421f84571f86161c104926f1c690e36032822d0bee067481980491f864fc46e6802d25690d0e053806d1fb6411475b8313a84205b6113929481831bcc6e640a7814e4a140538fdd00123adc0608fd502da3c0c22d846105823f347e1886b0d3e0ffc45c85948583170c21f845b08c23f347e18033068505b67ee80c11faa17a475b85c3014e01b4004843f02da3d1422d84611f9a3f0c34f803307fe0f3c431886b113622e461d86071c6a0c4c87e416d82da029a060ceb7014e3f740368009087e1b5c2e882c11e060304938845b08c23f347e183831bbe4894856816b04e243aca1a8e3508d628021c1c5cf0066069c026840127ba4b8a160c5d10dae3f7421f8d311a6a41a42fa90b51c6a0fdc85b833b05823d14108808308b611847e68fc308d600cc2e783cf10c61fdc0518ddf244a4c6c8f980fb20dd028e02580a2858317d40ba85d10dae18ac3868221114a33fc9aa88ad051905b60368221189105ae1388277286a0ea412840c180da029c36b80091a6234d431588a5095e3fc2053cfdd00da002421f8fdb0c3e029c0608f4502de079c75b803f208a0adc9808fd51fbe40cc2cd85bb0bd23f0c1de816b02da0af4781416b9fb63f747ea816d1e0649c40b58049009e01e471a90b7286a498a0b6c05523e643840cf40c19fb6187c21f80c126a64c043fe90331faa16742dd85e11e063f0c2f48df91fbe05b41de8e35009e08540b582bd83663e8414e8291058239720b5c69710d103067ed861f1a6234d475b85c9011215bc0958225044238d478180c11faa1a5c0d48383071a3f0a060ceb70ade02246988d350256088478185ed044a38d402782231f7207e42e4861f087e34bc699847702fa43ac0608fcd0d3611ac33b88c7118a1f6c43388a90322192c15e82bf057605ac7e18749286505ae0b583bd07a60f3c44b850b0e060fe43b286f688ef172430f838d1f860e0c22b869b1f990e360199056814f3f747ed861f001210fc6ef838d08ee3d140b790451faa16f42f490331f864fc4053802d23b2072415b8fa11fbe0a4437a8f9288ef377c7ed861f00da002421f87fd1e0641147ea85bd0d2e06d405383839a6234d41c1438d9bbe3f747ed861f00da002421f8d311a6a3adc2e481e71e8a0e3478181a708ee3f5434b80a70707115c1c18fcd186638d223bcfdd034e3f6c0f38f450056172423b90571c6911de0bb806d001234c469a82251bf228ac2d285ad0b5e0e0c13886e30ade44821c1c22501120e0a1c6cfdb1d6e079c7a280890b92377c7ee806d001210fc6988d3504420e347ea90fd0706029e6ef80a71f850e367ed81e71e8a0224036822103b216bc2d2859d02ee3f740048d311a6a41a49aa8e350fc60674082806120de1b8c7e688851f860e0e22f812a862708ac0289263216e433a160cf9308ba1bd48ff40c1883a32a49a2406d80da4a14060406d80da0b047e680c11eea002475b83131faa1adc7f58665155a11846248f031c6a3f0c0fc83ff24410c4e060806d0c4a0b0400485ef0d823fac5a18aad08aa118c7f881770ede1a243cc847f078a22b2036c2c11f9a030403680091f2212d47ee8f75087e34c469a8eb71fd611847e180330b9e05047ea81bb07fe0f3c9cb92f68283118c22a8ff1063618ac0bb8c49011200d423085d10626093c0288141209e40e43b787710be622949269402862717440bb8c4900aa4c6c60680351fe205044de42c1826a03061c18fcd1fb60c4c7ea85bd1eea1ab4060806d05820e3478181af0bd621f45568e35133e208444e860707fe10468198fc2871b17dc98f823910f90b0618983830de23f347ba8fdb1faa1ab4060806d00123f7430f887d0112104478181af04060e3471a856f058208ec1db897688233e4401c817300aa009415c859b01fe067a1c1c313018201b40048fdb1faa16f47ba86ad08b20e0c43e8665155a3c0c71a81af15d50e2e2f08d6687073f6c7ea85bd1eea1ab4374838310fa0b041c5830312ed0e2e7ba8f031faa06bc1c58aeb1c690e2e7ba823b07720e2c5b2438380723dd402a8075218625da189c06d26a6030216ed0b72805035602a82ee80db0354942806c826b116c00440d59fb601b46ef8f7510fa04d47e680d5252a19940fc8f03208a3f5443092cf250d03567ee903301a904d66ef8009087e115c7e180d51fba4a5433281f91e06161c18940d59f86171c6ef8009087e41147ea81c7014f4fc46e693970a5d01b66ef800901823dd475b81b9005610fc22d84611f9a3f0c2e78401079e3fac43687f5159a01b471a804d17323c0a004c0a70012035409a84b51d6d04d669a8d3108ee035401a809b07063f540458085026a478c7a282dd1f9a10443638661067e2c7c2b89165203110462e18fcd1c6a00546988d351fba1a7c23582111ffe231c45b8411037e06a403c94071f423c0c29281190ebd10462f4860707ee50221c1c6d70ba250c216ec47701aa00d404d80851c6a022c8f18f450b0234c469a86dd093a104416e8661096e3f5493f91551f8626040198f030bd60e0c05e4477a50a11da28bd2211e0511de06a803523c63faa225c6d528d1035694280d4871b11ac74742dd8dba50c404d40d581aa3f5487e838d1f9a377c6988d3518be007c16e84250082176c28b898322d60fb4313911f0cc5) (q (ReplayFast.packedGroup 6 0x172430f8ceb19da32ec044813504763b8474585ed0f4219d41af88c687bf00d404486e901aa0a0411d83fa861700d48f18cba84d302241e9823b080908166db8074830b0024189818507f200241ef8457087e0c4c0538cbb01121c8c1fe8c8d1d6235d475585c707a6081413480d5061509a670781f90c3e399c2f6826925e5081665d80890e4632341e981f91d621164227823b026a3a2c73387a1040a17b457f8eae87fb1c8c22b8313197602240f68d211bb23efc01985cf07a60ff414080d5046a1ba4202ce8b0f422e22140c28120ae09d21feccbb01121c8c0f68d2108ae3efc22c844f087e04d413a82051f9e0f3c1fb90ce879f173c01983cf272e16521fdc051094612b405b914522f50f7e05383a19976478c01a83759aea07b46ec430b8dd2281a102c41d219d029e00480a7040a1bb41858e891ede3dc47b5869b19d633b465d808906ea0e841e9c56f02550e867b7861f197608dc1d08ee086eb3dbc7b88f6b0d360afa185c20507a6002215fc28127424cea102c2050012029c22784591ee23a247b782bf1c421724015830b20ae3b82185c009014e1164102830a86c308d418d8a9086173dc46758ced1976022409582351d161e8450542bf9ede1a6430f8ceb19da32ec044813506163b82102c0090626029c22c844f08ae10fc1fc82bf06c23ac47558e0f0c3e171c10283751cce17b40028269903220843ee88a910b620d432586750f6609a21bac459001232343918cbb011204ac11a8e8b0f420e4c1db8a4e86c300240f68281040a0d8477e837500090d8622b81ed1f7e116400485cf040a07b4690802b0e4632ec044812b046a3a2c1c98269106e0d7e407817e86870edc0a689e2857f0fe43918313090e32ec04482bf191a3ac409a861f1cce0c2e1d0812a857f0fe439183131976022401581ed1a42348c68f8fbf0b9e04d477e80050686206443283cf07fa10140958005103a2164101809d011208ec1d08e8b0c3a10c4337839303b64574184888106c20d7c07982bf09cd04d654392bd07f604f43f240a78012029c1ef8e891ede3dc47b6802b0b920c2c2f4852f0b2e0fdc20381351ee50c2e18588b487bf1ba465d808906260fe422e8eb11d5e16f423b8e0f040a09f475580410fd60e945fc8269076e20dca0b88b70b3a14bc1fb83de88ef3ac475785bd23c60104755840725ee22cc3ee80050fd209d222eccbb03da11747e7427d880e09f222ec5c303da478c01e80411cb63efc203923b25ed0fee11b936a826b404c7b440a7801232ec04481350dda029c39183fb1ed63dbc6758f710d36187c3f58c331c420e840958565083f160c612441187ee10042ea8fbe87f7002409a83d3862606163768a0682a71ecc54141358012029c09a8e891ede3dc401585c907a63dbc7b886990c3e33ac67684151ed232ec04480650742478c548812b0fd600f47db856b0aca392c92e937102162b2c7b3861902a6509454b40cf817e033a09ac0a700120c4c09a818487f33f5c0f68eb2826b0c4c5038cbb23c600f400580890d2a0d0c233861902690f4e82b8e20874317b40fc823b2612416c745438d82ee405c9ea4185830a0e34718893d1fae0dd4979438d83da3acc002820306eb1f7441a83a504d10d0e65d83431fae001410187851042187442d81d90b2608ec3d08e8a868707b4759861f0f0904d625991bf2101029e0048cbb026a029c7b78f710d322ddc32487eb170d029e004831304ea04d465d8b77014e1fac7588649170d09d613a8e6686271ac43528fd68583480c88f908c826b002465d81351d123ac47598e670fd2383c10282c1046a3a2c3d08312858317d49aa819d15221f8c59d80170c921fac4c6413580121c8c34a8cbb04ea17d43f48281014e3dbc16082351d1604d461b83b702b605341ca8ad286271fac5c5864916f10b06675808926aa2a441608f5d02564d5c38440a7801232ec3f482810bea1c8c0538c37062608d47458393076e056c0a68ad28627022480d935526ae2a4416483fa8583012c015811100d21d843f740a7809600ac0f68f9f1fae0e8410280a704d10a0671081ed1c6109d677081ed1df904d61d98f5d1ee23d9c3d0838f16d1029e41b87f125cd01b60888f5c80130a0494280a700da0a0436380091a6234d475b8135187209d46ef89811e0606a47ea85d1244a237c15ec41f0e7e141413dc035286d09d675b86250d8e01940d390fd04ea3c0c2f790692016475a09ac281014e01b4004827b1bbe04d415e8f4513023c0c75b8455062638d41a18fd50bd60b049ed80bc8687189436385d10bde489423f868886271b1c119827084f73adc140800904f63c0c09a8fcd009a00ac21f84611f86173c200939a857b0a04053806d044e312213dc0a7050201b4004822d0bee09ec21981352576067209ac1350503029c03680091fb60d0c7ea85bd087e05b47a2816f0c420c4c75b8375056e40cc7ef8fc3077a0a046ef89811e0617ac15e4281a0663f0c0da81c91b9a3c0c7d0886316b20a74148870b1cba3e4c583828086eb0c4c75b803f02da3d1431085bd087e0e346ef89811e0640cc2f58fc306ea09b413886950da23f341ff943f1c6a4c4490d92ec86eb40cc7e182b71fbe2604781816d1e8a07e4a1a82311c6a020c05e88190b8a21940e7845d06ea2c1a1c6c3131d6e10fc1c68f0307a6) (ReplayFast.packedGroup 6 0xff450a4683a17a160c5ba45e3871609b4371867f0c3217521c5c38b0dc61a5404491e30f3e00f401a80410bc609ac3f191f7152228ac30e80b50c3204dc34186930e12110450a870d1d66376c0d389288e1b084c10a8e2b1c1e356c1d48367034e048496447099d563f046e98e2d034e30ca05acb3d016a11f428090a28d2734647e48ead1f76375472b8e37034e4dc40858faf152e0ea409046839df2363477b87f70802305c60c87b11835178e8f18041006a1b8c34a826d03f20894111822109c218fc32490f50fee178c2208eab1f82374c716846b1dbd178e7e480031d5a1e840d38b8a871718641c543fd8bc63bfc76c82111c2d0e2e00f85d50dc63e441c5867f07f9178e2f18ae7041638ca33fc26b09c21294220859887fb1b8c7c8838b0baa0ff41e884a50b32110450a85e30416079c75945e39e86085470e45999d56079c79d44a59e7a079c75643fd8dc63e441c5860f0f3e06741e643d18f3e152c29d9263010a02d423e850128a10f3673381e71db10e2e3198b0d0ee21854609423f8ed6480c3c4416f880e4882069cda7008d029e7ae83b30366090c7704047a90219bc1e68009014e0e2c11f8f6f07fa1a143438681094a1bc419d870d00123dcc3bc8757007e3db42de833b0d2a33ac676804707ee148c256875523c613fc84f8f190bc605bc3108f69084e0ef41408ee10bd6180c45988b50b32219437a83d11eb20a4c7254047808e3da414e82911c96034c7ac43cda9020f34337c66f00110f36a408009014e0e2c2528c71047e00fc3788f6f079a15bc3f243cd807e0f3438484a726b21a4a1e6c4e1057e011c25983cd1ed21a0c33f852f0e1a2fd47b983cb0ef21ac65f98c1c8c5b013c43444a58716029c0049045047f3dbc1fe8cbb1d1218c42e484a503f208e411e823f1dc23884027862d0d623db42f787f10f2e1c5c38790f90e920ecc1c946b18d521ac2316ccbb094a08e4770823f1c42013c0fc8f6f1d1217241fe86950d6218b47b646b1a51221a2316c68706761a1411e80890c6218542dc81db026e405c1458326894b4a5465d4405834e36ca1fec17302ee32ea1c5c0a700120e2c1fe4393969617ca1c5c41f0ae21e6c3168bb719762f3411e83b70f2e1c5c2b88bb719761e6c3168bcd047208f4424817707161dac1c986b11026281a1c9c62d0bde1ffc3c487490d120e4c2528b4b13390e2e2b8879b0ed61e5c202838b101d204e40981a3035e3aba409ce6703763bea1c5c1730715203e202868706761a142b8879b0c5a1e5c65d8177115910163cb85710f3618b45db8bcd0cf610123fed04505720c0c38f87568fef3be42208ef68e07293c3d78a4c87fb00243818da707f91fcea43875c8fe30edc56546b18d621ad47e740478bc6011a3f2d2951cea1f6e15c90330f0b166c2ce90030d251d965108a1f0f62286a3b0d02116bd1d7e4ec89d70f62274a384c5230e1114be29783cb18091c0ea4087028e1b05cc84947098e12518a385c57f28511c0e84587028e130a7c8774703874a002237bd14d204105768a6815c874b0e94379d089149907f60fe8e1d03f6385a356c247076d07f60fe8d008d370c04964467586421bf4147466f98e22b2a053c009014e369c63883fc8be726744dd87b91369171e01c933287fb2b2c18183fc8a3b041416f44e18a3a13822e0c5ed254d165e04780b707f220922caca8315021ec453d415382a6292a023c04709b60f82053c0a7208a1ba22c5c3cb1f7d15d63d892228ad32e3c5de4275970e09d45c04559a86e0ee2297cbf317e1147628e8c290f66309a28ec7bf0f7230aa270cbfb17fa1ec45fb43cd8a3215ac1e644af9402273c0338a5287270e4c8f34477a3a6162c03e445d915a427c3ae84ed0bf9116603c807d0a4e47e220fc67b0f2e1016151904a8807187c61943fd87722b2a1fdc1c7035a3bea1fcc059016d0d0e1a18ddd1aca034c6df43df8f622dca1d0ca9f0f622a8a1cacd2b1a26132c63e415382a62a021b0c77901a50d0e6ec87791bb9064e0c98b2686274c945d2430b807e461a16ec2dd1bae070c7ce42dd838e07146e142bf89c2251a13ac7b11711059e2fa875302cd07fe0f18f2a830b41840ff81fd1c65029e0048cbb014e09d4744818506160c4c7709289034a3db47ae83431ed61bb47b78f710d3233ac676808907a60afc01a8089219e08ec16e434399d633b41ef4313830a0e84185c30b030b09d46d9800904ea32ec74480a7034e3b840e08f6d037a3d740c28c0d19da17d461b8e2102b63d9c1db814d072a278a13ac0a700120c4c391834306c209d494481a303563abc74c8eb1191a32ec3f583df0dda2a043bc87491d690f7e01a943728020bbc02b855886c30d0c1b083a19976015401a808902ee01d403c90b706760dd66db91ac86c301941d0435f9d62107c75643439976029c09a826906ea06e40e18e99030a3a2c39185f5186e1fa41308e0f02b60d0a140c055006a100a134c2691aea071c7574269837606e46eb4185846a4d5a09ad4830372068c6c640a78012029c0c28f6f1ee236cc34c830b026a1bb47b582691c424e842358b7a84d304d4376830b1ede3dc434c8ceb19da09a465d413586163dbc7b886991d1217246758ced1976022422b844f08b20f4c7b4803307be04d414083611d161e8454141359d1200cc0fc8f6f0d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2521a1c00901a60d0c04747119c5e06a4707467f8b0628122c5c5bd0b863ac2297c52f1f9d15061e6869326c60b5c10485c31b42102486c44df9f8a3ab40e08dd4868731c436584270686260411692dd05f2191a1a1c34304d9109e2138ffd0f7e1ecc5c2434398e21b2c3cf83430eae137c01a830500e9137e05a8928868708cc0b68693003e07e427086cb0da21a5426f8d670e2246741a144df83f2138434a85df0e3a0d0e33f83430b160fc2237cd751bb2106e0f38da085af39e473382091c1d0256237820e811f02543cb82b7012a15c43cd854b176e034c004808f04d648243cf87e50dce1ac41d084df033206742fd848509664f1c2a0854707520b5c40d841b0a4a1c3632392c889bf09ac2b8879b176e4824358876d0f2e19ec26f46b18f3e021497f809b007a492a26fc6b10f3e09ac34983a109be11ec54e80b5006a01d40a3811b0769137e1e6879f04d61a541d4897f09be051c01e829b0e1a01e41fb83f113ea06cc297470d8e1a31a498c47e58ae21e6c5db826b24121e7c33d86e31a5a1ac434184a5894a3f1a358c3fd010a1ac2323c6471d5e35d40e48e988c8f191c0de81bf1bad1f8e59b8b470f722d02323cf9d0382370a31fcfd11e7e0844717408f81a602542b8879b0eda1e5c62f801f1992023a26fce9913623e7a047c6e7011e15c4136822904561e6c2a587970c7e469c0ad91f30a02121425984df24a518fe2b8867b0bc7157c0a344df89be467223dcf391d52079c7d9408f803e317c2b8879b0eda1e5c38b808f21f111be0d981a91d310d860cd81990b36002c15c434397ea301204ac095208a1b9c01f809b0116021482282b720661d5c1829407071613b427f87f2840f081c1a1846f036a3f3c7e98e5906c23e3a237cefd1e02390c1b08ee888770f440e08ddb1ab6085c6e843d19d66383c10b8ea885b711bc494420580a200dc10240b585b62b7a051c1990336005465b40958012034c04a80a301690f361e68efc8147028c3cf826b03f21a54270847b0d2610ec12883d1006a026c03c807501020fdc87091a706f20c241f883cd0c9218fc32384270a5e17ac30181a9116639e441181ce8a5f3abc0f38f3e87e33f3c75892211df90f4627083f109b646d41e8443b8d2a028c135847b0f3e08a421d91f321c2067c182899688771e7c00f8c5f0dce10ec291852f16be43849f3819f0082166c8088de3100514be291815b0a06494c3aa84db233910ee25993b916be43840cf842b0b3612148c7843b0a5d11ee270822b010a50d404d803d00822e541e883f187ee084c1e68649084e0b6e1f881a9036a35d2109cfd71f9e3ac47a08dd91dfa170c85940b5812a002406985e301461b9c3cf821307421a4c05a803500ea01e487084a703320ff450d82db0f62288216dccdd15d902d6051879f04260e8434982db07fa02d41d4870d125102d61da869b13722a5405a42db8f3e0e8400f86e70332067487082fd242a166c2fd94630966463c8068519013600f415282db05aa11ec209875f1252019c3c4ca5d0ef3296c3d88a5688f71de423d8fcf1d6207046ec447b8b3211ec3c48bab175d1e2632487b117611de659f8a9d16762d147f08b38874342f40cc93b907fa20a2109c0a30dce1e7c042821325fe026c85e8563007a2e5c3bc816f075239441d089b907e2083c10581a91cf10e861d08aa08ef320a4847470d841e0fc40d981b51b851c2629c854d0d63513c04d46938b8238c22f1c26d01a514be5ca83d189c20f447e78dd91f7e101c2978bf30d621ecc60f43d18b3219241e845c19c1e079c70e4593860a518a237c75f00ce11065f98a56884f2e0c5c587b916cd104e6d08ddb0422356a189c313264e2ee43dc8bc087e33abc6eb81a71df50f4615e86b0840f3ef46e981b51ded05be1e8816f1dfe081c7a143d19e723ed41058ef48427433c25393f8841f3bec73381bf1dd905be109820f1db102d67d88ef5036a374204ac00901a6028c373808923c600d4020809504d628ac54881370f3e02d497f838b09da13fc0b7875d075248621c5c48508de12ca0b7c4ed09fe1d7414a8754816b0c0c4a0409581461b9c8f18041006a00f434a826d03f208941118221012a3f3c7588dd91f7e38c40b78efc812b138434a863f0c9202d429c8095171a439c27084b308ce1ac415e8dd31c5a3aac7e08edf1ded0af629783cb17e902d615e84b30a46109c92980b4857b121428080b582b643cc5af408fa13e17f41f683f109650166515946d011e02d402c805d08fa428c05d40a38dc61a541c58fd71f8e3ac42208f410c46028c135879f1a5a3bf410582bd1c6211ac6198edf034a37647cf8349806a0c0403a42bd8f3e09ac7e38fd707a24bfc85e813110520ca47d985830f420d22051cf410c461b8c7e38d251a421a5413681f90f3e028c77e85931c6211ac6198edf034a37647cf803500f2104c15e459383f250d41178dd91f66069c02687a10b81028e0fc86e31f8e1a5483482291c623ecc041846b0f4218642c988cb0ff6028c8638dd888830e2c75886e31f8e3f5c34a808923c61e7c01a80411bb23efc200844104d61f8c8fb8a9114563bf430e80b5034e30cc71844419bb23ac413682211dfa069c30c89fc87171b8c1c585e304d6110425246838b06286a220c79f0c3217542cc84410c1e06741e6868325fe) (ReplayFast.packedGroup 6 0x63434c8eb11dfa069c6ec418d9dfe3acc0d38dda813f023c7e386a91f89023e35786b31f9d01be0378fc90d323f1a037c6a30d5e3f5a035c869016a32a404a4059813e023c02c84ad008e01ac135806f0dce485496e409f811e0164256804700d609ac04c856f013e411481982b90f0a1b9a04fc08f00b212b40238097013e32bc1fc409f808e0024047809700d609ac02c84ad24221294037809f031a4c3c92f8205148e160c04a898a831b14bc1e683f70d2a1a4c0c682d7035219fa0c6c52f079a17ac2c5860311661f74027818d03b30c0c04a41cfa79e01d204fc3cd00de14bc2f5858b00b20fdc34a80b50c0e22d440688a9011e025c004804700d609ac1c78929087e1a543bb8bb5039d01be30c805980d6023c04c87fd011e011c035805904d601bc04f8a9101460d8c60482c90769027e04b80090132465c135838f0a5e076436885f725ba0914252819d217a1a4c20482071426294c04f89e4840f10cc95d41d98a5e162c135843f0d2a1b9c251845706920d0c6e6840710c621ac44d88c113fa191c0e083a91d623acc1e88ea9039e18f445d41cf9d6239e4310864a80df023c04b80090132011c0358059232e09ac1c781750dc617d49aa9211058224a43c4806720021d7a02cc04700d609ac04780990ade01643ed804700b205b436886cb00d609ac004808f012e1294297841b00de01f433f8307012901be05a838f08122db41ef8b7080b301ac04780990ffa011c047806b039e09ac0048097013215bc34a80590dce115c037807900fa433c02481d918822a420ecc3cd07fa14bc2c58307012a21a2037c43f071e01bc10383d31966323c68a81d91a39081e6588c8d1a26346c0ecc407079d016613580990ade1a54371805900fa433c0ec8a2b152211949b3940e83b312941fe868280b3025c04c856f071e081c0ec8a2b1522406c02c861d08ca04dca078e37196632b46948d19186631ba103c3cd094a160c5028a5714ea069c0338e99060e1d7a0e7c26b012e15bc34a87eb0f2e19ec15b81cf0dce115c037807d219e051c08d8095041d01be21f80b500de0e3a0e7c797207e152c33d856f0dc61352035c04700d6073c116826c839f081c023806b0da21b2c0e78523206623643f941cf8012023c023806b02da0f34365852f0bd6162c188820707ee02642b786950c0622cc3ee8823079a14bc2f5826d084e07e41198231016a02540d4869308f650dc7588e79009e056c310808303222d7c0e782af00e2046c1a58afb12ea051a188c797056e023c103856f008e01ac368903f0a9611941ea876b20a605b41e6826d0d9614bc1fb869503f208cc1188d670d2611ec0bc92211d2e39e4188892489ab11945728146840f023c023806b0da24844365800904da1a14116868109aa05cc15b90f9084e1d5c889807d040d1356035804704da08b4365800909aa109c05a8095060a01f226ac0470da2023c20dc0990ade40fc3cb854b08ca1c648d9406b811e01ac25683f98c321b9a107c7eb041e1a4c02783cc841f1a543f5852f079a0ff42c58868818315fc5af406f8a5e0f341a1858b0bd6101c060406b811e01ac37384570012026421f8695008e09b40fc83f90212083c11482210456465c26a847b0d2614bc1a1846f005a012c2038dcd10c621b444d87f500de07047598eb10c3e17a4821420f87f201ac20d90cf0b3213540048427060a025610780951f3a06947574599a34e023c023826d20a61fac12890e106f1106e1fc808f008e09b40fc806b0dce115c34a82130836135615b91128837002405a842687f3023c023826d00d61b9c251833b012e02641fc8175045208ac5af813102b90fe6047807d008e09b40fc806b0dce115c004869504260fe405a82b708350fe6213800884271fac3cb82b704260d0a1c7cc4d18960f4c237406b811e011c3719045001202642b7826d0fee13543fd83f902ea17d48348229044211ec30a8c0b0de60e3c03584db281d01ae084846500d614fc17f816687f3023c02386e309aa1fec13687f70b324114004809907f2503c82084270e9229d474c81a71dd90fe6047804704da16643719211208a025c2b784652006151429f84350ffe08bc8a280b707f2006402e87f08fff0024084842714ea0c1403547fb813215bc81f854b08ca308ca0744d5808e09b43fb859900120b6c04780990ade011c371800904da1fdc2cc87fb08ca503c3cb867b09aa412a3fdc54b211a0b6a3fbc08f208a0264004807900fa006402a80f900ae1fdca0794330982134c38c87390e92109c2828d0325fa32ca3fbc08f008e1b8c908856f08ca151429f84350fe318542938c808fcb3acc0f38f428b33011c82286e30012023c6ed800308de088c11287eb1ba2356c8fa87a108d6300c61787bf185910ee02688688837081c3ab421788763f4471782171f610d2602d9262842714bc1e683490426101c6ec4349a5a2106c6ba43438b323efa047c3430e3a023a069c0d306911c7601f87fc86933ef42048dd281a70ffc2008dd6811f0d0c069808f0d960d241168361056e0be43ab43498686023c6388348840f40cc14e8291040d0d26069803f20660adc36580090f3e109c3ab829d05220c1403a820686870024069808f18e20d0c135879f26061b2c1a489288a830f34297858b0d261504316434982da14bc3cf80b50692)) (q (ReplayFast.packedGroup 6 0x113402386d718b218ac2e886630c1e130c36b86d51f220502226c0470c5605dc2e886d51f220c4a05ec6130bd6166405e8047013e41942e8862b1fe228a43b7865f076615b422646138bd6166405e808e87272b2c31581770cbe09241c98ff88bd7166405e809f008e1b547c88bbf07b7186402386d50ba218ac0bb84270cae172c2f58b5d0c7a0f6c5b091e516b5166602386d70b320b2616490628b33027c023862b0dae174432e80070ada023c10287490f321dbc586441b9fe22d2462443fb977e027a1bac3fb0b310b5e16b87b506e90636181818c840f00e420d41c3840e070c77045999ee21a747b643fb8d4a1ad47e841c3840e0fec6c6418d831a363477681c31dc106ae0d58efb038a3bb20d5c1ab035e3e722c5c57122d5027e04f8569a50a011a1eac58313350c465f8848917fd0b5e54287bb06e90b061ea856884eb1acc3518fd084b7428453d416da2c605b429c854b20e1092638788da82db197c3149162813f027c831809f02da092402389f503fa24a432b86b08493096c04f816d049207e4414869b077105be0b7906482db027c0b6827104b64194181825b013e05be0fc83b510524f3c964416d84b6027c02386dd02da09ac4fa416d8cfe0b0204fc09f017a00d409a8c5902de05b413a8cb1034632320b7c25b013e0ee20b5c5950f761ed4542409f82de096c02382d7013e313c22d82c902d60c442c1837594fe29ec3d78a7c813f011c0b782d70ba209c412d82c902d650d45a7809f0622160c1ba84630ca212742918613128622b42f8449da79e01f21bac79f279e44ba16bc0b502d60252133c09706e905be0b78135017a0b5c12d416f808e096c36b86dd04d6025480383a902de1a0a12dc25b011e127412d80bd006a05b4850826682db04d405e8c5919d63b84744827502d9096e24e858b04b6166231ec5eb0c322d8c5ae849516b516663f1866f04ae27ea189c5710b31096e24e858b0c7a0c4c337825b0de519be7708f1904163dc231ec047093a04d405e8657006a1e7c310c61900f117ae2b8898f0b31162e2c585408b33183c6649160826b204c77092891ed902f605e81351dc1162e24e824b0b1602148678035013612b430c86ee8b1702f47468e66893b12741364587915a458224ec277093a150402386d7286a02d224ec49d04d915d63888e16811f023c2ba87c10f6e2e122bacb810f722e2224ec57504ed027e2e89225013d11363a48798813f127420e844d013d15d602386d70aea385c7078e2f035215022bac4d50a8327ec50287b91415135602386d70dba02d401a90070a8211ac2c1894309aa29b22a0ceff1fa206a475944d5992247d400e809a8233015408c82fb023e4c520c2c1851c4d0b7616e8f6d1eba07246d9426984d23a246d981c11ed910ee2eb82b90016010c0939330842f191c1658216883701ec3f94405842645221fec42908810fe62c184de87e32874537867315050f7e41489dc800b080c33e800487ab286c3da8a2087470e8ca0243cd80a623920fec1fd28b90b5e30c90c300f9084e39c8747042509d639f8753286e084e8938458840f2b8c0d781ad1bad06360c681ad0356370a0c6cdb303623d720b6c1a503463d7205ec135080a3a22058d30126a617843ab409f890a12e2047cb6516c61ed45b4406b8a4610a46c9917080b312e494784ba808f011c02c808f00d609dc04c87fc80d7011c02c806b04ee09c4114908e80d7011c02c806b04e101be4eb87bb13a501ae638820700b20024023806f00d605b404f821307bd027e0ec827480d701bc103804703f231c4004808f087e01641e6852f0b1617ac058823104662384349806b013e1aa422b8eb11e823efc0d48033017a161c40c846f10ca4a4c03e406b8012023c1e6804700b2081c638806f016208cc349804f0462238429785eb0b1607e421f83d500d621a489783f70352014c30183f11cf23fcc45a862114f622a42ba864a816314bc10981f907aa05ac04a827480df01bc1fc804680df0b5c0478059001201bc058800905ae31c40c643f9840e0c0c62342d798e20b5a058c41d01610f7e7e786991fa102c604c8079016212e21eac52f0b160f3405a843b08dd023e047803f008e01643fe827684271a743548fd6811f084c02383d500b212dc25d83eb011e08b4115916312e61c221eac047001201640478271045a0884115806f094a29ec40f901f067d0f4601a9196871f3ac477e81a51f3d0c465398f9a811f023c109c05904e2011a047c20700b2011c3cf8213097612dc1f5808f006a44bc04d8307188e25ca047c04700b2084c047816d044a478c8b1803d24d9023e02c8311011e0024494846f079a069c7588c250c8a1ed4534418d831a24a21a1cf2b1f3e079c74c42138622023c02382070f3e002402c806f02da08c41a184a504260d7e5688a04868723848974311811e0b5e00480590b290b261818204842711bc1e681a706bd023e023879f18be007c00480590ae21e5c3cd876d279e1c643f588ad233a44bc16484a50426023c2f7806e859312ec3099198842715c43cd876d0f2e22b43f581f9094a084c11f8233016a0b22109c7eb06861e5c109846f0e92184c200820516dd0b262a084a485833be479e820b1f91083e3859066840f01643374205840a51847764205840a069c53a8e98840b35d40d28dc2831b) (ReplayFast.packedGroup 6 0x1ec13a92850dba04640038229084e137c10386470cc61e7c2d2819f21c20b4400842bd808e01ec13a86570ae21934329800702ea4a1436e8119045a2d3c0e785cb0b0e0d542fd84250906150426f80d3163a0b5c52e87b914ad09d603d82770233001c03d822d169e08a40e7804704d609d48f983d10a4a0464330846108b623646ca4119800e0f448f98525008e05d415e846108b6108427984f90bf610ac08c8ff921be1bec46d42bd857a0bec1da427580f6073c023826b000e08b494290630c8e0bf415e845b09be0fe413a8a7a857b2c7c3cf819e820f0b44169407b839e001c083805500f644bc087c05521c2149c2c9819e817b506c84f907e80f701ec0878aca80f7001c0e78107057a011c03d80bd0ddd01ee00381cf020e0af402a8047006a44bc8cb807b21c210ac0cf85f9132e1d5438c83550842285c22d82810a8a458a15ec055266e08d6870912e821f001c0838055039e2f1c0cf85f91b2a44ba083c1cf008e041c9428269084e073c18982bd020e043a0a0c2c11e3e101c0a0410f8dde001c02386570a8209a416e903305f21c6c21591510715041e0e78047250a09a449481cf008e4a141348313057a1bbc22d8007178e10ac24381750c7219342e5879f06aa40f42b893cf0716151429f842d0a96022c21e915122d6439c380800f020e4c54283874b076608d416081410e2a27fca088a97021e2232189c1cf000e011c12182bd275215049428268857b011c0e7928504d2418a124c2bd0881073e0e780070492015401a86208493073c30c804704921b5436b8541062611043798261258211842ea4313839e001c02386c1169e0c4a124c1cf008e1b5ca4041cf839e09dc003849d008e092433080070bea174430d84bb08c22c6ca3d842a8977011c12483dc893b51ec98d4249800e073c11685f5008e05d45a782491ff21e7ca3d933088ff207c53d41cf84b6011c00385f50ba2186c0ba8bc708564cc498d800b003611fc58d816f252e447c0e7879888ff001c0238bc72662116c3cf42c1858236ca225c45b09750ff617e864720c90c4e2e881750c9a0c4a1e7c2d717ed0f1e2d2866287270e4c759409f82ea17d430d8523013d0e4e70782111cf10c4602a85272335003631585dd0019055e0038157008d0b5e188849509162fba160cda103be35d20a0ceab02823da2103c0470bb6081c06983fc840f13b427f92a883b3195c2c541c38e3645420c6c571026615420b7c2d70b2904d629193ee813f22b466d401182b62d7a003c09f008e001c312816f0022076409a82c1031a014410383030e5e31d41d9418d808e001c04f816f0022076416081c3031904d60ec801102de027c0038047058204d483142c18d5a33420e7c71906a9029e05386b90d663db2053cf6b0d6a3f12008c09f03b200440c68047039e00440ec816f013e001c1818f8d014e20e40fe82c0839f00440ec816f013e04d40c6cf8d20c902f601a845b0f3e073a008c1d902de027c02380070c4a174497485ef11be1a241f5900b0cb600440c6809f20c500462e8844b017a11fc29c85450a96161c3cc80110ab2084a0ecc09f04b506ae03e92ed0a4600ec210416f813e011c0d58393000e18941e381d904e205bc183946f259105be023800703560e4c312809f078e07640b78270878f17747c6865c8727027c13b41ab813e011c00386250ba233442f788df0d124ebc0a840a78356029c7b6409f808e001c31286c70d821b1404f83c707260f3c23090c3083701f4897852300ae10821e7c6630bb248321c9c3c7006a001c02386c1013e18943298657243e007c1c943c7800e011c36086c7038624a40238657000e1b0436381c318be007c1e386b1189207f44fa43c78ae2011c32986250d0a161a04fc09f008e001c36286c10d8e2ab41e384b50d2a3c7c4af8085006a487c04d83a5087e11847708e891ed20ffc1e743fb96b62dcc3dc8b6c878f011c00386c70d82070c2a0409f808e4a1404f437582aa2d7a164c131240105060ef8f3a817b0f141e391fa813f001c02386c10d8e04d404f8c490d0e0cec02384270ca618940bb868517b5027e02380070d821b1c09a84270cae194c362862512be07f43f186870d0a0cec96a8571131e161a003c141000e0fec0234007800e05041ba80bd008e027c3158177159617cc164841a88bb013c58242c99596023c09a81c300724a320a0c09f008e02f431584d50282117432e41418ad2011c04f80bd09aa4ae45a780070c5605dc7f881410cb215b484d82c9213e22b4933849c89ab02f413b441ba836106a12dc25b214229243db8a7e8283197c2ec909c817b011c9428007008e050405e845b0ddd0f6e00a920a817b027c02381410cae1954003862b02ee02f41ed826b072641f21edc0470282195c003842707b609b222ec303283502f604f8047000e18ac05a80bd084d0e4e0109407213e36520a0c04702820e4a226c5711349106e22e87568727027c003839287b7027c02392b909aa15d21c9d2d7016a150205ec26b23ed001e0239285008e027c0038bbf0179001e1c980bd013e011c31580070ba219747f88a290ada426c09b90d30769075e1b1836903ad0e4e02380bd0283106c04f40bd87b602f402385d1013e0e4c2d4808f089a31642e8862b0cbe25dc6758140889b09dc1edc0bd008e027c36a8f9107b6))) (q (q (ReplayFast.packedGroup 6 0xbec39882e08d330d9c923924a8d27069477d46838f86195c638467f8aae472233ec87d03c207bc7ab4417881e105c282466fa84619bc76881e91d0919be0f281f11ead196e0b1890e84233c340d38dfa8417082c73082111c11082e10a820b1c15130e7358df1209a35ea1e7c4c3079d18fe0f48e0a8c7b096433581cd23c20d449a4462194560c7c771461399a635a40f48e508c132a4473a433f8a224a92120c33f048117e685592908bef1a3c7124329826e0ca2066c7d10011032e06680cb0fbd03a60748de28be70ba4033818700fa37146c587e128b62e5c6ac45eb9de6366c0de8e72894f037c8d380f700a2129a062c2ad018a0a9a24ec52309391756397852327611666867824e8b2b06946c245939d9a3ea40de8dfe80df01bc560425d86ae19ac12e458b8b161ebc5f245758c821cac3d240e981c203a42ba40e382c2038a2c5c2c117c1161e4eb851d14f915d666390108ad30b7c7ea45598efa380a2a0c5590a824fcc6a545598a8236140d18d9a8a8336f49f98e948a7f49ac1918293246514760b089f08a0f42bc1ab8847235513866d28af481cb039428d8721055a0aa414b942e89bf03ec49f4283802e2c0a071c4df16621ed4596403781c6048401c8037055906561b283031ff642440ca828323be1fa40e98b4f2125137e3dd87b1165d135613593a889974b147d0425d84ba23ba253c4a70241130e9d18a40897705e4886416d86da05b2253c1250a4a01e400780391b311276397913488fb3f8c7f5421f8e560d5ca13413b84aa087a047c13b011d10de21b9152887b142c8844345868a48ba12fc7b704bd0e962f483a488771ed4a3f4413a6a610ea0c6c4c7031909f60e3827c880b098495b434984560d221fec7c71f190fee27e8c3687f314ec3ca43db89ea45621e4d233197d0f1e4588cc487671ce48ed43a58d2e2bfa1d0c09728610e4e3d783c88717391c731431381660cec8d7425da1ca0972188c30307610b965f587b517cd001e0038f7485bf1eb4003421d892a290210bc261042d04b60e687690672095c33591e111f623fc42988330e52087409691cc85bb17dc37742db8ce64d2495942d78c86096435d42d393ae059452642d1943e02cc53842c18f761ec45f442bf94b6019c50441f58c8607d215ece4f1efa132c7c342759e26069c702409f8f5e027a0a9c15304ea1c0a146c73101f60bfc16f427582a61edc3de8a8482af2bc40ab42459eee4bc428e42358c86192458b401b813645ac04284f72041002e005801b2855002ea1583db0016006402886f6842f0b941d342078ab6030a0eec5772385073e8a68ff2833331443c3415782ae4cbc5e54185949e023e04789e282af26840ab416da49e337a0abcccf15e5050668580c282770d1c995413582063ddc8c48154821f314c048409f8c824ca2048c09f01222a3a04fc15f13a902460af89ee811f0d4c51a407b8aca3fcc278858880d7357c6aa81a91aa5011e025882a801b126452140098012001e003800d00d608ac136800700d601ec006822b263e17ec6a880471302023c36e809106d604ec957854d2109024611580bb285a024423e408f800e0034035822b04e101ee003806b001a08ac136800d008e01ac003822b00b601ec04786c70dba353c5cb859b0b4a17ec33190ad017602e4081836b1075023e03d8569000e0034035822b20d20ff45cb407b800e01ac00690691f1901ae0358007001a14540ba8f61006a4bec03d80fb080a438203dc51502ea3d8497d93870622265a035c007001a016c035807b1a5a023c2b48269084d023e003800d00f6016c696806b048a05d40239285189209a404785cb0dde0d540a09263094e0fea03dc06b000e003402d8175008e08dc942808500f6027c2138acb057e09a430c82c105b6149c17f8db72249027e003807b032a011c0ba809f0cae19343298c5f17b5027e03d8731000e0654023928500d605d404782690fce174430d8523013e0b443a48f851785027e0038047250a01ac006808f046e25dc160918b0e2901ee0239285000e003411b806b00b605d49c3933104d2023c21385cb06aa050409a83fa80d7001c00683b910160eda00ac24909c10036003800d00aa01ec6a88d2d04690036035809f00f6001c0238015001a043a08cc59b078d003649487650dae0034209863f03824a141c9400d801a085c051410f802a01ec138401580d6027c03d8007002a011a053c161138500565a7817512521d940c2862b001a1f9c13485f50ba234b49aa8cf909861ccc00a805f14aa07743a3828c80d701ec00385f7008e1894839800700f64b7404f8047014e1b0403582fd05ba24a2035c0470d8a1b04312809f00f601ac22083a51b662ba47b640a780f6055a04fc07b000e05d4023809f0cae172c62492850f3e0d54696819d033217dc87080a704da0e8417e870c814f05040c28269167248543f1409f84b601ec1388047000e01ec04f810f250a09a40538a06821f116c50b919927da0d5426093b725f1027e2fa85d11a5a4d5430d800b003601849db82fd0a46027c668865102da438a03dc007039e0464103807b1596043c8f9407b80f6001c1038119039e05d402391f307a209dc29290e10dba195c2e5842b0c11081e023807b04ea4a1436e81cf02320af421384df040e118421280d30881081e0e782bd008e) (ReplayFast.packedGroup 6 0x2a0419789490a3e15ec17c80ff02be27bc9eb81311a0e040c01e81350d1e40841f8808501720174693820e903f357453d481d86c6424240bc2df1f41204e19588e0901f00d401e8dd90216396a403c1c11e8d1ffe38c924a8ffb0b7c7a247fb853641423fcd41b0e361b0482e432b860e1f1c3d680df16a23dec09080f928be1fe409b923304ce14ec01a866123c60cac19483d726a60a641e247f9860e048401a8f7b0a4e0f1c35182b88fef05147f747f5a69e27ba133c09904cd1fce06f87d70aca42048ee91930a9e00d433c47f180021fc40f081df19191fc667581e519090e5e96d80891ce904ce09b8133072d1fae01e8143209e45aa3f3c1e91b391f8e15185e1260204823efc7df01ce0ae42ee8c728fc3501c04d4193812e064c13847df8ae2051c942827f0bc2447217ac36305ea42444418ffa8fb702241e9879e8f930b7c7ed47c1828a48da296c6310b710b86398810505c103a6074835123c214b450140e9a2fa41e2009c01301d102ae00980aa8f77004c939416d802605b2142c013050909160098244826b004c09a423f802608fa05ec0130179083e009820e84cf004c13341938026064a1c6c01307191c2e009870a8def004c37b415d802605723d2c01323a11e6e0098f82841b004c10643f980260fe21edc01307b51e56009914683a3004c0e8478980262fb23c2c01317b51e06009909e8edb004c622476b80262aca1d9c01307651d2e00993c88e8f004c45647398026453233cc0130cf11cce0098ce08be3004c2f8472f802645b2394c01327491c8600990388e33004c464471180263eb2387c0131a91041600981048e1b004c8bc470980264052381c01323591b06009911e8c2f004c30b46bb8026424a35cc0131b6d1ad600990108b73004c2dc402580260092359c87719ad1a4e14b83228d1b168c9c045f39ada39840d88e768bd707c42f58dcb034a365a2f5c1bd034e3bc22e9c68d11c516a66b98dc303ca07c46cf8c4925d5165673f8e111d9620ac761437f83ca0dfa2c9c5931d9207947a8459383e207a473f458b8b1606fc883458b9cce06cc74c45639f3a1a4c75744eb9fd23c2c0d98fa4894f164c25381bf0382373a253d1031d4d11fe0f08d6c88730c5c1d843d78b5239d21e2c5270eb50dfe0de8da885cb025c04c81ce858333bc4798c7a839f004c0e7421f878a0b04172421b89ea1d6210cc4eb09f61d620d5c5eb035606c42ca41ab9b9e069c75340a78fa20ee475f87d10772029c1bf81ab08fe28f20d5d21b0fa20ee46ae80a707ae0cc451887d1077235741eb83311412004c3e883b91aba06ac2b983d7066220a40e68253066a061c09884a70a2203c4174894f150a0b0c6a287690e5621144218841018620cc47e84bd0436086410f88930cce027453883e5204210e427885d323a1129e19889d688ff1f441dc8777014e3574066833108fe2a4425387d107721ddc6ae80a7066a06ac2ab8a3f0f621d8c33786390dae1d5c380878111d641648d58a22894f129c2b1447f8fa20ee4053837e8357029c1eb81ab06fd0f5e1d680088357286c05383ad07520cd423f81ab075a0ea483f85030a4618643cf9021225e0f5c93141ab835611fe23f858595562b0a0d5c6190b0a41fc8b98503095a06ac810447f88fe0cc45e28b570be62f7223fcbd1170617cc60e40a786c60da41b58c11014e357423f451d837a36aa23fc2df25060cc453e851d0ebd0f162c58be2814f0da41b18c1106d60eb41d48253152219bc1e280a71d0a09c436e86d711aa3d4c0df92c8814f0eb41b48363152219bc608836b04e21b7446a9283039a029a11ac23508fd1ab651786450c862f3a30dc35d10b21fe2037cac900dd16ce6498c950aa111fe596864516310f7e23f903707be124c53143dfa06e297a053ca1b014e0f7a2d7c1cd065a3d122d4c3ad0cdd16863b7933c8aeb14ec92c4531802605dc90344cba5163f52251c32d0f92085a1e2cea70996079479b43c3a522060c53b82b8873f0c042b890c9218a037c2a7803507920ae494290ec87370ae47f5439785ea0a3a19dc33b07360e7c7cf433b9ede0e5c7b140238a1e49d2009c01300460cec5bf894680270f0c00989308047008c486894d078a159428f8013067615f42518131239620fc6c489a90ac216243d6848728e22474356893112b2254c49190970aea24da251c013214e24c21e2c0130046467c49843c38046241a010c1f11d29004e6ae80230b520f0c2d0833b0afa004c010813118ba26a21e1c4a318be15bc1e18137067609c491c8d5d004616a21e1c33b07860f1480186c70a61128e0098021013616846ae80230b5e16cc2b784a30eea47b42d4cba11225128e25183670621128e251836506211686a4483c30676317c90b85a90b4209c49d7861b07f91abe293906b257d008e19d857d16aa16cc0118c5f0ade1abc620828e8d5f317c9b983050676317c35780130ade15f45aa89a902862f541e4467d8cfa21f479381e91f111ac606f91c08d5f0c1406f871b055113861ce82de89470cec27084a313451ab648e825912991aa621a870708c91a8e38f868d05591a6630c842888a31c6495881310afe15ac2608ad718ce1dbc3e1845088d32b7434c43258ed21cac192414f900e03cc097814f08d2224a192c0f3025e4d0c192469da49e0c4c9dc42fb81f6)) (q (ReplayFast.packedGroup 6 0x2961d68865075e212404d80810f3e007c35a93b90686012413581f9070213e40a680591cde3a0415a804f061a186c0524059a19208d2024c26b075e0884116822b00921f4c02c819f0252212404d808b22aa458c1ef837f894a0dfc0f481f11cf90dfe7a681e51d8904a60cf90c5033e0ebc3d780370572166c094419f80b21f4c024822b04d60eb41d7837f277205c43ef88850fbe161c96485c70f3e09fc822859b0bf6067c19882f525050dfe02c87d3009208ac110826b075a0ebc1a1817123e64ee496481930f8e22120c9c88703261dcc0f2851c832711bc0de8eb082e34ee487f412987a24c1429288b1052e137a02cc7d300920eb41d78129007e05c42e387df206608ac116822102ea09ac15c816d0b36175c2f092c921fe161c47c81930c86067c2fd8059066215d4194928282e31ebc293803708260ae440d83c50b363392094c049045608840ba83ad075e0d0c0b88865025214bc1bf84f9029a22b427e863e915b0724456437f844208ac0f281f1037e387c0a6837f1b5622b608889c1247a276a1bfc17509f904a611083ad009205c443283af06861f4c11585f502520dfc8f992c90ee607940f8851c8ee713e40a687730c7f35b40f48d7e89f318fc7094171875e088402483430fa608ac1d688ad0a5e17d41bf812923e64b2423781bd02223aa40b88e0e825317d41d784f90a4e04a227cc17509f122b61d787d3045605d41d685ff115a13e442480970a4e1d2a456d1f30c8e225e9dc92c88ee704444df45fb9f9e37640e48f9e8b2b4b0c8b5404984d601241f7c7c70cc10126135804900e71f1c8ba404987de08ac9428049075a0ebc1bf80730c8e16543e992c88b2b4314039d1f300e60f421f7c17504d6174485a87c707de13f68f984f980aa099a1f7c46108b6118c0ba8b1b09e613e41f78b9b01321ad2039c073075e43040ba826b04ce19843c886b50b2a051a024c04902ea09ac1d785fb218213f43e393310cc2420c04b86b889fb0ebc860852502ea09ac27e812921ae099c2ca45fb87a217ea338c5dd11c517ee02483af217516563308143219113f658f85fb08b6118421041298ce204a48d191bb09fa502a024c7d300910dfe951815b0202067a024c22b045a08840ba826b075a0ebc44b92c90f8e45d4330858706624a0c0ca832306521dcc0cf9305250a116c452804906fe16540f281bf105707046cf45958b2a072474f8ea51c1a20ac73b459598aa36046b6882b1aa50dfe446837f0b29225e11583ad277122367988f9d03ca4a14750488b9eaa3f5c0f28ece910f21947d948858c8a190c53348838e324f5a297c5930a5d0756515920920ee0752440c221106921f600e800f013521b6293946290d706fc737886783d23982432c86503d2079475d48659cf607c47a44849806a4dd2304d2ab0c110d2e3e893b4829f0d2c2b9872b2232448c0a789009073359c37444e38f72138a3f1c147007a478a21ac4350b710e661cc82de86e3246c493891112420dc449d47d98fb206422e9c79f225d16d62da883887e316741f842e1a7060b82251c29d0ba50cde19b84a28cff1ec433f4621864218823d7c29f0fc503a63d780e88ff31bf442445ef82ea17ba296c1770a59039618280e48f6f1c6c3e187971ac612ec3fc412d8f6e04b21edc4fb07b50ece39b83b28a7b14ec29e42cf865a4d42091c549059203ec0918125006a01e416791f890c7000443181e103d233da431cceb03c63482430c1a91b1d2176031802485bb17d416e485b836a382242cd2d913910d0e1a188591cee07c4799485983ca07a4751484986422742423c847149a0cb451e484786660cc451a436f86de4242422c845190a32640f78c8c908b21140f581f119ed211669081ed19d5210e78e80011a42079c646483b98da32c49108d1a89ff1094210912f09fe0f323bdcca119321dfc646455996161dec2ac8e068ef71dec3bf8e0490731aec37f483781ce036c0124835a536162c41a85eb036a072473248358bd64a6c6b981b31ad520b641a8837105a35ba41bc1ed03de35d241acdbb1afe07ac6ec482d83e236ca413c3050f4920967838ebb034e379a311c62301064de22f7c08500b60092296c5ef0a59208e3b7939c90371cc41e244898dfa1dd21e5cabf1572122455a411d818629041e58a42822f045c08e881a891f05944118aaf091e2ada411c49509162ac21a8ca35149e0d44508424d81ba1ae48fc874a8497092c126482186261bda10ec21d1491126652484991495201652587f39492124c52242cb844a088c9dc424b8596092a3e2c6db0dae4382386c48b24f104d639580f311f604d447e46318f6a124c60a89168b4b18c40ed44e783b604f40ae4479827a0dcc91f43f18b4a10d438643e58dae1b6c3ab43a785be34c2192c4c727d211e438542c386ce0b92107c0b307bd04d627383e5064904560989117234e49241bb80ad0d71024640f8a7b0122043e41f81528123207c0488a7a817305e40b980df060a0a92048c949012220fc09a4091950602e43e28a8114964db4048810f145d02464ea894901221c641b98a1d0a0e281a05cca831292292c51d833d107e2a0419780b9145e2b8447e8903100a210442f813513aa03c417382c3074e024426d93d7018603242868115035a281a09ac7f323a502e605c90db13a902e65258731107e) (q (ReplayFast.packedGroup 6 0xdc135864300c901ce059923902b615348ab4065a7720b2c05983df05ca05e49c489250d1a3ca202cc1490fea25240b882e5041d012601b8043090e0eb403d40378fa6010c13583af006e4b24a2f835f033e27f4503849b140900de1d78059006e016403287df2066010c243804904d60eb41d78587250a09fc321859d0b3e175c2f08073029a0f7c12083eb08e1053601f85750ade0f0c5869233026e2bba039d03b2409019613583ad102643fa02cc7c700b2010c243804904d607e41d683af004e053425d82ad018a0a9c0f390ff0b0e01cc0328d4701ce190c0ca93130e9a1cec0f98227044a19d464881910e5e0f7c95683cd0ade151423241f3908603e405241e7875e01740a6c02700b2012413583af0e861d0439b832b029901963558065044e079c1a1414d906a43fc2c38643262607dc07cc3cd225d02de06f88490ade0f22039d0ff0b0e4a0c3218331071d016602c80b7075e09ac330868d033e01cc2b78049075a149c089889922b618ac314862704a250d439440b780b20ebc3c7805d81be0ab202cc26b07de0164039804904d60eb41d793af0f8e2d0c452862b0c4e0944194913f016d016613590ff0086121c02483ad075e02543e3868d22ea19842c3856f06624a0c09b92332786115404b8461083620dc94d869f137208cc934868880871f1c02180f90bb6168c942805d00b2012413583ad0cc20b943e992c908b6106c26140f9875a03e4021826b0f8e1974313832900922374128928500b20ebca1a87d3016d03e6021826b0c561f1c32e40b78d1a198417292c90b0e4a0c198820480bb03e4021807300b2012413583ad0f8e1a343308b4305ca42dc04b845b08c20264128874d016e4bb402e842281f3010c135862b0f8e2292039c26b00e6426202cc3af1092010c02c804904d60eb407c86610ade0bec06f83c881f30eb4277839e80b312d43388120808701641d7803700b203e402483ad075e1eb402187d302e600fc34e826b04a605340f942b1879a01d20fbcd09036632e20f9c7df21fe161c0fb86bf11a220bc0f941f7a06617fc275919900721f820f9c17b03e607dc0e58331250649ac1ae414d8fbe05cc135825305ca025c82290ff0b0e00fc13f859f029a0ac47e78fa70d7e0cc417488d7250601fc17a833f14590ac62b7817305ca05ec1e2833105c24a0c1e1923303960a5c0f9883100fe0cfc16c8a2c829b40cc13f859f0b3a0adc01f87df02e60b942c3826b21fe411404b856f087e094c17682e1078608945869233052e0ac47d18e2912e20532158c1b31e0e3bac70c82b1029b053454443c59f3e06cc77e43c38ade05cc172835d25063ca414b828f002e1c0a1aec69324650bb60bd8fcf1fce1afc7f6833111a250e4941882f1cbe07cc14b8c3c80870eb402c87df02e609ac17687df04d60ebc55d8043110a0d72021c17302da0b2c02180390c250bb617282ed0c860d7687f830d8b02207a176c7d30b0d0b661748970856b076c2ce85ad078503e607c8058806f1ebc01b82b90bae044ea3283c481f303e43e98173259200fc0b640f981f20ebc3d780df055103e61d78299052e03e40908f7b26a60f1207cc0f9055e0a5c0b983ad007e09fc34e859f25924db42b29235051d03e602483ad075e03e414c89f700920ebc1d6903b007e0ae42eb88e681f30b644fb405981f21f1c3e98059044a089c024826b03f20eb41d793b9022605c42c38643032201f4032803500ea0ad4989406580ca3a8c0d48ef0856b148c20e873b1a8234fc1e64191870208142f583311d460644737411380b205dc1d781931092149c0cf86b081f31f4c02c822502ee0eb41d7811327724b2413380f923b908d69ea8550836313dc27984c710b9018e27684f100c5067e8608266832306c46bb8d811aa6053415a85ed009e064442b835c832721248f14113844a478c424889680cb06cc0df8e6f0d2e39c202cc7d306fe01241d683af00b2044c032889701030d0c052807d083a14bc2c581b310d501961d783ad00920dfc02c8113025206240a68343108648f4424819f00ca07a40f88c831cc20ad40c9808103660bb429741e7836606fc7374065875e01241a1837f033e1eb402c8457075a044c0948189029a48f413589ef04a6094433386bd11ae01fc0f3808100ca21cc46790591092113c4218ba728be099c86084b90afa0c345898601046a14ba186cafd164a2c449d9850f0c0214ac20641e795b62e9c57e8ad8833f0ebc42483ad00920164089923d025206240a683431086079c758819f1df9079e02483ad075e079c7338c8f056a064c102858b0ac60bb620e82358e7611620f3c1e71db2067e0d282b5032713bc567418990ca11ea094ce130b8207c427c411384d60214a1a80a50226212409080d728be1c44055900f09710296052834282274b2448a82e480b30ebc1a1804904d612dc2338059230e50d405988492592029610280818bd618fc2f981b103d239ba02cc79f075e0d0c02483ad27720164964912f032608140f481f10be501663cf801f075e0d0c024826b03f20eb4424809b0d6a0204052811300b23ce40f38ea880b34ee40948e0f029a0162094c1e71c3a3b640a681a513de191456a4113910e384c7588efd029a069415a804f02260622052c109075e0d0c02481f9075a0e0443280a503ca07c476e81a505d9) (ReplayFast.packedGroup 6 0x27468389c318a6271c3b18049039a0b6a090c2f7010a212409081d180a20092029cc6302c616049a7865b13be2b8447d88ed0ec60e0402491dd2326014c133923113cd043e19a869d142101263d6810f00921ee43d98a7d05be326c1968a3880930124496810f0de6096c3d687330e3629842e5879722a227ec32b864d14861e04899821d00fa216408e930d1bd212cc36a86dd0d8a1d543ab8deb1b6a37b427681af0f4212146c8880b1bc1043e024908b021d0126181816f0ae235740e887ad0fbe31cc38d8c9b07fa1edc4f480430cb212ec82e91510be2031415685f9047e194430b87850a8e039c85e8a9908960e8403e85f5004a0da4024416f9aba05bc0e887ad05be07745a4903d00c907766ae81d10ebe05bc17a8779242a077449482e905be18643d68765030e0c0c1dc91eb0baa1d5c01384f503361c7c13f8e6503ca082c89787db1dad0bd61818d5d03a21d7c494806707ee01f40b787ad077209ac3b282f503ba0ba40c38d8b06c24d542d442f58f5a0ed46ae82df03a242f41b1806485e72edc928804283a31eb48e993cf060e05bc0e88a6b23d5074606f81d083bb28b43d88a3083a30c1c293935c81db07440ee895701da1ec49e7895081db077407680e5018503b64ab81dd01da07442b983bd097e0f042a9850905e6249c09787690a66225444488fb099e4464064908312410bce179892f03ba0744284895701da12fc1df8b4d12a24714499892085e703b40b181d083bb03b40e88161121503b6076890b269e2442076c0ed05ea24ba076c91101da254417d921b121503b607689271222255c0e890bd124212fc1df87b12436242c28881dc81db24440e890bd12420bcc49d8573120a12fc1df8ca308d20b0c85189571216254449a80ed0e5614443d888910e190bce4888131120a0bcc49792391236255c19f890b18ae469c06e80d70f750cfe0e890bd124212fc1df851101e20bec4a885730e560d5c3d888f523550bee0e88511217a248425f83bf08d2249c4ab81dd0f6a3bbc4a542f582ca0742179c91103a24d3c0b2890a83a324141de894505e624bc2b2851f05ea252c0e8891127ae20fc8e587190f5625443d6833512ae121c3b182fb1276128449a8641088e21d443c905911e246ac2c68c7706e107464a281d1107e25420e8c2f512962514179892f0aca1ef44ab8763068e074449d82fb090e1eaa0e8c9450aca1eac4ab82f512960bcc4978945120a0ef425f83c1090e128449a855d0c82110c43a90590af22b842c689271242074448d42fb877e0f04334914f08d90bd6845894485e735744a2420585e61b6c10242698b122d7a119c4c106aa218a0c1c5d70305063e0c7904509d20a7415184f50eb5077e6528ca70aa1067e65281eb19f906765c1833116ad010e181804282e3067c0ce8171021611fc6b7419f833e077c0858e4883bf42c40ef8da0833f38fc0858d74833b07ac0f28e4482e338f40f08e3a8087067425d819f0cc22c7c2b881710bba00fc360804320961524119404385da05c40ce819f0cc212ec58f85dd1ca616e417a930b145215c40a180430afa285c1ef82691a31010e1768171033a067c33084bb163e177436081431ca616e43149195007e0bd49858a290ae21544314918722c6010c1348d1682e30bd41768a29033e19842b8819d15161fc41dc878b02e21fac92542f585da067c3308571033a0eb425d8b1f0f32506c36042ed876200dc1da419f85b200dc55282d90f9600dc0ce83b1250a2a2c3f8819e85b306741f283b884d309a43838cf303c23352134c00103c233c20cec71b0bb21984331862b0c52189c0ce803d028605148a08ee30fa208148b583b909f6313c3ae419d8bb2067433142338a8645aa0d5c06500110676312862b0cc204643e88d5d09b60ee4627826b0dba1e7c9429173033a26bc8b49263041e140c7bd81aa841f35743ae8d9509e206ae03e902103564b24105cdc9037e07042d441ab80fa4b240d584c31372160c1058a1a840b13a427a83a700021d740f081e50dae4a1464241e79cda23720c8c19103f209cc0f38acb0fae3c9a0f3c25b03ce06440fc827313c607dc09b8a35069e0dec78d41f78ae2178a0f3c571000206440fc8273198204c40f390d10ede00f48b587eb20a2208c14c8e7483cf04c40fc892d149628d4825871906ee293c08191cd0c79064612b8259149505363e8814d02e200dc3c7832b0cc2116c4af88990fa61d0478f90ff0d6e1a7c0f34171806e0c0c0a6819102e21fc454583b1055a1fac2a7878b03e64b0c18c82a683cf25840f38f7083e705c438391ef0cbe1e2c82741e783ca3a4a0c8c7cb006e1fc4545814d03220ec40cfc2ad054e05140a187eb0e0e0c642444191806e053436987cb0faa0eac0cf853f06023c7c032826925120644897419f8faa1a6a0c8c055071505c63c884630cc1053601b8e7480f7161c83c928280e7264c4f940659552161a031d24f0f761c2201bc7d1006d01666cb8d8d03d2361a024d3c100c500de01b82708087121c1ef901f048100de021848704d60eb401b8073009201643e6830d14e212342488a670956296a02cc05904d60eb40218487006e01cc1ef806512860b92032c49312720b9202cc3ad008600dc135805880930eb40218487006e01cc135804907be01944a482e480cb01243bb83ad0086))))) (q (q (q (ReplayFast.packedGroup 6 0x103c01d870a85f70bcc13f80111d3e1b9417d42f384fe0bec37282f285f701f430c801104fe09bc26d802705f60c1e03e82fd895a174a17dc41b05eb01f430c8523007601d400c83550dce089c3408f1d0f020f32179c07d0c32148c26d80270d9e1d1439e82ab02f20b8c207803b286e200c03a850500aa13149bf85fd04190b8e03e8619083509be01382df1d32079c6468eb7060a1b3c36d86e10e7a1d4407c8eaf1d66121c6ba8141044208ac2158129090610a423584ae81df09bc7dd8e5701de3f2a165ca0502c6276a13cce69036a35da0f3c2df1d5a1b9475b419386861b747cd8e9f03ca3cba0acc7e511150046171801081d7210c1e6849d218d033637387570e26359a008c27f04f2004475f826b003e1e7c0c9803d0286037c41b80eb028a478c8c388030ba6408c5af815928de055411484f10a02029459a84270cde1b94370837f084203341e7419384f221f46cc923303260b2c0f3419384f2007c43e8d99055a0a9437d92330a7614e429b8d6726da009c008826b032618dc9358b5f0b721e0411488492326183c2fe83ed08b1064e135819316bd09e600880b704fe09ac17980970132497c16580db104200640ba912f014a261413c898685e702dc4db826b16bd02de13f80b685b31b8c3728756858b025c4108b5e802300440bb82210c561b1c36b86db07ca506c102d1730f0217f435d40118dae1b6c00880df2875004601382c500223afc08c887d250a1b7436d826b07ca4f1435d820505b205146cc81e716bd0b66313887d0e0e1fac09b8d9880231b1c36b86db04d626dc327865505ae1e041f287a522e61aec27885fd045608a400842d78a4e209a162c6dd0dae1b6c75f826b0b4605cc2d891430cc626dc23080df083624b41cc84a7130a09e6173895c84b73e5c7d181f11d3509461a1808916be056c39c804108ca4954818423f879e000a105c29b028d079e1b9926a83bb09ac4fd400380fa216400141cb9d9a39cc0da8d848367451411791a6832b50d41284059914e1b1c113852f032a07040d48058832b04bc0ca81b50c7e35d20cace6103d205020c3c1b3039235aa0a0d10f038206a46c6412f9cde3b240da8d7e81e73de41db40cd80fe0bac17389f6813f14f4888409382be01fe4ec807f0126272400d89d7013e0cc44e3836503e9027e04989c900fe006c4eb809f0c86275406687d11691033600d89d70126272404f8649139a01fc0fc8909019a26fc41482e4819b006c4eb80931392027c32189d5138e033447d885300fe09ac31c876300920d4c097831503961f4433e40cd81262724024807f22320d2c4e2409f81262724024807f013e23ac82c80cd138e44644e2836905fa0bb2066c09f019a273c03f8093139223ac82c801b13ae1d8c024883d28e227146e389be819b027c475905900fe024c4e483650036275c3b18049121213544ea81950f46271204fc01b13ae1d8c02493a70f0e1e0c07989d28127012400d89d700a6274c84589d5019a271404989bf068e027c3b183330c86136c061855b27f623ac82c87a70cce19a468689ce81e7156c0a040cd8036275c57088ff11a6027c02989d3211627542b280cd139e19a43d58487135903362b284a10f55027e024801b13ae014c4e9908b13aa15943b1807f139a1574320809f2466351c01e80c31a220dbc4e2872b15c221ec47d89cf0d6634dc4e5409f8036275c4e3832f0036275c024805313a6422c4ea89cd013e159490e89cf1a6e272c47888d30f56121c3208f950d7e18044e0407f80fe272400d89d713b2014c4e9908b13aa4da44e1866b066609cc3218f7103ce3dba03fc20b0036275c2c089d9138601fc4e3833101d203344ea407f80fe520403f89d90092006c4eb89c303ba26fc1ad855703ea0ea41b189c521aa03cc47d88fd0c1a210426d80c30a12136c06189d90e56270c4e08187058a09e438e905483eb0c0c176407f93b2012400d89d70ec6270c0ee89bf0aae00dc3e889d50cd60964843825b11fe2404469807f158a0b5c85c848724f617fc4e585231b264c4480541dd93b201244e1801b13ae242485e89c5157a23ec47f882f11a607d43e889d50cd609640ee8ac5058649ea0fac9d91386006c4eb8049060625041dc82ed138e094c19881cd19564f2a0eec01b13ae271c19881f51385006e4ec81dd139215c400d89bf009208fc3e582f3138e0d4c16c87df08fa09ac1d489c31e223d2a16cc7cb05e615c417683b904d61f7c78883d70cae0b6211fc1dd139208fc5a689c684b702ec54685f6847f0c240ee89c90ae201243e387df08fa09c4a3d871b060617e2105cd5d13a5077600d89bf02c620fc4e940938206341c62989c3025a271a00dc571026215fc82580e703ba025c049801b0ede271a0eec9d902623514061904b01ce1c6c41f89d312121e2437b89cf013a10ec4ea87c3243e1e5a049c1312096242438c833513b2012441f89d31a8a030c284855301ce1c6c2b8857f012e021400d902107f2040c93d8f091389014e19980530092024c4e2834115c2240c42f82171381024e2c087770702082c3eb80ff00a6058c4df8d071386314c4e3810320421cc4484809304ae07340ee8f190002273c372912b0f76026479e89691399082e0298163137e341c4e18c53138e040c02480930b5d07760b18053137e040c7f983352042) (ReplayFast.packedGroup 6 0x3f347ed8fdd1c6a100c781425182f609ac0fc86950dba1b8c63882490cde088c1128221008e3f6c71a85691e061724316404783e2011c1998fe506822d4a124c06705bd0166845801502f6009c00880590dba1b8c372812f04920d0c421852f016a06a40f281f1021a0a0476e424980b204bc37286e30dba422c00a817b004e00440bb8057016a079e183810c80af1b9437186dd00ae0b8a097c487002a05ec008830505060b8a02cc01502fa422c0bd801100b20c1475f812f0db61b8405bc343044202dc96b8834825f0394182817b04d6205c0f281f1025e0d0c79b81930dae1b1c1aa888d1e6a0bcc7968249231904be182881706660cb40bb82d703a618ac5f18beb0f723eaa02cc01502f6009c008808303e203e4097805903ce1b9c0b38223044220941c4827482cf07c40f2817b06863c746d58167034e3b720f3c1e50dae079c1068389042208a44038da28423084476d81a71b5108460e081a91b0d08367a981c11b5d079e1118221070e079c78281a71bc9079e0e08860825f07c40f2807d0c32056c097418b8eaa499c35d415b8ba6118420d412f8dce089c1188f5707123d2207cc1f10db61b84086807d23e6148c09781a91de232e439e80f8825f01f47d38d430e7a106c13d8416821b07c40868221042207040d48d96821b07c40f2817b0a5e07046d54083a11600540bd80270022025405a86db0dc2020c39e86e1002a009c0fc869500fa47cc1fb841b286a09ec41d8416812b205c370809523e6191a05ac2df0d2a0e9c05a807d07ee18642b481f9286a47cc28b8e34816b05ec87e8ddf02ce0432041c0b5044211bc0e0852e802b422c00a404796d20ccc5c5401584d6005402386e10dae31c4213808304fe3ada041c01500e9011e00a8011008e01d60ee8067865a0ccc504871b0f8642744fc404784fe077416f81f90d2a3a640f38eaf1d6e1d1436786db1d6a3acc75885bf0bd2187c1d2860511661f7444d867708d6383c115822f1cce3aa41a0818a802b09ac13f801501be039c02380670dae020c00c817500ea072c270892c8107009c00a814300ce09ac02386d701be039c06d808309d2051438384f1025e1a0c8c38760825f0b143314083810613d43c080cd8c4e05143f540838eba0a843aa4067808e005406f801104fe09bc1358c7101061b8c30c807d019a05dc11180671d360bec75340cd98e209ac33782fb057d019e00a82930542039c008827f04de011c041861909b6503c30786e300ce15bc2ba8465237210d2033c01104fe09bc00a80470106037c30c807d0dc631c406d80e70f3e0094044866f00ce0afa041c083062a0164373408381ce037c03e80750a46006402b82a10eaa1cb46b382fd0dcd015e03e82fd0199011e00a80e701be004413f826f09b6009c13586e50db61b84023807d25da01d42918d3d0032015c21092291306020c1a1822304a1020e02b805500321f0c37086db0dca1b3c13587450e7a0f342fe84c5193a1dec6498c61041a11ac5ef832d1801011e13580df0db61b8404187c30dca1b3c06d80e704de07e419f83470bd2011c6b98d7f0c7e1d14149861f0b7a05dc112822104f2360c6b88c911aa635ac3bf86f5057611ac02789ab0fb1011e13580df0db61b84041826f05ea06d414980470061020e297817704461c645af40478db609ac0ba822104520624191871902ad00c636d86e100621b941a386cf067e04bc70481e908d63984111804680630894115834a802b004413f826f09b60054018815b0db61b840418225045618fc1a5c52f025e06d443340838dc21b6c0418d5309f23844110885a81070c5436d86e1068e016419f81f90d2a11ac0418d731afe35f43a2861f0b7a17a46c186770efe231c46288b71152180c32583f707fe10fc8c78d788107016404182f5060a011a1a3c37f0442130a19fc9b91d9e08840f48e8285eb25f41108342808f0164135804716bd020e111822906860dfc29789b9060a020a0adcd851c823a9c182810b00fd011e932815b095e140434c403184fe0054008826f09b609ac3d6804705f600c202cc22d0d960162033c01104fe09bc1c4826b0de5011e38d8c9b0d064174155887d205900c63d6831504d6019c36b86c704f20bd4114822f098626e419f80471ac235f46a98d6d187623142e283550c4610946bc832d0062032e10e918c808f130c0418e7f1c220d540238425065a2162041d01d036a38e47308e090096020c61d80ed018601fc06588c6867f0c1435742f59d7235dc1aa8cb5084a110213cc223044209e2033c7ad062a09ac15f822704460bd474d8d770c321104182806700fd0afe13583430c7e062418282310dce186403f885906660afa18ac26b0dba1b4437186e518e20bd4337852f0c7e06d417d81890452219c09742fb87121bca17ac26b0446088409789b904f2072c3be8389209109e613c8eb885c71b8c36e84871102064a00ac27f00220b8c18282f5002a121c141c28303250bd618280110db60d0c141c0b725ad005617183052286149c26d87a5002a4ab401d80cd0c9e200a00ac01104fe0b8c1828ea710da0ab438991431d7e136c1358e9d05e60a0c00a820d1b310bce293861925be1082171c01104fe09bc26d802700fa148c30c82f319120bec24382e322e60bd421042e3a2860ab403e8523280e09ac171873716be)) (q (ReplayFast.packedGroup 6 0x4c44968d070206293c02c8351142205543b4809d002e1eec52281cd05b609544fd4017816601fc06e9082801f03fc00e8017026224b4387813101b6051c5268a25001e29242b7856b1486030c28480eb011e2912075d24f28fa04e205bc07f16be02ce52481310132290c2aa803f00b2144401e8035028e15c45268649016e28940598a45091610bc1dd40b78262051c2b88a4d18a6341c51a8a911422073419881710ffa3d0436d81908167293c3b18a490132290c2aa80590a221cac05980b711ed02ce19a8357277202cc50840b780b2293c24c821d2012284405ac50713f5023e527872b00b224b4245916f021e19fa02bd25f16bd00c6013928500ad009e018805704fe1674013808903b64dcc9164031804e015c01889b7245900c6013826b006244ec5af402780ae023c20f818f04d6009c05b80b501d626dc2b2827f007e1652075c2b7208a04ba047c7cf00ae00fc0b9826b006203fc04780d398c62d7a05bc36f0061023e098876c80af09ac0fc869501a6042400180b70d9e1b9436d86e106fe210c29785270f8600c415780fb05fe301c39883430eb6009c61f80fd0252023c146829b024e00d407584590d760fdc30e810d0bd211ac33b88c7116e213430582f100ae162a086c88b02b207a40f88e82811f30fc11481890366023c996818481fb0bdc115822f286a40ec78740b7806202dc3e280d2816f00c40698003016e00d4421826b01f643848a489910425000e00180b781a64004018400380060a24069400381a6088c1108227016e15bc001859d18822c32077c9cb02ca295a069c26b21162d7c05acd070061027e23780958c7e07c40f28daa80eb1e1433140598092293a018d08b012a000c2d1859d01a6027c02c80b50062088c11280750112139a03ac0030dc21b6c38f80410bc900c636d86e10b26210c2bf80030b46167c2cd871f0bca03bc02087510e7a0ac4a05810d0c7e01d40da8030816b02d40898094816b000c2d1859d0b3613c428186150d761d5202cc09f01a602542bf80030b76166c16f8059074e02d46a684f10a060404a058f0325523adc337912f044e08946ef8fdd1c6a00ac2c840b585be000c2ce80b5161a19ba05ac2df1d6e000c2cf86dd0bb24a4405a824880b3025408980590006167c2d1809501a61b8438f86db0bca15fc27b80fd0202055c961828f055601143fb802482af000c2cd859f0b46025406986e10e3e1b6c2f280ef07f603f43678041027a0dcc189938502b903be94882ad018a01143b584f118d5034e135800300b202542eb85e12066168c04f811309e2140428180fd0eaa128c36786e509ba10840c0869d062632441b9925f047e211c03e903301de123c0698a5682273fcc1179020813f06cc04ac09f04d62d7c00180950bae1784182811280bb0c1402e4095812a000c36b85d90db6027c135812fa2262d7a05bd2d70329025600185a30b3a166c35d809f012a09ac0978189016e056c0ab8137226d04be00181670082478c2b7812e82cf18542f2412f80061674586809f04d604ba086c0030c2a043403a415b8312055c0a2812f98822d7a07cc29b02860c9a05bc1890652055a04fc8d5000604bc25486e30da21b744db80950006166c04f8047245a179204fc79f25c21d9a04ac0030462025404f80b701f20b64097c5a30b3a166c35d40f9800618543e786e6816f09ac00180590462025404f80b701f217849a3818f0dc21b940c0812f0abe0aa2097d03318ca0de414b92330ade1e7c09780790283464c5af412f8a46457c09284fe81f309ac00182230462025404f80b70dc20de442182c9004e1c7c15385e5055a0c64072c145208d02de2d1859d0b3602dc37186bb0ead02de30a86e6813f000c36d941a812b025428f84d7012a1f3c93e89b700061c7c30a82310dce12c48db822304d602543e7851f0522027c1bc409584d6020e1828b5e80d7132c0a081cb03ca083202cc0030f86298202bc32d066628f2023c4570e4d005691f822320a1004613f83428007004401380152116011c02c8083016e015c05a806b00061b5c30c807d02cd000e0f881e502f6000c363822d0a5e06a476e400383ca09ac04a822b085647cc08686dd090610a442c80031b5a355c2358a44812b084403e85d3095a056c373406b82f609ac0bb8227044a088404a86d70dba18ac3c080e510b201f4001806b137211ac52293a12682070c33140e58a46062a04ac2210446089c0f8817b04d631c404a81e70dcd025630c874910b201f470085591c0a4124412405782f602540f280cb02ee089c110805701ca1b9c2f5861900f903960bb86d70c5608141f240cb82f6064c1a184870dae056c415888c816f020c00a805902fa011c845817b002209ac18280e5025e205c0f280b703260d0c36b86c706aa223479a82f301963cb205bc01101060c1400a817b04d605dc11182d703a618ac12d81b302ad020e02c801502f6004436d86e101060c1405b40838dca016400a8027002203e4041405983ba011e84580150022016402387c31412282c502806782ca014a023c047060a019c40b404784a205ec023806705be19bc124c2df0d2a1b5c3638fdd0ad217a42e1815b0c0a377c45a802b2715011e0fc8695044a088402386d700ce0b7c71a856908ba3c0a023c22704460884112825104d61a546388249008e) (ReplayFast.packedGroup 6 0x39d49a98303076201ec1b3882906d60db4098803f001e043c09c86f702aa07f404b84f10a02044c0f781e901c2386c76a82151e46045436684211a8a46a208ac03710a20a3c78a82b30f8e1ab2089c03706060ec403d882903fa037408981e11c3e080476e411380f600dc06e800f06060ec44148e751e423b941048e23021f0c2c02880d724bd043679981111b5503f601b80e102221f9c6d940e1806e03c40f48f1680f71f4c3e880fd21fe0c0c06e80371cea1f1c03d82a30532038429e923281c3161c321928300ca0c3c972807e80f700dc06e8e75206600dc06e8e750fa603f43e890ff0f8e161c26d864306060ec43d6807f0186156c086816114fe01ec50d825910aa3d8c07680e12506171c14b90bf1dca3d6c1598a2c80f7161c19a836906ca01ec516410d81fa1f4c3e38587006e03743e890ff09b6030c2ad864306060ec419a87ad13e6043412c89dd06d20d944ef807b958e01ea086c07f0b0e39d47b18f6f01da038403285c7052e42fc7728f5b0566277a07ec7d1065503c67cf81ff258903b66dd81111ec503ae7b78fcf0d423f5a070c2bd1caa1dfc0f48f2481bb03ac2bf80dd006e1f1c3e8868d01c2063c3f840eb81ba4a140a640e18086118c09882c3209e4b0c8f740dd945200dc18840db875609fc2ce8b0d24660a4486e40d7812e20da069c6d30d860fd43ca40c980020e540f082c0816f00dc05b80c901ae034c14a83b081a700dc04480b70df60c5c1f18a9b0d22182462d80d281af00dc05b80c901ae211439180890df615bc04c83d30536051c09993350791035e01b8a291be5032605b80371cea0534021829b24bd02de0bc8037016e010c0648a8b029a1fc4098904f05ca1bf41d580da819302dc31580430ade00dc7f8828b0192035a06dc36706d64a4206bc3b1062e075c94840b7860602da069c87d051d03261499233028e2c342d68132818315c41cb40b7806e39d421c80371cea182458685ad266a4a4205ad29b037e061a059d1a1096502be17f881a8157195c021408f82ca29ea031c57b01810186018883880bf09b4018827680b31eb464d401d860a50949a982ac802f189c3ba401380c2017ca3592f8801f05cc0bb8e74801b159418280df1bea47748a1854f109219e2001c059149e000c00689e301d615945219023015620fc26d8a4b144a293406182070c821cac1ac876321aa12f447d86b3148234dc522887f029636e2006c003211602ac45e8059149e289400193d7125a1c6419a800d107e29348d588fb0c1a21dc48087630aca147c2c4848700fe03c43958581029205a4404908b149603242bb892b01da12f4264850d0ab6224c26784d1001e291428983e914821c14255863b08621124521400f9a6e158408e400d944a000c9eb803d2116292c02c8a4f125a469c06b809d0626284412e89fa8007000c00b800e800724b45af800d018603746f180af002603845d3851b030a150c1ec8461024609fc745818904ee000c136400d816629242848553097a2d7c4f18a4f144a023c395835901b6293451a867f01a6292c9b9800c801f4d3c5128059149e24b405b801d016a0dcc51a800f2232208447d88ed09b6030c0478a4d2482018a05ac0b7003a28945088377016a29340478451018502d6527807f00b202d2031c0971485007649693b90d3a018c00e40d3a1162d7c45e8a25149e278c1ac908b14921cac25e808f0aa6142452680db0cfe28d409b80df1492051c29c856f1486122c10e8a45198e37f497f9184816702ac07e908b01a502ae26d80c301fa02cc5268a4b13c6016452787630ab602ac52286311492147c2b280eb0b12290c24391c68157278c069856501d634dc05540fd949e04c400b8c531f32422c41f8a351422292c0748a4c815f41045d380132025005e62980168157290c5258a41092e293c2ae86410156291433485b707ce23345248393023902ae5208a4b015e034c4f18a430c82293c24b80590aca147c26d80c30d6621c447d88e9142202ac0a38137030a13348a5870109ca48142ff843c8157142c527876300b224b4064888f134e1c0421680ff01ce481405585ff2322102a057c92d1a0e040c62980172042473c2b293d7015e1eac01e80250a3e1cc419240eb917a01642b2851f0b12121c2b08a45149e20fc52684ab14820f9c4db8a4b182a21bc25e850b238a289486d807f12ce27ea06ed36716bd023e2b8808f01ba310451a40dd811e20fc52485090aa612f42b8892d061202cc51280db13c6469c042811481b7293c3b48059069a1cac47b8487223215cc0a78135148902ce631808f80fe15c441f8a490166292c3e1816113c604c40a3808f18e102ce41f8a490aa6036c03f850d149228d44968a4f00b21da40b089e30ffe003c00b80b3066a28941bb872b104223dc04b800c81b701fc2868571125a20fc86880db1492032444f88a10aa6416430688a309a2292c380909d200a343c3d68a4f144a058447789e314220dcc3ff40db826e20fc86880db14961f0c0478bb681b7434401e883f0ede0164524807f0a1a24b493b8afd14862d7c3f98097086615fc37b818d0f75023e2b886570fc600f48c3887d0ca60164524839b14860164527892d0062054436e8a11192247f4522401d813a29145128a4f00b228441ab86730e561ea447f8833027627ea00bc00f146a))) (q (q (ReplayFast.packedGroup 6 0x3043318a8b0199007e00f807b0c9a1d1a00fc01308b6007a009c5d9054601ec05b803d0172048c009878d03b1004e05c817705460a8438a895f00263fac2d885d90cc626dc1cc83b907a902e62ec82a300f602dc05c8a8b019a0a8c54585d900f602dc2dc86f901a700f40ec87eb08c6198a05cc03d0112487c06040b7898a1fc40bb862b0b7101ee38d80130232116c16e89b7054603047f5860f05420ee403d4013854617643c780c115161fc40668663017216ac05b87370e86035c2d585a70026034a05cc2a30f1e03043f88a8b0da6176433184550f821be42dc8019225202e489740b78db216ac08c83b3016d03060bb8c490c56176406d866308b6115423180c1161a050c0058745076602dc3908ce9000502de2d380b701ad0306060868523e103065868b49028605dc4c88720816f065c06940618ae201842a485430c4e19448b580350262010c41f814080c315c40a3862700c21944021862b0c9a285c3f5818f04ee1fc2041cca503ca34c2030c6510c4e0184041803f0af615c42c484e922d5020e04185710c4a18a40308b0f0ca219348c1902e81071944021862b00be257a030c0610c5219440218625237a18ac326859d04fe0f7c13b895e80c3018401f86510c4e010c4c88571010615248b54083831e1c1a030c6510c9a189c31480430c562644120857100c2020c0a180b70f81020e313857101061eb487b408380c2194432686270c521674021862b1322063412085ad0ae201143c7808303e602de2d981e50001020e15682ab026204dc14782f716bd0186328864d0c4e18a40218991031a09042d682df1f9a345c3c7844d0f820aac15682f9051d01167638fcd03ca3d3a013c58306fd004602280b71cea1c8c4228011004e1bc43e880b71cea1c8c42280110106009e044860f0c2a009c030838d18ca050c0724083a11602dc0088e75011201143758aad252a16948988082802302dc73a8089108a1c8c02282ad0022017401e86eb0f9e1f448f18143155a4a5411c85a501e244c44b782e11d163d7c29a40b7822a01743e8805e81670b4c53e40618c32185401387530acd01760088756808b011408a82d8808b047473a8723108a022402385e5008a147c291805d0dd21d44156803d02860514a3c80b706420a9a02ec0890b4a4a5434281370d0e0e340594045823a39d402385e501122114391800f008a00f40a18145013646848119003025602dc1ed8771071a01846b3831d0eb61f4438c859716be045c12740459cea017443e82ab023a011c15680890226030496b8c65055a0c14181882d21162d7c7fb92530089030615682ab01120be4087405d855a0aac0608e75108a1c8c2b7844f0ff2154418f805c823b0474013412382e627a208ec41518c9009e0088027022b0c0c02f4113858e0c5c087c28f0b5a076a013d045004e39d4008810f00bb422c04481db0b5a0aac02e830305f22d7c147925f10f9043e8228027055639d430786150112003c008873f0e9e186418b830300ba1bfc2dc852d03a61bb406e841525ae20b4022c8591c9a5042013d0451cea183c30a8089071a2114391800f00221cfc01340118c1e185425d9045055a004439d86e10e4639d44228089071a009e0a181450f8202dc31a85b50b71004600885192069004610c9045055a004473a88450112009c0a18145220a02da013d045002239d4307861501120e344228219055a12ec15a82a7051616e431a87c08023186482282ad008a0864062860f0c2a009c3718011054e043c5158a910cea05143e086210435043e15680df0cde009c0cd8797278a01f405289288023009c10c82ad09761cc48d891490eb213a42768143028a0a9c882828703aa16e4337801106fe1aa48b48583079604448b3809e808b0114a0740b5816a4a6c08789eb1ae5043e0e0897c821b1ce463f40fd806a02140e840db8bb218ac32e407b8f5a109c56586f1250a25ba031d2d700c6002c92f807a80c7002c02f8062816f40c411a4063806a02240a192d702ee002c05b80db00c603f442280dd04761bdc0868b5e81fb0a8c9a9800b016e036c0a192d701fa12ac03e410d8ade0224070844f0f5503f696b8177001603c427b8f6106e903c62b7808907a608f4070854b089e1e7454940e1863608d206dc14325ae15bc22a845b1fe2312418b831d1bee036a06ec723108a0f4a06dcee304d102de01a808925ae05dc0e7800b00f701f42558b5e801700dc188803701ba036c005807b108a4b5c39180b7086e0eac7bc863301c103b63ea830c81b7002c06e803700f6022405b800f01b603b40b6803d055600dc06d800b00f602dc04480ed06da37ca076c6092036495a070c7c10549036e00580dd006e01ec044800f0fa61f1c3e8830301b6149c424874a81b720b42c380e101b64b22070c64321fd036e06d81b91999036e7b181bd1d2101ee03d829d01b6002a03dc0370762002c9ad8f78801700dc06e8e7506060ec403d836d06d620a400580ed234e0d8407040ed806e0374076830b1ce903b6005803706060ec403d80dd1cea00fc007809724be1bdc90d80d71052016c070c03701c203b403f810d03c207ec77e40ed81da01fa070c0e101fa01fa070c1ef03c603c49be807e801701ec09880dd006e39d4007800b24560c2c0288266801701ec01b80dd1cea171c00580dd006e) (ReplayFast.packedGroup 6 0x3f741c18f0280773dfc6de8e951f023b9c1c18f8a800b07ac6c28ebd1da639cc1c280048073067c1d3402f82ee038411d81b0805b3fac7f8817708c6116c22a86550c9e27a42a082dd005704dc3904029a0fa44b402286d7099610241ff8dee804b0094845802c804b00b46ae80251f6600ac0014025805200b46ae80030b0202440128fd7007200bc1bd4039805a35740018581012200947eb802f004a3f5c6908d25005a159409b862f0052357428f868f0d160df439a82cd005a35740018273067500a60168d5d00061604048851f0aca00a40128fd71a4234940a491cb02621eac317802b1f66213c7189021020604040d08efd00721a3c345837708ea179c18d80a11e8100e60128fd7005f08c41328f6e805300b401780390d2a00b40128fd704c2000c01f80ed278a00a43648fce807300b42c08091005a098c017cf6f1aba017a016c7c9001600947eb87c9000600ac7d9802d048e38c41218efd009e08c419d8f6f03f21d3c3a28fcf1fb206bc2df826510d100b6001802d080a3dba016c0251fae1f24001802b11563eca015c39100be3dba014c1bb038e06bc6ec8efd0b8e3ac2012c02d004a00ac7b740258052009433390450dd500ae0148fc70d4e00ac503402d805e017a014c03b007237640728f6f090e00ac02082df009627ec502839102c605947d989db00fe469c392880b01863bf4284855315fa01344508029005a4092025c33b13f5010601c8dd900823e7c088800d00fd010601c8dd9004a003403f810b018100ee015800b1fb60124505403981ca3dbc012866700760e049a98fcf01d600e4718803f0b8e19b477e403f8016474c3e440398cce009401d803902e603f4042830b219e42dc96693e906da073a01dc02500720ae42f0903301ca3efc015802513f60cec05b88be805f00ac01280370fbe3f6c0b78a0a805703947b7802b01723762015c0251ede00ac2e38efd035e00ba015c02500763e7c14f8fd90212046c72d802b245a40cc21f94391f7d00ae01d8f9f023e009401f94371ede00ac3338d211a4a01047e781af1dfa0154661824b262901068228024807700947b781c5005d00ae012802b1bb201c401f81c7035a3f3c77e805b266203fc2f7402b804a035c7b7808502e603f4015802fa08a3f3a015c03925da03d402880790a4a348469281c5035e3e7c77e880b262a493c08383eb259900967588025005e00ac01d8dd900a2348469282ef1f9e06a40df80f91df900ee0e081b9034e00ea015c025005639d47b7800f005e010411b823b1dfa3ecc1c8804b1bb2018c002404b80a203f496b8035249e099c970849f22f501067588025005e01047df8033010a39d47b78d211a4a4f8c80d87db25fe04f462991a11096461c96b8efd101e01346ec402b805600bc01280db04e6409c3e489b7095241d2015ceb101ae3764015802f004a07e41158efd2612206440680770083115c0209186805f012c6ec80d70cce00940258dd9005e026c7e38f6f1cea1a9c0349401181a3bf410180cd1fb627d4005823b00c227ea04dceb101ae3dbc73a81bb03463f3c6068efc805f00947588f9f005e06dc0df81a500773dbc7e790691df900be012804b1bb23e7c0288eb10136396c8a1802f01aa02fc06785cd02fe3f642e78fbf08324ab401d917f09a614c407a8124819f012c6ec80251d62396c017881110024b9407e80cf1cb502fe06a8eb10136396c0178025009637640288fc70cce3f3c7fa85c30bd24ffc4088815055a200444e860707ee0ffc7df803b0bbe0f848bf85310992042405f80d081ab012c6ec80d71ce9031625d80c501f9026e012804b1bb2037c28a404b809601c60728f6e80973f1c758866704a61a9c0dc804b00d31bac503404b804a094c73a804b0fd23bf2025c02504a6021473a8eb103723f1c353802b1a4234943f68005080210447df845f025608ec03040259d6203947b78e75004a37640dc804b1f8e38c42358667140212049d085390a9a1f8a025ce3101ca3dbc0128dd91d6206e4015804b1cea01c408480690fde20340238077a53a3efa038c0251bb201fc0888f9f01ca3dbc71880251bb239d40238fbf04fa3f3c75881b900c6281c3a4801080c71a54352897700163f6a012c0e501aa009401a8e750112026c4db80630f91009675880e51ede009402a8efd034603cc7188071123203c2012c0f301aa00d40728e7505de3f3c087802500ed043e25692d6804b003c01a8f6f1d6206ec73a8089004a02fc08486b91cb600bc9ff802f263a204207cc2811f3d03ce0728e75001e4b5c0798267225d03ce71880e51ede3f1c3338eb11cea4b5c9d0846b00aa3bf40d18a0081ab00d40728f6f1c62199c06a8fc708d61a9c537901f09064e8412083f30a4201da06ac0d51d6203947b78efd034638c473a804701e33a1c7df40d581ca3dbc758866701aa3f3c07581bb140d035e06b805e81cb017c06dc0371aba1f2206bc03708ee1f22066c7ad0b1e0b7a026c1ad009a080c59040c1853a396a05cc1c703723f3c8228eb0816f0a7c14e89651fb101861c88fb2803f002c1dc40138bb2004c00f80b700c2197a05bc01f0f261e343c782a30ca2116c26c807b161a312407980f906e6157a03dca8b0fe21faa00fc01305460304330915b15161fc422a86270f81004e15185d900f602dc009845b003e)) (q (ReplayFast.packedGroup 6 0x3453e804d14ce04dc6f180c30a12154c024801b027e1254011844518f101360179373006d00be4a780370096287c542872b009200e403f802f05ce422c2b293d70f562a049bb803d090e11cc335825f11fe234c35e804d012e07a4086809d068901368458a810c8a299a025d473008e00ba01bca85129e00e451e8769009601fc0068a7d212a1c948a291a70186154c284804d146200dc63c81f9015a0b44133848b14cd0136025807f001a00e484a894f0031012e5428a3d007204240af802f13e2422c540804b1462341c081812d143d012e01c8109005e422c5408a85147a0cf402482e71915011e1b98882808b058c4f94043801a024a018c03119b1010619681cd04ae3c62004c00912ed00fe00481528077002451240398012293201bc00906ed00462308027206639d4007808708ae004409b85a50dd61d04376400fa06600dc23084570022177c01380110df2003c73a808901ba0e346b3860f0dd500de0048461006e40cc02f8844806f114c22f8551006700244c8403180623122017c0090165009e004805e804300240fb401b8036297200fc6610ade0f743d5401b803e006c41f8a56803700842c0801a803f008452d8027003e00b62c085650f56147c88880910017190c199800b0049005e3218333002d00ae22d803e8053059403f401f8042007c52d40278042422c00d40218012290200fc06714ad006e0778a5702c6019c4f293f714b5006607f91a701be048200bc19915c1002e36c83dc80070024001400780122d7a002c005000d002600583031b4e0022003c007002e006c75b4017804214a2003c00700423e22000c001005e1542004c009002e007c014827080131f441dc87d1002e445400480430fa2193c36e86d70032005c055803b12824b24253816f00e629fa00cd17300fa148c05e8421003244f2004c7d100121f4400b9115004e1c4c38f803b13d225048f4802b10862074019802d259100ce09b807d0ba644bc2ea856f00321e6a016c343014a02549aa81c90b2500ae3e88017222a00ec4f48137128247a40bb8a2b23ee022450c863301460bb418b82a501ce05143e091e309ea4d948f580bb00fa06c2014c36505d9009e3ab86d700b9006e0f68024802f006c9428303003e006c7f8801b008600dc0138099012e116c230802d0066005c01886d7005600e42128029008205d403589888083010c92f89e9008100e6897851500321bda015c0370355005e01b80270036010c0168001262e09c4a3d83030086026422a89e90ade0f2400b87c0804f006c021802d00720c0c17680330056253c01389e9008201bc138836d01c5010601b83032836010c32783e50f4a4bbc27480d280730c0c1768037008615bc15682a5028e116c04c9449079251ec39882d504e202348f586d7041d00ce18080328057009c3d882df066228fa013c2df0036010c016803713d215bc0ce80270662266410f86550c9e1b7436380310dae0c0c16b87a522e61d5c27490ad25de00ac7f7806501321bda013c1f50752009c019c0df0a4e0f1a013c2df03ea006c021802d0b0a2f8c0ce8065075242f41b6882917a209c40e682e9019639da00dc039003600dc38e401b808200e401b801b006619bc0b58041060600e401980370cde009c16f801b0dc6011403280df1ef63652022c6e30a5e00dc337921b12520d0c0e4808123e6027a020c0410071006e005895b006e19ec022802d209600dc3cb82a10546037c1a1879f225e027c088801a808b15c401b8fe280670c0c00f803300830c0c65582ec806700e401b830318e601040228713006629e4631907a806700e401b830318e600cc020866f05be0bb4032836d04e1011633782df06862f5c15690f10b0a050c088809f018a0554032404198e600e418180370162002486285850c260a8c14b81830ead00fe3218024806700cc01dc00b0e3900e6181801e8067002c1818033077200c454840339cea00c405382ec804307bc010402d8fbe00e4019800b077200ec32b82710066002c01c83b9005a0bb42b683690e3617e201dcc73006500e61818032805b00dc84e876f026e00b2019c71b006600e42b6845b012e026464f803b0f1600fc156827700f500fe182811500f6015a01dcc9f279a00ec08a89771fd6257c0038b5f073a160c402899b0f1100ee64f805f1fd6257c1d187148073195c019c05f1ce900060418000805f150c4ca81de805b0ca4828836506c60a6ca2a402b86924fe405a40059fd63fc4016802b000a010c96b91e30a8200f401785d905560c5c845803311863fda019c2cb000500be7f58ff1000a18ac33191e3007a4342016cfeb1fe218ac00285d10cc6427400990d080573fac3158177000a00ac2e885f500e900ae7f58b990cca001437792d7008e00ac71a8ddf1f863f547ee827d1ee900ae0028feb0cca1bbc96b8b990d2a18e40158f7f0dbe3a547c5802f1b7a173c0198ccb0bd200b2017cfeb0cca325c34a86391efe1b7c67e8e951f16173c01982810bd236f40e0802d880e4982015c1eb1d8236147668ed304fa3852002c0051fd63fc4231845b08aa44b432a864f1fd605dc64b89b700720c6c01586850c220b742cc40059fd63fc422a846308b6118489686550c9e00b404c89e9026e07e47f58177011210fc34a87210d0a0b74017803b000a3f3475b8ddf1f86) (q (ReplayFast.packedGroup 5 0x43c780050fc6004400784651456005c23c8020802f00240068cfb0005003e004800d00021e3c00181370ae2051c151803d0ede1b94391884528f10016004800d000604dc2b887fb028d0006007908b000604dc0048571028e0034151803d0ede2edc00290530bb2487c018808b0001003e004805900050036004800318ce42742b88137028e1dbc2d087c3001e15fc3ff84510fd60dcc061827118920034828400f8012000c41f8137004100363f88233052e0322005c7231cea21148154003801e005c00680490016000c165801902c6278419b89de8033000c00580170596003c0068049145a0cdc51c4017801e0034024800b000600249fb807f02ca28b451c83371409003e00b800f003203ec05780df003900660058006801f002417c87b7002e002c00193f700fe006c047800300320034005800f003e059450d401f8092000c8f0890310be059450282eb059d003e001800b001d006e081813105f212ec39882852272039c04c830b0559005e38d8008801f059451c400d8016000c53f8029001a4d3c4f9400d801629fc0b18002801720fc004c0030036002c004815f0212001c84589ef0056417a004c0030016006c00b801f00fe00240068a2d0036000c53f8ae111f623b43b1800f26e648c4531401f80fe002429391dd2326036406f83050a0636643519300802f014c022400f803e000a004c00b18c6001c631807f0006002c004800f006a147c82f856518c60be4398807d28ee501c07f8033056204142a4820b04890026001908b18c601fc17c80090035003e0af890e80130ccc004802700da36ca005c003001605949a7807e8017007c007801b0046002c570890310be0d0419982171409002e007801b0046007c84580910016030c2ad8016801715943d5801b001649f2011ca7f0aca422c3d58a830056006a00fc01b0f661efc01f908b14fd00665078a3f06722882007c01b0046007c001800f02ca019c03f89550031003e0819021013a000c85283351a0e04c400d802d09c24b2c51c8a1b14fe0cbc074809127c6073412b80410b5e0b6c36d8a6d004a1924531856f001e400a016c0030036422c016402b8016369a00fc023003600ec511832f005e01fc0b28a2d2116159451787ab0056289c320801f004900be01d801b001a00bc51640238036314c01d8023005f019c519402398a6247c01d801b145a422c2b280470f5602445198a0d090e19ac2c688ff11a626b200dc0370046314c00d8a30804700e44f880432129006e01b8a85129e00e40258a1f005e00348d380f714fa013453384e314e2496c05486b90036258c06387ba803700bc01b8a850072) (ReplayFast.packedGroup 2 0xc09b80090ae2051c0068001000a09c414d8014800b00242b88003026e051c006829b000604dc004800d0ae2051c00982a30e46168401e876f108a45ac1f88fef176e002c23c883f0e2e1e043a18745049a001a000c003026e00242b8800d2116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32105 : (runProg 6 (evenMask 217) (s32105,get4 s32105 0) p32105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1154,Z1154⟩,⟨Z1850,Z5772,Z1850,Z1850⟩,⟨Z2647,Z6878,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3683,Z194,Z194⟩,⟨(R Z1279 u26 26),(R (R Z4899 u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,Z6298,Z2046,Z2046⟩,⟨Z2817,Z7419,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z556 107),Z3885,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1451 90),Z5263,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2239 107),Z6524,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R Z7537 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z929 90),Z4248,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1625,(R Z5408 u84 84),Z1625,Z1625⟩,⟨Z2435,Z6790,Z2435,Z2435⟩,⟨Z3179,Z7677,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1175,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1175,Z1175⟩,⟨Z1884,Z5812,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z7109 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3759,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u90 Z1349 90),(R Z4950 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2077,Z6342,Z2077,Z2077⟩,⟨Z2847,Z7448,Z2847,Z2847⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4003 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1510,(R Z5297 u127 127),Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z6586 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z7574,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨Z988,(R Z4588 u127 127),Z988,Z988⟩,⟨Z1643,(R Z5541 u127 127),Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R Z6809 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3220,(R Z7740 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3575,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1191,(R (R Z4859 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1955,Z5960,Z1955,Z1955⟩,⟨Z2748,Z7201,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,Z5047,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7473,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4028 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,(R Z5335 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3089 124),(R Z7601 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1005,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5586 u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3284,(R Z7779 u94 94),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1212 22),(R (R Z4877 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u70 Z1988 70),Z6110,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2784 u86 86),Z7398,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u78 Z498 78),Z3848,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1411,Z5223,Z1411,Z1411⟩,⟨(R u43 Z2212 43),Z6440,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2884,(R Z7503 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u16 Z784 16),Z4076,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1596,(R Z5376 u84 84),Z1596,Z1596⟩,⟨(R u109 Z2357 109),Z6749,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,Z7647,Z3105,Z3105⟩⟩,⟨⟨(R u22 Z1097 22),(R (R Z4773 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1781,Z5743,Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z6856,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3322,Z7799,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1160,Z1160⟩,⟨Z1856,(R Z5778 u127 127),Z1856,Z1856⟩,⟨(R Z2652 u60 60),Z7068,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3707,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1286 90),Z4925,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,Z6310,Z2050,Z2050⟩,⟨(R Z2834 u127 127),(R Z7425 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z565,(R (R Z3974 u8 8) u72 72),Z565,Z565⟩,⟨Z1466,Z5272,Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z6554,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7552,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z957,(R Z4278 u84 84),Z957,Z957⟩,⟨Z1629,(R (R Z5414 u84 84) u127 127),Z1629,Z1629⟩,⟨(R Z2483 u80 80),Z6794,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3184,Z7684,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1179,(R (R Z4842 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1888,(R Z5831 u127 127),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z7133,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z3765,Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),Z5002,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨Z2851,(R Z7453 u94 94),Z2851,Z2851⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4008 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1516 u94 94),Z5305,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6592 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3016 43),Z7584,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z993,Z4624,Z993,Z993⟩,⟨Z1656,Z5554,Z1656,Z1656⟩,⟨(R u113 Z2513 113),Z6813,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3236,Z7762,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z88,Z88⟩,⟨Z1196,(R (R Z4863 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1967 u6 6),Z5992,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2754 22),(R Z7218 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1388,(R Z5053 u127 127),Z1388,Z1388⟩,⟨Z2155,(R Z6414 u94 94),Z2155,Z2155⟩,⟨Z2872,Z7479,Z2872,Z2872⟩⟩,⟨⟨Z724,(R (R Z4034 u8 8) u72 72),Z724,Z724⟩,⟨Z1583,(R Z5352 u84 84),Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z6692,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3093 124),Z7608,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1009,(R (R Z4741 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1731,Z5667,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z6843,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,(R Z7784 u94 94),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3637,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1226 u8 8),(R (R (R Z4882 u8 8) u72 72) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2003,Z6120,Z2003,Z2003⟩,⟨Z2795,Z7403,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z503 78),Z3868,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1421,Z5230,Z1421,Z1421⟩,⟨(R u107 Z2226 107),Z6456,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2888,(R Z7513 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4104,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1603,(R (R Z5381 u84 84) u127 127),Z1603,Z1603⟩,⟨(R u109 Z2361 109),Z6760,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3121 45),(R Z7653 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4777 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u43 Z1801 43),(R Z5749 u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2576 49),Z6863,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,Z7833,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R (R Z4816 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1870,Z5784,Z1870,Z1870⟩,⟨Z2660,Z7077,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1335 90),(R Z4936 u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,Z6320,Z2055,Z2055⟩,⟨(R Z2838 u127 127),Z7430,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z3983 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1477,Z5279,Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z6572 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2975 124),Z7561,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z962,Z4404,Z962,Z962⟩,⟨(R u16 Z1633 16),Z5526,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2490 49),Z6799,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3198,(R Z7701 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,(R (R Z4847 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u45 Z1904 45),Z5855,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R Z7141 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z345,Z3774,Z345,Z345⟩,⟨Z1361,Z5022,Z1361,Z1361⟩,⟨Z2092,(R Z6366 u94 94),Z2092,Z2092⟩,⟨Z2855,(R Z7457 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4012 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1528 22),(R Z5312 u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2309 45),(R Z6598 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7592,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z997,(R Z4692 u127 127),Z997,Z997⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5565 u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),Z6819,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3267,(R Z7771 u94 94),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3586,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R (R Z4868 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1975,Z6005,Z1975,Z1975⟩,⟨Z2768,(R Z7248 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u26 26),Z3827,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1394,(R Z5197 u84 84),Z1394,Z1394⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨Z2876,Z7485,Z2876,Z2876⟩⟩,⟨⟨Z764,(R (R Z4043 u8 8) u72 72),Z764,Z764⟩,⟨Z1587,(R Z5359 u84 84),Z1587,Z1587⟩,⟨(R u109 Z2328 109),Z6712,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3097 124),Z7623,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1082,(R (R Z4745 u8 8) u72 72),Z1082,Z1082⟩,⟨Z1755,Z5700,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6848 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3308 124),(R Z7788 u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z176,Z3653,Z176,Z176⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R Z4887 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨Z2020,Z6140,Z2020,Z2020⟩,⟨Z2806,Z7408,Z2806,Z2806⟩⟩,⟨⟨(R u43 Z522 43),Z3877,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1436 u26 26) u60 60),Z5247,(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨(R u107 Z2230 107),Z6470,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2892,Z7527,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,(R Z5388 u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6782,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3150 109),(R Z7657 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u22 Z1113 22),(R (R Z4782 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u107 Z1827 107),Z5756,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,(R (R Z4820 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1879,Z5794,Z1879,Z1879⟩,⟨(R u124 Z2671 124),Z7091,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3733,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1342 90),(R Z4944 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2063,Z6334,Z2063,Z2063⟩,⟨Z2842,(R Z7444 u94 94),Z2842,Z2842⟩⟩,⟨⟨Z599,(R (R Z3994 u8 8) u72 72),Z599,Z599⟩,⟨Z1505,Z5290,Z1505,Z1505⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6580 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2984 124),(R Z7569 u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4534,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1638,Z5535,Z1638,Z1638⟩,⟨(R u49 Z2505 49),Z6803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u94 94),(R Z7734 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,(R (R Z4854 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u109 Z1930 109),Z5864,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7188,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u72 72),Z3799,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨(R Z2100 u72 72),Z6386,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2860,Z7463,Z2860,Z2860⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4022 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1574,(R Z5331 u84 84),Z1574,Z1574⟩,⟨(R u109 Z2315 109),Z6612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3080 124),(R Z7597 u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1001,(R Z4708 u127 127),Z1001,Z1001⟩,⟨(R (R Z1677 u80 80) u94 94),Z5579,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2521 113),Z6824,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3274,(R Z7775 u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3610,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1205 22),(R (R Z4872 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u70 Z1984 70),Z6012,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2777,(R Z7260 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u90 Z488 90),Z3835,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1407,(R Z5202 u84 84),Z1407,Z1407⟩,⟨Z2203,Z6432,Z2203,Z2203⟩,⟨Z2880,(R Z7492 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4048 u8 8) u72 72) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1591,(R (R Z5372 u84 84) u127 127),Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z6738,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3101 124),(R Z7634 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z1091 u86 86),(R (R (R Z4750 u8 8) u72 72) u127 127),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1774,Z5712,Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R Z6852 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,(R Z7792 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3675,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1254,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1254,Z1254⟩,⟨Z2029,Z6182,Z2029,Z2029⟩,⟨Z2811,(R Z7414 u94 94),Z2811,Z2811⟩⟩,⟨⟨(R u107 Z547 107),Z3881,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 (R u90 Z1443 90) 124),Z5254,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u107 Z2235 107),Z6480,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),(R Z7533 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4234,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1621 u127 127),(R (R Z5396 u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6786,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3169,Z7663,Z3169,Z3169⟩⟩,⟨⟨Z1148,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨Z1838,Z5764,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6873,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1155,Z1155⟩,⟨Z1851,(R Z5773 u127 127),Z1851,Z1851⟩,⟨(R Z2649 u60 60),Z6879,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1281 90),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨Z2819,Z7420,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z557 107),Z3886,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5264,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u107 Z2240 107),(R Z6536 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R Z7538 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4252 u127 127),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1626,(R Z5410 u84 84),Z1626,Z1626⟩,⟨(R u16 Z2455 16),Z6791,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3180,Z7678,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,(R (R Z4838 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1885,(R Z5816 u127 127),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7114,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3761,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1353 90),(R (R Z4951 u84 84) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2078,Z6344,Z2078,Z2078⟩,⟨Z2848,Z7449,Z2848,Z2848⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4004 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1513 u94 94),Z5298,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6587 u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u90 Z2990 90),Z7575,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z990,Z4592,Z990,Z990⟩,⟨(R u16 Z1644 16),Z5546,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2510 113),Z6810,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3232,Z7744,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,(R (R Z4860 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1964,Z5972,Z1964,Z1964⟩,⟨(R u22 Z2749 22),(R Z7206 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,Z5049,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6406,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,Z7474,Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4030 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R Z5336 u84 84),Z1580,Z1580⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3090 124),(R Z7602 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1006,(R (R Z4737 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5653,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6839 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3301 124),(R Z7781 u94 94),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨(R u22 Z1214 22),(R (R Z4878 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u70 Z1989 70),Z6112,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2785 u86 86),Z7399,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u90 Z499 90),Z3854,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,Z5224,Z1413,Z1413⟩,⟨(R u43 Z2213 43),Z6442,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,Z7507,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z787 16),Z4088,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1599,(R Z5377 u84 84),Z1599,Z1599⟩,⟨(R u109 Z2358 109),Z6751,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3108 45),Z7648,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z4774 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1782,Z5745,Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6857,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3324,Z7802,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z1161,Z1161⟩,⟨Z1858,Z5779,Z1858,Z1858⟩,⟨(R Z2653 u60 60),Z7069,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3708,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1287 90),Z4926,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,Z6312,Z2051,Z2051⟩,⟨(R Z2835 u127 127),Z7426,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z3975 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1467,Z5273,Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z6556,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2971 u26 26),Z7553,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z958,(R Z4294 u84 84),Z958,Z958⟩,⟨Z1630,(R (R Z5417 u84 84) u127 127),Z1630,Z1630⟩,⟨(R Z2484 u80 80),Z6796,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3186,Z7686,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,(R (R Z4843 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1889,(R Z5837 u127 127),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7137 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z342,Z3767,Z342,Z342⟩,⟨(R (R u90 Z1358 90) u94 94),Z5007,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,Z6352,Z2086,Z2086⟩,⟨Z2852,(R Z7454 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4009 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1517 u94 94),(R Z5306 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6594 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z7588 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z994,Z4667,Z994,Z994⟩,⟨Z1658,Z5557,Z1658,Z1658⟩,⟨(R u113 Z2514 113),Z6814,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3237,Z7765,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,(R (R Z4864 u8 8) u72 72),Z1197,Z1197⟩,⟨(R Z1969 u6 6),(R Z5994 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2755,(R Z7229 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z463,Z3824,Z463,Z463⟩,⟨Z1391,(R Z5056 u127 127),Z1391,Z1391⟩,⟨Z2175,(R Z6416 u94 94),Z2175,Z2175⟩,⟨Z2873,Z7480,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4035 u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1584,(R Z5353 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3094 124),Z7611,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1042,(R (R Z4742 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1742,(R Z5671 u127 127),Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z6844,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3305,(R Z7785 u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3639,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1236,(R (R Z4883 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2006,Z6132,Z2006,Z2006⟩,⟨Z2796,Z7405,Z2796,Z2796⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3873,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1430,Z5231,Z1430,Z1430⟩,⟨(R u107 Z2227 107),(R Z6458 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2889,Z7518,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4108,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R Z5382 u84 84),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6779,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3137 109),(R Z7654 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z4778 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u107 Z1815 107),(R Z5752 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z6864,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3333,Z7841,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1166,(R (R Z4817 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1873,(R Z5785 u127 127),Z1873,Z1873⟩,⟨(R u124 Z2662 124),Z7078,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1336 90),(R Z4938 u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2057,Z6326,Z2057,Z2057⟩,⟨(R Z2839 u127 127),Z7431,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z3984 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1483,Z5280,Z1483,Z1483⟩,⟨(R u43 Z2251 43),(R Z6574 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z7563,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨Z979,Z4414,Z979,Z979⟩,⟨Z1634,Z5527,Z1634,Z1634⟩,⟨(R u49 Z2495 49),Z6800,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3201,(R Z7704 u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1184,Z1184⟩,⟨(R u109 Z1918 109),(R Z5856 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R Z7142 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z346,Z3793,Z346,Z346⟩,⟨Z1362,Z5023,Z1362,Z1362⟩,⟨(R Z2097 u72 72),(R Z6368 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2857,(R Z7458 u94 94),Z2857,Z2857⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4016 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1534 22),(R Z5328 u84 84),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2312 45),(R Z6599 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3041 107),Z7593,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z998,Z4694,Z998,Z998⟩,⟨(R Z1673 u94 94),Z5572,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2518 113),(R Z6820 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3268,(R Z7772 u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R (R Z4869 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u70 Z1976 70),Z6006,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2771,Z7253,Z2771,Z2771⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3829,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1395,(R Z5198 u84 84),Z1395,Z1395⟩,⟨Z2195,Z6426,Z2195,Z2195⟩,⟨Z2877,Z7487,Z2877,Z2877⟩⟩,⟨⟨Z767,(R (R Z4044 u8 8) u72 72),Z767,Z767⟩,⟨Z1588,(R Z5361 u84 84),Z1588,Z1588⟩,⟨(R u45 Z2330 45),Z6733,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3098 124),Z7626,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1083,(R (R Z4746 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1756,(R Z5701 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6849 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3309 124),(R Z7789 u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z182,Z3658,Z182,Z182⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z4889 u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2021,Z6152,Z2021,Z2021⟩,⟨Z2807,Z7410,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z531 43),Z3878,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5248,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2232 107),Z6472,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2898 49),Z7530,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1612,(R (R Z5389 u84 84) u127 127),Z1612,Z1612⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6783,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7658 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨(R u107 Z1828 107),Z5759,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1170,(R (R Z4821 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1881,(R Z5795 u127 127),Z1881,Z1881⟩,⟨(R Z2677 u84 84),Z7095,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3735,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u90 Z1343 90),(R Z4945 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2066,Z6336,Z2066,Z2066⟩,⟨Z2843,Z7445,Z2843,Z2843⟩⟩,⟨⟨Z605,(R (R Z3995 u8 8) u72 72),Z605,Z605⟩,⟨Z1506,Z5293,Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z6582 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z7570,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4570,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1639 16),Z5536,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2506 113),Z6805,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u94 94),(R Z7735 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1188,(R (R Z4855 u8 8) u72 72),Z1188,Z1188⟩,⟨(R u109 Z1931 109),(R Z5865 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2736,Z7189,Z2736,Z2736⟩⟩,⟨⟨(R Z350 u72 72),Z3800,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1371,Z5032,Z1371,Z1371⟩,⟨(R Z2101 u72 72),Z6392,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2862,Z7464,Z2862,Z2862⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4023 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,(R Z5332 u84 84),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z6616,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3083 124),(R Z7598 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1002,(R Z4720 u127 127),Z1002,Z1002⟩,⟨Z1678,(R Z5580 u127 127),Z1678,Z1678⟩,⟨Z2522,Z6825,Z2522,Z2522⟩,⟨Z3278,(R Z7776 u94 94),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z4874 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u70 Z1985 70),Z6016,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2781,(R Z7261 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3842,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,(R Z5203 u84 84),Z1408,Z1408⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨Z2881,Z7496,Z2881,Z2881⟩⟩,⟨⟨(R Z775 u80 80),Z4056,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1592,(R Z5373 u84 84),Z1592,Z1592⟩,⟨(R u45 Z2335 45),(R Z6739 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3102 124),Z7639,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z1093 u86 86),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1778,(R Z5716 u127 127),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z6853 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3318,(R Z7793 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3677,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1275 u26 26),(R (R Z4894 u8 8) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,Z6186,Z2032,Z2032⟩,⟨Z2812,Z7415,Z2812,Z2812⟩⟩,⟨⟨(R u107 Z548 107),Z3882,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1445,(R Z5257 u127 127),Z1445,Z1445⟩,⟨(R u107 Z2236 107),Z6486,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R Z7534 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4236,Z883,Z883⟩,⟨(R Z1622 u127 127),(R Z5399 u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6787,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3171,Z7665,Z3171,Z3171⟩⟩,⟨⟨Z1149,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1149,Z1149⟩,⟨Z1840,Z5766,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6874,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1158,Z1158⟩,⟨Z1852,Z5774,Z1852,Z1852⟩,⟨(R Z2650 u60 60),Z6880,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3691,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1283 90),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,Z6302,Z2048,Z2048⟩,⟨Z2820,Z7422,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z3895 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 (R u90 Z1455 90) 124),(R Z5267 u127 127),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u107 Z2241 107),Z6540,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,Z7541,Z2963,Z2963⟩⟩,⟨⟨Z936,(R Z4266 u84 84),Z936,Z936⟩,⟨Z1627,(R (R Z5411 u84 84) u127 127),Z1627,Z1627⟩,⟨Z2456,Z6792,Z2456,Z2456⟩,⟨Z3181,Z7681,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(R (R Z4839 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1886,Z5828,Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7115,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z326,Z3762,Z326,Z326⟩,⟨(R (R u90 Z1354 90) u94 94),Z4977,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2080,Z6346,Z2080,Z2080⟩,⟨Z2849,Z7450,Z2849,Z2849⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4006 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5302 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6588 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2991 90),Z7576,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z991,Z4596,Z991,Z991⟩,⟨(R u16 Z1645 16),Z5549,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2511 113),Z6811,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3234,Z7755,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z4861 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1965 u6 6),Z5978,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u22 Z2750 22),Z7215,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,(R Z5050 u127 127),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6410,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7475,Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4031 u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1581,(R Z5338 u84 84),Z1581,Z1581⟩,⟨(R u109 Z2322 109),Z6680,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3091 124),(R Z7604 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1007,(R (R Z4739 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5658,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z6840,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3302 124),(R Z7782 u94 94),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u22 Z1216 22),(R (R Z4879 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1990,Z6116,Z1990,Z1990⟩,⟨(R Z2786 u86 86),Z7401,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u90 Z501 90),Z3861,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1418,Z5225,Z1418,Z1418⟩,⟨(R u43 Z2222 43),Z6446,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2886,Z7508,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z796 16),Z4092,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1600,(R Z5378 u84 84),Z1600,Z1600⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6755 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 Z3111 45),Z7651,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z4775 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1784,(R Z5746 u127 127),Z1784,Z1784⟩,⟨Z2574,Z6858,Z2574,Z2574⟩,⟨Z3326,Z7814,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1162,(R (R Z4814 u8 8) u72 72),Z1162,Z1162⟩,⟨Z1862,Z5781,Z1862,Z1862⟩,⟨(R Z2654 u60 60),Z7072,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z231 65),Z3712,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1293,Z4932,Z1293,Z1293⟩,⟨Z2052,(R Z6314 u94 94),Z2052,Z2052⟩,⟨Z2836,Z7428,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z3976 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1468,Z5275,Z1468,Z1468⟩,⟨(R u43 Z2246 43),Z6560,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7557,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z959,(R Z4308 u84 84),Z959,Z959⟩,⟨(R u16 Z1631 16),Z5521,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2485 u80 80),(R Z6797 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3189,Z7693,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R (R Z4844 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1890,(R Z5846 u127 127),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7138 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z343,Z3769,Z343,Z343⟩,⟨(R (R u90 Z1359 90) u94 94),Z5019,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2087,Z6356,Z2087,Z2087⟩,⟨Z2853,(R Z7455 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z618,(R (R Z4010 u8 8) u72 72),Z618,Z618⟩,⟨(R u22 Z1521 22),Z5308,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2301 45),(R Z6596 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7590,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z995,Z4680,Z995,Z995⟩,⟨Z1660,Z5561,Z1660,Z1660⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3264,(R Z7769 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3583,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R (R Z4866 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1972,(R Z5996 u94 94),Z1972,Z1972⟩,⟨Z2762,Z7230,Z2762,Z2762⟩⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,⟨Z1392,(R Z5194 u84 84),Z1392,Z1392⟩,⟨Z2176,Z6418,Z2176,Z2176⟩,⟨Z2874,Z7482,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4036 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1585,(R Z5356 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6700,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3095 124),Z7619,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z4743 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1745,Z5682,Z1745,Z1745⟩,⟨(R u49 Z2531 49),Z6845,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3306,(R Z7786 u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3641,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R Z4884 u8 8) u72 72),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z2017,(R Z6134 u94 94),Z2017,Z2017⟩,⟨Z2797,Z7406,Z2797,Z2797⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R Z1434 u26 26),Z5233,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2228 107),(R Z6460 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2890,(R Z7522 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4116,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5385 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6780,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3139 109),(R Z7655 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u22 Z1108 22),(R (R Z4779 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u107 Z1818 107),Z5753,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6866,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,Z7844,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R (R Z4818 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1875,(R Z5788 u127 127),Z1875,Z1875⟩,⟨(R u124 Z2665 124),Z7081,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1337 90),(R Z4942 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2060,Z6328,Z2060,Z2060⟩,⟨Z2840,Z7433,Z2840,Z2840⟩⟩,⟨⟨Z589,(R (R (R Z3986 u8 8) u72 72) u84 84),Z589,Z589⟩,⟨Z1490,Z5287,Z1490,Z1490⟩,⟨(R u107 Z2269 107),(R Z6576 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,Z7567,Z2978,Z2978⟩⟩,⟨⟨Z980,Z4416,Z980,Z980⟩,⟨(R u16 Z1635 16),(R Z5531 u127 127),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2496 49),Z6801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3205,Z7708,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1185,(R (R Z4849 u8 8) u72 72),Z1185,Z1185⟩,⟨(R u109 Z1924 109),Z5858,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z7144 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3794,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1365,Z5024,Z1365,Z1365⟩,⟨(R Z2098 u72 72),Z6372,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2858,(R Z7459 u94 94),Z2858,Z2858⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4019 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,(R Z5329 u84 84),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z6600 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3045 107),Z7594,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z999,Z4696,Z999,Z999⟩,⟨(R (R Z1674 u80 80) u94 94),Z5575,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2519 113),Z6822,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3272,(R Z7773 u94 94),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1202 22),(R (R Z4870 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u70 Z1979 70),Z6007,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2772,(R Z7257 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3830,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1397,(R Z5200 u84 84),Z1397,Z1397⟩,⟨Z2201,Z6428,Z2201,Z2201⟩,⟨Z2878,Z7489,Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4046 u8 8) u72 72) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1589,(R (R Z5362 u84 84) u127 127),Z1589,Z1589⟩,⟨(R u45 Z2331 45),Z6734,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3099 124),Z7627,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z1089 u86 86),(R (R Z4747 u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1769,(R Z5704 u127 127),Z1769,Z1769⟩,⟨(R u113 Z2551 113),(R Z6850 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3310,(R Z7790 u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3671,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4890 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2025,Z6156,Z2025,Z2025⟩,⟨Z2809,Z7411,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z542 107),Z3879,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1440 90),Z5251,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2233 107),Z6476,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),(R Z7531 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4214,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1615,(R Z5392 u84 84),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3153 u127 127),(R Z7659 u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R u107 Z1830 107),(R Z5760 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R (R Z4822 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1882,Z5809,Z1882,Z1882⟩,⟨Z2681,(R Z7098 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u90 Z1347 90),(R Z4946 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2072 u8 8),Z6338,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2845,Z7446,Z2845,Z2845⟩⟩,⟨⟨Z607,(R (R Z3996 u8 8) u72 72),Z607,Z607⟩,⟨Z1507,Z5294,Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z6584 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2986 124),Z7572,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4576,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1641 16),Z5537,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2507 113),Z6806,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3209 u94 94),(R Z7736 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3557,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1189,(R (R Z4857 u8 8) u72 72),Z1189,Z1189⟩,⟨Z1939,(R Z5868 u127 127),Z1939,Z1939⟩,⟨(R u22 Z2743 22),Z7190,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z351 u72 72),Z3810,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1377,Z5034,Z1377,Z1377⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6400,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2864,Z7467,Z2864,Z2864⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4024 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,(R Z5333 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2317 109),Z6620,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3085 124),(R Z7599 u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1003,(R Z4732 u127 127),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5582,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z6828,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3279,(R Z7777 u94 94),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1208,Z1208⟩,⟨Z1986,Z6020,Z1986,Z1986⟩,⟨(R Z2782 u86 86),(R Z7264 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u78 Z496 78),Z3843,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1409,(R Z5204 u84 84),Z1409,Z1409⟩,⟨Z2205,Z6436,Z2205,Z2205⟩,⟨Z2882,Z7497,Z2882,Z2882⟩⟩,⟨⟨Z776,(R Z4058 u84 84),Z776,Z776⟩,⟨Z1593,(R Z5374 u84 84),Z1593,Z1593⟩,⟨(R u45 Z2337 45),Z6742,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3103 124),(R Z7643 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1094,(R (R Z4770 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1779,Z5720,Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R Z6854 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,(R Z7795 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3680,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1276 u26 26),(R (R Z4896 u8 8) u72 72),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,(R Z6198 u94 94),Z2043,Z2043⟩,⟨Z2813,Z7417,Z2813,Z2813⟩⟩,⟨⟨(R u107 Z551 107),Z3883,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1446 124),Z5258,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2237 107),Z6490,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),(R Z7535 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u22 Z895 22),Z4240,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R Z1623 u127 127),(R Z5401 u84 84),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3173,Z7669,Z3173,Z3173⟩⟩,⟨⟨Z1151,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1151,Z1151⟩,⟨Z1841,(R Z5767 u127 127),Z1841,Z1841⟩,⟨Z2626,Z6875,Z2626,Z2626⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1159,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1159,Z1159⟩,⟨Z1853,Z5777,Z1853,Z1853⟩,⟨Z2651,Z6883,Z2651,Z2651⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3696,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1284 90),(R Z4921 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,Z6304,Z2049,Z2049⟩,⟨Z2823,Z7424,Z2823,Z2823⟩⟩,⟨⟨Z559,Z3898,Z559,Z559⟩,⟨(R u124 Z1458 124),Z5270,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2242,Z6552,Z2242,Z2242⟩,⟨(R (R Z2968 u26 26) u60 60),Z7542,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z941,(R Z4274 u84 84),Z941,Z941⟩,⟨(R u16 Z1628 16),(R Z5413 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2482,Z6793,Z2482,Z2482⟩,⟨Z3182,Z7683,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z1178,(R (R Z4841 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1887,Z5830,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7128 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z340,Z3763,Z340,Z340⟩,⟨(R (R u90 Z1355 90) u94 94),Z4997,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2081,Z6348,Z2081,Z2081⟩,⟨Z2850,Z7452,Z2850,Z2850⟩⟩,⟨⟨Z615,(R (R Z4007 u8 8) u72 72),Z615,Z615⟩,⟨(R Z1515 u94 94),Z5303,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6590 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u43 Z3011 43),Z7577,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z992,Z4616,Z992,Z992⟩,⟨Z1647,(R Z5550 u127 127),Z1647,Z1647⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3235,Z7759,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,(R (R Z4862 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z1966 u6 6),Z5980,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u22 Z2753 22),Z7217,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,⟨Z1387,Z5052,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6412,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z7478,Z2870,Z2870⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4032 u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(R (R Z5339 u84 84) u127 127),Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z6688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3092 124),Z7607,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1008,(R (R Z4740 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5662 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z6842,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3303 124),(R Z7783 u94 94),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨Z1219,(R (R Z4881 u8 8) u72 72),Z1219,Z1219⟩,⟨Z1996,Z6118,Z1996,Z1996⟩,⟨Z2787,(R Z7402 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3866,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,Z5228,Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z6448,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,Z7511,Z2887,Z2887⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4100,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1601,(R Z5380 u84 84),Z1601,Z1601⟩,⟨(R u109 Z2360 109),Z6758,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3115 45),(R Z7652 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z4776 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u43 Z1789 43),Z5748,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z6859,Z2575,Z2575⟩,⟨Z3327,Z7823,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1163,(R (R Z4815 u8 8) u72 72),Z1163,Z1163⟩,⟨Z1867,(R Z5782 u127 127),Z1867,Z1867⟩,⟨(R u124 Z2659 124),(R Z7073 u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3713,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,Z4933,Z1306,Z1306⟩,⟨Z2054,(R Z6316 u94 94),Z2054,Z2054⟩,⟨(R Z2837 u127 127),Z7429,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z579,(R (R Z3982 u8 8) u72 72),Z579,Z579⟩,⟨Z1471,(R Z5276 u127 127),Z1471,Z1471⟩,⟨(R u43 Z2247 43),Z6568,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2973 124),Z7558,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z960,(R (R Z4310 u84 84) u127 127),Z960,Z960⟩,⟨Z1632,Z5522,Z1632,Z1632⟩,⟨(R Z2486 u80 80),Z6798,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3195,(R Z7700 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R (R Z4845 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u45 Z1892 45),(R Z5852 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z7140 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,Z3773,Z344,Z344⟩,⟨Z1360,Z5021,Z1360,Z1360⟩,⟨Z2089,Z6364,Z2089,Z2089⟩,⟨Z2854,(R Z7456 u94 94),Z2854,Z2854⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4011 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1523,(R Z5309 u127 127),Z1523,Z1523⟩,⟨(R u45 Z2306 45),(R Z6597 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7591,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z996,Z4688,Z996,Z996⟩,⟨Z1669,Z5564,Z1669,Z1669⟩,⟨(R u113 Z2516 113),Z6817,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3266,(R Z7770 u94 94),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1199,Z1199⟩,⟨(R u70 Z1973 70),Z6000,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2763,Z7234,Z2763,Z2763⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3826,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1393,(R Z5196 u84 84),Z1393,Z1393⟩,⟨Z2177,Z6420,Z2177,Z2177⟩,⟨Z2875,Z7483,Z2875,Z2875⟩⟩,⟨⟨Z750,(R (R Z4042 u8 8) u72 72),Z750,Z750⟩,⟨Z1586,(R Z5358 u84 84),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z6708,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3096 124),Z7622,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1068,(R (R Z4744 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1754,Z5685,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6847,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3307 124),(R Z7787 u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z165,Z3652,Z165,Z165⟩,⟨(R (R Z1249 u84 84) u86 86),(R (R Z4885 u8 8) u72 72),(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨Z2018,(R Z6136 u94 94),Z2018,Z2018⟩,⟨Z2801,Z7407,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z519 43),Z3875,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5234 u127 127),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2229 107),Z6466,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2891,Z7526,Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4120 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1609,(R Z5386 u84 84),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6781,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3141 109),(R Z7656 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u22 Z1110 22),(R (R Z4780 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u107 Z1819 107),Z5754,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6868,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1168,(R (R Z4819 u8 8) u72 72),Z1168,Z1168⟩,⟨Z1878,Z5791,Z1878,Z1878⟩,⟨(R u124 Z2668 124),(R Z7086 u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3722,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1341 90),(R Z4943 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2061,Z6332,Z2061,Z2061⟩,⟨Z2841,(R Z7435 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z594,(R (R (R Z3988 u8 8) u72 72) u84 84),Z594,Z594⟩,⟨Z1503,Z5288,Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6578 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2983 124),Z7568,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z981,Z4508,Z981,Z981⟩,⟨(R u16 Z1637 16),Z5532,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2499 49),Z6802,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u94 94),(R Z7733 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,(R (R Z4853 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u109 Z1925 109),(R Z5862 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,Z7167,Z2731,Z2731⟩⟩,⟨⟨(R Z348 u72 72),Z3795,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1368,Z5029,Z1368,Z1368⟩,⟨(R Z2099 u72 72),Z6384,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2859,(R Z7460 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4020 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1573,(R Z5330 u84 84),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3079 124),Z7596,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1000,Z4704,Z1000,Z1000⟩,⟨(R (R Z1675 u80 80) u94 94),Z5577,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2520 113),Z6823,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3273,(R Z7774 u94 94),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3609,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1203 22),(R (R Z4871 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u70 Z1982 70),Z6008,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2774,(R Z7259 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z486 78),Z3831,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,(R Z5201 u84 84),Z1403,Z1403⟩,⟨Z2202,Z6430,Z2202,Z2202⟩,⟨Z2879,Z7491,Z2879,Z2879⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1590,(R Z5368 u84 84),Z1590,Z1590⟩,⟨(R u45 Z2332 45),Z6735,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3100 124),Z7629,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z1090 u86 86),(R (R Z4749 u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1772,(R Z5707 u127 127),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z6851 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3314 u127 127),(R Z7791 u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3672,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R Z4892 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2026,Z6160,Z2026,Z2026⟩,⟨Z2810,Z7413,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z545 107),Z3880,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1442 90),Z5253,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2234 107),Z6478,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,(R Z7532 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4216,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1620 u127 127),(R Z5393 u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6785,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,Z7660,Z3158,Z3158⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6872,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1173,(R (R Z4824 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1883,(R Z5810 u127 127),Z1883,Z1883⟩,⟨(R u49 Z2682 49),Z7103,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨(R u90 Z1348 90),(R Z4947 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2076,Z6340,Z2076,Z2076⟩,⟨Z2846,Z7447,Z2846,Z2846⟩⟩,⟨⟨Z611,(R (R Z4002 u8 8) u72 72),Z611,Z611⟩,⟨Z1509,Z5296,Z1509,Z1509⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6585 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z7573,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R Z986 u84 84),Z4584,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1642 16),Z5538,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2508 113),Z6808,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u94 94),(R Z7737 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3559,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1190,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1190,Z1190⟩,⟨Z1943,(R Z5871 u127 127),Z1943,Z1943⟩,⟨(R u22 Z2744 22),(R Z7193 u94 94),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨Z1378,Z5037,Z1378,Z1378⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6402,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2866,Z7468,Z2866,Z2866⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4026 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z5334 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),(R Z7600 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1004,(R (R Z4734 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5583 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6830 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3280,(R Z7778 u94 94),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1210,(R (R Z4876 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u70 Z1987 70),Z6028,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2783 u86 86),Z7283,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3847,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1410,(R (R Z5207 u84 84) u127 127),Z1410,Z1410⟩,⟨Z2206,Z6438,Z2206,Z2206⟩,⟨Z2883,Z7502,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z783 16),Z4068,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1594,(R Z5375 u84 84),Z1594,Z1594⟩,⟨(R u109 Z2356 109),Z6743,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3104 124),Z7644,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u22 Z1096 22),(R (R Z4772 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1780,Z5736,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z6855 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3321,(R Z7796 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3682,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1278 u26 26),(R (R (R Z4897 u8 8) u72 72) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,⟨Z2816,Z7418,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z554 107),Z3884,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1449 124),Z5261,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2238 107),Z6492,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z7536 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z907 u26 26),Z4246,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1624 u127 127),(R (R Z5402 u84 84) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6789,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3176,Z7672,Z3176,Z3176⟩⟩,⟨⟨Z1152,(R (R (R Z4791 u8 8) u72 72) u84 84),Z1152,Z1152⟩,⟨Z1849,Z5769,Z1849,Z1849⟩,⟨Z2628,Z6877,Z2628,Z2628⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32105 ok32105)
