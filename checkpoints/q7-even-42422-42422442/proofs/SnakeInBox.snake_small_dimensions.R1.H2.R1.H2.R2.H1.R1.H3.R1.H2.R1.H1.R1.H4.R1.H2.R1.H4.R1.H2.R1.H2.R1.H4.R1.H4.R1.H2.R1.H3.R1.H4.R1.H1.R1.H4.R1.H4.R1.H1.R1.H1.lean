import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s41059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889558077) (lf 8781442906086034505770) (lf 57349)) (node (lf 129204361732267) (lf 112161125400640) (lf 129204361732267) (lf 129204361732267)) (node (lf 1144019320927797406) (lf 112155286831156) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925349) (lf 6936714436824497684488) (lf 1925349) (lf 1925349))) (node (node (lf 83572078723204) (lf 3195173) (lf 7674701316454277955634) (lf 83572078723204)) (node (lf 105015240155307) (lf 918817891968090136) (lf 105015240155307) (lf 105015240155307)) (node (lf 119310502109321) (lf 1144024264971190336) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 6272631653468280750094) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268876947) (lf 3391821) (lf 9003083092232709718120) (lf 10268876947)) (node (lf 1089973376620322978) (lf 9371873817837565493278) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523156041) (lf 1044957718224109576) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058031) (lf 7010609506107596963860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 794655) (lf 3473789) (lf 794655) (lf 794655)) (node (lf 105015911211163) (lf 94564442865708) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 846773492539424816) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 8707718976887310499876) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 8781587021274110623786) (lf 1335431)) (node (lf 59926403964965) (lf 109962102308936) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 139646433230900) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 6494019600652427411464) (lf 7315726437) (lf 7315726437))) (node (node (lf 1417355) (lf 3391789) (lf 8560172059089269456956) (lf 1417355)) (node (lf 131404458746023) (lf 1143997876692320280) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893214411) (lf 131948912312384) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 7010555459613533536270) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3408215) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950764670996) (lf 1080959575597105192) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7583965257) (lf 1004417076045676564) (lf 7583965257) (lf 7583965257)) (node (lf 9372022478413690945710) (lf 9445795896623801139220) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29140078370853) (lf 89620801388574) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 1144008871808335916) (lf 68723570860077) (lf 68723570860077)) (node (lf 761931) (lf 1099000916571226162) (lf 761931) (lf 761931)) (node (lf 68727329169461) (lf 8781713118765142343716) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221568645) (lf 70927023841377) (lf 8560136023695180660784) (lf 13221568645)) (node (lf 11879686309) (lf 139648916504700) (lf 11879686309) (lf 11879686309)) (node (lf 8412670170696942895236) (lf 927841587118587958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 6936777487219280986120) (lf 15906676901) (lf 15906676901))) (node (node (lf 113811198697607) (lf 3277107) (lf 9003083068043453907004) (lf 113811198697607)) (node (lf 62126769446959) (lf 774706005648179230) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980293) (lf 1144024264971616328) (lf 13758980293) (lf 13758980293)) (node (lf 110016824868412175078228012) (lf 9445777878926756741134) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3959676955) (lf 3309923) (lf 3959676955) (lf 3959676955)) (node (lf 16577454263) (lf 112155286831144) (lf 16577454263) (lf 16577454263)) (node (lf 1990867) (lf 1044951123033391140) (lf 1990867) (lf 1990867)) (node (lf 70926084186161) (lf 7674611236765148987428) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88859811120685952419553314) (lf 107213927219244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211759) (lf 819750796135940142) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 950367286265937982) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 6936777503711955402790) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9002947953457562779696) (lf 11208302727)) (node (lf 34637904994319) (lf 83571205537816) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535120437257) (lf 918836585008037946) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9445588724443871952904) (lf 16040911047) (lf 16040911047))) (node (node (lf 663601) (lf 3162431) (lf 9445669822222513602628) (lf 663601)) (node (lf 16107577518) (lf 837756396404949022) (lf 16107577518) (lf 16107577518)) (node (lf 100949364644900102929432590) (lf 1080980467123880020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 7674593213570546450452) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1810621) (lf 3375473) (lf 1810621) (lf 1810621)) (node (lf 34638576115755) (lf 1080977167783411752) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 1153037514224697382) (lf 974937) (lf 974937)) (node (lf 141303419363505) (lf 7010564478907416199204) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 57727649128487) (lf 13087014964) (lf 57727649128487) (lf 57727649128487)) (node (lf 96111964126363120197550110) (lf 927837189072076846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794719) (lf 1153052361456877678) (lf 794719) (lf 794719)) (node (lf 1153056760913527000) (lf 8707800042780114944038) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 90119) (lf 114852675792889672658419804) (lf 7010609518202224869418) (lf 90119)) (node (lf 102816082649227) (lf 116561319460928) (lf 102816082649227) (lf 102816082649227)) (node (lf 70922862583869) (lf 131948912050228) (lf 70922862583869) (lf 70922862583869)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351))) (node (node (lf 109961364447366) (lf 3326245) (lf 9445669812326908952626) (lf 109961364447366)) (node (lf 97318524477583) (lf 1080947480969347096) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 1080976068271767616) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 7010501416418004992014) (lf 1925227) (lf 1925227))) (node (node (lf 14295441557) (lf 3408207) (lf 9445804952201567518828) (lf 14295441557)) (node (lf 33538661834789) (lf 86869740879902) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 950349690858405902) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 8707709960891962720276) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6510092313) (lf 3383707) (lf 6510092313) (lf 6510092313)) (node (lf 7010609527555859234970) (lf 819749696624312364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002143725928598) (lf 950367285326413872) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 111830139851395719213236274) (lf 8560172045895129923620) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1597579) (lf 141304358887615) (lf 8781713122063677227050) (lf 1597579)) (node (lf 59927477755949) (lf 113262784675918) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115941660810297348) (lf 837769592691966006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 8560054936911655288840) (lf 7852630117) (lf 7852630117))) (node (node (lf 1679533) (lf 3408175) (lf 8560226102284798001212) (lf 1679533)) (node (lf 8781505959783715651750) (lf 837756396002148382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8634004080183119200394) (lf 1144046255204073536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 7010609502809062080526) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12282159239) (lf 3490139) (lf 12282159239) (lf 12282159239)) (node (lf 34638307581975) (lf 4295393320) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178595529) (lf 950352990869733412) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 6494001601647080685604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88255274414894044227608610) (lf 89620801880094) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570810925) (lf 1080958476085887020) (lf 68723570810925) (lf 68723570810925)) (node (lf 614427) (lf 950367286131720252) (lf 614427) (lf 614427)) (node (lf 16443662549) (lf 6494019617145101828134) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074183301) (lf 70927023611969) (lf 9445579739234849751088) (lf 11074183301)) (node (lf 12684992677) (lf 711652308303462424) (lf 12684992677) (lf 12684992677)) (node (lf 6912860231) (lf 100063880413238) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 7010609499510527197192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 927837190347636870) (lf 3359031) (lf 8560172060188781084734) (lf 927837190347636870)) (node (lf 62126769446957) (lf 783713200876404766) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832771277) (lf 1080976068271931468) (lf 14832771277) (lf 14832771277)) (node (lf 132507057823949) (lf 6272631656766815633428) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3309929) (lf 1269899) (lf 1269899)) (node (lf 135802505322675) (lf 131948912050216) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 1071972720797663268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 9445498667844487168036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100617059360903) (lf 95668451147822) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823350956079) (lf 9371783754641110941742) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 1062972121565462608) (lf 2056347) (lf 2056347)) (node (lf 17249001705) (lf 7010609516003201613862) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 9003056039848619868208) (lf 13355835527)) (node (lf 25841409253391) (lf 774702707113295896) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135164195684672269221896) (lf 1080966172667281466) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3408193) (lf 8707908152260916215888) (lf 10134659219)) (node (lf 30240126951443) (lf 900806791725056030) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405666967751) (lf 139646433460320) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 6567833605142233874452) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86441664369572064459407374) (lf 3391859) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550600218) (lf 1144030862041055272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974871) (lf 950362886877184042) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 9002812838871671652388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57727112224777) (lf 139648916504628) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866551) (lf 1080959575597514798) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 9002650693891923230728) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 8781695105466144456742) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114852565098911132447113276) (lf 8707709972986590625834) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 13087014976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362575921) (lf 112156629106740) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 6272640657369000624136) (lf 1990891) (lf 1990891))) (node (node (lf 1171595) (lf 3260711) (lf 7231979464182001549372) (lf 1171595)) (node (lf 131403519221903) (lf 900803494800850968) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 113256140750912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 6936723447322287325198) (lf 7181262891) (lf 7181262891))) (node (node (lf 1237015) (lf 3539279) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 1144001175227432990) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 1004406080526581774) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 9002866873271107174420) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 319523) (lf 3506559) (lf 319523) (lf 319523)) (node (lf 9224218816401005428890) (lf 837764097012875308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 1044957720908464176) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 8707800041680603316260) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 140204310388927) (lf 6936777509209513541680) (lf 2483101701)) (node (lf 97318390292645) (lf 131952334995552) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377215173) (lf 927841584031465526) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 7010555456314998652936) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154370575) (lf 3522863) (lf 9445669817824467091516) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 954849988058611742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625468997) (lf 918844281589432392) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930605) (lf 8707709957593427836942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893333) (lf 3440993) (lf 10268893333) (lf 10268893333)) (node (lf 11437512784544503578646) (lf 100059853537320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360118984) (lf 950357388916310052) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913457) (lf 8560036937906308562980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 94569074278532) (lf 109962102112296) (lf 94569074278532) (lf 94569074278532)) (node (lf 11658900734477227950124) (lf 1144008871808827436) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1810643) (lf 1044951124644003900) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 6567833615037838524454) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1006706695) (lf 70926084087873) (lf 9445588746434104508464) (lf 1006706695)) (node (lf 1433647) (lf 711652312329994264) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 918836583665762362) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 8707709954294892953608) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288457225) (lf 3359035) (lf 9002947961154144174142) (lf 3288457225)) (node (lf 7583703081) (lf 86865713987614) (lf 7583703081) (lf 7583703081)) (node (lf 15906480325) (lf 1144026463994871884) (lf 15906480325) (lf 15906480325)) (node (lf 1080994218402152652) (lf 7010501419716539875348) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12550660251) (lf 3244397) (lf 12550660251) (lf 12550660251)) (node (lf 1499289) (lf 954873077803057192) (lf 1499289) (lf 1499289)) (node (lf 119311307415701) (lf 1153037514090479652) (lf 119311307415701) (lf 119311307415701)) (node (lf 111225898279994892218925104) (lf 7231916400593078714404) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1035927981531652258) (lf 107214061666350) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216705591) (lf 95663954591790) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 1153044114113036368) (lf 6510321741) (lf 6510321741)) (node (lf 17248985305) (lf 8707709970787567370278) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1122313) (lf 3178773) (lf 9445795912016963928112) (lf 1122313)) (node (lf 61026049810447) (lf 83569326587928) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147973) (lf 9372026955618059157562) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 9445669789237164769288) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 8781713142954398154832) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 86867861569566) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717199) (lf 1004393985495842824) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567638062) (lf 9002803822876323872788) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 999903581552459926) (lf 3252619) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001528627387) (lf 131949717749800) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777863) (lf 950373881993625642) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 7674692301558441803812) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 32438747504683) (lf 100066497658934) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015642808479) (lf 1144009971320455214) (lf 105015642808479) (lf 105015642808479)) (node (lf 106390194929471084095537232) (lf 6936642379230459625480) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17114816747) (lf 9445831935316424818726) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634747998) (lf 8707718980185845383210) (lf 1335429)) (node (lf 26941055131685) (lf 13087244352) (lf 26941055131685) (lf 26941055131685)) (node (lf 565315) (lf 116554675683380) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 7674593206973476683784) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3195179) (lf 8781505966376422457404) (lf 11476787339)) (node (lf 105015105904783) (lf 927825092565123096) (lf 105015105904783) (lf 105015105904783)) (node (lf 1663051) (lf 116554675683392) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7674611224670521081870) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3473749) (lf 10268893331) (lf 10268893331)) (node (lf 64325524299797) (lf 95661806960680) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510223437) (lf 950349691261059092) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 9445669795834234535956) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1368227) (lf 89620398997528) (lf 1368227) (lf 1368227)) (node (lf 35738222026797) (lf 954857684640202796) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 1153037514895786032) (lf 14564368537) (lf 14564368537)) (node (lf 68727329415253) (lf 8707908128071660404772) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 9445881518900173848766) (lf 9445534703238575964208) (lf 4630814725)) (node (lf 130303739125925) (lf 139648916504672) (lf 130303739125925) (lf 130303739125925)) (node (lf 117111747289221) (lf 100063880151094) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 8707655911099364409352) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955787) (lf 3326257) (lf 9445777904215524180028) (lf 113810124955787)) (node (lf 35737416622121) (lf 1144001175226744862) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124504285802504266) (lf 954873078608461896) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 8560226076996030562318) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14563877001) (lf 3539297) (lf 14563877001) (lf 14563877001)) (node (lf 12282388631) (lf 900822184887795752) (lf 12282388631) (lf 12282388631)) (node (lf 696403) (lf 950363985986175012) (lf 696403) (lf 696403)) (node (lf 70926084186217) (lf 6494019616045590200356) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1026915284114751620) (lf 139648916504616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244535) (lf 95665833541678) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 1153024867290472508) (lf 1827019) (lf 1827019)) (node (lf 2023607) (lf 8560081975002093977638) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 9445615768031868780592) (lf 2617368583)) (node (lf 61026184060971) (lf 918817891967893528) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486430125394151096454) (lf 102262903406650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 7231979435594699227144) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219407) (lf 3178813) (lf 9445804926912800079934) (lf 5436219407)) (node (lf 11879694508) (lf 6863008537417445982238) (lf 11879694508) (lf 11879694508)) (node (lf 61028331806735) (lf 1144027563506499662) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 9002749779680795328532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1548443) (lf 3211631) (lf 1548443) (lf 1548443)) (node (lf 34638710399019) (lf 927853678659469352) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002018649834406036) (lf 1004399485067329574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 8781442902787499622436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26940786663461) (lf 13086752820) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638307647519) (lf 900815589428756526) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369933) (lf 1153049062921994344) (lf 8389369933) (lf 8389369933)) (node (lf 17248887001) (lf 8560145025396877279270) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 40134926082057) (lf 3522841) (lf 7674692309255023198258) (lf 40134926082057)) (node (lf 91276186993368266130636814) (lf 7379535382582227583000) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013061) (lf 954873077803057216) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145191) (lf 9003074032256896827400) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122309) (lf 3375433) (lf 9445831958406169002064) (lf 46732801122309)) (node (lf 133603213631667) (lf 900806793335734302) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 950362884595482632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 7674647256766074994708) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253977) (lf 3375485) (lf 253977) (lf 253977)) (node (lf 103916399583387) (lf 783720897457799212) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023635) (lf 1071972721200316458) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014928) (lf 9002857874867945439268) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 90068884532266470469812234) (lf 102265520914490) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 860289795624386718) (lf 102258876825652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 942183) (lf 6125057697579801018376) (lf 942183) (lf 942183)) (node (lf 1144052310303654074) (lf 7231916403891613597738) (lf 1144052310303654074) (lf 1144052310303654074)))))) (node (node (node (node (node (lf 90117) (lf 70926889492541) (lf 9445525692740786323498) (lf 90117)) (node (lf 102815948431499) (lf 113260637044800) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371806279240076607646) (lf 113254932676660) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990885) (lf 7010501413119470108680) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3227941) (lf 8707718984583891894322) (lf 900803497552822404)) (node (lf 97318524510351) (lf 927825091357048856) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 927853678659469376) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 6493992582353198022670) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 3457357) (lf 9445804950002544263272) (lf 117108257235091)) (node (lf 1089971177395601554) (lf 954849988864278558) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 1062965519663857672) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 7231970434992514236436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6510092319) (lf 3506557) (lf 6510092319) (lf 6510092319)) (node (lf 138001528610987) (lf 1080958476085526572) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 950362887279837232) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 8781505953182282924068) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597575) (lf 141304358985975) (lf 9445669807928862441514) (lf 1597575)) (node (lf 59927477723179) (lf 109964249792584) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734412161093) (lf 131949717749812) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 6936741458422261956616) (lf 7852597349) (lf 7852597349))) (node (node (lf 1679499) (lf 3457325) (lf 8707746011679214305340) (lf 1679499)) (node (lf 131403384938639) (lf 1080947481775046680) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 8322285632) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 7674638246268285353998) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3424599) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 95665833492520) (lf 1499191) (lf 1499191)) (node (lf 7584096337) (lf 1153044110086504468) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 9445804903823055896596) (lf 1974385) (lf 1974385))) (node (node (lf 24741763391493) (lf 107212987432990) (lf 24741763391493) (lf 24741763391493)) (node (lf 35738221977645) (lf 7527172396562072010796) (lf 35738221977645) (lf 35738221977645)) (node (lf 1007709) (lf 1153037515030003762) (lf 1007709) (lf 1007709)) (node (lf 13724936101522781798452) (lf 9003074047650059616292) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1220741) (lf 70927023841345) (lf 8707709976285125509168) (lf 1220741)) (node (lf 12685025453) (lf 139651063988348) (lf 12685025453) (lf 12685025453)) (node (lf 8412670172895966150788) (lf 954863183003811894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7674647250169005228040) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198828687) (lf 3424565) (lf 9445804925813288452156) (lf 113811198828687)) (node (lf 7583703087) (lf 783713200071098398) (lf 7583703087) (lf 7583703087)) (node (lf 15906480331) (lf 927853679867445324) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873101) (lf 9003074035555431710734) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3959644171) (lf 3178857) (lf 3959644171) (lf 3959644171)) (node (lf 12282290327) (lf 113254932676648) (lf 12282290327) (lf 12282290327)) (node (lf 1728659) (lf 1044957720103157796) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8560054952304818077732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811084653856798556166) (lf 95668450885678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 837765192497971246) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 1153037516237963332) (lf 1728667) (lf 1728667)) (node (lf 17249001717) (lf 7674647266661679644710) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9445669811227397324848) (lf 13355786375)) (node (lf 61027123601455) (lf 1143997876691861528) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259970569) (lf 927843784262795322) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023082331226120) (lf 3211583) (lf 8707908145663846449220) (lf 1225023082331226120)) (node (lf 16107577516) (lf 837756398552432670) (lf 16107577516) (lf 16107577516)) (node (lf 100949364644899552838074382) (lf 1144030862041382996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 6494019607249497178132) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 120958896783508) (lf 3457393) (lf 120958896783508) (lf 120958896783508)) (node (lf 94902964506261946789871642) (lf 113258019799080) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 729111) (lf 950356289807319082) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 7674647265562168016932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 57727112241161) (lf 131954482479156) (lf 57727112241161) (lf 57727112241161)) (node (lf 96114251527134608856891438) (lf 9371873826633658515502) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 778319) (lf 6051171642093026263048) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 8781587019075087368230) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155655) (lf 114852675792889672658419772) (lf 7231970447087142141994) (lf 155655)) (node (lf 129205167055019) (lf 6442975267) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592305) (lf 8322023476) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 8781388844198808289288) (lf 1990887) (lf 1990887))) (node (node (lf 109961364447364) (lf 3162407) (lf 9003074055346641010738) (lf 109961364447364)) (node (lf 131403519221927) (lf 83571205734424) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906121) (lf 112158508154944) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 3440975) (lf 9445831973799331790956) (lf 117108257235077)) (node (lf 33538661834773) (lf 1144001175227203614) (lf 33538661834773) (lf 33538661834773)) (node (lf 62128917192783) (lf 1004392886386851854) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485231) (lf 9002857866071852417044) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 794689) (lf 3408255) (lf 794689) (lf 794689)) (node (lf 9224227824150620029098) (lf 819749698503360556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 950373882396278832) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 8707745998485074772004) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 140204578889967) (lf 9445795908718429044778) (lf 1597587)) (node (lf 59927477723173) (lf 116559172075604) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681115943859833552900) (lf 9371783759039157452854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8781415865796572561416) (lf 7315693637) (lf 7315693637))) (node (node (lf 112161729888388) (lf 3440943) (lf 8707800054874742849596) (lf 112161729888388)) (node (lf 8781442908838841073806) (lf 86865713889310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 139646433460288) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 7231970431693979353102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 116553870114856) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178579145) (lf 1004396186398179364) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 6936723459416915230756) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88255274378863047984037892) (lf 107212987924510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658630518499585720364) (lf 94566322274348) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1007643) (lf 1004410481660166204) (lf 1007643) (lf 1007643)) (node (lf 16443547861) (lf 6936741474914936373286) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221666949) (lf 70926889525345) (lf 7674701315354766327856) (lf 13221666949)) (node (lf 15906218149) (lf 7526983234382605828120) (lf 15906218149) (lf 15906218149)) (node (lf 5302181895) (lf 1144014369366736950) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 7231970428395444469768) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354310794) (lf 3408183) (lf 8560226103384309628990) (lf 927837191354310794)) (node (lf 7583703085) (lf 783713203023888414) (lf 7583703085) (lf 7583703085)) (node (lf 15906513101) (lf 112158508318796) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 6493992585651732906004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1532059) (lf 3342697) (lf 1532059) (lf 1532059)) (node (lf 135801968418983) (lf 8322023464) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 1071979317867429924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926083956785) (lf 6567833613938326896676) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 127005875364007) (lf 107214061436974) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956063) (lf 918829986595995694) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 1099000918584492112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105591) (lf 7231970444888118886438) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 9445777897618454413360) (lf 11208417415)) (node (lf 61026049810471) (lf 783709902341521432) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877768) (lf 102262903668794) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 8707800026287440527368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3522881) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 63225610018867) (lf 918821190502973470) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858267791) (lf 1144046255204171888) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567834702) (lf 6936768486617095995412) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 105014032031887) (lf 3424627) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559987) (lf 131948912312360) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038938879508502) (lf 1004406082405629994) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347153) (lf 9445534696641506197540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57727649128457) (lf 139651063988276) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911243935) (lf 95665833902126) (lf 105015911243935) (lf 105015911243935)) (node (lf 2089183) (lf 9445372551661757775880) (lf 2089183) (lf 2089183)) (node (lf 8523833459) (lf 9445777892120896274470) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1106053) (lf 114852675792886373586534460) (lf 8781496949281563050026) (lf 1106053)) (node (lf 8633913990596238000266) (lf 131952334995520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8657575997) (lf 112158508154932) (lf 8657575997) (lf 8657575997)) (node (lf 1925315) (lf 6494001586253917896712) (lf 1925315) (lf 1925315))) (node (node (lf 1269899) (lf 3326247) (lf 7674701321951836094524) (lf 1269899)) (node (lf 105015105904807) (lf 900803496679899160) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262138234951729288) (lf 1080977167783411776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 7674593210272011567118) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3375445) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412501) (lf 94562295316520) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 1062972117136277518) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407143362735) (lf 9445588731040941719572) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 352291) (lf 3539327) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 900814488306450476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 1062965522348212272) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 8781587017975575740452) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 9445881521099734106334) (lf 8560090987698906873904) (lf 4630585349)) (node (lf 11879686315) (lf 131954482479200) (lf 11879686315) (lf 11879686315)) (node (lf 117111478853765) (lf 954863182198341686) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 7231916385199915925512) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301854223) (lf 3178801) (lf 8707908141265799938108) (lf 5301854223)) (node (lf 1450033) (lf 86867861372958) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 8781496933888400261134) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893321) (lf 3473761) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503480342) (lf 100062001020968) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 131955422773452) (lf 1004400584444756004) (lf 131955422773452) (lf 131955422773452)) (node (lf 70926084202577) (lf 8707610890496253411364) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 125355869642914) (lf 10939531304) (lf 125355869642914) (lf 125355869642914)) (node (lf 12685107373) (lf 819750793317351470) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 1044957721713770556) (lf 1810635) (lf 1810635)) (node (lf 2023667) (lf 6936768496512700645414) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1543577607) (lf 17249067249) (lf 7674728336952530599984) (lf 1543577607)) (node (lf 26941189349415) (lf 837753097467265048) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 954865381221597242) (lf 15503843527) (lf 15503843527)) (node (lf 7986798631) (lf 8781496930589865377800) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435940873) (lf 3391803) (lf 9445669818923978719294) (lf 5435940873)) (node (lf 7583834161) (lf 954849988058710046) (lf 7583834161) (lf 7583834161)) (node (lf 15906611405) (lf 1080977167783559246) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218402152620) (lf 7674584206371291693076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12550627475) (lf 3309933) (lf 12550627475) (lf 12550627475)) (node (lf 1491096) (lf 109957605818408) (lf 1491096) (lf 1491096)) (node (lf 134704470204565) (lf 1153044111160246308) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 7674638258362913259556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035923583015338118) (lf 100066497314868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 34638576082975) (lf 1080959575597252654) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402717) (lf 1062977069569114216) (lf 8389402717) (lf 8389402717)) (node (lf 2105589) (lf 8781496947082539794470) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2751668233) (lf 3277077) (lf 9445804919216218685488) (lf 2751668233)) (node (lf 34637770711055) (lf 819738699360550936) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 1144016568390221882) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 8707908112678497615880) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 3227973) (lf 9003074071839315427408) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 1080950779504230430) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 950352988990685192) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332299202606) (lf 9445525680646158417940) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 999903581552459918) (lf 3449251) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399648939) (lf 1144046255204073512) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023641) (lf 1044951123436044330) (lf 2023641) (lf 2023641)) (node (lf 141303419314353) (lf 8560136017098110894116) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 90067113590792198824411146) (lf 107214598307894) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833775) (lf 100059853537332) (lf 140200551833775) (lf 140200551833775)) (node (lf 843877) (lf 7674512142180183867400) (lf 843877) (lf 843877)) (node (lf 17114816699) (lf 6567833617236861780010) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 9445588743135569625130) (lf 1597573)) (node (lf 33538393350187) (lf 139648916504640) (lf 33538393350187) (lf 33538393350187)) (node (lf 1614019) (lf 116556554731572) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 8560036922513145774088) (lf 1597603) (lf 1597603))) (node (node (lf 13624270987) (lf 3244331) (lf 9002866895261339729980) (lf 13624270987)) (node (lf 131404458746027) (lf 954846690329395224) (lf 131404458746027) (lf 131404458746027)) (node (lf 5302231115) (lf 1080980466318344256) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 8707628892800135020558) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3490133) (lf 10671562903) (lf 10671562903)) (node (lf 64324987297813) (lf 918829986595848232) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 950352989795991572) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 9003056024455457079316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1400995) (lf 107212585041944) (lf 1400995) (lf 1400995)) (node (lf 68723839311931) (lf 94564442964012) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777865) (lf 1153044111965552688) (lf 1777865) (lf 1777865)) (node (lf 68727329415221) (lf 8781695104366632828964) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1122437) (lf 9408965512754617893054) (lf 7010609521500759752752) (lf 1122437)) (node (lf 12684992683) (lf 139651063988320) (lf 12684992683) (lf 12684992683)) (node (lf 8412670172896167502018) (lf 1144014369366474806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 8781442887394336833544) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697611) (lf 3162419) (lf 8781713131959281877052) (lf 113811198697611)) (node (lf 3288719401) (lf 774706000816341022) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285802504260) (lf 1080973869248675912) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016824881924623630630988) (lf 8707800029585975410702) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 972861642219094152) (lf 3162467) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16577388723) (lf 102261024309288) (lf 16577388723) (lf 16577388723)) (node (lf 942163) (lf 1004407181514620964) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 6567806592340562624548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368103) (lf 94568939257900) (lf 1368103) (lf 1368103)) (node (lf 35738356244527) (lf 1144009971319865390) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056415) (lf 1153037515701092412) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 8707655927592038826022) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 8560226095687728234544) (lf 4765048839)) (node (lf 34637904994343) (lf 927825091356852248) (lf 34637904994343) (lf 34637904994343)) (node (lf 1646665) (lf 1144016568389730362) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7674701293364533772296) (lf 15638257863) (lf 15638257863))) (node (node (lf 401417) (lf 3195197) (lf 9445831948510564352062) (lf 401417)) (node (lf 131953275027628) (lf 819741997895434270) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929465414) (lf 1080980466318442580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 9445471637450629873684) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1548437) (lf 3244399) (lf 1548437) (lf 1548437)) (node (lf 33539064487979) (lf 112156629106728) (lf 33539064487979) (lf 33539064487979)) (node (lf 9002984002601856041108) (lf 950362886608748582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 9002803831672416895012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 22542605918217) (lf 6442876963) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672815) (lf 918829987938271278) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 1071986467847127148) (lf 14832804045) (lf 14832804045)) (node (lf 2105577) (lf 8707718977986822127654) (lf 2105577) (lf 2105577)))) (node (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 8560136024794692288562) (lf 79791760605869319544422404)) (node (lf 91277957943850287122169894) (lf 837753100017549336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 109957605818432) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 9445795890026731372552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182836929063844724740) (lf 3408201) (lf 8781713156148537688168) (lf 10182836929063844724740)) (node (lf 133602945163411) (lf 918821191845249054) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125265038) (lf 950373879711924232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090799) (lf 8707664924895688933396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4362330137) (lf 3391869) (lf 4362330137) (lf 4362330137)) (node (lf 138001394393259) (lf 783720899605282860) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728663) (lf 1098994318964588586) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 9445579732637779984420) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 90068884532267569981440010) (lf 107214866743354) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1144019321196298414) (lf 954865381221548084) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 942187) (lf 6272631650169745866760) (lf 942187) (lf 942187)) (node (lf 70926889607277) (lf 7674638261661448142890) (lf 70926889607277) (lf 70926889607277)))))) (node (node (node (node (node (lf 155653) (lf 70926889361469) (lf 8707664936990316838954) (lf 155653)) (node (lf 129205167038635) (lf 113262784528448) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356260913) (lf 116553870213172) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 7674584199774221926408) (lf 1876163) (lf 1876163))) (node (node (lf 109960357789828) (lf 3260709) (lf 9002866889763781591090) (lf 109960357789828)) (node (lf 131403519221931) (lf 954846689523925016) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668971721) (lf 954875276826345536) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145161) (lf 6567779558648170446862) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295408787) (lf 3490125) (lf 9445831971600308535400) (lf 14295408787)) (node (lf 1089973376418857106) (lf 954849990743326750) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436465229) (lf 1153037512211431432) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735727) (lf 7674692292762348781588) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 532505) (lf 3539325) (lf 532505) (lf 532505)) (node (lf 102816351084699) (lf 94566321913900) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 846773493344731184) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 9002866882067200196644) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 141304358985967) (lf 8707908131370195288106) (lf 1204363)) (node (lf 33538393350181) (lf 112161125564492) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734412128261) (lf 139646433460276) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 7010528434717234380808) (lf 7047258181) (lf 7047258181))) (node (node (lf 1417349) (lf 3522861) (lf 8781532987974186729532) (lf 1417349)) (node (lf 131404458745999) (lf 1143997876692549656) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772278987) (lf 139646433230912) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 9002803819577788989454) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 3359067) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 1144009971319816232) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 950350791846445092) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 9445831925420820168724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 55528357437477) (lf 89620801650718) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 918828888426643500) (lf 68723839311925) (lf 68723839311925)) (node (lf 761883) (lf 1153044112099770418) (lf 761883) (lf 761883)) (node (lf 112434676543674628493180980) (lf 9445795905419894161444) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1351813) (lf 70927023743073) (lf 8781496952580097933360) (lf 1351813)) (node (lf 130304812916909) (lf 711652306692849688) (lf 130304812916909) (lf 130304812916909)) (node (lf 1630279) (lf 954863184882860086) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9002812823478508863496) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 3506485) (lf 9445831947411052724284) (lf 783713206178758790)) (node (lf 3288703017) (lf 6715398556030482104350) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323589) (lf 8855365009061525962828) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 9445795893325266255886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302683) (lf 3211625) (lf 1302683) (lf 1302683)) (node (lf 16577388711) (lf 116553870213160) (lf 16577388711) (lf 16577388711)) (node (lf 1744981) (lf 1062965521542905892) (lf 1744981) (lf 1744981)) (node (lf 70926084153425) (lf 8707628904894762926116) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88859811120682653817520134) (lf 107214061174830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 837765194645454894) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 1153044113307729988) (lf 2056395) (lf 2056395)) (node (lf 16577896681) (lf 9002812839971183280166) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8707908134668730171440) (lf 10134610055)) (node (lf 61026184060943) (lf 774702703086764056) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874249) (lf 927843786141843514) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9002893888271801679880) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3350935) (lf 9003056050843736145988) (lf 1204243)) (node (lf 1466419) (lf 8855274911780210950174) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 131949717749856) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438324303) (lf 8707628896098669903892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 116554675683368) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974919) (lf 1004399485335765034) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 8560090981101837107236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26940786647049) (lf 10939760692) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911309487) (lf 954858784957300782) (lf 105015911309487) (lf 105015911309487)) (node (lf 1040479) (lf 6936615357632695353352) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 9002947947960004640806) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 155659) (lf 114852675792889672658288700) (lf 7674692304856976687146) (lf 155659)) (node (lf 6862972516324592599178) (lf 10939531328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 70922862583857) (lf 139646432968756) (lf 70922862583857) (lf 70922862583857)) (node (lf 1892547) (lf 9002749773083725561864) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3211559) (lf 9003083062545895768114) (lf 1138699)) (node (lf 105015240155279) (lf 1143997876692058136) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769540) (lf 1144026463994478656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 8707601871202370748430) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408773) (lf 3457359) (lf 9445831974898843418734) (lf 14295408773)) (node (lf 64325524299827) (lf 1080950780309930014) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223439) (lf 950352989393338382) (lf 6510223439) (lf 6510223439)) (node (lf 131407411798191) (lf 9445579723841686962196) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1297089473536049176) (lf 3441023) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9224227824150620029082) (lf 837764092986343468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 1004417077924724784) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 9445615761434799013924) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7158066364012550996100) (lf 140204578889919) (lf 9445804915917683802154) (lf 7158066364012550996100)) (node (lf 11068316686594672508964) (lf 116554675683395) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 117111747322053) (lf 900819985864589366) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9445498652451324379144) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3457327) (lf 8781587031169715273788) (lf 1171471)) (node (lf 8781505959783715651726) (lf 900806791724859422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 7600977402648716738632) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564993069) (lf 7674692289463813898254) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1677893641) (lf 3375457) (lf 1677893641) (lf 1677893641)) (node (lf 11437260579116744491030) (lf 6442876968) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1080978823360118984) (lf 950356289404665892) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202601) (lf 7010510435711887654948) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88255274414891845003001860) (lf 10939269160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95509714830349899919687724) (lf 1144008871808598060) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 104576584825608356753915930) (lf 950373883201585212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134706416615636) (lf 8560054953404329705510) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221798021) (lf 70926889525313) (lf 8707718983484380266544) (lf 13221798021)) (node (lf 15906349229) (lf 7822131139562495524888) (lf 15906349229) (lf 15906349229)) (node (lf 13893181639) (lf 1144014369366966326) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 7674692286165279014920) (lf 7449944167) (lf 7449944167))) (node (node (lf 927837191354310790) (lf 3424567) (lf 8707800055974254477374) (lf 927837191354310790)) (node (lf 4362477609) (lf 783713204902936606) (lf 4362477609) (lf 4362477609)) (node (lf 130306960629957) (lf 1144026463994642508) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 6567779561946705330196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671579283) (lf 3178861) (lf 10671579283) (lf 10671579283)) (node (lf 105015642742935) (lf 139646432968744) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1098994318561935396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991998988336) (lf 6936768495413189017636) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 127005338427527) (lf 1080971124630487086) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576148527) (lf 927837185984954414) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1153035862406750288) (lf 1810525) (lf 1810525)) (node (lf 2023657) (lf 7674692302657953431590) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 8781713125362212110384) (lf 13356032135)) (node (lf 34637770743823) (lf 783709904489005080) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485861384) (lf 1144016568389992506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040712) (lf 8781587002582412951560) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 3547567) (lf 9003056057440805912656) (lf 12013723795)) (node (lf 63225878470707) (lf 927828389891932190) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967695) (lf 950349690455752712) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567834670) (lf 7674638249566820237332) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 105014031999119) (lf 3228021) (lf 105014031999119) (lf 105014031999119)) (node (lf 105016045559979) (lf 8322285608) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777875) (lf 950363986388828202) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 7010609514903689986084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10920940892388331913224) (lf 100066497396790) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 140200551866543) (lf 1144009971320225838) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826975) (lf 6051198663690790535176) (lf 1826975) (lf 1826975)) (node (lf 8523833403) (lf 9003074048749571244070) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 9002857878166480322602) (lf 1138821)) (node (lf 8633913991695749628042) (lf 131954482479168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8657575985) (lf 113256140750900) (lf 8657575985) (lf 8657575985)) (node (lf 1925283) (lf 6936723444023752441864) (lf 1925283) (lf 1925283))) (node (node (lf 1400971) (lf 3375401) (lf 8560145037491505184828) (lf 1400971)) (node (lf 96218744414351) (lf 918817893310365720) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 113258019799104) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 9445480641351349747726) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3391829) (lf 3691241495) (lf 3691241495)) (node (lf 33538661720085) (lf 94564442800168) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448841) (lf 1153037512614084622) (lf 5436448841) (lf 5436448841)) (node (lf 140203773255855) (lf 9445615752638705991700) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 417827) (lf 89620398735384) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 918828887084367916) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1062972119417978928) (lf 14564368585) (lf 14564368585)) (node (lf 9224480056519836713138) (lf 9002947946860493013028) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 9445881521099733975230) (lf 8707664940288851722288) (lf 2483200005)) (node (lf 130304007577771) (lf 10939760736) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907571875973) (lf 100062001102902) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 7674638242969750470664) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301985295) (lf 3211569) (lf 8781695117560772362300) (lf 5301985295)) (node (lf 35737416622125) (lf 1080950779504033822) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249052440094493458500) (lf 918844283468480584) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68726792429645) (lf 9445579720543152078862) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876937) (lf 3490145) (lf 10268876937) (lf 10268876937)) (node (lf 12819292339) (lf 1144014369366392872) (lf 12819292339) (lf 12819292339)) (node (lf 131955422773448) (lf 950362886474530852) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926084202545) (lf 8781397866791225835556) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1026915284114751620) (lf 13087014952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685099180) (lf 95661807009838) (lf 12685099180) (lf 12685099180)) (node (lf 2056413) (lf 1062965523153518652) (lf 2056413) (lf 2056413)) (node (lf 2089207) (lf 7010555472807673069606) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617319431) (lf 17249059056) (lf 8560172052492199690288) (lf 2617319431)) (node (lf 34637904994347) (lf 83567179005976) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 102261024358458) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 9002857859474782650376) (lf 6912794663) (lf 6912794663))) (node (node (lf 401423) (lf 3440955) (lf 9445777905315035807806) (lf 401423)) (node (lf 91882494649641645491191848) (lf 86867861471262) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8707854109071898132676) (lf 113258019946574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 8560027921910960783380) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12550627467) (lf 3342701) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 109959484866600) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 950352991003951142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 8560081973902582349860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1035927981061849222) (lf 107214597963828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216705583) (lf 95665833639982) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 1071984268823871592) (lf 6241820749) (lf 6241820749)) (node (lf 2007273) (lf 9002857875967457067046) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4899151881) (lf 3293461) (lf 9445831940813982957616) (lf 4899151881)) (node (lf 61027123585063) (lf 819738701508034584) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614601) (lf 918844280247222336) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960348811304) (lf 8781695088973470040072) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46732801122323) (lf 3293509) (lf 9445795929609149972560) (lf 46732801122323)) (node (lf 92487031319405306755432466) (lf 86869740617758) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 950356287525617672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361574202983892762670) (lf 6936777493816350752788) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 999903581552427150) (lf 3187075) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399648923) (lf 139646433460264) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777815) (lf 1062965521945559082) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 8707709969688055742500) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 90068884532267570048622626) (lf 102265520652346) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551833759) (lf 100062001020980) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 9002677715489687502856) (lf 876645) (lf 876645)) (node (lf 16846315707) (lf 6936768498711723900970) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138823) (lf 115457138711704186097745982) (lf 8560226092389193351210) (lf 1138823)) (node (lf 59926672416811) (lf 139651063988288) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630403) (lf 131948912312372) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8781397851398063046664) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3260715) (lf 9445588753031174275132) (lf 11476885643)) (node (lf 131403384971407) (lf 1080947480969609240) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167996939) (lf 116556554731584) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 9445498655749859262478) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893319) (lf 3539285) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950764785700) (lf 927837185984806952) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 62128917192777) (lf 950357387842568212) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762365821102) (lf 9445777882225291624468) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1466531) (lf 107212987236382) (lf 1466531) (lf 1466531)) (node (lf 33539064504365) (lf 1080958476085624876) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564270233) (lf 950362887414054962) (lf 14564270233) (lf 14564270233)) (node (lf 64329148440629) (lf 9003056033251550101540) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 7231970450385677025328) (lf 10000343173)) (node (lf 130304812884139) (lf 131952335093872) (lf 130304812884139) (lf 130304812884139)) (node (lf 7822338331541218279556) (lf 900819987475267638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 9002803816279254106120) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3195187) (lf 9003074060844199149628) (lf 96217938911367)) (node (lf 62125695688745) (lf 774706001621647390) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432139) (lf 109959485063240) (lf 14027432139) (lf 14027432139)) (node (lf 110016824881924623630630956) (lf 8781587005880947834894) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080595987) (lf 3195235) (lf 2080595987) (lf 2080595987)) (node (lf 12819292327) (lf 1144016568389681192) (lf 12819292327) (lf 12819292327)) (node (lf 1745107) (lf 950373881590972452) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 6936741473815424745508) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30239724216359) (lf 107213926957100) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244511) (lf 6863008546213539004462) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 1153024867290570812) (lf 1826971) (lf 1826971)) (node (lf 16577880247) (lf 9002803832771928522790) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 8707800048277673082928) (lf 9597689991)) (node (lf 26941189316623) (lf 954846689523728408) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453701) (lf 900822186498523194) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 8560145008904202862600) (lf 15638257831) (lf 15638257831))) (node (node (lf 663561) (lf 3244349) (lf 8707800059272789360708) (lf 663561)) (node (lf 131953275027628) (lf 819742000042917918) (lf 131953275027628) (lf 131953275027628)) (node (lf 100948774286038799349235726) (lf 116556554829908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999))) (node (node (lf 1810581) (lf 3285391) (lf 1810581) (lf 1810581)) (node (lf 33539064422427) (lf 1080976068271767592) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003002017000365523092) (lf 1004406082137194534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 9445525689442251440164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 57727112241189) (lf 10939531316) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672799) (lf 8855355985369596788782) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 1153051261139943532) (lf 1810645) (lf 1810645)) (node (lf 2105561) (lf 9002893904764476096550) (lf 2105561) (lf 2105561)))) (node (node (node (lf 110511187370119) (lf 3178785) (lf 9002857882564526833714) (lf 110511187370119)) (node (lf 91277957943850287122137102) (lf 837753101896597528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455598217) (lf 1080973869248479296) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 9445831918823750402056) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645083369476) (lf 3424585) (lf 9003074085033454960744) (lf 10182981059645083369476)) (node (lf 133603213598867) (lf 927828391100006430) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 9002812830075578630164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6509813785) (lf 3416479) (lf 6509813785) (lf 6509813785)) (node (lf 105015911276715) (lf 783720901484331052) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 1153037514493132842) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 7674701308757696561188) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102816082665643) (lf 102265521143866) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196298398) (lf 102261024309300) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 106994141370981130044981282) (lf 6493992579054663139336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889607229) (lf 8560081977201117233194) (lf 70926889607229) (lf 70926889607229)))))) (node (node (node (node (node (lf 548869) (lf 68727329366077) (lf 9445534699940041080874) (lf 548869)) (node (lf 129204227498123) (lf 116559171977280) (lf 129204227498123) (lf 129204227498123)) (node (lf 4362592317) (lf 6442975284) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3309861) (lf 9445588747533616136242) (lf 900803497552822404)) (node (lf 105015240155303) (lf 83569326686232) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013001) (lf 112156629106752) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 6936714440123032567822) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268876933) (lf 3359055) (lf 9003083094431732973676) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 1080950779504492574) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1153044109281198088) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191861423) (lf 8560136008302017871892) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 794649) (lf 3359103) (lf 794649) (lf 794649)) (node (lf 138001260109995) (lf 819749694476828716) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 1004406082808283184) (lf 2023575) (lf 2023575)) (node (lf 7852679219) (lf 9445588739837034741796) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335435) (lf 141304358985919) (lf 9445777894319919530026) (lf 1335435)) (node (lf 59926672416805) (lf 112163273048140) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 837769590544482358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 7674611221371986198536) (lf 7047258149) (lf 7047258149))) (node (node (lf 1679493) (lf 3359023) (lf 9445615774628938547260) (lf 1679493)) (node (lf 7010555477762724118670) (lf 86864908582942) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197963) (lf 131949717749824) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 9445525677347623534606) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 3391835) (lf 12282224791) (lf 12282224791)) (node (lf 30239992635415) (lf 102258474123304) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178595533) (lf 1004393987374891044) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202605) (lf 6272640672762163413028) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88253503491431971867082756) (lf 107212987695134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311917) (lf 927836087681400876) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007691) (lf 1004407183125233724) (lf 1007691) (lf 1007691)) (node (lf 13724936101521842143284) (lf 9445831934216913190948) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1613957) (lf 70927023743041) (lf 9002857881465015205936) (lf 1613957)) (node (lf 15906250925) (lf 6862900447727854010392) (lf 15906250925) (lf 15906250925)) (node (lf 5302198343) (lf 1080963973644025910) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 9445534681248343408648) (lf 15369543845) (lf 15369543845))) (node (node (lf 927828394254614662) (lf 3522869) (lf 7674728344649111994430) (lf 927828394254614662)) (node (lf 4362477613) (lf 6862972508620426952734) (lf 4362477613) (lf 4362477613)) (node (lf 14027432133) (lf 954875277631717452) (lf 14027432133) (lf 14027432133)) (node (lf 130307900154029) (lf 9445831922122285285390) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269907) (lf 3228009) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 6442975272) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1062972118612672548) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153393) (lf 8781415881189735350308) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88859811120685952352403462) (lf 918829992434565166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356146207) (lf 837765196524503086) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 1062965524495695952) (lf 1663131) (lf 1663131)) (node (lf 2023669) (lf 9445534697741017825318) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 8781695110963702595632) (lf 11208351879)) (node (lf 34637770743847) (lf 774702705234247704) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877828) (lf 954865382027067450) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 9445615746041636225032) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3375425) (lf 9445831951809099235396) (lf 3422724115)) (node (lf 32439284441139) (lf 9371783745845017919518) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 1144046255204073568) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438291535) (lf 9445498659048394145812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 4228112399) (lf 3506545) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665754) (lf 1080980466318344232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 950357389318963242) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 8707664933691781955620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 57727649128485) (lf 13087244340) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911309471) (lf 8855392014166615818286) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271)) (node (lf 8389615731) (lf 9445669805729839185958) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 548883) (lf 114852675792889672121417788) (lf 8560136020396645777450) (lf 548883)) (node (lf 8633913991695816810658) (lf 6442999872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8657575999) (lf 109957605818420) (lf 8657575999) (lf 8657575999)) (node (lf 1892515) (lf 9445471630853560107016) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3227943) (lf 9445831941913494585394) (lf 2885804043)) (node (lf 131404458762415) (lf 7822320290746845429784) (lf 131404458762415) (lf 131404458762415)) (node (lf 7969930299079227113608) (lf 954876376337989696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 9445471634152094990350) (lf 7449960491) (lf 7449960491))) (node (node (lf 954846693886673028) (lf 3490127) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 29140480991253) (lf 9372026940224896368670) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965263) (lf 950362884998135822) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 7674701299961603538964) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 303139) (lf 3473791) (lf 303139) (lf 303139)) (node (lf 9224227824150619963546) (lf 837764095133827116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385241) (lf 1044951123838697520) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 8560226089090658467876) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 140204578824383) (lf 9445831937515448074282) (lf 1089541)) (node (lf 11068532865974057410596) (lf 116561319559252) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 125907840344261) (lf 918834384642506806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 6936768480020026228744) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723143) (lf 3506479) (lf 9002947960054632546364) (lf 5301723143)) (node (lf 8781505959783715618958) (lf 927828389891735582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 7822338331533634011208) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 8560136005003482988558) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573011789929414664) (lf 3408225) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 8321925160) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912791199944) (lf 1004399484933111844) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856913489) (lf 7674593222366639472676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88255274414894044026257412) (lf 13086752808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900736126696767532) (lf 1080958476891324460) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1827037) (lf 1004417078730031164) (lf 1827037) (lf 1827037)) (node (lf 8523800691) (lf 9445498668943998795814) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1105927) (lf 70926889394241) (lf 8781505959779352690736) (lf 1105927)) (node (lf 8707709976289488486564) (lf 711652310450946072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 900822184887844922) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 8560136001704948105224) (lf 7047274535) (lf 7047274535))) (node (node (lf 122889) (lf 3522871) (lf 8781587032269226901566) (lf 122889)) (node (lf 62126769446953) (lf 9371729702649489375262) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832738501) (lf 1080976069077368908) (lf 14832738501) (lf 14832738501)) (node (lf 130307497500845) (lf 6936714443421567451156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671579275) (lf 3195245) (lf 10671579275) (lf 10671579275)) (node (lf 9076653868811560468630) (lf 918844280247222312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 1099000915631702052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279995991730552880) (lf 7010555471708161441828) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 819750800901554310) (lf 95668451377198) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638576148511) (lf 954858784151830574) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1153035862406848592) (lf 6510321749) (lf 6510321749)) (node (lf 17248985321) (lf 8560136018197622521894) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 9003074054247129382960) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 83567179104280) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455614661) (lf 1080966173472718906) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040680) (lf 9002947931467330224136) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013756563) (lf 3178821) (lf 9445777915210640457808) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 954849988058808350) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 1004392885984198664) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 8707655917696434176020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 999886538786652302) (lf 3277173) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105016045559963) (lf 139646433230888) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827033) (lf 950367284923760682) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 7231970443788607258660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1400875) (lf 107214598045750) (lf 1400875) (lf 1400875)) (node (lf 140200551866527) (lf 1080959576402952238) (lf 140200551866527) (lf 140200551866527)) (node (lf 8657838161) (lf 6567707497755597504520) (lf 8657838161) (lf 8657838161)) (node (lf 17114816755) (lf 9445795906519405789222) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204357) (lf 70927023726655) (lf 9445579735936314867754) (lf 1204357)) (node (lf 1417261) (lf 10939760704) (lf 1417261) (lf 1417261)) (node (lf 11806492703664705601584) (lf 113258019799092) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990851) (lf 7010510420318724866056) (lf 1990851) (lf 1990851))) (node (node (lf 1663115) (lf 3162411) (lf 8707718990081450033212) (lf 1663115)) (node (lf 131403384971431) (lf 8855355973274968883224) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 1144027563506122816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 6936741461720796839950) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175943) (lf 3424597) (lf 3691175943) (lf 3691175943)) (node (lf 64325524299813) (lf 95661001654312) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192781) (lf 1153044109683851278) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017742) (lf 9002947938064399990804) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1351843) (lf 107212584779800) (lf 1351843) (lf 1351843)) (node (lf 35738222026805) (lf 927836086473326636) (lf 35738222026805) (lf 35738222026805)) (node (lf 1777877) (lf 1098994319367241776) (lf 1777877) (lf 1777877)) (node (lf 2007157) (lf 9445669804630327558180) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 9445881521099197104318) (lf 9002812845468741419056) (lf 4630683653)) (node (lf 11611234469) (lf 13087244384) (lf 11611234469) (lf 11611234469)) (node (lf 125908377247941) (lf 1080963973643763766) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 8560081958509419560968) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3244337) (lf 9003056046445689634876) (lf 96217938911371)) (node (lf 3288719405) (lf 86869740421150) (lf 3288719405) (lf 3288719405)) (node (lf 12249124497688531386436) (lf 8855365006862502707272) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 59930162339885) (lf 9445588727742406836238) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14563877013) (lf 3514795) (lf 14563877013) (lf 14563877013)) (node (lf 12282388647) (lf 102258876825640) (lf 12282388647) (lf 12282388647)) (node (lf 131955422757064) (lf 1004406082002976804) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856716849) (lf 9445480653445977653284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 125355399856260) (lf 13087244328) (lf 125355399856260) (lf 125355399856260)) (node (lf 1564735) (lf 95663954493486) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1062972120223285308) (lf 1810587) (lf 1810587)) (node (lf 2023655) (lf 7674638259462424887334) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 8707746005082144538672) (lf 4764803079)) (node (lf 26941189349391) (lf 900803493189976088) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503777927) (lf 1080966172667019322) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 9445579717244617195528) (lf 16040927463) (lf 16040927463))) (node (node (lf 663567) (lf 3522875) (lf 9445795919713545322558) (lf 663567)) (node (lf 132503030849709) (lf 1144001175226843166) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 1144027563506270286) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 8707601874500905631764) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1269909) (lf 3162479) (lf 1269909) (lf 1269909)) (node (lf 34638710399027) (lf 1144024264971190312) (lf 34638710399027) (lf 34638710399027)) (node (lf 8117540287063797563540) (lf 950356289538883622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 8707655926492527198244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8486322024707295297670) (lf 10939269172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 1144009971319963694) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 1153049062116687976) (lf 8389369941) (lf 8389369941)) (node (lf 2007257) (lf 9445579733737291612198) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4899282953) (lf 3408153) (lf 7010609522600271380530) (lf 4899282953)) (node (lf 61026049777679) (lf 837753097870065688) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 927851479636181056) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 9445777875628221857800) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46732801155093) (lf 3342661) (lf 9445804936808404729936) (lf 46732801155093)) (node (lf 102816619585683) (lf 1144001175226941470) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 1004399483054063624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 7010564470111323176980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140077751713934) (lf 3219847) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393267) (lf 783720896652492844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728711) (lf 1062972119015325738) (lf 1728711) (lf 1728711)) (node (lf 141303419117745) (lf 8781496945983028166692) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 90068884478223274941366282) (lf 107214866481210) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551768223) (lf 100063880069172) (lf 140200551768223) (lf 140200551768223)) (node (lf 876647) (lf 9445399573259522048008) (lf 876647) (lf 876647)) (node (lf 16846250171) (lf 7010555475006696325162) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204359) (lf 115457138711701987074490430) (lf 8707800044979138199594) (lf 1204359)) (node (lf 33538124898341) (lf 918844286085726280) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663171) (lf 8322285620) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9445480638052814864392) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3326251) (lf 7674728343549600366652) (lf 13624500363)) (node (lf 105015105872015) (lf 83571205996568) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181295691) (lf 1144030862041055296) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 6936768483318561112078) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282175639) (lf 3359063) (lf 12282175639) (lf 12282175639)) (node (lf 11363716799950764785684) (lf 95663954444328) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510223433) (lf 950362885400789012) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762097385646) (lf 9003074038853966594068) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1351717) (lf 107212987334686) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 94566322012204) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777817) (lf 950373882530496562) (lf 1777817) (lf 1777817)) (node (lf 68727329300565) (lf 9445777891021384646692) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11074084997) (lf 70927023841393) (lf 7674692308155511570480) (lf 11074084997)) (node (lf 15906218155) (lf 131954482577520) (lf 15906218155) (lf 15906218155)) (node (lf 8412634141899923931268) (lf 918834385984782390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 9445525674049088651272) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955783) (lf 3227955) (lf 9445795918614033694780) (lf 113810124955783)) (node (lf 4362477615) (lf 774706003769131038) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 1144024264971386952) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 9445669792535699652622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2080595979) (lf 3228003) (lf 2080595979) (lf 2080595979)) (node (lf 12819292311) (lf 109955995140136) (lf 12819292311) (lf 12819292311)) (node (lf 1728707) (lf 1004417077119418404) (lf 1728707) (lf 1728707)) (node (lf 70926084186193) (lf 7010528450110397169700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88858040197222780681601030) (lf 94568939520044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 819750793988456494) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1153044112770859068) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 9445525690541763067942) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 8781587024572645507120) (lf 10134560903)) (node (lf 61026184060967) (lf 83569326489624) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 900822188377571386) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 8781505937789120135176) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219401) (lf 3277117) (lf 9002947964452679057476) (lf 5436219401)) (node (lf 131953275027628) (lf 9371765731446508404766) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929465358) (lf 1144030862041153620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 6936723450620822208532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14832607381) (lf 3342703) (lf 14832607381) (lf 14832607381)) (node (lf 67624059232299) (lf 113256140750888) (lf 67624059232299) (lf 67624059232299)) (node (lf 729159) (lf 1044957720237375526) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 6936777502612443775012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 26940786663433) (lf 6442999860) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216607263) (lf 927837187193028654) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810637) (lf 1153051261945249900) (lf 1810637) (lf 1810637)) (node (lf 1908953) (lf 8560226090190170095654) (lf 1908953) (lf 1908953)))) (node (node (node (lf 110511187370117) (lf 3178789) (lf 9445579740334361378866) (lf 110511187370117)) (node (lf 97318524510375) (lf 900803493190172696) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906181) (lf 109959484866624) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145189) (lf 6936642382528994508814) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645284720644) (lf 3375437) (lf 9445795942803289505896) (lf 10182981059645284720644)) (node (lf 837769598262853778) (lf 927828392979054622) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 1044951121154342920) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 9445534687845413175316) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 532511) (lf 3441021) (lf 532511) (lf 532511)) (node (lf 138001528610995) (lf 94562295382060) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023647) (lf 950357389721616432) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 8560145024297365651492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 96218878664843) (lf 109962102112320) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019321196232862) (lf 109955995140148) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892581) (lf 6567779555349635563528) (lf 1892581) (lf 1892581)) (node (lf 70926889558125) (lf 8707655929791062081578) (lf 70926889558125) (lf 70926889558125)))))))
set_option maxRecDepth 524288 in
private def p41059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b542028b27034d2a9e0d98e0501d637cc01a88971116386471a818f0bea17dc0e081c3001201646f38aa706aa2c5c713837d06e6396c7268ed5044a10140d68b27910625c446e83aa962f063c10c81f2954f1a240d98e0501d637cc07680ef004a067467e83010f1e39bc18d92251cd62c5c59392291c4e1a3c73682a51cb60f3c0b88aa6a44b1a243469225042a389a914c23f0425489e39186d0a44b1a343458e27053a39b2911c1b31c0a063c19183371c3207640e05221803e0bfa90fc33901da0c0a90ec5950b11486e3c892198fbe162290bc6370d0d48568a78686a4271d4c34352118faa39ba904d2091cc5483e03681d4a41b0cdc0cc878f0f8e0c0c00f80ed03aa482e3328588a41306cc702830f062237cc737920780964502902c199036638147268ed506120c5c7218e6f066e1e3c8885203812203124a3c971128d480634986d282ab05540a9802ca3ff064c4458897038600240fb51fd9136216c06651fb8d1e39b28fcc29500ce084430481d6a3ef098c16a51f58f1e39ba8f9c6410da547c634f819701320a7411b8210a3d747ac73751ef82da03128f6ce6b23d7201c1d851e9832209440e081c3064a016472d82991bcd479e32687310cdd479635085caa3c725c44a851e1842e463a8efc0d51bcd47762a285471cc6476e20d91d989a2110a8ebc4190c5e151c21544cd899a12fc2e541b3808a06ca43cc975117521964328878a3a320a41fd47a58f4a12ac8e841b7832e18ec0db41b3836239348dd8e6f0366466c71a8197036e18ec3208e691cd6201c8eb877d165e078470c8c0b057210145dc82a11cb5475e8dd8e6f036239347358807233638d439e81b31845475632091d3832e06da3ecc65d03aa01ac03687d90f9216228e8c5450a8e110c73151cf80d216228e6c41b0885472e0368588a393195c34351c792ba25ba0d8c197008a09240d851c580ce074a8e1c977116946fe04c871ea373073c0e8801d0c1208528d1c197237146863e98e70836745d48d181b3032e08dc71391bf1c8646841aa83591cb60cd418082ff0f1e03ac73783191be547060759176a37f08dc71391a303660d6c8d0486190c225528d5c9751115468e0c991991c4d18a60cb8628a33308dc8ba41b3832e06cc314c217233106ce0cb86290c82092c0d948578faa39a2314c197237246ec7379175046e389c7358629233638d40cb86030c7639a439e82491c9a0c3418c88071c8637cc8959111129a46ac42b8897234546f60cb804d0c8e06da8ddc1970c8a46e602281b6a36f070c02c8de6a34b469444551b59c9a46ce0ad8df290b7216c44744f3883a01a4279866108b1459e8b38e26a3631a340fa51af8da246b634a86970b95468e10b91a2a357389c71a915704aa0d1c72d51a9911625d445951a790b6251c337487586e621d28d2c857128619ba8d1c1f50d1a092c73551a1849239328cfc88d230325dc44c41b5832e09fc8ce81b50bfe18048c0519d802600540e986090421466e1209174a33301140d8519781ce0bba8b0c26722c2389a8cac14b07194586128827504e645828c9c645231d06e60cb81b8a3231914120918f832e01140dc518d88360134323843ea317106c0268647088121d634c821290bf217c43a5189832e18ec0d9518792ea225a8c2c88d12ee22f28c1c15b1c9946060e9801d042145fe00f8451021e167424a517d8b2a45ee2ee8558a2f325c447951778f1e0c128bac04522e145ce140820ca2e3065c0d8513f832e013489f516f92a245b64b88882a2d718b401a81aea2d31a8c04f8212a2cf0dcc72651659be6381476a830f1c860dcc1da516390b624fc2fe51619bce39b404c915f8d3e0842886c6bf220f225c4ba894ca203193433746d78dae180436d40cd8326016413481c28197032c00e80cc9dab381472683151be5397e76a8e5f1966141465b4e5f8a36143c6564e2b9c56397a87ec19d028e052c1824ed58a4214542848cc49c5738ac87e87272209397e71591009c7738ec76a83191ee538ee18b831b1e0d38c602a864f038538ae71587390e4a4432715d1070e5a442a712ce251c5638c41378e3a9c57096412a8e5e9c4b388471582631c4945768ae8e111c42096c712515da2ba385c12a8e12a2bb099c1298e30a2b7027c2e551598136172a8abce191c6a094c71351558eee0b826fac1e103b2381a6f6cded1bea0c3c7064ded86260c446f65153828a05ba898c5e9226145460c8818f03263c9a8a7c47f08e216228a6c69f0e35452e3508210a2930e448a3c7f70fea18728a2d12702ee450e0a7802c892f193c0e24491892e15c424851418836154c3218442a27f191c0dc513d8d3a1a6c2e54149828e0524016513b925e19de4be89148ceb19dc2f98674a27325f44975137893612d2487c4a709f920b62f58589105a172a431c863121d44d61f583e7178144ce2f4844d0942149427b5131889a13ea897c7f3106d44b625084d48e3f1a7c10a471d8e3e182438e438b841a08440a586a10d46172a1bcc379013a084a1c4c38b0b920e22895c68d0d7944a6326868f0ddd449e090814d02ed449615181d6a24705440b8512185ce0cc288fc11301ee04ba88ec72f0e5242ca88dc14502e144661dc82e72101445e7368e6b0e5638d288ac093012e172a889c19304de0d640fa511181d60c0a887c18f0355) (q (ReplayFast.packedGroup 6 0x7c1aa825b033a063c67d8cfd243e0dcc1b583771c4e396c3ec91bf063639bc9198e6b2362226c4b8888303561f543eb8e69241a48e60ee8e18a467091431e87ad0fae17742ab85cb099a1a5c36c51bf836638140c781af10fe25d444b91b103ea07cc735868f011e09147368de705222dda3ecc25104ce073c70c4443a46606740d98e05031e48e41918335066e396c70c84430fb248ec73486270c9e07740d5887f12ea222c0e281c100b2094413382751bce389c8df8e6ca477484422181b31c0a453e18b92228fb306740d98e05006a37cc075815b22ee393418b8e6e888748e419b8e19066a396c19d8339064648cc12d819d036638140c78cfb19fa110c18291770c06185c3c98e6f0c621f640d781a9005e00e401a81dd1cc637cc734914f02ba055c21f896f8982172a3ecc611036638140c7887f12ea222c3ec8e690c9e077424b81c100b209441338de71c4e026410a47d9910a25744b781b31c0a18c43c287d91c9a1f6c3d18e710ffe0ed41228e6aa36f205c3764443a4720cdc70c83351cb60cec19c83232466096c0d98e05031e005c01580e501d60bec6f98035088639bc8db80fd8f5a151407e887312ba221490f81aea36f06cc702818f0c02187c31b81af1cd221fc32781dd12ea222c8db44438366381401a819d031e18c40d7887f110a25d44ae888b10e603f42a285471cc6110c30086391cd2193c0ee91b7a36e07041338e26888706cc702818f19f633f42218441229e39a432781dd038202a48b05239a46606740d98e05031e0c0417f878f01ca03ac7378df30c6200d418d9237835e22144ae887301f648d60958352a467096c0ce81b31c0a085c9188e27043e48ca918c217246248ce1da8e4ca46306cc702822b1cd6025434c8b26a45f0a0c7368de70ca248b602c81c6a457099c1ac81f503e617dc00481c6a4371a3436051b7833a06cc702818f236e08540128099060e379c1918059038946de0d98e05031e094414191b6a3a30a341704b278466084a470c72511c121d6228802c8fb31e140d98e050c621f6c3d188011ce1098620c85470851096e71a81b31c0a096c0ec8e19066e06740f38e690cba0754035806d003e33ec67e921b0605096e71a819d04b60cdc8e8835504c2389c3ec81d50366381430586630cba39b4734862724591f661aa80672456379c3c78b271cdd098671a825b23a209841288337033a06cc7028cfb19fa0a5c14983731cda396c726822510ea1cc439a8e690fb239c2130c337033a098491581cea45b06740d98e05031e086412c868f03ea226c4b88883035600d48888df2a4570cdc912c19d003e0c0a130c355066e067467e860b0f1e075c737806b00ce379c5938e2706e60df41c292051cb605dc130816715852c9e0d98e050c62063c12b8219011e07cc44d897111062c9c0d492239c9a0c6c8d95221833a182430881d7003e0c1a8e8c25b066e0674911922123a1488e12d8337033a182c18051d184b60cdc0ce81d4a2271a3c88951578476084a43acb27080a22048e182d487c7007401281d70c160c1a12dce35033a38641f1825104ba455c12f825b1bce39b472d80990d3e0df410a43e39c6a06cc702818f07c625d443f8b271c9a21d490f91d10355487e0d98e050c62487c7374875833a06cc70282170432089c7138e6b012a21d290fc1b31c0a47763138856a3b306cc70291d1806a46ca593c19d036638140c78395044a1e94737878f164e39ac31681a903563b540178039222203ac731855306a2043a593c19d0f1e487c0d98e05031e33ec67e863d154e069c0d58ed50c66189c8888e631cd20cec20d804b0aa6453c2204aa78c7a06cc702802f007200d47318df30836154c8ec47a5831e18c418b81a887c7386471a83e30f49238634586bc87c7238444b888b033a06cc702818f0646488c19a81bf0c9617cc2fb86511cb6000400480591cda379c55381ab03ee220471389770d3e0a7404c88b5042a0d541b98e4d080a0b541f18723102a1c62553c19d0366381410b822504323934713809506e60a7410647a59c3238d40ce81b31c0a1e9417f83030c0618443c78e6f244a06cc702863106aa225c0c78abb1c4e0df41b98e5b1c9a101418b81a91102220c4bb8971116a237416a8aa70e4639ac11f86d29577225c44581f503e617dc00481c2954f0d540d98e05031e46c4713837d06e6396c7268405100e0eb23d2c8971c3238d40ce81b31c0a063c01280170056039407780ed01d637cc01a8aa7164e0c0430186110f0a1e4c3c8878f1cde18c418d81ad110622144b8895d12a221cc4b7922b1576084c3d28e4d047a39ac07e81b31c0a18c467d8cfd0a8a151c73184410886453c2558e690e7a1afa3d2c1b31c0a0c6c31891d11cd6201c3d286c0a3a306cc702831b006a33ec67e80fd0a8a151c73184cd08852aee0d98e05006a063c18d8631035a22144ae8873112e222c71a8e2723fe07d40fb864f0ca200240478e691cda06fc6f38abb23a2093c8ee80fca3a306cc7028035031e0c6c31881ad110625c44a8888112ee22d41268e6b245a0b5489583b90ffe396c73882a523a148b63a087db1ce12aee67e8b77054a396c1e78171157548ae0d98e05042e08641098e26964f06cc7028b27244b089410c9166964f0d540d98e051be600d40c781f51c4e0df41b98e5b1c9a) (ReplayFast.packedGroup 6 0x2a9c0d55229a3d2389c0018e4303663814184821f06ed488e0018e430366381490491b386ee237e18791b286ef47a471381b31c0a069c46f887f1bce25d415283771cd9483612283b4a413085c1da5205800e17f28f4c0031c8606cc702819b05020a6c71a8e6d0ca247a44458975129a21fc9028225044e3934735836d23fd481673680031c8606cc702818f034e0c24726836d047a39ac88b862d0d161afc0d584ab0072482211ec23d076947fe34c80952451470e8e18880a2d719748b551f58c7a1b62266c1b31c0a33ec67e84cc813b02742e55173812a45ca8f6c28f23f647b21f1c19d07c547b60d98e05031e094414681f7011e379a8ecc01f05fd46fe128827f237e389a3d2c59b0b111336319862d1cc639ac02584cd2281069e0d98e05031e1e940d391d91c99470630886d2a2d7019c0eb5167833a0d1c32e828703a145860ce91c086ef1a3c1bb4ed59cda379c5bbc68f04e2023c0fb48e3851219748e247a5836638140c787a491bf0164134818f11be070c2f985f7035249141d648df831e222c446897512ee21fc44c81a90bea0eb23d2c1a90f4a069c3168e6f154e39aa46ec0c511b301942c4444392ba237a1d7c0eb05ff067417f43ad811e09a40fb437784d619448ff434b80da074a12dc34b0b1103f604c924080070ddc72680fd066e386419a8e5b08860c8c12d819d036638140c78cfb19fa000c6f98ed5006a0ebc7138385070e487c1d6821704564584735809523d61a641088285050639b491d8de70ca21b5402c8635038e39a444581dd12ea21fc0d643ad875e389c0d98ed51c9a0d54702818f075a21fc441897512e2222c46e88d91cde238c8b08b77050a48ba471c23523d923660d98e05031e1f5473481dd0c9e07041199160875b06cc7028df3006a3b540c783ac875f06cc7028df3006a3b54726818f043e47d44ba887f075b0eb40d7400384b60ebc12383af06ee393422181b31c0a33ec67e916b1cc64834713821f19fa33ec2218377075e45ac731920d1c4e067407e83371c320cd472d91611c9a0c8c1aa81b31c0a063c8fa897510fe000c8b383ada40a18c446c4003836638140c7800303e62264268897711c60eb2906c63f070a0e1c34c84cd0db1459e1bb9166a2d70ddc72680fd066e386419a8e5b064606cc702818f0c6600e48b58e27043e459c43f897523eb222c44b922aa2cf39340d991671c0946fe0d98e05043e063c88981f31cda023c1488de6a2d70ebc2218cfb19fa0e141c391eb00860f821d7c3af1cd52b4e2fb81c6875f0ddc72681b31c0a08ac07e83371c320cd472d844306720d5412d818f075e25c444d8ad30466389c13391b0a2cf063c8b343af86ee03f419b8e1908860cd419c825b111e0eba8b3c1af240a0c5c46cd2111cd10ebe72681b31c0a08ac72d832306aa063c56982331c4e48ac44b897511b2101c1d583af062e200c8d08e6e95a706cc702822b1cb633f48918407157a1f660c08b9a87c3025405543ad808602ac0488de7080e059c1f0437781fa0cdc70c83351cb6110c17c835504b606cc702818f243e0dcc1bb83751c4e099c1d687d91cd646c444d89711106056c0d98e05031e37cc01a916b063606ac73781dd10ad1f660ad81b31c0a33ec67e8df3246600d4737831b237d0eb607e833508860dcc713825b06ea0ddc17c83390366381467d8cfd042e088473591eb02b648cc1d680ab1be639bc0238e630a8e06cc702831b19f633f40b0855d22462b4c0bf8c04875b058488a40fd888606cc702920d1cd603f4115822122cd03f69068e6b0366381407e92471cde18c4221835504b6063c1d682431c9a47d44039237241a39ac12d83ad0466389c34680fd248e39bc1218e4d100e47d40d98e050c62110c1aa819d031e000c01a81f91be6226c88889710f0a25b43d143ada41a39ac07e92471cde06cc70283ad006a37cc0ad8e4d23ea201c5c243ad81fa491c73781b31c0a0eb48fa9222875b483473581b31c0a03f49238e6f0c62110c1aa818f035e220c4b888dd0fb2389c1b9837d1c9a396c403840707591f66441897112a221fc4ba8897241a39ac0d98e0501fa491c737863108860d5412d819d031e46c412887d91cb60dac72682df100e1c8c8955245a30e21fa906c443248a052c9065247833a1e3c18147d984da099c3ec8de700ce3862922c0fd248706743c98302a41b33ec67e91eb241923d649588f4a4830a0c108520d84b6091c90651f5833a06cc702831723ea0c0a91fc6350da148f68d5887ea47739b472d81b31c0a33f43b4876d1cd239c489781dd0812205c5a6520583663814313818f240948de0d7888312e223741d85205835e06ac9029238a41b03f40ce83030c06184436c40fd888606cc7028cfb19fa009400b80ef01fa085c91b8e4d06e60ddc7138221241a39aa91bc217088606cc7028cfb19fa087c1158e271cd60e1c906c0ab23d7130c26985ca81fb06cc0758df308860bf4072920d1daa47ac73592371cde18f40d98e05006a063c07e52378366381401a818f0c6248da8f5c0eb0366483476a8e4d1be6110c1aa8e05031e45ac441897111ba47ac07581b3241a3b54702818f1be645ac441897111ba254472681b31c0a18b422183550faa1f4c7348e710e72200c1d6912b0812389c1be8e5aa41b06cc70280eb1be600d422182fd01de))) (q (ReplayFast.packedGroup 6 0x188e4c488e686f3210c1bbc7e510190dbe08d9122835700e40d5434b8b2a17742ab42f58bb610b42ab42f3812a0a5c8af42f18d3e1c62177c7f3048b1f0441a423d8c4619ba0d3c1990cca483a0d2c199034a0d142c48665069506960cc81d1005f1edc905400b8c2218540778304800b1854304806103a5000e0018e43036638140c78cfb19fa001471a81a50016085c10c8227044a389c7358e4d03361a648ff837906f647ac0ad8df3006a0c3c073802f034e06b443f897511760bd43c391f51cdd069e67e8cfb000a38d40d98e050016089c73582191c4e0894726821703361a641bc91ff06f647ac30f86d8805f001471a81b31c0a002c1138e6b03ce39a410b8cfd19f6086471382251c9a066c34c837923fe0dec8f586350db1002e0d280051c6a09440018e43036638140c7823d001638641228e6903ce069c43f8975112e22ec01782f5001a2c5c177402f847a001471a81b31c0a091473481e7034e22044bb88b510fe25d44ab88bb112e002c70c81a5005e396c12880031c86063c2fd85f903ea389c14b8e6d0e621bb416a83c5080a465c8da42ef9c4e0a548ef42458faa39bc11e800b1c3219740cc81a5000a38d40178e5b000633ec3ed87cd1ce210345fc8b7f13b22ca41688c0b18121ffc33f8e6b228e1b143ca861c847b000c72181b31c0a0c2446f8e4c8017001471a81b31c0a07640018e43005e396c19281a504a2063c0d3887f12ea222c45d81bf00160bba0f9c5f30bea1bb20d2c02f1cb6000c72183611c4e0d5c726835504760ed2007c19b012a455a002c02f1cb609440018e43036638140c781f31cde0c443188787001e0d541b08e2703360a0c13f82851bce38647368059064a19440e3888b111a25d44bb887f117a0bcc0029231035d003e0018e4303e639bc3c381b31c0a18c41888251031e33ec67e823d1c4e069470c819905160a241b78e6d1bce023c0fd889b12e222fc49f82f105ea0c8c00785fd0c9619340ea8e6900da01ac3e69218834b08f471380031c8607cc737878703663814188802f1cb609440c7832505e223044ae8891113a09146f382911cda1a3c32881a4848b023c02c8ad303f508f60018e4303e639bc3c381b31c0a0c440178e5b04a2063c141827f050a379c70c8e6d064a016432882f1230a071a0f9c1b31c0a07cc8ee824483e700bc72d82510006390c0d98e05031e1a242fb836f1c320c9411e8e6d050a0a441bb8e271bce39ac1b08059011e18f43ac81c7111a25dc44c81f3092f085c369423d8006390c0178e5b0d1e1a2c7138e6b092e0d541ab823d1c99125e12881b31c0a063c1b78e190bee000c721802f1cb60c943478e270506379c02c81c7111a25dc45e868b1cd608d42fd82f10612220c726436f84fe0a2c8fd8e26848b09141b78e6d05163864327885686df193442b4245848a39ac1bb836f1cd90dde0178e5b04a2000c72181b31c0a063c142828b0522389c70c8de7092e0c9402c889b10b6071a1b7c2451cd600bc72d82510006390c0d98e05031e0ddc4bb8899092e389c141827f1bce386402c8325038e223c4b8895b06dd220e0d9815b22c9125e0c78361044246c21bbc2451cd600bc72d825112b20dbe3e98e71102e1c9c3764245805e396c12880031c8606cc702818f154e18f41b78e6906ee393412284971c4e0d844418e1905160a247368de7011e07ec44c897712b246844aac8170e5a1bb2441c02f1cb6000c721836f1cd22a9c1bb8e4d04a206cc702818f064a07740e0888b12ea21fc46f81ac892f00bc72d82510006390c0d98e05031e0a0c13f82850d32379c70c8e6d0da6016419281dd0e461db424b8e710db7223c40b897112b61bb21bbc02f1cb6000c72181b31c0a063c1848377043e389c141827f1bce386402c832503ba125c91e81ac86df2a9c3b4836f1c9a0ddc266c21705c50dde0018e4303663814184802f1cb60d5c128818f035e21fc4ba888b112e07d48df8e271c320a0c192922d1bcd0dbe12287690c7a1b4c34a86d719f633f40ac91ea834b071c00481fa805f09440d98e05031e00bc1bb8e2706de085c10c8221034a38d47358287051a0a3c70c8de71cda0774047868f0ca239a43b486db03f6226c4b8893f0faa000c72181b31c0a063c73784cd0f0e17f236dc1b31c0a0ddc713836f044239ac10c8e35043e39341aa920c899b18d420c8e6309a21b6a1bbc02f0366381414082931c6a076470c436f805e06cc702818f06de25c444d91ed1c6a076470c82a1053e3b521b7c02f0006390c0d98e05110624fc90f836f050e0a3c70c8e6d03ba1a3c3288e692422063c1888787240a06ba1b7d21f117e220c01781b31c0a38d40f38e690006390c0d98e05031e1f5473783110f0e06bc002803505ea37cc1ad9182805f000c72181b31c0a063c1b78e19050e0a4c150829f1c6a389c7368de704321a3c5bb889b113e25c4472888312aa069c1888e6f23ba000c72181b31c0a069c1888e6f061e37cc0c781ab005e00e45538e631cd6445c8a084ab0d7d0dbe0018e43036638148f48e27245239341b78e6b044246ca1b7d2291c9a47a47138251036638140c7922306aa0dbc10c8e35051a0a3c6f38e6d011e1a3c32891fd03f50dbe9148e4d24460dc41b7835523d2389c12880031c8606cc702818f06ee2aec187831112ea37cc737887f099a) (q (ReplayFast.packedGroup 6 0x4a458ac0630b1110de21b8554931316d42aa497d8f9616224bbc63d0c7e1f844bac5830919048e091802c92e73634927487b8f5221ea4b8c01322fd25ae2f691448717066c1c549698f6248aa441c85311052556326895492cb163c88f495f8a522c520d5c633035525762f68e1892af066c8dc494f833647e2470c62111c1252e11991729283066c59343ad83220eb249bc1df1be906560ca919691db078c718481b833646720dfc191037d17c60cc9124838706440e141c78322071a0e0c191038107de0c981f683f3064c0fc41f5832607d20fdc19303f5109e20c842688531064214442b883210aa0d4c18f035106be0c781ae89bb178c26e454d8a7215322a4c5390a91153e29c854e8bc317842f845e58bca206a0b4c5e702d120762f2881c9033179440c48218bca2082271c5e309c513862f184e089b7178c26d44df8bc6137a0d6c18f0359229647688a491af23b446b48c791da231a2d6c9370b5900464b88010924b25dc49248f192ee23c246dc97711b522064bb8880927b25dc4a7490392ca240a451c965114521b64b2886c8f1325cc3c4456b92e615aa461c973118524a64be8928924325f4490490192fa2402450c97d1141248e4c4892291a3262446848a79312229a472c8e512bd24ae472894a91ef239447b48679256219a439c95d10e517f64ba85fc927725d44ab478992d61e22494c9690f1117f649d85fc924f25042fe4925927a17f22d6c9290b59248e49285ac9243249c2d6456b924615aa42cc9210ad5004642c8010838b06440e251b38bc246ca93dc37d041e18441068025060949e63c780ed06720c0a93bc14524eb046c0b8481f8bca207a1a5c53d0695475e01b91d6a2d706648b54b7783262dda07ec19b01f947160cc91c485e7066c17951538bda454a8bbc19d22ed452e0cd914aa25f17ac897490f8bd2243a38fc19b0e3d10ee20d843a8883106c22047958a821e52078c54301e107560cc81d483af06640eb420d833608320e9c19903a507460cc81d0839f06640e7455d8a7a15722abc53d0aad156e29e855a8953107c254443d883610f221fc41b087d13de2f484f688b3107422c421583360852107c19b041d084e0cd82128423066c10844f98bd213e227ac5e909e913ee2f484fa89fb17a427e483b8bd620ea419c5eb106520de2f588369c0b06cc7024305833a0c12183c19d060d0c0e0ce8302860306741805111833a44420bac5ed02e905be2f6816e82e317b40b848358bd620d241cc5eb107147fe0cd91fe91c706644715169833645a20dac2310369449e2f69126a4e700b445f8119027549c60a2926f824e0fc40bbc5ed02ed446e2f6911aa4db16d40b1526b889e1622532cb9b030e2992934c49b0965499e00f810ea4cb1a143f0526382a20fac0b9c5ed02e5497e2f5925ea4c300ec040525f824e0fd488d525d8bd211342c4525b85ce3f028f1c4770b1123ce8f188f2a4b3260c482c937120944de48d8982912f111c89b8469112e240292bc63b0d0d49560de8fd6a4a71e845bf44679132119a928c623082d23f64b988fc930f26242f289871035493e6c58fb7034e1622926c7ed0bca0f443d8881aa497150c2c442458bda0fd41225249920e23e22a5c5390a95491624d84b890bb0044495885ca48318d430e42ef8bd60bba58ac44d162948ee2c2813a9c3b148482d491b926e246a437c8ed10dd382e73a8e0b03ba3872483c989120d2a9e0cd8aa6a4570f6c9155237927e258288bc7e1222e220a919c5630ac20cca17ac53d05e9258e4b28962a4631edc33c87e0a45f16243f0868508b10dbe1f785eb06dd48b62f6836ea24717b489148b191da22c2915c1bd066548a62949130a44709f4456c98f12ca22b290fc8bd11d1484e25085caa42311d42c4520f873e2032906c5b50b6e0e32448c5ed11210bbe1f482ee91970504465517d8a7a45f2465c33106ce232c469c97d11a5482e29c84230a9148163f288faa3f700ec05548c99312232248ac5dd122947b638591dea3d3111c48fc989123e15aa8efc7bb0f7e18728bdc53d22f523ae47688eaa3bb263c486c965121946fe2f683ef224546d6031808491bf451c46f51b38b2214742f851b18a82172a46fc3e5071a0e3c17c88dea34319743435185a22a00b28c1c0b70059459618b8f6aa2bf0cc4466c9731199455e3db87b30c3945064c382d313124502311c623130d4506473841692db25c44b64b158e0613d2589cb15162544e63f887ef0c39445e2a087ef0f293b5613890449cdb17ac3f983ef1075156629e85db0ab139ae29e85589c8718d436945558a7a155249ac93712692c560c58b149c4f17ac1fb870510713866092808b88a21622044c0890026022a441c67f110537ce32b86352425379e173907e99fb1c2c388861c99f718dc3d64b178fd20e6c4064ad385ce41da55dc6f70dfa1872467c8ed119d2a9e34c821092f724b449fc989130d245e2f287b1078a206a48ac10902c523ee2f287b107ba206a46fc20b0c392306342878086f31ec41e28378917f041c080802c917b25f44bd48bb922e20344b9897e863f0b9c18f4899922a225e4be88fa91230f9c093912286f317943f2884306f2206c447c97b12fa262a43bc91512fa21da445d13912f5220e3da85eb0cf218743f886f7106521ee29e87ab227a187242bc93710f5) (ReplayFast.packedGroup 6 0x4c4610c8227044a4042987c21f0442410a933c01324cd4c36024864503714c2e00a8025021d4c2602591cc92f7207c4bd85e0a60f17542a646598cb619642c453058b9e1532981c193043206aa979c21f044a400a8b2d2f32606459483f5303861a0c447bd52f39f4e4bcc86253018f62261e4c385e0a5ff2b8c0bc8a7a880717b42f58402988b311458283dd19c53b1e83a80d51d8d4bf6211854aa5f744dc1bb52f98f2244426d0c78f2221353e1c6914b071134ce6a78da1062e34ca6a7c30d0612353a97bc23f154d4bd66a98dbf06123692979c309211d4bc60fe838e840b081430e52ef8086043a467c8cf1325231648d88c4863f0e7c18f515f8f62457c4c652ed889a14a424a4b8d82962e321a5c433021a0d2a975c8610d7d4ba63828838930f261c49652e78b361a1424652858b1a4a12972c0990059253e04c894ea3e71a648f952e3812a0842970c70725bf149c27c52dd80c2498296bc04123994b4e20f85caa59f1c1489752b58e0613d294dc7a11729494e211909ea41f195c89c4ba18b0e05da5cfc3d525352e6e89c8832973318f45cbc6930c392e563f4920e9727249c47a8426971b1fcc1c64b8785161c6a105c20b071d2dfe2ef85ca94cb23dc444470fa0b2151c77947098e1e1c2430e49bd8c7e10fa4ddc14f017205ba481c4590b11235e2a4890309751f661b388d7130910e60588ea685eb2e6c17a87d914ca1664084843925ae2dfa21cc5dd1cd6155c321843925690bd63ec8a650b32042417a85dd0aae10cc5cd89bb137a2dfc03e8133029202ac048816f259d2dfe3ec8a650b3204249698b9a96f31fcc41d4abd889a13d24b9c29d22991f665cf8b9501e62af441e87d912e62e4c5cd8b990b9e162c4208ba10f6a494c2a68913123a241c4638b7f10661c0c5bc8507172d2dfe5328b7f0fe62e341cf8351063e2e1a5bcc6dd0e061c145cb8b79088e02d427052db8ae6161c09d52c9808e10f25cacabd107a1f644b98b9317362e642e7858b173e21045d087b524a64b245ca851108461524489890725b620cc2da85c90fe60ed40b152db8dba1c0c5cb92d9888e4492964ca650b3e26ec4de92c9014e4b5e042811d00ba454c96752c5816e02f401645f180ce17c255ec97317262e6c5cc85cf0b162e7c55e8b950a22108c2f0892f0cee4b1255ec97317262e6c28f8973157a2e6a8bfc5df0292058a55ecb990b16173c2f0892f0cee060455e512d8a4e44b25cec7b510651f665ce8b9b1732173c4b98b93173e212c8d9892f0cee162c9628423172a1f6455ecabd14ca046c2cf8b9f137626f48bf9153259201740538084a58b494c2a4528d85f21e52916c7b10bc9437621190dca373191c8e64fe58236454a4b9ca6517364b14946813517364b14532928d173248b45ca8519173e26ec4de807f00fa0524589859d0b9e162c3428351170e25cc2948475172e126c0c08abd0bda046c93b9153015a2dfc7f2892d0bc221045d087b506de16241da90ed8b62058a7f2c3b71192241c26e85670aca0ccc19881bd05ce2de41f58b8c92e729941a88b950a322c4c2ce8b9912e6123489f91cd0bfe190c0ea8b7f0f4243b47ca81dd1fc925ce5328351170e1464589859d0b9e162c2c2858303022af493b9153015a46e4483892d0bc221045d083f716f20b6415d81bd12e548b64dd89bd14ca01fc03e81490bbe058c051802d023203c41da836b245a4b3a96ac90d12654a36532859d1732173c2c58b9f251a2e5496a917f122619dc483892f0d0a4b5c27f85e1107a21040c08ba1157a1ed408d91530fc202b490391b909254b5e5ca8a650b3a2e642e7858b137a1a1424a849112e216142c185770afa11342279207172e48bc281883d0bc14b56532859d25a704ec08d92cea5a31a1424a528d94ca26ec4de852b0b3a4b243428101020e25c494652c5a58a2e62967c18115794b2e3d98300a58b2e6c5ce85230b9e162c5cf884b0bc224bc49c89010cee22f4437917f25962e5435792c5254d4b362d384b8a597148c532859d137626f4964807100fe01f40a48b1305a2028c071802d030202b408c816f15794b2609d80a7014649ce08e9272a58f113429952c5a4a62e7a961c44d018d45fe079917ea583160c27e52bf87ea05c295ec53d0b96155c02384c1252d4aee2aa842109694ae6486898f103d4ade089812ea56b155c959c047087d4ac63c99110a55f44dc4045293a526263a956c0bf22a54aae04880aaa51f14a494752a9824e454a47ec8fd08d54a9e25c85a710114a962eb80f70f421532951c04101054a8602e8082a53f0fbc94ec7f31069022e032808aa5371b8440e52998b4e2062104c209071d4a5e88a80aaa52b187437cc4a50df213d2949c90d09bd4a461c385ca88db11b444c854889e344f427884a8a51f113427b528d814600b28dcc445089a46e45cb528b808210f2944c63d0da504a625185ca824704a40915287a2761522942c4230a9612cc481c90312314a0e27091dd1039119e2ea842308ce152a4b3c86312cd4a06090802c8bcb1f942f2527f82de05441fd527d8d5e1d32927c92b0cdd48ae321843ea3f3128427a51b9893613728cec627221d465e09080f0a2ff494c2a65173a27a1c6a42ec85d124d451631c843ea24b126c26d511f809610fa718c63908753866226848c9beb00f40208556964f)))) (q (q (ReplayFast.packedGroup 6 0x361c697821f1ac9508e009801d0155351ea118d47044a08ac6ca4d479a5e08a46a3542d969a2aac1ee8b30a3b7011c31f91daa6d7354c6df82251b354bdea168d3e9aef1c0437d861c93a317a49b549cf939e274430e4d5f99462bd40be8a8a95ff02d457f4d43812a4bda693c19d03360e42680c7950c3933c66788d6b044236da678c21f045635da476c6a50c3906460c888ec99df33c46938d4303c633ba678cd5f19e207746804d5f83b607a46af542f80c202029fbc5810ade04ea67bd3f719ed50b66c682251b5d50ae99a866ea853066c10986130059509e10c8d36a84b509420884131b3550966c384151b7d508e6db8d87044e34daa10c0950419507e0bd8abea83b05ec0c18a66a8370cf4a0cc65d03a1505e5d588491761505631d9413807e06e2a08c93b1285503e4338886a81b1dd41714ceb99d6212467254078b7a16ec97853b3a76617ac6518cab108a329a9e4c20103fe501c9e481d4a7ef4fdc68081e51a854fde0f393f6a817198c0ea540989120212a03c60d039a00b267bcd2f19ee07a46c854058cba0752a00c06100ba0aaa9e6c5eb0bda4f34a0093c728074f0c57b5401a79a17ac2f68adb18764ffe1eb8c26a7fb19749fdc06103a94fe634681f6a77f17b49df93f907be0f5457053f98bd617b457b83d318b54fde0f58ceea7eb2f5465586e919294fce65193f183022bd2883d10716ed4fbe33181d0a7d3019c0e753bfa77e4fa29efc3df18b535669ef8d5919ee076c69753dfa7be07640ef8ceea7bf33c40f28d26a76717ac9f793df2766213c67353df8bd621349ef53ef907e210c9d94bcd81662f329f6c68b0d7d4fae1e583dd177d4fa62f585ed27d22f241e58ac6a7d317ac2f683bd077e2b3a9f3c4d922514f96427884317d94f8e5e8884117ad4f8669b8d8703b235729efc84b19494f7603081d2a7b701840e753d98cba074a9ebd3d727b2349c0f38d5ea7b307840ec8d42a7af34bc6c881dd1ab12abe05a80b1155d4f5691e8928a7a7164463c53d18c621e1c3d153cd8bda4f349e7c3cb078a0efc56c53cd8bd617b49e68c2b077a2b7a9e6c5eb0bda0ee41e18ae6a79716f42dd85eb0bda0ff420081fd07214f26011861c955317ac2f68aa90bd617b49e48aab07ae2d329e4c5eb0bda0ef41df8ab8a78f0f741e88ae0a78b01549d853c3879e316a9e0c66303a5211e4288847109a33a29dfc5eb0bda0f241e383bb15cd071602a81c4a77b17a42f6809114894eee34781f6a773189c398864d266e06a29dbc731276b1934338492980b209dc9d8485992522162554cb3715520f2c59e53b38bd632a4653884119414ec632881c2a75f1c8c9c746c78d8e18729d6caab03022d1a9d5c091018d4ea602c864f03854e9e2f485eb0d3e195c39053a581321c7a9d1cb471686140c5a053a183864e7e338939d9256224a522c05d018d15a62b48ab3030e29122b4c18102f2297a197c66323890cb619785690659021e2cd859f010d4e6e04c829504214e66018910ea72f1a6411a80fca72b45bc35f5393853a08422f9c5f30bee1afa40ec6e910394e46223850709b932de0be818315090d362c38833106a198c150834d03ad32b665b8cb30a0e3312285c5170a1614746564cb78a06144465b538f8d261b429c6c6ff08a613d29c5c4830c72010422053898b0a11dc09d48d78b1a235a9c3c1e723394e1631a863d0fc14e0e2c885070bc14e062c885d30bc12e7e3f68b9e89b7142c36f937f103215842b285e125aa136a9bfc98f1322243449a84db0abe17829bec09504294dee0208639090610fa9bcc23926c94dde1428210a6eb04242ab4ff392c624ca742cf6102ce3a12709ce1303ce07840f58df89c273fcc0f481dd1c253fce7f98dfc9ffb3ff48078f73043241027fecffd043608947a14ffd9eaa087c7fe53738d3e4b8a9b8c7030a5e1e0a9b7c0eb060d4db60ee81e11e994dae2658532a5ff4bfc9b58f8104523db29b5c225044e425a97fcf4f209a08ac81d4a47a5fe061c523536986223c929b3d01b20a2086410e8f872682435a802c69f041d3fce0f18f289e773cec7f9903504323d9a7f9c21d04423d2a79dd0051fe6089c79d53658c82463a2f8c6630be12a5e28c8523152d4d8e41b88390f7e44e29b0c5d10bc14d7e2e885170bc14d7605f80b900594d6e29793598f0613b43bd5357809201342ab53558bba1552609c5d30ba2304a9a9c59525d94d0e18087930f2220d28c1d3272686446c0a28173021a04948c153518b6a16dc1c7534f894e00b29a6c69709514d2e2ca8494a693010c0238556a68f0e8460f52b1871e4ac41c45143a64e05d40b9812522854d168ef8838a687177488d9327028a15d409281730aae0244023802ca68301148ea533f8fd2203299ec09101914cee89c91ed906a47b441b53398c060c0299bc671266b24ac4445333828a177c0b153318fda261a997c5c509a94cb60a88172a65715d42c28492a653189c887923d0385291e0c08a46a64f05340908170a64b0c34198532394ca109a8cbc14d232d4c860a28162a63f13b4299531d8936137a98dc1fd07114c662e2883682a7054c1815281824a4a028f4c3091ded178e2f191e891ff1c143bd4897912e23fc48380cf09b94c5e3f486af101d4c560a382fe91af175421188d6a6271fc441d48c58d72203a18fc8c5063d) (q (ReplayFast.packedGroup 6 0x2362aa9c05d0059554613881faaa9f131c9644be181662f82aa6c59d28c600b2aa5c60500592ef61e38bbca1d7240445e90eaaa9318cc0d7554785160b6aaa2c6b11015550e03380c4a5b3140496c554182962452a9fc42d1f7154f61cb8c6aaa7715dc2e555398582105aa9bc0a9076954d6472888889d313a42c455338e0e1deaa98c2e11bb60b8a9ffc3dd27fd546e24d951aaa5f0ecc0b1552da8fe00b2a95d52b0e061c145ef552b99a61c545f45529859a2daaa93c23707c122964528984887718fc21d521fa43e105aa92c395082d23162ec83a71189548e1fe9521a10e3c4c1878f86aa3f093c35384b8aa3b1a8c254551b8a0a1372a8cc3390b114b3e1f692ceaa2f031c1534875883a21d24b3c51b0586259aa8ac7c107e64ba2a58c44d2961544e3e08832aa2303dc45d550f84323dea8add15b0715529e2ec94a685930f2c1e18c4a856b0ad416082c916f50ad65f482b517510b3ea878be9059e2c7aa87c2b905822daaa86c3cb078e2fb2a85c3c707862f02a84c4570ccd541ea838c55079631b2a83c3bd07ae3292a82cfa71e4a0c3c84747d98fb22e52a81d4eb2a0316fc27e4ec3a0de035476154ff805e0752a6dc5ff29b53e6e30b8613083e3e6aa7ec41f094e22fa70dc60d083a184c20f8e1aa9f717fc98454f9802602aaa7bc4fd0ebe13daa7ac0911b4953ce120945a9b4b01740624d239aa6348c1878da4a9e301dc52e51b9809a46e2a77c04923a553b60758304a9d7073c0e8806b005d53a6060806ea17b42f483782251f4537d623e8df5087d539e0ab85ca93571c544d554e5813e0852a71c451243916861128fa489771a6410944b7896e168425d54e1a9ba18fc2e587f70da1451623d9144a9bf052c3f9838ea9bb18fc34b86d0a9b7182436854d9900e43faa6bc0b309b9535602e8080a9a708cc1f054d18c86011c8e654cf848e1b5aa66c5eb22d202542e587f10425532e30186110da1532624d85030dd24dfc40f54c78dd202d498e54c58a064d82a61c6410371080e101838ea9831ae41d4880aa97f17fc8e954bd8c8a474aa5dc1a1064115768be855ca973405c80182251e9152de22a84fca96b17742e554b3a8b63deaa58c9ab09f652be060802ca95b16cc2e38162a957113c33354a78fd2529aa54c6c50c394dc69b8877aa94f0e8446254a58d7212e2a32c52928c904960a2911b02e6024409252c789264b1c24854a38396199aa50c7e5130d527e31f9308a93b018404252878a22108c94385e0a9370e2419b82a8a93313e427e844d0a6d52569c793130da14a9e45e89010bb21ae4953455da31a1572a30c59928c10da60f8836898570f0c1de8c2aa79f4f3c9f58ae692cf1b8ca4a89670e99525e28d86e3292a259c93e54958dc64c72a49c013002a0312a48c2cd058e2c4aa47c93f11f54b362d192cca91b0414086802ca9170e5c1cd839917094bbe9778162a5e33d5c3c48ffe9bb70fb43f98e9a9ba7364c6e987311bb53a6e0a583b325e13a367588e8d043e3a6aa44c2130c0206e2a43c41d0a7e1622a42d48520d61d9c83854858ee21dac832548385160a1c41d54819f7216649159460a4e715d4939547f823203c282bd03d1ea208ac82b547da07a411c2a38eeaa8f73c048488547213551e684b9091095e424a91dc571247551de228806ea7d70ef49f55475892a123ca39c639239951c60c58c18a8df0174a36c03b010951ae811908906b642c2a34c17f03162c0aa33c17f03162b52469c98b11a60d9aa32c7071579477640f91dd263926ae05d890e935326a44d5802ca8c7047403e813aa8c304248bd545f87d6448aa2ec12707e2446a97ec5d525f9049609280e900594fae1dc83bf15bd4f1e0bf818b149d4ee60f393b8a62f176498b44f18b6613c2233c58d08cd25de31a8976a7130f149e34cad87be4faa285c50b19590486090816ea61f15c49c4478984324c3a29dc53b0f11513e2f5944ea84f173ca1345ab8fca16aa9dfc251277d0d36035834ca6ef1a7c9bb545b807e45c295fc127257d4a962c792a492bf17ac4af41ab831e06aa4a5c19b129551663c886110c161c6c3c9883aa69f13ec27c8455269d515e8d9851d1266258c3a854558f7e1eec89c8abb106d487629e921ca8a7172c278c09b09e151460a8816ea89f14fc20e859f289b1ed42c444db8fda136a9bad01f20ba086c85548bb8f4222ec2a650eb8bb24a9a7f4c59726a93ee62ee93749e6b262c709c8bd06ed382e7098e0b03c607a479a4f9b8ff2172a73ad0e920b61cac8754e1b8e3213f2709ce751fd2076c7cd49379c263ee449b8f3103ca386aa25c41b083a167424954498a7e10743eb94478f8e16221c0c3810b9551169be824ea6eb16649ba5443883e107495a4fb99c2638dc7aa81db1f714b9e20d841d25cd50e6a1c88511096286430e54418b2e50fe2ee8556a87b165c2ab543b8b3e14fc20e87b9023e1622a1cc61d1422213451b543786d60c12a1ac7b91071250604a8940a867214c5ce5431a71e1b4434a8832a84f162c2f052af8bae4abc2a6527d8a3649f270cc5291c314e4e36e86690ef516ae421891686cb0fb494e436386ca16ac1b14d6b8cae1a6c30e4813859635aa405c80b0b46204a6b5c6b10e99359604c869f2725345e06c80df1a2e4ef46834d2b9aca509c6b582251a55509e10d94269acb) (ReplayFast.packedGroup 6 0x108c2365661826a59820e2c031038a48f4887437b82960dec8ad5661807a53520d2d4eb06860692b2fc25f0ddd597608d9450a5271ba405a92931031596e36f850f0fca49f44b09659920e24fc8928565103104960218124a4b34964408536191164d82469c2e711a6493295fc2450b924afab2bc56509c55956094861caca701b40e9565191061fbca1947d98fd20b9c1cf87d8ac9f06f447388c90659593694c892cac970e9420b564987ce49dab23c127223559161f5838cac8742fc7bd8221202d2e865d0883a8df3149c89686f9271a5906364861cac7f1f9441f8818ac7b049c0b84b9388322e4ab1dc7f3076947f68fe83acac731ed441c4bb1909250cc5d8471d90520a9438e5595852a19748e248ed8a7e15042df85c111d953c6aca8ca1194a20fc6514b51a9e201cc5a854f1a9e22a3ab1ac63908814f562578461084d49fe2ba83431e1541f64278ba883f31a340fc4f698916478a785c1a703aa01ac2c44efda2de06ba77ad3d503593b6693f84009d9f0884b1a4ecd9d9a41f477a831706123bf2766cecd1d9e3de41898f5e9d9f0c2c18c8f689d9b3b34767830d1db13bd683e8ef506223c2a83ec31b062a0c3c83e5637803a005404056358c5a06bc43f91870d1a0eb278ac039006a3c52b19c72b27d958c639493ec9e0758c401a80391e0558c676780371edd58be1a293fcac5b535402e9277018d58ae09c848b011158a6318831b006a06b2b13c62703595896449889f0013070c00481f6ac4717240bb56218e06477c5cd561f8b3a21d4016807d091d4c064209300ac3b017499e5271818649c290dc2212435586e0ed81e51f7d5866a338ad10302301ab0bca71031629bab0ad605258e14da9e3d3c72c2729240c08a86ac235844b098edb06163daab09c31506123bfab08cf7b1e1a0c3c83f560f9cae118c853560d889e124ab05c029003602aab04c027003202aab03c643256558162cd8536ac0700e444088f103561acc21344a5894a13f2b00c2cd05a22f4aaffc01f004a0322afec7310e7a4422afdc2ff075e03b409d55f9834e075432e8492abef0e7cad155f5a37a474c31d8492abe7026410a55f187de054494e912f0b0e35940bb55ef930624d4a1349d393aa274c9628bb2aa97065caa591d2abdb00fc0db55eb97ea2edc0de8b2cabd3026410655e7abce41ac3979062abcf1cdc39890eeabcb1e3c18055e38c42193c232873b0ce157863128191084e577e478888cab8b18cc44088f12b8a06b2a29d453174105360488081005a36940a6947eabbb1a8410952d38bda05149694da3ab3a368a94cc907127e4a62aedc1bd04f95766a1e87acabaf016412e81c2abab05140b955d3818214ba107c6a1041d574616b8d770ef5573e3d88849130d573629e85410f594a6627084df0aca4a62ae5c2ef0f8208543508832ab931fcc4194edd862a0c5c1848edd1f7a36847d855c7802e004c181860b03a9571607b8428ab87118c21355c186fa1c7aadfc06500d2162409b859724cd56f6ac68c7b0a423282addc18505e956e693b95b786a20feaadac6a30421353e0a580a30152353aabfcbd510962f4aa72cc37109630e24f6c35113d953764208c38a79f1a0c33e913899c74f3c424884f19c54f3e64e8841193d33066608841109e320221bc7ab0b2e10da615cc2b279d13c62e384f092ef166c4bb53058b164c12a31c58b2afd4a363de928c897f12fca6e52fd8b1a4bf2910c59d28c504860a6812087c71a8ca724347868e0a4c1be83e324420852917d231245d4f260cc93c8a57b177495e446d8b1a11b226dc84509b54b069608838ab671e3c3d650cf80e62ce2866d0cf219a1c94865443985a610e2670cce110a23272ad8c1a11a5d56be38984fcab5b21245204cc198fe212466055ab87da2de2ad4c7052865569e32287aca8af19aca2b55a58f425512ad1c5d30b1622ea709ce13125d2d4603a8b50ab4318f43d6559f8fca203aacec5430a820c0a5ddc3c707962eeaacdc7cd0b11566633c861cab2f1f742c45595ab2a32ac4258ca8ab2b21144208ca6aaf7210454545598b2e1562493c68509211e7e3cc879f124d54ee0118029083a031427b51f98bd21284293953b23f14b361f2957b11bd1a0628b92cc8cf71a0433d5593808a549a1e9c3d3184d19ee33d861ca5a714fc96955918ba6203aac7c50d18ed563628f852318f9562e2ff8458ab1319147b85587873a3162ac2c5d306ed560e25084f8ab03222c407557f8b9e1522aaac7e90d62555296fc4a125bd484e2f49212a8cb1284a3252e189424b82abed0b1100e43d2a57c4cb098613d205dc0bb295d55ee0e582aeaaf323c44a255778942149455e55758a4e12849c685e9089a1be48d886c9085e44b28d8c61d228e46c295ac4a10a4e4ad2734ce691f1e076c7ef51858af604748c254c98ba25322104c155041200b21efc3df17a15156a2a8834aae718fc8e64d278296349a9e1d3ff278630eaab8c0310c5a06b25dec3c3177939ae47288928aaf155c9158e6aaadf01248b84c2b879630aaab6c1df278955ae0ce819b071155a602494bcaacf111c2808468aacb0fb4897556380ce0752ab0c63f0c7a1552aafc83510661c141fc555d87a62f5a0bec17d1501556e30486d2aab3175c45d55578c2a1b4aaa2c3a92a8955561d0880eaa23175ca8848d980d2))) (q (ReplayFast.packedGroup 6 0x277408d91530202041c9628bb7057e042460c837f182a03cc0569277076e111c2c6850912322ff460f839b0fd2274c61089e70dba1b8c60e89eb176723a420b49eb97fa1fa460c85d713ba278433b88bd13ca2fea4f3c4e1122223ac20b49d38dd24a0a48cc36f112230845fa86e90f624ae4270481d93a654bcb58891913a654bc1bf811b22a6009c40e491993a6229e08d944e903b21b4084881d28e2301240ec18b103a0aec594481d93a6497c08d9277076e454c056881d12321434a13818b17e621b40798b29125a229c0de968513ce30224e9c9d32d51275624d94a4903b062c4ea86dd13a620f440e837f0236454c2f68c0d17fe54bc2ce87b5173a1704045c08b267927564e989d503163034a978bb493ab062c48c89d30236454c0569277076e303492f8bf30a1a2ca40de95db115e22ac43188cd09c2159c2b2833293a7246443681090202041c08d9153015a062c28689d713b230149628bb50dd24b4cb26942692330dfca92481d86fe5494283859110da0424079811b22a602b4911881d107a274c1b7925f2a5e0ebc2cf944f13aa213c42589d7180a2ed46048b2900ee0aec4f487970a9a5a9c48c49e98f6a445a4f3c92d125e229c33b827d260a1b744f2c7972a5927560c58c0a93a7274c60588491849274e420884f1819207608d9153015a21b40849223270624b448393910b4e111c28384e1125e22f433b893f0b2249dc1db85ed13ca20744f589e7245a50ec4ea481d8b2221b40849223270624bc33b88bd0236454c056892d120e111c28384e12722169c4f28101020e49dc1db89d32b72046c8a99277076e21b408381010b22141c0849223015a4e0c49689072722169c4978677117a111c27089e513a624fc448881d18163094ae78bf6903b224493b83b72d5248b440e8bb293a70944a2e92c513a627a4ae789d693cb21b4084922301e60dfc08d915306de54bca2789e517f61e5c013811b289e54bca9b4bfb8a9a2034602839b17f554dea9b96b183162ed2a9bc6dd0dc6308ca96c59f1771308e0c58c0897731ed4a9649e58dba2ee44f28c1b0dc6167c3da930518461e5ca96c8532ca21f82911c5cf2d6921b61bf811b22a6167c09d805d10da488c610952f2679488e43692232a5e5aa2911c11b22a6167c09d805d06fe4cf2458c8b1122121b61bf811b10da454c2cf961d027521b6436837f244654960c58c02a44749dc1f5886d24462fe428692d306a22fcc4368145249a262c4c888bd126a509c6029461122a302c3cb83952b09488e0c5886c982754dc999486d8236167c09d835106fe454c93b8c15180e54b459682cd17ea02b41db922307d62ff4926898f132621b447595251825488e5fa87b1076e2edcaf58c1f0dd2488c2f24c1380e202b49998c110a0a0b34071437fa4ee0edc08d9153028a030c95680b92d6220541a88c1313c227745fa88bf0f62307c3f2952d0bca262c4c688bd119a0fec603837f182223145c080a5005a51fc17295eb065954b660f8843180d304eb588c1310924b4e4208c0a98270d44b5888150236454c0619277076e4b4c1fd96b706fe304c3d8818b17e5304e609818b17e62ed45948c0b180206f43f285e50a3226344c388cd24654b4eb5b92ad0236454c05c96b3117d0dfe08d915301724ab493b81450bda177c250933306fe4b4c053952cad6b174c60d56b1ad765ac42ce811b22a65ad405c92ad181a275cb5c56bbad62167408d91532d6a02e4956818b13ba3084b5cc8bf027601fc3da802d0a864972b58d6b52d622774b5bc18b13ad5ad64f096b383162762b58c11b22a602e495688bf2d5f046c8a9859f2d5b51bc09d56ab8b3e04eab54c18b18194b4e0a285ed0a7e4b4c1b88f9aad4f21b40714dd58e561cf46ea414d80ba00ec0a652d99226241c96c56a58f6a4a72948c38525215a8e99a8674a6331ed494f52c1a6324b02410c6e910415a8628f8986ad3f19643434c478f521eac67e48bb8bae163445d469d8d3a12a261bcc47031630dab4ec7d328c15a6e2ff86570f5a1f82b4cc59b24b95a5e2cd8494ad2b09d440b8b24ab871894ae1569382a21fcc1f7838e80131944347826b00115a468d59187019a17dc1d6568f8afa15c42c285770cb211dc343568da01e3f3c1348eae833f067c79781e31cd1067e0cf81e91cd146968d281c2ad1759443bc5689a186405c1358fd6ad0f0fdc061883b0b8a172427e858502ed0dfe93b889106fe56742e555db8576576ab42c2bd0dc609f2b41d2c505324c9ab40c067052a073ab3fd44f14394ab608e92ac813b45a434c809d0425009e0108027019159f62a083048fb30f3c3ec567b823605baaacc0f32ab159e6a4882f5058a0b2c5a4552f87ee49da5dec14b2a5d026e04d80c895b3031c1554ac5977a59e456c83bb158959e61dc83c1158d59de0a289a313420522b3ac11d16292ef61de8bbcace70754099802eaab717fcaad56718332066c155566f97862b241e78bbeacdb59ac8a983f8acd7047c08d83f8a30b04648c25669a27a1394254500582960e0c8ad420f85de083c8028832accf165c22047a58d0e1ee43d2511dacce447485487252155599e85690b50e7642ea3c4d66726221e247fa56679e9a3dd410e8f3caccb01cc09752af8b1a4abab31c75d2ca1053e0a7816ea9b353648824203805a0554101446d8a2a) (q (ReplayFast.packedGroup 6 0xf462e987e90b3e521c08d89ef2cfe0f4498049f38f6a557a4f0c9e102fe570a4f0c18b030a266c2f68355114e14fc0a289e1144e177c7cd49e18bda50ec45389f313c20e5c20d8fb9145e28ec2ea8a372b8b1e841bc55c38316269aadcc41b083e177c26a4a298f6a214c7134a059452062c50254878f7217b40939486a2df17042dd858898e31a2c31686bd22de4e625f1c69927351bce0598be28de32fb41dd8c6c8bef1bc42fb86f2877b0ef463854a98d9652a2ac5c2892389559e31b87a4aa6f239444f5525a35a390aa7cc6452b6553261189412a94b131c436548b8ba657bc94d5459a97a1f82a0fce2f283b03546f25249812253e499e44dd888e108c24d95672492137296bc7a126094ae699c91d2a53338040ef8f2aa52b516418148cf87a21ec4467924ca4b70f6ca6442099a4e0822907c5cb097a4a5a467c8cf2243044c8904bab85ea062c5d5507b83160bd25d8c59722f52ebe08d945e974f030c9314b91a47a4e625c5c3f528692e1624696970c864b5a5bec5830f664a52569c7b90b112b06244853694d359d404249c18f6e1ecc4dfc78317321e0248cc5e90b1123568b781aa90c700ccae1431f8f420c7a13ec7b52c72483c41a4169907a4a643da816906ca218c17a8baf0e0a545471392e92abe0edc3f187ef04fa213c1cd8abf028250744e089bf11062e24589952d076a0c045c0919305ce3d7c83d836703ba235213ec7b51c4e09f45d54863a5321ed441e816906ca2e3c4318b90915f3ecc74f82691fe905a60b4835105ea22bc95c816906a20bd4457883d2532213c95f941e82d305a42cf82f52b7622be534884f14cd05a694c883d10ae05a45bd8b7d10c7213c17a48578bd64fbca7583338b822e720b4d2990f6a2c4c41e8ad3076e2464ae483ef05ea1b745d782b90e0605a4427827d83062b020b4cb89157e2e9c0de8115016209f445788ab10ae218c4668169066616a4b2b491995a64a643da8b13107a0bd45d782b9294a213c5c58b91037a2e1441783b5291624625c2c2f5109e4a645d887ef17222e2c17a83b52916496c5c254a596260bd415c8b8917562e3c0de839b294a2e743f783b51702496e180925aa94b1ed441782f517562e3c1cd83b5123324647d94ad3a5322c4c41e96a505ea2b4c42794a5171d2b4e17a96a526860ed45698b84a94b0bd41dd96a517122eac0de839b076a3f22a38cfa91f660d6c7d854178a8614f42e192eea7830a849f753a1867a4fba9cfc3f306a54e4601e810ea5334a6417a5383826a481c24952fd82365ab48a952d9875e3ec2969c7a11f894b4609b81310b11235646a88cd065921de2948abc88db1754236412f90ee04ba83ec0cb1d3d232e3d8811507860e5c3f682e711952ebe83e8bab10a22eba83ec84d20f92b4e5c58b910782522c56952b983122eaa18fc0f7063e4a9294cd417109e210c5d652938c6a1d4c369528386d60c02911d5790cd92f4e5e98be9109e2fba8becb231632213c58f5145898e451288bc6392565309614593c0984316241a294fe982b19343388943235609ac0c8496f808e25bc94b4c0d92761bba604c351248d2fde0f18bf697ff0a2416c4bfb80760244a37829117e655dc0554bf78c9e118c019862b2bc20644359939e84c300dc1304bf580be04cc0404bf3851a58b25dbc03b0332018496e8133027253fc19b834528fe521c0164bb583ba193c02c93a097674e2c24194610111020e23e886d01052e4e023843f22fa4732538c94512925714433807a94cb193c8d249eb808226f24f3c6110c7a0ed43d685dd029646b24f2c5830fc1276e3f087b912e31ecc18149199066244638282d89213116c041436987320da2436d481087920b614495428dc718cc214856794ca06aa270d2d925f9127e0c2837f14e11266940858888931ae425b437f903a301c40e886d13c2277408d91530202041c962810918320dfc60a80f3015a49dc1db81450bda112441e849f06de497c1d78bf5183e175c4268c1d0b3e1ed44f495eb0f2e152c2b38c0f088e142426e84e10932126c36e8c112866177c2e087ef105a56fcac587ac8acf49dc1db886d01e6042440e8c19093e497c5fa8c1f0bae278408d91530202041c4ee92c50892213460e95eb06de0ebc41e859f13d21e5c596854b2ad24fa41bf8c15015a17b43428135126e0b642b386e309fe25c499e46e38f6a137426f84450dba16242e094328acf126c0548c108a9724244858677119a48cc2a6449f889220746108843183d112640e886d13c2277408d91530202041c962837f182a279c607844909fe143c60e80910b3a2774064887500ba4b42224c81d183e0dfc40e8c150dc611242b2855f13ce21b44f089dd0236454c0808107258a2edc15f81091832276c07980ad0bae159c61086e90fca4a64949886b1226126c24f854b0a9a18bc3cc8b930066038a2b3c86d103a15942b389e113ba046c8a98101020e4b145db82bf24ee0edc1b7925f17fa2fd41cd841711ce2324af583328dc7207443689e113ba046c8a98101020e4b145db82bf06fe30540569277076e24645fe86e309c224444758c1f0736105a371c81d24ee0edc08d9153015a0dfc60a89e110da040408389dd258a2edc48c8bfd057e042436e86e90dc6308460e8c1f183227744f085d707362ecc45e89e5162d279e40e886d13c2) (ReplayFast.packedGroup 6 0x2cac2bb877710aa011c26382df015626ac29942db93be35d459588ed0fb635cc60c8a930c62063c6b780390d561ddc42a82db0bf22c4c6048d690d661e7ea158d7c8d5735bc20c8d751ae616fc29e85770b6215b46b8848d09aa117c2578cb51746109c65786ab11ea1e7a4efcb2b11da1f6c6b996cf0eda215436b82db0956277c6b78c09965623b460c8a930c62302447a8887129258a43398d1b08b6118c5168cf29813475c43184271a3633cc22d8a2d826a02224efc8ed16561db416d86d72d9e306454986310b8215e431f84c50da635c43498d7910761cbc3378945110206b418b83111ad250dc6b346a9965623b43ed8d730d521db442a82db152614f45b68b650f422cb2354cb2b11da1f6c6b98c19152635d460488071ad228b435489df2b593066327864d1aaa35e43b095468d531aa434586ab1af21d845d44a2d8a7a1e6c3cc8c1893bf2a4c318818f0a7a17f451687a113bd56b659588ed0fb635cc549863110fe250c6be81dd03d235546798061184a35e4392866d08b656b442a87771ae2117c6b78041010956b6476885305b535f6b1496be85b72cac2e0857903ba0b6ca418d5498132eacb5d8d6915265b5c60f48ed95262cac60482e30f2e15b42bc8d7d0fc248c43b4867f1aea1ffc3ae88ed142e56b451a4c098b8215e441a883316560a3c16d8b2b152617042bc88330f2e15b43ae87e0972f118caf04a939af65acc6bd8b972d7635a43ea815b2b9a1f4c30386431afa30246b78d731a3615dc2bd856d19e604ec249812d08c62a4c53f884f1521302668d85c30a8615ecaa9816f2c32068418785691812359a5cbcb971af52cae6b18b2b1af65acc6ba8227172f05a43e98d7c9657358cb6a82271aea2cac0f381d903ca35cc6aa8cf3033219749fe93dd2aa62e5c19e82ac96575b4cb6b853d23b635bc29e8b2b02b6151c68d56d786365afa60dc54718355b566b181691afa1f6c6b981e716255b4eb698d7303ce35a41128b12ada735a411281692da31f6c6be4b978a8214fc31a8b96a81300ec0309408ad9f14f401c91db1add5b36244946cad97116c23184651ade553c6b856c98be619bab63c0cf1a195b1632195ccad87036c67956c181be35c2a1bc5410a8650dab5fc15b1a355af68ed8d74aaa700ec29f85430122554ab5dc22b043e35d2b5cc1db2d6f19444948e6b0ddd5ad68c695690aa94cde99b910ead6718f4ae656b18bfe180438c4cb38a3e148c65954b58a7a52d2b56c02300520312905c58d2415589e28d85231961471e2c1883109e913be2f4857709de172a731c5151cc5467e1fc951307fd2f8663f8423193926f622d89bc939b06acb2e90a293971a3c13593c5233e07da1c0c3830701271622f93228f4f1e9c833873920d91e9e393872d20c91e8e0588be08d83272c0c589c48c5f18bc50a82c3138918be16982bf139917ee3b494ce8bf300e418b9627111224ac4308885238e18bc11588070f461e9c2fd85f90d82108c3395301812213b40339300ad531d8c98f565b907e596a93fc58724fd59be562966eabc300ccaf056038c66580aa4bc2c3292d4c8e01c932293ab17644ea46e380721b8a107c7c1041d4f5631593d4a7a30c449e8521b8c5a486aafec7472bf928262e88a08885718cc21553f9843a4fe28f9c23923e54e8615093a0a5271a4c9495283866a4a0a130c62f04c1570614d95c0aa77107ca9d4e1b9c360f42278c5bf09e156d601f94bcaa3b09048c4409f813e54722edc09f2b6910de2ed8436a887510c1e856a7857e0adc17a5687852a4714304939aa45f0f4491752cdace24b32a4dc3e52935525e05a949692cf02d44b352858baa4a12a9dd53b07a156164209584a537175c94d53ff87964ffa215c0390855472e20181d700d6472a946c7f5251947de20691f6ad0b177c2ee91cca64718cc99181aa984b0184612534b808e476c268934b13790cbe151832eacbb18b488753f984ae023c9fc40ef86ea03bc8bb4fdf861e0c4c7d3470f8e1e41d27c7cfdf2cba3d4c0f08f8eacbb07740ec905a9fbf3f7c7db81e71e5d596630886010f592a5e54b8a9d0a362a52b2bc19b002a00a404c9142a31f463c8b88601002a084aae2c62d27314e9681a8f57061e3bba96ac12d1dd9275628289d4a583167403f813a9f370a749d24ba18e2a5a1a411c3f70e2a030c960968710462e824fdd0ef21ea1c9487b49a78a7e3e6a4d1ce6d0b0e46fa4cdc5d713350f464d18a1113460f444d3499b874a57121e8c9a307a227ec96a965d13354b560c289a31421449628185d10ac215942f092d522494b9e3da88532b91290e2e8849b26fe596440c892d0ac217824fbc59b0925268e0c081870316265c4fb80290046595c4d149f787a2062c4fb4a1d8a564b9a1b2c7b506c926de4db884f135d286650c8849109e290a50cca1910822872b3fc7b510a64a7a5bfc7f30bd6107c29f814b16fd597601480232caf59745d780c8a003404c80082251e8d57ae8068ffb044a3d02ae7c1851335570e80b9049043a42fa1b4c3bb06d1269e0bf89a6a50f0edc93b4a05830e284226fc0b509bd27861fa8245024e588a1e8c9e107a24a1c502548790a65452980c2a301914a1e0c389969413162c9434a0593c228421e8c9e1140a106c508850d2602268c7dc8a090b160f4450c5301830228424f7c1811345))))) (q (q (q (ReplayFast.packedGroup 6 0x450e9629142896f144c21184b6a71b12849c656d3843208747d256d19d92087476b4ee5abba172a771c2211ddd3b267728ee3044e3b223a8c5230ea15b3e01793dcad97212ca4556c78172243a921c38924860e3ab61c5230a322d72b60c181156d5afe3da8834ad7b48dc93e56bb8aea446a9a2c5ff0c124d1252eca5908462972b3ec5c5105e13f2b37c0b513a5578621f855a9ac3046c09d4b2d9ac22cb21ecd3c707b256b60c3958182f22bc21ecc185278d0f4e562966f07a60f341ec8ae087a70f4c56d54538af2514a932c59b0f6a214c932557f8572105aab6c579227a455aaa3c29d00ba13b4a4153ed8e4a4fb2a41c099019150de41d87611069504631381e9221d4eee347826b03ed4e4665d842319b53336666884319954e3eae687e0a7172fbc5e88be9109a2faa680c19b2b8234029b0c5970b114cee19f8588a3df01948f74befaafe213c4288beea5170f4438d933b0e2d35f64258d7ca4a3093c3c4816899fb1fbc3f88cfd2689490632791fca397395472b87ff1ca143b684e90ed20fd46960cc819b05512aee3f787f115764d12876c361202d3bf61a889f09afb145c9b093169af7193c31391a49a5355a46944cff99fe38526bcc6af194135d61738c348aab165c2aa4d73883a0f44b56870309f915562aa87ab0fc135c6ac085e09263222c40448fd91fa24c22aac6390c6e15526b7c017010935b6310868b1ad319bca0886ec9acf00bc8e54d6380b2193c12e91a49ac32ccc1738b3a99ff33fc7e74d55988e1f4ca1a44598cc211622f8c5f11fad34a68de86452bb1346e13482711fa5343646888e699ff07a47954cf39f9240ec0ec81e103be3db484a95ed1c9133b62a1967c996b49449164caf9ac235440ed8d04983718b477e86be98330a64af44c09852a57a2355c25f0d552ffe23e928a951f066c2a0853f151d2e8e69a81e71b612e665cc81e703ca33fa5cccced03d63502547c699248103ee0f080fa935714f42bb856d2ae610ec02084948e3b13b43af871c90f31d5c9c7485f867a0a7c9f446df8a8214fc5cc46ab8ca20702354c89f11ca1bb22f9c25927750b6e47a8953129217cc33840e781ce34a40d885c30b8215042a182db071e0e4419a830285b715042a183051ace1aa46b196c31ad2039c69493410d5635d46b480e71a5214f4ada82db237a35ec68d8d6f100e306a354c0e71a52090435446ab81ce34a4185830d1a3655a46bd46a981ce34a48c98d7b0d52039cab78d288d53039c69486a9231235ca354cd1b01ce34a489f8d6f0a8e1aa42bd856d027615dc2b686a90cd2124c6798d6f08c614f40968a8e8d53039c694945b01ce090469442db807e14f42a18135021d039e29e85430d56039c2fc8d1a832b1dac36840e781ce34340ca80d51ac5065636f80350d5235cc3138723032a35540ee864f285626aa0cac2db05ae1aac9ed833d03291b7e2e1857b01ce05bc686885f1af61aac2e085bf0a8615dc2bc8ba31aaa30946bc84fd05c20a1ca418d6d02ce0654923839318562bb457986df15ed06566b680350d5235cc31382db042e0c8c19b8d67061e06bc43f8879032a0d5c1218d689747039c68680350d5235cc0ee864f00b226ac43f91ab0386094417040fb8c9e575a073c6ab00ba1aa46b98ba301ce079c0ee80811ac63554144835127b5039e5d186ab00ba02040959553006a26ac4428873033a359c073830f01f52e8e01d86aa96570c5407d485f85b6085c01a86a91ae6189c18d81af111224ac43f91ab10be35bc5958d550d5235cc32781dd1746343402c95d70386358c12882e10e4608f25d1c6ab00821aa46b9853d00ba021422d847d152635c439d96bc965714fc2a186ab00820664030802d01420b6a549c62703ba193c338485f85b6085c01a86a91ae6189c18d81af110e23d444288730d56151c54946a98d560b6c10b853d271635bc01c86330d52346c3ea8d7b0a8e0c6c0d7888711ea217c549c26108b6022409580fe8d531aa435548ed8b8643b23cfc45b01111aae3558d7101ba33ca355ca931ac61aac67980310eea1e7c4718d5503b626ac43f91ab11da0b823cfcd0d019e33ca355ccf31ae61aac6b98cf3006207a44d588891256189c5498d6305b62e8c6b88b2b1af2193433887250f3d2e8e679803103d226ac444892b0c4e2a4c6b182db01a634341238d750e76578c3388d550c96562a595ccf32d8e2a4c6b187631ae633cc0f48ba3263d2a4e67996c119e62a4c0688d0c952733cc5ff86ab1ae62a4c3ad845b09da14d2549ccf317fe1aac6b9845b006207944d5887f235635e44ef8d5501a219746868a9316561cac6ba4bff99e607940688d0d17fe35cc5d18c0916561d6c98f4b2b9ae633cc6bc8b2b2da13026391931f1af21cd4b684ba385b6085c5d14bff83ca00c44d580d11a1a2224495887f2356189c9db8d79260235543278191058619c25d1c4ab098e4c8c6b74b2b806207944d58881116a21fc8d582db042e277c8fb8d551ada0a7ca0d4a938c6a1d9c34349df84be55b24d5c2db042e443c31886271af61f546b948ed84a20a441448d79278a35523cfc2471ae91aae29e96ca8d5314f42a185f9826a4e4216dc6a920f623b459587db1ae6277c16d8d711aea1cec60c8a930b8615ecb5d8d692dae17e40ee8d5517fe05bcb0c45f98c621e7a16dc2db11da) (q (ReplayFast.packedGroup 6 0xf64a839781161235e4bc190beaf03541c1ec8b0b15e22b8c1df9780aa0f541cbc283d8af0f1e848625785af0642fc0bf8ba919455e0e2cf96f4aa0f0f64a839781a13a0d441fe577f8dae2e9485f54318f6a5814a1856f98a66330c28790b0ab3f14dc658852121612c162118b04961f1764acf4ae595d61abc57a43bd95ca5be41de8ca895cb2bcc58783bf15c95be61e583d718ad5b46127944523830f8c8f24d79960e1abc57d4ba5974a3394b7c8cca975335e46434ba5aefe2ea43578ba49dc7180c8e047f98d421fe2764d6d11d920864771577f8d621ae4664577d83be3cda447c88f24595dee1ed922caef331f42118c88aeef0b0c15d8b6aaeeb099c7fa46f381621bca8a7c07500e62cfa737ce05229e39ba102d14704095d061ea83db185147763748505016a477279ad5ed1cad2eee3578a8095af3cd49164ac397762b5c1e48ac2aa1b5434ba08b0a858333241608bda8be3430c2f88eb4a07340e41878f5caee702c4059952aa81f00c403d940f28215dc634780550ca209ac735c1c31cd61bb2bb7d3ef03a24fa43df816f0b9220cabb6d2c921c15dae31981acaed3590426a54b18c3a1c34a584205840a0e3abb3c07500ee298ab45c07500ee294a521c5031485529602394a4acd3214cb45565f8ca2597a0e2c1db038953c62df9668a69f3ce49a753ed8c424fb29f3c72f27cd505e2d89416a4ff15ec93f45a78b4e53c2af1c1e32bc55c8e3f99722a82300c4a0853d580664f528a2c047228913c62dc84f0ae57028436b46f989421be2538c03514e130560f18c1496fb1edc5be5383826e4e0ab45cf392d1527a642989e886f70ecc1bd51858b024612b34c5b32cd152c679c94b08de35cac3784bb58c4e2ed29f3c27127cd067e038819ead07066cb4155118b1e5442bb2c87509294bce01792f2aec7136413b96b6aec304742c447bb8f76557a279c4f302e95bc608f83f12de157862758588a3db107420f945299fb33f48f646238782210c31185aa8ab31564af0575f88e60212baec849109e2c42ba9c3fd185642720a9c38902a60e3a626c3c31899338eba98ce310863372badc2970e412f9e16982bf17cd5d66aff9126aeaf0b345b6552985a654a2b8fc6e92e3d5d563b190b0acab1c0ca19410ba28e5952081c10302164b12094c7b722ae451c09455618a7a55848d7575399c6337aba8d37d24a1333eba88851109e333aba8ccc9109a332aba7cc3717d206f45b54c3f97b630fc0de8b5aae9b13dc1e8474d8d5e1d32ba5c6790f01307e4268c1eae9331a44268c6a854f06640cd82a689bb163428084dcae8f108c853574590862c22ba1c7b70f6652a2ba0c3c907962b2ab9fc3c507962b725e0c3c9078a2f02b9ec3c5077e30a2b93c11b0bda26ecb7f972700595cee2e18176ae730b3415f8b1eae6f1f5449b573598962dbc0de8becae671a1470c5731a1523dc40ee8fcc8aeb15d42c387e0ae5f1a14b96c59b1c315cae1e483bf17895ca6b94884310923122b94cc4d109e312a552caa5109e2a82b93d7112ce9594e04882aa99d716240179652908f18e434346cf87e258f2311c6232afd169e4238ceb109e210c67343678b4e0d9a363c6cf0d8d119e223850108cd450e1fb8ba1264e0f448a14ba187ee2e84061858702e93b5674f8ed51fe95c961f7912eac4720e441b85872c455c8e1f7815107255c861a883d10b3e214c3da85eb0d0a1f5444189e90a825c6417f571f816a576ab8ec4bd0992172ab8dd6ed049d5c6600f811912055c5e8dd824e9ae7107c6b957158e7e40fab89d13917395c462e1816eae1f0a845ce570b8b361f82acbc6612b2d5c26b859708ae1b21444278aa2ae1721444278b0cae132c244268b06ae0f21444278c6eae0b30dc428884d18911d3628b874cae0717145ce57018e2a56aab7fc9bb017e00b2b7ec3ef26595bee0ec8f70adf31acc5d556f78a2a000ab7ac7b528634e14a18525b8f62496ab79d4990a655156397904095772aeca2a4d718ba61fa41cf8d709a1b0ee41cb82e7082e34341b356f1a64e4b140ba56b5802a0852122c3f515760912b20c6c32c81514e27e83d090771ed441d4ce1a2ae1622663cce1109e212c64d4c85998e3212469c3d702821fb44694cc78316331a52ec7f314b9234e1cf88d294bb05442f683ef253e514c8974a5794ba295a9abc29f23894c963f287b1022a0f7447d898b131a22f44668809264a203a2aed3572d6a52f42ae409b80d215dc2e584ef0135159e2b3842a936326c428f89b2addf0c0c76656ed808a06dab75ce571ef607a485c557b951a55ec54356e999c63262b73cb4b2dcb2d344208b46937326b44dc884913655b8e0ad917aabd716dc1c852f19d960c647ad4f57abd64bc410f8f56a5e34bc47b8550f863640daa5cc1a11e513fe610f8ff89c4338bc10f8e20a623404c1328e96a5e735dc15452f1abd6086c7a94f57a01a086481f4f45a9723d14a8790489e8b4bcc10d8f5c9e73107420f84f507a11e263c492f11e72086c1148f449e733d5c1118f38a5e31e24988822b25e15b8604a8212adbf5b7427a49e58ae22792b6ecd650e0e176c27b520b8baa482ab6dc77f0cae1e0a6bbc70707a235dab68d6d11d955b6612e8faaadaf18643de96d700590bee17d834eadaf0bec3ca56d39e925b4c7ae56d5807e530aa14c0952851) (ReplayFast.packedGroup 6 0x310c2ec87a106ed24862d589208cab5ce46dd8dbf12ba166ca758fd72e6a2f0420b88e7127e1952490c92117d51956bc18655124306f42d58b6c8be30f7c0a1889102860f7cbbf96f90be2318232ac18514e917c60a583eb018607f4893924287bf050c1ef892080b7195402d81c281f703ec7eb43df87b20d442f8904907be318c96782c9213a3cd492ac17f168d3cd679a8fd7053e0b02631c5f120922bc41668ab287bf0f641ef8c6306a21002631c5f12092318c92a8eb52552032a631cacb057e2bc22f8c5f1259e0f649c893c118c642729e0c2510e460d54146828f05020a1c75a90c3202e3f5c047868f0ca207ec44f88e501661bba9c8c5f115e24b3c585919f05662b74b9f841711ce24fc2d58b08a5531c0c97352558e465dcc97345f1a33e0f7c200882305b24b9c38193c101963f5c75a82690be1379ea2d8e5692e713b44b94d79990e32642118c7a9243050c4909049195b54a465082d1168d2486bbf8c611bb60f64490909d18c62c246bc8247217d318e1a882c9859232941ee8c3492435be40a5828d051e3ad4a4c85c51a4e16ccb7c891502c6033c08394fd1cae01f44904c6185c241245edc2cf19420b0c5e843dfa13a2f6c63082ef2a1a0f7c6524c61aa1632b4b528ca497b72b2c578950d07820bbc56e49218a6e21b485890a72b3e4e446644823959605fc5e845f18466405a1a6c3f70e0a588a160c0d51d69063606d90488287379c2f8945d0be209441a68de70582208c82481432a0e5cf484e892101860a9414c829f2186405c0c68fd692433ad4411887d81aa41220a1cde705820d342f888232092094493b8fe5053e030c15282991fae430c80b8143031b1a3c32882cd058e038406d96252162395c495852f08b611f424490a7217218949db41439bce49dc2f88fe50532405c15290c3018602dc0568145122a04ac160834d104641240b28db91b7a32946438c55186a32440c68c990baa1fb492680db093621f426e898b1cae24848c38c7b00fe050c2f989d3842e02aa411c2d713a60a3484e92772e7a208a4e9cfe506a52576ba080891cae252e039978890472d1c54380731cae58dc8fd45f185820d344a58c610de217c4411818506a22a5453d8aa10fda25745ed974092bb02b44ae89d3153131862f88823194a321c62a83d50fda0d445438c6117b64f0a630c0ad192225744e9d1dd0aca274a5edc5292162037472b8a97807653524a5cde7069a4aa441145f190460d44bc1434d85821c8c6f3834d2a2a0fd44f08b8b213a1c0c7cd90170be22a5c85896a912952a5e54b83bb18c214146314a9797b61414a9545f197a2321c64882550a0a5d54824434d9bce0b045148de7058217c41a6894bae7241221a6c5f1152e252c1a6852f2162257606e961d1cad0d362f88a97069a5e0c0c28a7527d2495452f434d88b6252c2f88a97102a36ec93b859d2ede25749f49689069a50ca4aec83112ba4cf2bb7c72317b62f7c28290b12d521dbc3ba90c3217e42e4310868b0c9a1bb44afc95b128e19b24a5c5f1152e1c0c4af894b030a5d060448a5f2f0a395a4a5c14524ee046c48a92c9214e2f644a5976f2d112f665ed8bd908462f924afc95f13921b04bc1811b2e812a5e75a8fe522a65754bc185850b0e2a5cbc5c7032cfa20ca54bc185016a2a622f8cbd1152e41242f880db01aa405c72b8eb52be63e6c02e86092186075c12f8fd6952f2f4462a8c35079a427454b9781986a2f449f49255168d257e38180bf12be17141f188332d121efc0eb5741937602fc4af88bf0b664c8254bceb51fca02d40678c911cae1c0c4a592dd2d110d3635095f285835be46f38a97194231a41608ce7077e4274ba083f106995d06650882301863f948a0c18515392a5ebc09271152e42c41a69140ab3f5d04acf578185822a5c858882301865d4e06b8eb4ae83144cb1351418a36321a54bc2c1028a2a5c0618fe524e24504ba0573dae7a5d4c636514182e60edc0c29140aea70ee4625514194f629d4550914124995d060618fe524e2541e62a8c35150e32944678c06952f0b040a28823024e2a5c0b79783263e430c3708ca5030a2a8254bc2c11046049c29b8dbb24ee16741a0925c90470fec84e86f12a0e5d045e842c1828a208c1608ca1069b0b3cba942c185820d348588a972f025e2a1a6c7b50a6e36ecb02925d058205144119783069a575498f9638869b05b41a6578b830a321a1a6c537089a051475a816f2cfa0d347eb825d04d241244a59016af072f440c28a6c858305144118dbb02360b042cf87b524ba14dcbc0c51b21610b0664382c12ea70b8482456f98a6642c4b7c8cc90a0a334ab7cc5332162146cb7c550798da312c1e68bec9bcf379ca83574794fe01dc52a4bcdae8e02c45e6574795da02d456453c38112453c72b4de79bce467cba993c315e1379e6f397472a2a56a42da85c90fde058c9b7907f2c3205fc6bacd7518a95d1ebc0919f86a20f626f3d19f2a2a56a43f78de6a33f0f6457d8ae315e22b2c1dd909d2f061c0c8cf85c50b92257c48a92c92e8e2be279ac1e103b2077c85c8f351ef55e2603a8b52af0b01dc5485747ae8e2c0abc1cacb15fa032cbc153c387fa4f0c84e5783816a3ad2983c0f70b1e4c1a2f8c25304ae09642f8400b8016172abc0c3d307f242726f3cad515c62b741808de6aa0f))) (q (ReplayFast.packedGroup 6 0x3dec0f2803101f642e431382c108b61274a0881ad042e3d14b0483e12c1602546a186990976005c021814b1e1a5844b1490c5248e18f43c7833706761b5446f86ff9aee52aa24ec62703ca222449580d1276e3ad4a6190c285833dec3138e572092079429b87572186318c853960f276e250c4a291ab110206ac06882171e8a3ad45f189df1fad03ee7bd90490c6a1d9c07d8217187d03ee8a290a70c661d9c29b845b09fe079435393990dc64c8c43f85cf284e46ac8c3892f01a2240475a84b92986127486185f313be405c7eb82951a85014e0a1805301f653cc01d94d3202e42fc6dd8dbf1ef6088443382c121621bfc85c873b03ba3f5c5fa8199184a4b7403087791e7204d409c814929fe2edc19b80a12c222e0a37fcf7b058242c401d94d3202e0884316937b214e00e425786ff08b6109c47a8953224d1bfe9bd90a7095e00eca6990170d1a32cca3787230eba3ad435f910721850b0601d8dbb1b7e0b0485c81dd0dfd0d161a2858890cf42fc01d94d3202e088431688672162490485c873b1636116cb618779184a3f5c5498945127a449a58dd0b9216242fc01d94d3202e1a34659877928de30948808eb490cf00eca699017044218b434682c12172219c22d847d214e52640d590c310fb222449593b490cf0b0485c803b29a6405c29b876321861934a3780851d6a01848fe8fd685831dd456040fb80a642fc0a1904910fa03ec1609376806f109c01b8f0c858300ec6dd8dbf2a4e405c16090b903c21bfe7eb80610be32fd40428475090e3082160c68d09125b3429b852f28de0184391875b09ae3ad47eb90c327f254dcb2f40fb81f642c401d9527202e0b043c196c2858342c482490bf26f6429cb6184af0efe54a42868b1b0e0e2d6207dd0490076549cae180fb08b6122443382c081f700eca939017209242fc29b852f09ae495c75a85f127f242e43bd889b0dfe1c1c42d93dd01f517c639194152d9a1d6c11b806121865a242f8487da092014c6dd8dbf1ef621f40f381d921723f5c03093fd2c5e0d0c7b4946c90fb42fc8248f7b00a6050c43e927b28e9559e06c8eb4a8eb41249bbc0e121614d6e2579322a4f7116c113847d0912429c85c81ab0e7a5a8a43ed0bf20923dec113887d216249043c18cb38a3232ca920d37b214e12bc28f932290fb14dc29790bf007641247bd84d72482063443e8eb4a4831c8c113937b0eb6429c86181ab0d1621fc49d965f08ff52747eb405380a6466c23f520da27e429a880d2411fad29c606990b088ff014c0228e57209211fc0f581b7217111fe022847f042e0f84ae147af842e462223fd0491cae5bb402b90491cae1ebc22d847f10cf42fc85c862120921cf40228091015608dc80b868d0fd63f5c98090c30ef64edc32682590a66250c26b8c0c8fd7094c3278671125658923d7d0490f5e395a0c6d35b0a6d014e72b814300a606323d7c5370a5e4d6423fc0d11d69015e06f90b080a73dec72b90bf1b7636fc23f82170442405c04a80532dd6076c7eb865d04fe506ca10838b03a20cdc9064053a17e3dec23f8221202e025410b9377218618b472b805308b6015c85894d30086011c78690a70f5e42e499593b5128a29c4440805100aa55c475a8fd72c2220b4141927b22351ebea698047214e116c04a937721861dd429984d705ba1a2c128828304fe3ad47eb96b91252580c44640578442405c10b84ff00ae034c75a4057812a4ddc07e82830d462af49244053a17e02549bb90c30d1618b4018818f1b7236f443390b129a614dc2978043008e1c8c3ba84d71e1a429c85c841928ea118c3268943128a29c42fe893b110223c402980570dd655c4b1484290f5e1fac187858b10b1219e43390a718c3011ca69486798c242fc2578b4e88ff3dec3168e5708fe42c4acd95c510ce22248a2892b2172440422d9566a20342c429b87230ec64404861559b9ef6395c6dd8dbf2dd6076c3ba8fd70a6614dc32e87df24fe1134acd5567a76a430cb54959ea76b1c949da4867a14e42c472b862d0356222449594750a6e116c299844d10ce42e4249859d2162033c75a96a90316061c86187251511219e0d5888710ce00c4ab38fd711c6567e0678eb4aacf01540c3807aa8eb1c8c3ba87632172430c23193b488ff3dec72b8dbf09fe559c85380472b3e5bac0ed911708fe11c47eb94750cba49fc3e6921cab3f011c3168e572b8a222443091278a32148ca6991270d7d559e7bd862d1cae00c46dd8dbf08c212bc9ea932311ea5bac0ed8953110e3f5cb1881af0cba430c93f875d051650640e9833700da559c8b2552984ae094c75a832f1fad542e10b913eaa0f085ca2d54c38eae4c7aa4cd6a9184a3ad47eb93c383ba4f06b48887f03554e4610b94c2a553117c2135257807e490e02e8084a343195c92b51278d1a405a79ac2170dad318e31f92b298c3119423090b9222e429a61fc6d50d323d125e0ce571ef65bac0ed863523423f5a4aec7cd1e150ae615c82bf05a62c8215cc2b92c0117c67eb868b2d6d0f7e61a8bd1037a2d1a0a1c3df028622441ef81430be224861f5927706a5195622d852e8be317c41ef8655186a2f44bc08b471d6a3f940de80b512ba3f5c64893ef245119562f883df0286052cb3f97390caa49dc7f28915076e4fa41bf84171fae239c4749735187e24fc45e89211892) (q (ReplayFast.packedGroup 6 0x2ddc75a84b91fae077400444b98512017499e957728dd11fe02984ab27da25448b68f7b2822395c4a3894d23561c940cd847f1fae0774549965d125206ac22d80351d6a429c04a8f0d00ba106c45f92a288ff3deca088e57006e09fc00281f784664b8a02bc0572a3a00da02bd0bf218600dc02980571cae3dec31684ab1b7636fc0fb901708fe3ad45bb889f10c258acb1890b1093b1224b6680890f9a59d223fc62d00ba51bcb66845b090642c48539631007223cc21341f79ef618b434584ab1b7636fc11980950bbe0e2c128828304fe3ad47eb8651281a42c4394963109b230344a640579ef618b4861803700a6015c80b81f71fae5a2402a81db0ca22e440e141f7806218b425588e31d6a2ddc44d889f22da45e443081af2c62486c85884c7214e10ac3d087d52189015e01b823300ae3f5c0ed8b1280af025401b823300a609fc1069419067a0cdc6a7403780ae4d0401b41bf928625148d588f103860004213405783ee06fc85880372092014c7bd805721721d2423f82171e8a0bcc6b284d11a863f5c75a90a704a2117c5da447f9ef6412402b90b903ce06fc858803700a612ac23f40579ef600dc0fb8057090f085c949405780a6015c01b81f72092121c7eb81d909561344853932308b637ca243c7530cae18d434981991be64f741979133054107de0df90b1006e015c0298f3903ee085cb6a8217218641242558dbb1b7e3dec7a284d1214e00e431982db2172079c22f84272af24eda16dc4d3098647fc1c086990336350c04a803b09a218d416d82af00ba05548f591b10fea196c72186f92c590b6e31a819b1a8601849fe959505b507de01b9341037e42c401b904900a612ac7bd81f72172079c23fc4d1138a429a0fbcf7b037e42c482481f72acd0b6e01d91ff02aa4b320fbd049218600dc02b8053095607dc7eb81d909a20b6c85390172646116c25c42db847e2c4a0fbc1bf1e7200dc02b80531b7636fc9fe865d033218d401d809128de048c23b848b0f4a162436187bd0cf506fe0c88037890e42c485f849d21721884824873d037e015c02984ab006e07dc7eb81e10c9e0b6c10b95c31aca559a16dc0d908fe3ad48f8901683ef42fc824832f0cc63ad49ee8297202e570c16d4037837e015ca8390bf090e127482490b900ae06fc02981f700ba430c01f84ab010a535422d80370c5746f48534487893a06fc02b8053217e42e431090490e7a12ac263862b090e085cae182f31aca3f5c75a81e11ac5121e31090490e7a12ac2438fd703c2193c23f9017046e2c4a243c03f1b7636fc030940b010a020408f8475090e0d12315d0a7217e42e4824803f2186194c7eb862b03c21934310873d08d64fb2329c03f217e0184042808108b600dc315c21722e100de31093ed12a245e409a8036893b06fcaf6805681f7122407d447f8d1a094c9759624837f41240df937688d7469c4a8432783b2089c316963104be25344a891ab22da4ec4000965c85b71a3488693f884bb55dcb1641f7aace42c20dfd0bf20923dec113862d00ae014c25584c7214e00e40df90b90e7a079cb2e888910c224acb6441bf9ef600e485f9049044e18b433494091fae0764b2e93230ace21fc444858d23562184b1990c3037e093c58941bf89fe01c46dc8dbd012a551c75a825d00b2575c02d81bf0ca611ac47c891f06520c9c84e95c120fd015e02b934103ed0a86150928a8323132c0294057a17e07dc72b904900ae085cae1847f21620b6c9b982f304a23f5c8c490b903224e74af142dba18644fc16d447f9cae014c25584c7214e0b6c861937305e609447eb8b97231242e216dd0a70c56395c02984ab231242e40f58143ac1e218cabc93b480af395c8248057217e07dc72b904900a612ac26390a70c56050c8c490b90e7a07acb0782db10c507de72b805303ee4124265805683ef42fc0a18f7b2092089c72b81e51625050e054805281f71d6c8d040538286014c0fb824701f600ec055809108fe5d4c858447f83ee03ec01d849c83ef4d0407d81f72162412401d847f01560244ab3447f81f607dc8588f7b209200ec10b823f0142405c23f90b90e92079c371845b0d22429c20d91db0c7e5a1456089eb1fad2b060f3825312a527ae0cc8061029252340b149538c4e193c5498943128a46ac44081c310cf000488746e383ce1d244f590a708be5a8c981447f847e405c10b803b1b7636fc9bd90a708fe430c3a98cb308ee122c3718cb308b64dec34890a688ff00ec6dd8dbf08fe116c23b848b0d221b8e0ec8fd72c5e2fd42c446918a324c8a23fc03b0972076423f44b9a60621fc8c38b7728de3ad20fbcf7b209200ec0fb83e1202e219c86187570dad07de36a90b903ce13fc3538217047e405c43390c30eae4c7c29b8eb508b611f412b808f214e4c0c371932310fe173ca139187125e07dc48086910971219e36a90b90c4e079c433845b08fa4edc853894511024c0a433c2590daa42e439881e70a5e27ac26b90a7225254d498146d58ece2b0207dd34101f517ee26c96b6893b091c3b7972b015503ee7bd85fb2172189cb75849d2162395c07d82471b7636fc36a8491008e18fcb4292970d2a1b6236ac4651966318cb138759214e430c3268671128a23c428c88628bf717ec07d449d81f61dbca6742c19fe64d7a07dd3411cae412402b8e572092) (ReplayFast.packedGroup 6 0x1a2c310864d08ca4edc4a18945235624ec47889df27aa0b747b7804710363a1c13284d90ddd206e0cd8c092736253c03381550d420cdc19e838c81bf089c06f47e78ef6494403883e1008e58523d2c45b087d18ae14a954285730044029821701b63d34821904520821e9c3168c712b8a1ffc444904712564ed422d84632c0e40f20dac2b91691014e00880530efe18ac0da87a5207e410c2f78ba48f4b0044029862b036a1e9406fc0df21551e960088169044e1a4606f8f70836b085c348903f1e9a410c822872903691a4634889df111a220406f8f712b8a42aa315c01100a6494431587a51f651ef6257903c8f4b40fcaca879981a63a7a37cc04707c118ae029862b0dc7037c0688eac8d23037c856462b8022014c3bf9251035e037c7e641af812a0a548b595cb0b4d014e0089251012a014c06d8f4d1b0e410c6c19045006218b434587270ca218ac3718e9f125209dc77a96b91126135c472809f0dda205c81d8691063606ba371c16920864114393868b1b06361c8a2903d24a20254038867b07c250841c5804329265c942ee8eeb2d2a04b42d3903b0d0a47bcb558a568db742ec1138f768d233bac0ab815d07023b9233dc65104a20a649e286db25fd194e0cd91472bb918ae8a2821701b63d348219045006227343168727111221843ea80568bf7223444991ab127a239445985db8d7a1bb442182d485bb0b7479540538022014c06d84b9819e3a7a23fc7410e6a42ea235c0d1075b3a7c1138eb085bb3ecc1138fd0836b31c43ff81af8faa411a07aceab1d3e3acc75480cd8356470c8fb4057a0864114823868b0ffe1af2029d2512b2a036c7d9403781a23a1a008c0112682015c01b80110eb2014c6dd8dbf1ef6033407a8e57184a3f5c0ee90b90c6a5a3c6f9819189161f342c480fd80762fd207acf7b0d261d6403881db2dd62f047eb865711c644cc5c340cd8022015c01b805301ea395c0c89017184a3f5c7bd8247035e3ad494990b90c9e03f4aef80cc835f091c3ac829105b903d607a80dd216106460088057006e0a146a140f58322004602b803700a642fc00890b901ea3dec1208de701ea3dec12084ab035e3f5c0da83ad216106d60a190170956131c8538b9704d206d475a43adabc625144788863241906d6148876305bd06be145832f1d6a034cbaa82dc81eb050c80b868d0956088407a8e57184a3f5c0ee8c251fae193c0a1901704421a3431091fd1d6a0a4402e933d09da42c439d846b0d7d03d631084ab2822221c44488f510c2218c35f90a70e76131c858401180ae00dc02980f51fae195c3ae90bf095654747bd8143202e1a3411081af03b6395c23f8eb500b2023c1d6889b036a00e4008449dac56127223fc03b0eba0a4402e946f29ea53548e896cd267a120c93a84a10b6e13520d7d51d1ef6050c80b82210cae1d740d78eb52d2221fcae281ab1cae06d68538483108d06be3ae81a385220b820a1c2850d3e07da07ac057006e1d74029828b01cb02a416e405780ae4d0402b90c300a63dec07a90b901ca3f5c26584d101fa42c485388f50e5e117c4a48a9281fb189c25584cb09a242c485380392551039686180f5217219347bd862700ae00dc02984ab01ca405c26584d12162429c397803908be109c47788f5127625249f386711d6a12e4b7540e581ca015a07ac0fd00ae00dc3b482e281cb00dc13f8d42802345e48b6818f083218cc2158011035e151407280f50bf23c3207ec057048e00da02bd0c3006e014c85f8057042e03f40a19017044252ca0a1c21728b6085c85f8dbb1b7e3dec31680950bbe0e2c128828304fe3ad47eb8059028642e439281dd14c9050e7bd85df042e02546dd8dbf071609fc7eb865105063ad402c8281213a0944316868b095636e46de814303465034858872909b21bbc4ad895910b645e449e81c70d760ca41958325036a429c22ec7d5176506d60c784190856109c492858d0f3211743f3885882870164316868b09564ec444681b5214e050c2638729216106d64788651031e106401c842b124a176c77a40fd80ae085c8ba80fc828736ec6df81b481fb395c02b8217218642fc345803700a612ac6dd8dbf1ef618b4110901708fe3f5c0ed80fd21721c940a181b5898e06d485897631d6903f6861865103b642fc02b8221202e00c431682170d16014c07e8eb504ee3bd4494888d0c56429c26390b10e5217ea315c8f1217e18b40c7868b0956106421589250bb715143ce878519f6431207ec19b006e014c6dd8dbf050603f42ed86090c22184c0da82dd0eea177cbb441b5850602540da447fa17e015c7bd8221202e02543168e57042e430c01b8053095636ec6df827f08fe42e4b7581b50287395c0a190a688ff015c10b90bf0442405c04a803704fe084430986090c02066c6dd8dbf11c6506475a881b03a6048c03687a50eea29c20dac4cf0715015e86190bf0d1600dc02984ab00ae42e4326872527da25344a89187127645e423f862b1cae00fc0da8fd70ca6405cb448b7727761bbc75a808d09ae01745f9933c8ca7532411886450c8e431485391d72ade3c320dac03f1b7636fc0da8061202e2ddc75a958b0512535404293db023e1674017462b88fe430c02984ab27da25448bc88630c5511fe861805309564fb44a8916d129a461c8d580371ef6504472b847f202e)))) (q (q (ReplayFast.packedGroup 6 0xae41328eaf064e3aaa15cc62d16420a4c45a88b6835f18b4854909f1d5a19340d582650bb503d6030865d010a02049ee91311fca0a4c5b08ab5016603d2066c77f08fe494404a805d019a42ec85681af1fa60ae4852937b216a19ec22d895304a236940648abd0b661f9c1f1467b807627aa15cc4af26b6147c66441afa15a0a5433d40cd8076494479c877f08fe06bc066937b10360ae48598fd112a6116c4f5481b84be1e6e0708fcc857318b4345937b14ae017404a819b0bb65974000803504c60ae414c879b018e135c377895b1276216c45993b123ee3f223cdc0c3024a397c76f8f0708b6254a15cc79b17b9098e8548a651f99033606681f381c242aa066c1f304c63f2c84f825f019a0a643cd42638c5a06ac2578a711f9906be3bf8f3908fe4944aca884704c6206c15c8633035606bc44490ab216624ac22f93b69037494404a862b052a00ec0cd805d005a206c33d9092908f0a5459042b9852a19ec84f41af8c5a06ac444886112560ae425791e72151001e06f80531c9a001c06c8de4800f014c008847f01be39347288e53000e38540b48f3924a206bc72783271c960254315806703360294016932710370a54033819b068e0cf48cb81d7291a53ea3cdc51917d119eeb61977716410c9e22f935a835f1dfc0d740078c5a1a2c0c7865104be0c9c2ed84af2cba06a47258001000e00d49d88df1111a481c49e89251caa1e6c35e40df8022037c47c801101be11fc02988b9108e380433d881a90b34bfc32688171ad919ee92880951a8e085c69a891f04a23dd426484bd05321be497f8f2b102e19ec3288d6d1ee51fee3fd8858908f351c10b84c9097a131c23f9251012a066c1138db51ca2428c01d80390c66247c54988471582502403082930ef6052497f920f102e57743f98b7295830eb46a38217012a0b741578ef507025774109920f0c0218440ab90fd2bb23b32549d251012a351c10b82271b6a131c85184c9097a12ac37c82dd0cf642cc4e2845b28dd27163198039084e55e454948b980221a4406f41f3857225344a891ab22da06acb2e8fcb0002097c9d840df83e6037c06a8eb281bf004402981f31ca6494436d8f7708fe037c7e988b90a6e116c244847d216a429458d8a929173014c0f985fb1ca5037e06f89c483e70044029925103e6219e0b483e10076173670082271ca107ce0f985cd1037035474345cd83e63dd43458217002211fc928881b138a3cac328825f17a60a647b6881723ee1734376481b80a607cc2fd8e008b9b239445c41f3842e004423f805324a207cc2e6877b1036252452e8a570c5a176c4334a5d84be0994748486783565074433847d0a6d295e32686511f9d206e92882170b9a206c4a4c0d51d61206e0528217012a066c316881b04a20a4c45a81ab10ce50740308082916b22042ed88b50c9a47dc84a481b8c5a085c40d81ab2cba00d459082651bca3aac73f806108fa106ca4692c8903722244958b2104ca479c75745cda28a173440d89491d62428c4a7c929247a06aa4a4c25f0ca2451431685db116f06ac433c0d51d55206e7e58e910356099444088b5082a0b522e6d1452812392c0d58881116a47dc7248293283507ce10b801108fe014c928819b12921734728881b129e3f4412f8bd30532425c40b91f7116e22cc8b6885b12764ec40f98866929f01746db821724a2025414a862b2812032485984e70c4e253c0ae85371e12116c23e8035276e273699a89cc9037014c72885fb80ba5b343bd45cd8022494402980a5042e11fc345862d0b9a271440d8251053203342108a570ca2176cb2e80010bf64ec2066c62d0199206e928847f138a18b405282171036057429b845b158229747e78a57276e2c6e99a81aa958318b48a284891e0638544e68a718ca2097c2ed481ba4a211fc4e280a51036295c52ec25f1641295e7e58e1508fa27ae43692a0903718b434592510336252410b8095035621fc4448881235624ec43088b505721af425887ff1036357470a8da5028a1f9cb6849c5852a06d24a7c14503365b440b183810c5e04924a4d55319f11f9e52e85a68b9b18b410b801108fe014c928877b228a037c2e6894904a20a64066c0cd0ca2176c0d5965d212200048fb91a92761176e345887f1112220449d8861116a176a066cfcb019a3f222e6d1450c5a1a2c10b85cd02ba3c0c3f389cc92934514052821724a202540cd894f0356252444488610571253e7258fcb1b4a122402e825f25421b0445f9320929318b43458217035612c43f3c87f111222048d5893b10c222d435e87ff0fce206e328825f0d560b541bc86ec8fcf385433dc48928dd037eaca877a80a7004402987e701be12ac7a69043208a40fc394868b1036085c6c18d8724a202543cc867b123f177c1c5467ba0861a2c92882950cf63eca3ccc799207d23e636d8691815205a206fc7e70d221f9c00880530152037c0b447e78022014c25e84c901b612ac7a69043208a1a2c393881b0fce12e2479c29307025082423c41d28a51f9e10b90430e4e1a2c6c18d8724a2025437c87e71f65206e31693952b8911ae23580368fcf19ec1c546f998124e6c315815123c90ae6316963280a700449288053057205a43f3881b207e3d3482190452082119431693b5128a23c49ea86f92079206e88e8f390db6037c7ba8f731ee2) (q (ReplayFast.packedGroup 6 0x2aea32dc0cb253e3e6a2edc0d51d5e0784748425784ae3a5c1298e908a173abc74b8eb11d221a3431087ea84af095cb6c446ba4a20a740fe816908d6219a1d6c3ad1d0d016e371805a83bf1a7c331975a800b1f9c008800503be176c28590428a5b00fca17450ba08a1c9c2d38b9d0b6a1fbc40d850b1a52169c3da90470fc21ffc2cf8ce515460624653450b8b8a065c31d93cf2272463432d903d0a1614dc27a450b8a5a40fc28584af1991211e5a48b6b109e2dc240dca15147e213c51945db903600122aec5db0ab9206eb76877a8ff7194473541df83be1f9e002879d808a02a48b8479b8f720d4a37cc099018e17348e746db8846428a35dd267010d1a46933808084bb2dc412e8b6a8cf70fcca1a462b8cce2e6a2fdc0990c5517c66608c7a8bb73334427884919a115766458c8d1082321a23fc5970bba1572215cfd51f96151c76f41df8856077c00280110ef611fc02295270bb6169c3da859f2b6a1f822edc08129aa500406f9601164110ae0ef95ed000908f604280890b3e59d20efc23d000a004421585db03be393c0f08e1483bf07ac0ef8fce8bb75bb400245cd80ca031a215c0452a4e11fc21582ab01be2c840db877a88570114a9380910156085cb7680db08fe388c7288e531c9e385413586210d1a19349279624884f15c43f0440d80ea2d521f1c3bd129601d44208b56877b297c4208a6284cb461c004423d84ca0014008823d05250cae72887ff1ca90ca69f18bd4847b0114a9382cd08fe01140db877b297a217c65393b3057608f4b00804510be474c2ff956324fe50d4a4d911b07790996002801108fe5bb43bd82650527036ca0e4265808a52f442f8b71047a10345a4425d90822dca11ed09b0ffe425a0e0c65d0fbe25720c7cc890a32328206fd31104b2095c7594007a01e096485a4005802249440038005047a037c0c78fb326da41040e0903f1b06361c04a80a9123e097406b8e9e84bb00ec04a946f053209720e0cd831b0e12720c7c23d01be00440e0925081bf0014132903f0efe004411e80df042e00ec82190450e4e1a2c7a6862d031e360c6c3800705263ecc9b6865120824decb158bf5207a196420c8039095e306c35f894d12a217f48bc842b084e1e7422d9217208d0a4e008823d0076494404a82651e7200146c18d87033601840408085005a05242ce88bf28fe046419b94fe84cb08f4002800705263ecc9b690412d9a01741324293800a08f46c18d8704c508f60028e2f002200149288f4d000e076c7d981e92082565425c4005800e0b1400241c180c200ec04a819b01020214abb83d1019b22fc8bf4037844e42ca002c01102d202a4003803703820014795936d1ee60334743826501b23dc2066c05d2d9a0332002c011006e070469a8d3724a2098c7b880f500c200ec04a82952d02020431580052c9208520e0c011000e49440f381d9038208f47488fcf04ca03647e64265ad9a12240318089026a14bca5684fc847b004492880070382079c11e8eaf174636cc13180d92151098e030803b0be108f6008925128124ff432e877f27ba0a4ca1a85a6838307640f3803b012a0174a37808103823f3c244879a83835a04315833d24ed016e6f280d91c99015e02b8e0103d63dca02bc1e703ca393a01bc05700b600dc700405b80ae001c0f2941c80af001c029801124a2025414a862b2d02019c0e981270c1208541f3912280a74a640f281d91c29001e0088053000e410c8228e2f0e4e015c10b80df00b61dfc81f81c11d3e560c26c8b608383016c3bf8f39042e037c01d9043208a1c9c6c18d8707c6494202dc21701be12ac01d9043208a1c9c7a6862d1b06361c9288095098e12f4264891f207a094401c805b1582502447988592081016e7a680390832094410b90430e4e18b4345818f1b06361c6c08d8524a2025437c82991f664bfc32888170dda256c4ac916d10b645e48b1893d035a016c0e0842708561aec1928329065616343ce87fa81bf00ec1f0925080af001c00880531c5e05a406f877f207e02a482190450e4e3d3402b904126f640f42578b5c80af410c82287270c5a1934193903d00ae251411e93b5208e116cb034057a0864114393862d110224f4b2e8057006a481c77540df8022014c0038e2f0076410c82287270d163d3413180df1d3e09943bd90410b9a01847d982772d6e254c26b845b0a61173631680830a6e40f422d887d035509968a29409207a253c7d942638c5a12ac26386bf11aa40f206fc053000e38bc02e803b208641147a6862d010640f40d588891256037c29b845b09124ed482040df800e014c2fd8e2e800f014c008925108fe037c79c877f000e098c13286db0bb634d47b885cd01e9176e13286db0022494402980df0efe001c1318f3908fe089c6da81af0b9b351c10b803b07c702540cd805d0bbe247c0a4829925fe205c5b982b9a25e5332132c0110d22001a131c5cd0d21001e008805324a2001c10b8866800f037c00380cc81eb036474340cd81c23dc2003c01101be001c06680f5215a036475940f58022037c00380cd08fe03d40d780e10c5a29747e68ead0ca201642ed81ab213e4dec13140f5819a1dfc23f925101ea06be85580d91d6103d607a937b0336025479c803b01c218b403090a91d5a193413285db2cba00d478288bf010103d601d80f5035e) (ReplayFast.packedGroup 6 0x3dbc852900b1c96076c135917c84c342b48068e4d1ee242bc13581db0ffe2c8a12ec7750cf2445c2dd85c11e720b642ae80a5014206bca0c81d30f72048c0369218841312bc75580d31c95077e795819384423eaa0c7c6a112821fd433f959881eb118c5da4005831e077c008800501ea082482188670e0e1bec12e87832376411c02290410c420f443918d831b0e1b8c22d859b0a561f84a9385830f661ee48ab8ff50c8e064c346903d092610641318fb30c9e19b44a189450bfa23c43c382612062444477546e38f3a14ba0efc1df031f004400280f50412169c3da825d20860114a2c859b0f3a063a337cccf191111fe6678c891916212c643418f831e14dcb8a418fa31a14dc81e818f207d077e12e8011000a03d40ef8209008a1b8c3ce937083bf08240228783208611fc2ef80a903be05a223fc04508fe0134294892488ff15748de847f207a18ec8dd8ce3208e108c3ff865b998232f212ec0f5000a0044b7682098412169c104925104ba0a5c7d9829d1d3e016414d825120863d3431680950d3e219cb5287110e2a084c94580a90a6640fc39f8e5f075a1a0c8204209a4a2097414b8fb3053a3a7c02c825120863d3431688670e460eb41049040875b4db453242098e0e0f443828701053a0a6c04a869f0cfe1d6c342861d22ae40fc1d685df014e0824054821284133a7c81d80951b06361c0a581fd11be451c1c6878f05fa411c3ff896f02ee082481e8fe9188a151c775810f019e167cb3a8e2e875b157488b87bc84bb494482183ad0cb6097498c82ef0cde410439c8bd3103602c474f85fb05e23eca337d3730152195c9f78fb305e21cfc81f853712e612244f542f1908e2f4c0de8c36831f063c2578cce84bb196c928904305e2195c33190411f661ce49b6825c8cb749449b980a9075a3d346c18d870cde1c0c3da93192d4a196c04f88b507023a7c818815d179a3bac18794668cdf1c8c92893730152029410b90431e9a18b42ae895d20821e0c5198fb326da193c33789451102443c0d59411006a40f47178eeb08fa28b2519c663065e4f744f5ce9f019e38ba4aec67f0eb61a1481f843f0f79254e0ed8e2e929f0374717494b80b2299245ad25106fa0eb243ed4bd2d6a5c5a433c197033649421d6d2510d3e5d420c6c18d03b207847b9418d9e56079c7e740f5800a004407a83ad0319206eb848af28e17182c32f969a875b02a405380a302d2206c1d682cb10cd0eb61b2870b04260eb2433c0a902d20b1412e486183022bca40dc0a9014e4dcc1d6d17124a106d60da82bb2c0106be7e684af1f950636008800501ea0eb40d7925110361c5429991bb031a211c1668ca7031e42ac3ff90ae835f004400280f5075a066c34f881b052e0a6c14e87150e224a2c299818d108e0b340d78ca7031e1ffc7e690af03b2562240dccad17de0b0c15d88468fcf40341298fcc8e9741e47b8830f1e090eb600880f50b4d06363a0874b215503d60028011031a03d438280a9014e05a49b991710f110b76a4896a7058a2c620efd3730f1206e489f85ff0c0244b439040f581521e7443e870702d21c8c9288d6501ea0b143ad84c702d249443f3881b03be359431282dd1ac60eb2371d4bd24c901362cd8861009a166cb06803f10c118ee2f884232dd111ae64b884119290636002818d002211ac3c196ed0cfe1bdc382925126fa066c04a87f30faa1b8a235c63b08d646ec932463b8eb61c0c1e886f70e0a17ac391925126fa066c04a9373013e4c64b5282ef0296029406595c108d6219c1a9815d28fe5532235c75b26e10636002801108d606343c186850022157431d92b308fe10542edd6e90be21454929450b9b6a36b42578da8831b00140c6801108d6011445a91710b36116c23595930e0e0f4437d875b008a065c391821701425c5c3f085870af215fc2c187b922ae191c249835304c604d403e8149005a058c07885b525723a6c15285db01aa142a45ac005116a0636002801108d606342cd8529008a2184492c7210c02474a24cc5ed09312186a5e9230831b0044002875b031a218443ec169082a0adc194486190b211ac4308045032e028447c892510fa0f641a893ef07a6095c679917c924b467c20048f9a502454a42cca19147628dc421885890c308dc9b9446ba4a2066c34f88610e0e0a6c1e888f90f06157433f86851aee4acc8ab854128f2494414e8297012a11ac05281fd00b60224042859f2cea4f8455448f990c2494414e82970eb610542ed96e688d7494434f846b042523ce9e68da691ab1e4c18048b58e0e14ba430d2510d3e066c9be93730296029445a87832db615749d3867f0d0a1c8443085b311aa016c8da84f691ab4714a37805322fa0afc06d8b3f168e1444726486190c2016c04480850b3e008cab6861d0a8259d2430c4f1238a51bc8d8805310c122d69289373014a1a7c9be875b116a14a42cd8721246217fc32f866111aa16bc2d896850b122fd4b0648d58d3e1c843308bbd27060d4c45cc89107b105de9408176916f538c8e648b58eb649449b980a50d3e4df40c6887d052602245fa83511db121f6996841507b20d449f785db2759219e9d08381174634d46da8db11a1e356c3168d6290c328644da48599432284240dcf6f044e428a3f3c0371ee503d60d7822701ea3dc2371c70307a21bf437b91df1a02))) (q (ReplayFast.packedGroup 6 0xb5c45a9423050e237c01d8083010e4b747dc835103aa17fc30587ad2461237ea1196092c1605a43bc88df0b3657541ec83512bf2075402385ff029224548e648df8a5e57541ec835103aa069c2ff84fd256653f4a208276916b15740b4828901222fec0558043008e510413b886788b61efc0ef86b90dd61fee4dc81dd03c638023dfd0bb21663dd48088e511fa2189c60a465b8f462b3231dc1531d6102fe00280bf05b117d612e815303be18ec02c85f50c421fec85a463b84ba054c0ef805914ca42d47279771201d09de2ae82772166394485184630c7617f6660865b108632fa13bc7870d7225ca0a9ce8704423a5a05fc0f5002200140c787790e46085c05f90bb21663dd4808864d04ea394435e8eb102a609c47e881dd22f909d631381e92856504205fc0a5000a085c07a8011031e1de439180bf02a609748be8329102a2e74b1c87b504ea09dc2cd847501fa45ba13bc52f010a018cb3e427584ba382c4dc868b14ae1884376895b12b2251c49e91810cda17f422d88f1245624942318e2316ee37920a9c0a1014a054c137d3db06a24b720a9d1ed02a62e74b1c92e70f7e172429788b5067a0fe20a9c26f04ea219c13b859b11be0d447f281a703a2073c20084930c161edc918806b29a245bc90e815311e5237e0cc91ed11f20f6213bc52f0bd222dc1a8859f10da069ca7585bf04ed22de03b807319825e12433c26f033247b437588670a52166c47c8aaf1a22343ca758351077922d62cd81990bda05dc940833d034e07440e784930bfe1edc45b48678a5e17a41f183510b3e069ca8146eb96da2dd44248b4a84eb388c72982711bc909be8f683290bd60ccc3df852f0b3622d4a7540bf8142029410b818f0ef21c8c35e80bf102a17ac1998b9d2c721ed413a91ef04de1bac294859b01151bae29784d709d625748b7843d0b3e0ef470589b9124a1a2c52b86210dd6256c4a3866d08c6388c416c26b1c290ef635f83bd0c591afe46f8a5e877b213c0c38a5484df1b048be8e0b13721a2c52b86210dda256c4ac8947127a19b42fe86bf08b614bc43384eb124a25745ec8423109e2f3a05fc18f0ef21af405080a5042e1c8c42c882d04de47bc05f845b0a52166c99e80cb00d217b40a28493077a382c52b88e107f626e4310866d128a24f42fe88f1240e53442ee8bbc93733dcc72781db1f9d23c63ff832b1ef207a485b48e18b360d443dc94170b110ef62ae862d11be1ffc35a83bd122a534419590b71faa405460a90c0817f47bc42c855d0a5e17a4275886711c224944788401017e0d4c2cf8fb9027622fc1308cc1144123c62ae83510f722574478897384c2196a4aec53d26c124968508e4b03c63f2a478c8f1124a06144218aa0924b35e42f880771c9523c6420884f030e2a32470d1ef10b218b446f83bd06a2167c09d8401020202fc4dc802c91bf06140c38b468c5b2db40c58b4a86530ca49f2818b17d509be137917d065218b4705881717da213c5f8426f91be09bc7e982672025237e804909904d63f22416c19927d220b4033802d067a0cdc0929196916b066419985eb17161f040918ceb0b3a0f623dfc83903320ccc2f587bf2a261f04091967d0ae233aa3dfc1a703a21efcbc54839866617aca1a88390ae653aa433d2b30a5e10f4a5286070bba0f64b7f8145020a058a35ed46f0a52587213ad3e9171620b2137c27504de3eaa316d0951f92078c72445fd8d161af4470862d1ee503d600880f5000909de27e820993ee14ba07ac18f0ef2534c023803b008608cc04a872304ee0944141828104fe064410490b31eea39448518eb101ea3f42104c55d02d21c8c35686b9041216cc04f943d2452157429784d70cb609847258eab1ede4294b5c8fca84c318ec2118ce284130984297859b09264cac104426189fa1614104c17524760f620c8d2cf2bba20da0c7c18f21763dd410490110d1e1dd48558db71b6a1c8c130825105ae508c2fe8fd110ce3ac426c96b91ca200ec04284770321219e1288bfb051a394484b81db00aa205c3fd45fd8eea42ac4718eb10d0a034ca368e5084c30b643ba90ab1b6e36d405282611fa209ac8be868503b6219c728426191c619749ee8eb101a63942104c18f29a600ec7288775215609dc14180d31d61063e2fe818f04122e743ba86a10d0a445a104c2d90bfa063c05280a1173a1dd42ae86790d0a445c2858209035e09842578f6f214a36ac805826b22fa076c7258867811202143e687df2ce909866d787cd0fbe1f541308a690111082679c81992b1650649ee81d30f72048c03682091b5e48623decfcd1c2a034c74845fda9a6011c01d823302d2063c3ba872304ee0944141828104fe20dc2ae86ad0d7251e40d785fd095e3dbc8528e4b1d561364b5c45fda15a000c7b8881703b62dd213bc23305b1063e342818e84bb09dc7e98fab04e23a420c7c775222e063c01081990032066cb0482d7010a17f44e38a25143e147c12e45fd835e1f542fe418f8eea3ce4b31818e84bb42b4806827104d63ab44718fcc831f445c3ba8f39031e1a843ea825c84ef09dc68d826b1d651a8616b81690aba1c44257878684bb1dd479c818f0cf219fc8a391170d42097213bd01304ee3a5a3c3cf6f0442402a388d00d04423dc2350cfe90aba176c2fe808928de3f941a883ff158a51e22fec261095e) (q (ReplayFast.packedGroup 6 0x22409c81351a6a34dc00f967526420d443d987c72dde586203dc02700f614ac34287788323388c4168e5281a717b41ec407b804e034c3bc84c7002202a40b480a709561c8c00282d904a20644095826d050e09fc144949d22e21e1431d80b104d225cc019805108c6218c47788f7127621a403d81e91eee3dd4345864d236d09b60c880270152029c136808528de3f948b880270bbe0d442cf801f026a058c2e185bd029659d417f87c71d9a5862136c0270152001416c80d30ef2131c0088169014e1c8c8b88011000a063c0d7963905020a341364191804e02a400282d901a61de429383d10146029c0c88199050e0a241ec814502ed064601380890152034c053819122e2063a15cd14307b1064601380a9000a0b6400881af14520f62069c027000a1dd4a8e8011015205a416c832b0322034c471827f0779034e013834d0656029c06996350faa5182069c0270152001416c81910eea56e4a8e80a30bbe135489685bf0b72128c069828d24ee031c2e6802100d20c9a069c5df09aa171c2df80a9000a0b640088169077a0a0415c81af08ba034c74381db1d2111767b881db1f990ef638880d30c750d361a68027000a004405482d906560644146963904ed0d3601380a9000a0b641958191002209dc1a683d88657009c05380850112008408e806308ba009c00287752b72177c26a85bf0b72128c193c67f0b3e3382139cf770442404a0c8c0052a3a1dd40088027015205a40518e53000625cc14082831c9206446f292e1102e136464b8cd9109e335a136c26904ba02c40ef826d0f7e118c728426d97ee256470042698f0e428a133c26721421194725426788be1184727402787c6009a046c5150a322d4a013c011000a009c04641d39d5e077474340bf8c42189c7ba40b191c242ca013c02701621c1437e81d3003e4fbc3e093a1106a16d42e485eb06a202fc97741c5a1523dc40f48e4c804f02c43ae8027038a1ed43f0859f077907163ae818f0f6a49943f0859f0111009e3b180b128861c0c38285eb02861d7439180272c3a0b6410b80a10d3a09b48be968d116a099c0e287b511e220bc01d83bd04d2167c09a967502960214a5a845b29a219d478189cc84db17ac0a187b504d907e60fc813502c509b61368f7101ae3a1a136c2d9014200ec13681f91fca167cb3a808508b609ccb4681dd1f9a035c7484273904617bc8548fcd176a3ab2136cd5b03ba36c2134c1f906a259b20fcc08107b2008447c402781621d740c787b50e0a1d8ca2187030bd6050c16c8217014a02840fc8027267a032caff806500d25a4c8bb895d29a209a493b83bc84d3063c3da83f504d23dc47af85ef165909a61de859f093236d46d68db1064e36a20fcc18f22fa099c478882f077a0d442cf966d0296349c1c892730f1e444409d41c581ce343c1348d5a8163050c3ae87630aba02c4612828b0cc60cbc9f7832903a60d443dc834327420cdc009801f00da05d41c49697038a1f842cb84192592043ca3d8ecd1586176a0e2c7d72c0e142ca3c93bf19d502c60d781430eba1d8c391826d0652063c01d82d9042e02c40e294f529aa59841a8837f03f209cc7b88f2b037a17bcb948c3484e707747ea831b1dbd07e671d90b6838b5a3445a82670c4e07744788fab1fa23a447ea808f0ffe44ac4a68951230e25b40fc93d106aa3f0419a83fa816306bc0c7803b0e4602c4a7a94d5124a051435641af8dd65b94427884316dd02c616c80a5042e0ca42ae968d116a071413981af0dd602c4756851916de210c5a340b184ce23c4058832b1fca0f9c1a9432b9556213c55941af83ba1f5c3e380fd1aba3f446ad81af0b1211ccb034273916a5a343de864f04ea09ca0e2c32904ce23c41fd83ff06460d4409387b90bda0714040808900c6538c2cd8b84838b5a3445a86270f7a193c0e282739bca09a4711426d82861d743b1829105ae05a4a1187110c7609b4139803b0102021c0558fe5026a0094b0c89db1d9909ce0c786eb01a60caa136c29102860b5c0b4863b2c1209442ae875d0ec61c8c1398d770f525344136427384a2157439186430f5609b635084190db6219a133c26d1d22099c74b426d84e609b47d549739c0239444acc2211c4524f60748131021d2496a37972d2c3923c67548fc904d2402246fc7b90b76170404080890b362c9a45acf3d1e5609a474347118e2242aa3fdc0cf01ae000a3c2d0091eda088484b46ad922a53422fac1d1039e17fc00981b88833338cb74408d811a0f8e8cd800485db167c1a94277916e0f8c375418f8ff633fa07ac4fd0a5d02fe29e8597034902360088005031e1de439180f5017e094416b81692c165824a118277102a19ec96786ad0c761adc8a881df0bea016401d808301560214012808d08b6219c3c388e10c4210643278bb51eee3cf434586ed12b6256442d91632302071c3c281fb05da0c1c7af46b78cf60a1c9a281d48beb18ec0ef80590ff617d48598d7b1ee91ab6146963883bf077c7e84277831e1de416b942302d20944391855d116a18ec46f82b104ee00ec05580850102023422d83511fca0ff41aa886703be1ae435686b70dd62384327866d03ba250c79e918703f523867b98221201d219e8598f75176a3f4213bc55d10ce14bc13b85dd0b2e4d24a4083d924e20d4a13bd2c904ed237e391818f0ef2) (ReplayFast.packedGroup 6 0xeb628085110a0631da150ce23043238020e9c0050c7e063413386a08387198c0cc871505410646bbc8c9a831b15c42c19384815f074c0c887bd0e061c14057961d000a1d5c3a987590d2206346a1917d0be21f9a057c191000a1ef43a987590d2206340e987051a861c0c3ab872303862c7c58e850d1d5a42a47b88fcd015e0eb2423c5050a3232423dec00511c21ef442385cc91c300140c88693247e02a494948dd847e1ffa3f3c7e7207d23063da970a916b03b417f48af89961b52434c2c915e1219e0ba83d8909b42a47268463213d211e423800483a7074c2d34847a6820632416c03f23a520ae04492610b36018c24641d3800a4d040e948239082285a3ccc5970f521f821d6c62707590b6e20e841f2e99074e0c880050ea61d6416d419183a600140c887b52b9247fa0e9c5a7000a06449bc81d2846b005c17f41d3846a074c16dc18d035d074e11a81af032200149cb879903a508d60c8800526f2169c11a8005032206bc11f80050ed24f8434c86350db219e454787690ece3ce416d47ff812a47ea11ac23500a606ba11ac0050c6a064434c8769046a1b4a043c03f0c82065c0dc80872e8651623c3c68501091a469a080048cdb13d48e384531735064600293410321140663d8501192119660ab91ae8c57477c31545f181c2253a245c0db0005109e213866686c3132ca18425d807a1a42066c0a3019906460c885cd04ba06442f88091000a4f84029818d0c6a00ec1b096cd1e7251bca6a848b04d2169caa9802d02321964b8945f183860aac9c5436180ba50040e1938a8323097433685f122fa06bc0e187ff0f0e0d8435e80db032117c6002825d031a1d9c79c86350cda17c415d87ff9f663fd413590448be30ca433c85f12ca119b612e866d055206bc1fb93ad0ffe05fc55947ff909e5b023c3d4330fde13fc3c08f390d0a26c4441466d84ba00140c687670cda40fcb7d8fcc831b06347d9936d208119b612e8053055651bc27f88c080a719b40298fb284bb001412e85f7848e0b621dec519168109762fb825d051a0ef22fbc25d051a01ec16b80050ed22fec0c7425d84ba17dc9c5917d000a1dbc3b487872e621ffc26c81d383a63a423ffc0050ed21dbcb9883290bde2f7cb8184f88bef17dc00287bd848e0b8a2fbc25d000a1da42fb8e911d2e3acc7438eaf0ca21a3c31381dd0f7a20540d747bd8e4635a22fbc0050ede1da4391825d0f321ef42fb8fd3216a1efc7bb45f78e4609743ff872309b217dc5af92e124522d6c28a8b528bef1364424851f0bee256c4a3885b0cea24a47e747bd8e4609745a387bd0fff3f347b890a90f7f01646bd47bd8a3214345a092df16851e6600287690ede035cb9847879fa642d40ee8f768e7306dc009940481bf037c76a405780ae3d3471781e920811cce81e84632081016e02d87991c5d1cb6244803f29391bae1ea8ca48db705c4a4946a1ad2e09b225cc7832a8e1dea110c2210d410a4ea0f829309711ab622d85368d53037485546578cae13b48a646a1ad2221fcae2425780be2c520e1c257115d000600081c28d1b1f343ef8bf523c608f2337c07718fd19b602989531e99197e3da8b9d051e20d21a6cbcb037a30ba134c269069917362e688468c7744f432f882b0e2d17f658f8b2310822c922f8c6190c2a273c4e1884f1391176eb8294e5186917362e6884d10a22db22e6cb4710962d2a285c45d05c10f8e14582872c71077e85987272169001600280a903bd00161f1800483f31cb439c90ba804f51043d6400583f2001401382e083f3004401381f9000a11761458287077b58e42d341f9804e00140fc82e086c33f34806826b21590cae24c88dc84d309a44268851146909a6506884b142d07ee290962683f307e401380050a6e14cc22680110b4e1c54b1c8b9d051a59f20fcc0050022009c12881fb0b4e09a43378847031e5cc401d82e30142141428c952b03f109a613490ab0e7242a2134c73f0e8a42ca0fcc0270022169c0028f39065658e45ce8847051a16d42e481f9031d07ee0028011004e09a40fd85a72a620ef4147871507a21a0c13e819d069a117428d90ab201a424c83c86af06c227f222ecccf14010ef601380110b4e3ce419586830cfa5c4c1a6ca3d1462213c509432b865642b439390aa86571ccc39f90ba84d3050c11980950502169c41b912f2bb907ee013801103be085c13485a703f61c5472f90ab21525cc439c884683f7009c00881fb000909a60ef8217004e004400291170b4e54c40fd829123921c5430186371cbe42bc7b88fcd2156403484f8ead00723b3c18d83111e0a53b483c41fb902a09445ce96390b8a0a3427c8e5f1f9a42b4855900d1d5a1c9c328868f0d522dda0efc02705c6001205fc067290501eeb1c81ae804f009c054800500f602fc14582d8817f09a4013800500f61d8c3ae80a9014e02fc2cd913f12ea516205fc00500f6009c05489110022009c0548169000a01ec0a181df0eba02c432780bf04d2116c05385df0e4619b44a191ab230e05a40ef80b10c9e0b640d7825105220a3c0c781dd0c761e145fa8f751e7a01640ba868d011e071c1ec81fb064601f409a83cf27d659dc0b1432780d24cf2136c5fd0be109a601380a7015245c403d80270152001416c87050516050c3ae801102d2029c2ef80b103be06bc0c781dd010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1eae1821b045240aa5c2c473090216225c1d64317063e941118f489707087c115902a96e705fc4d245098a1e142463e4b719cee076c7f54b6b9aa637640f48d0696c7579c83991030e9243da4e6c08524751ca64e6905b20ca1ca483349cd939a1cec397906c939b273482e49eb9cea1cdc3a190fa91fb1cc43a490f08e6b1cd43a090fa833f067c73492391c090eb64f583ac8cd7088c740451d8cd646cc28e88fc96c351fcb0f41fb996607ea5afc14b071d07ee0fd8cbb0a2a33225aecc1d19b62b0c6344b59973e1b8416196bc96af1fa4afb4b2da95a53da593c3db23b92c9616186e10e99044e089966489c3148c2704ac5958a2452591c1bd0d5e3eea498c6af12624d7a590c05d117e053258fd1c104292c7639d90409637107420d848c92d7107420f83d12d5a53da487c90f0b0a11544b5490f921e13f42e3817690fb21f4a22456b8b3615aa3e4c7c92d3d2c662e885cf19092c560de8a3e959b38fc06a8dea958b04241a58ac4946f0b9c1cf907e946728cc0c38a36946728cc54f4ac38fd22b0a562d22102912b0e1cf9510846b08d495c4ac1924a42e2557d08706b6406a554c39f2f0d2a4e4018e78951f3ed44ab93ef27d23fdc82782711d4129c649b81351d9929767f381e321dd295e52e8a572c365df2534c1d1283253ac2ff87b7271d299673e8e670a8e37da52eca571c1e076470f4a579c7e586c7ae4a518b1e153251fcedd1e5128f60e881cf0c16489251dcbf5162a020251bc179161128ce0c08a50945b04541ee915f2409080e014801d002a00941014a219eda0c3c83b4a1fad5a386a101d56b040525ee3498716915b007c6b746e785a20b0c58c41178dce045a270c6e112f5129e2cf868525da01fc03e802d0172129c947446789c24e4c2334821929a22b441049eb8a3e563a4f3d0d306b2408a4edc50d1925273e3ed89368f931f248f149cd8e4a417a372c5ed27d25c44a75456b8f6e49aa225d7592529045e372885d022e112c2b548218f620f6c41049c7908230ea411c823143502be1f780ae938306f41ed8fb4937314345b140af934602bcb4940838082020a4d8cdf517fd08860ed82208caf0a7432b42dd842e0b724c4c5b929e102fe14a80be8f331ecc3cc49758b0249fa4b9c4d118c504a62bc812892db19e4b9049598f6e565a201c4031acd0fce1f98d5492a71f144e049518a865c624a7d6b313cd188e1d28622929b0f6cb8f49478c2e5b5a04dc57d01351fde06183d12589082e3fb820a8e9b212c3a64005800a4122492c83d000920d62c3966b106905ee0bd8afa9223143464148f7851a0a943be4261877e0982478c1870b47062c54543698b4a168c1b448e18b164f4a45bc19d03365c8c4fa46918b2e1f822c1c5830d220f4242cc5df242645ca426c3f524ed20e6add8a668fcf061454f47bd99461cce0c38a8a8d6f147c28c8c748d43518464c46918e2a19ea331c2c3179d17f6718843b0f0515262ec85488967176492c84b28bef077470f45bb902244dc9524549884616343d092fb0a91160e1f98cfc810f30ac043450b86a230da22ec0f32d5d0f5eb0e8fe487ab056ca1f4361898e3ee2150c2cd082d09de9268a7284df4a0488d4267a8ba0d4a130c3d707aa2b2211ccbbb1515021e04394031875021e9ff8086815f35949964087a7122b6a03dd1630166256c377405b86824cea008c5d906f1001e0088005815e001c02d8005051217da003c007015e016c54b8351152e0664aa993bd0a01001e057805b00ce066403d91c527d24f642ff860d000e015c0d785cd048a480a003c0af00b60cbc03d93e9000e0cf441c400784720014057805b010e019c03d93d9238a0cbc19481af009a09b442f8e25237a001c3994239815e016c03d832f0b4e217c41c407b815e016c1978005052a0a7c9a082610cf601ec2d380570d0a08e40b482a106a209da11cc00500b602bc14f934104c20cbc33d807b0b4e015c34287b910b2072c0cc86cd2952318c19b83510faa1f7c11c89890f2909860029341015e016c14f80670332558ca0285ff0c1a015c67e81ae847322dc0e28e4a800f07ac00341d3802e010cb7741c584c215720e1c2671099021e11c8be280b702bc02d808704dd016e04380050bee016a06fc5ff0b05016e0e191ed010e02bc0cc800506c2016cb2886911a86037c8be405b80b6350c3b380df0d2217f20e1c0af000a070c3ac850a838700143318360810f02bc0cc808705160a1c13f91ed0386018435b85a725ba23bc1a885bb0b7a0e3c47941c3800a021c22e93410ede070c0578287051601ec0e283e303a61344248826704d9074e0e18005010e11749a0876f015e0a1c145807b038a0f8c0e982470db2508c30481d506a20d0c433445d88ba021a1a2c3430689021e0e180af000a0a4c03086a123da1ef43f38087035e238493088ef80c20d442cf81d50bfe48c4ae6850091c336cc6c381e71a6d1f9e05782930b4e1ef635080610bd60ccc33d850124c11a86030940b06a24982348d34100ad0986130826c8cc71d5c02d4361800a169c1b0805a8387070c057866300c200ec3c34663838600143b3876900b5070e00280af0cba18d40cc81c323da5c4c2d341c38c6a1a4c0e142a1854238ba2f8c4cb0a6d117622e80ae875b0eb464345838c121b62280c0610b3e59ca0e1c1c30b4d) (q (ReplayFast.packedGroup 6 0x28c44298a29200e3f1c12989c88c2706740cd833f141a27740bf89a52e4627e451a860513e20ee43f4841f1a1a105c2d288e9117a4a6c58b8a2b0f2e1836a3083528c0b1f040cc819d07ea049c1a7453f8fe6349a19fca0d1472183419f441f874a28d219fca39067e0acc4ee8a0d146a0e9442187e5082e1814473433f832e06744ee8a0d147228d41d288430fca107c21c860d067e14fc4f880a9076a22445b9453f8c1a245c4c988eb082e02a4a48433f946a1f94506884313ba289419f899b002228ac3cb8bb0867f28344ee8a35074a18640cb80190332181c0ce89f10a7e1ee43d695cd0fa61f543eb89b30bba50f4a908a5727ae155c19f8b848c1b0f2c1e283bf134a27c444889f8883f28e451a87e5141a210c4ee83a50336065c0ad824f0d4e107c5128b0f12f2181649f89171dfa06144cc441f832e066c0ad824f0c2a181c05486d3032e066c0ad824f141a28e451a884313ba0e9436684cb02d23d5c7a280e10fa6107a2f8cfdf26d23b6a29fcefd133254445d88a2a887358443e98ecc883f065c0ce90311e9a0c448234011874a0042127c24f0f1205a2050c0a102d110766118c1c88373a6c0b443d18f622c9a171cddb02d10b6e2da932e8583003c0cd92e48443249484e41b9876605a2072c2c10e9900ae28890dc8047117c72e400f801e008c50289968047062cae7401b84563d72007c3d1001e02a4309860501ca08842f4802b0da656e4292801b03722dfc16d943b0c1a008c2d38855133a0b8c0ea808514ad08861e885270e0e3ce2015c01b004600ac00780a9285205a430986050da606e417183b50f11075e7a58f5b06263b2a055cb872b86400c1119070801f039416d843908363ee430b86050f5a003a014c4131249003e30b83d10bd2039416d81d70052006c055841b1f72167c20f86130a7e186c3068605083a09241d9815902c2003c12182210b96513c3da897502660aa441387e10cd217c4b99899d14ae50e440d817f142917c64f785f114ae062c4da45f193de17c400d802b0052008c317817f135118be4278a27144628bc03b87a108d917c64db89b4883b185c1e885e9287600ac18180e505b6075c79c8029003602ac2cf853f083a183430280230c5e17c409894ef03aa0b5c2c4944f0f961f348b28a71035d18be30b83d10bd250ec01583030052006c011954b1d990b6e00d802b0c361fdc7f241d78052006c05580e507a21c5411087070bd250ec30b802b00460c0c0eb82db2a9617c43178ecd087118be1e885e9083651243ea81332c2908861d982208be3167c1e885e9083614fc20e8131026a16243e69614887327640bf899e84430f442f4815902c2269a0ebc3d101ca1c543838029003602ac3098605052213b4152829d10aa169c368859f07a217a4a1d801b005600a4011954b03ae093c0fd83b3010e434a0ebc3d10bd2106c00d853f083a2c6c346848e81cb008c1e885e92876006c20f853f083a00a430281d701ca088495a88a7018a54ec27e91330be2132441488250b9602a45bf815902d206e416f83d325fd08860eb80e5083a167c1e885e90a7e26bc21c40e583ae0f442f4801b0c2614fc20e80290c1a1814110843901ca18bc38c9577295e02a448f96af02d206e40ad87888c5f075c1e885272b720f440eb8a1d044210e42cf85e92876106c30b860526823ee4b5787ad026a273a072c1d701ca0f442938f390eb256e221cc3d1143e149ca9d42218442075c1e8841d256a0392110c1d7114e54ec1e8802300520314899841d256a17c420f84fd083a0f4495a85e9003614fc014860d0c0a02a448f816903721e240ac963b10b1075e30b83d10bd250ec01583030c1a008c0eb86c10836006c30980290c0a02ac7dc8931289e229c6b980c52a7618bc29b954b05c225ac21c87ad118212240988ecd07660934007966b07a64e948ae8ff71f6a3d3c1108ea08873184c30b861b0c1a18144ec89e3133e50e421c496ba89e04cc3ed944a926324c4508896b143d284649883d10bd2167c29f841d135f046c4be49318052006c055859f07a217a4a1d841b0a7e00ac20e802312625cccaa58085135e2864a9d49ef93de28424d7c3d10b3e106c014801b015624c4b99860d004617a4a1d81d70a7e00ac20e954b010a26bc50cc11b288e273a4d7c023003602141e8841f083a00a406284fd0ec61d6c49b899d935e26d40c1899c939f185c015830302360dfc09d815b22ca28644928413142124c620d8fb90c2e0f442f4943b00560c0c00d80290c0a008c50f927706fe0fecaa583b30b4e1eb48b244a3894646b426a43c7878e2b1c5e483cb17850f1e49883c727bd24c657383c915c105a683d816890731fcc0a585eb171a0e441f690048b53162c2e7893089c74c9c3fb95d486cf4c84aac837e85eb0b9c46488d1120e448419683630aca09ac27185a906cd0a864e78a5682d32e0455f82a1107256ec533952f16f65a9c92f8b8905ea2e6c5c78169072e0b9c20b88e711922e2a41cc2f517362e3c1dc883917112afe55f82f485432eb45cd8b8f02d220e45c4924d132623ac17a83bf17020e5c1508b1290730d4441c47d982821f625cdc2f5157e56ec5338baf16f65a9c1b78bad029649d41db964917120bd40b48b8117560e9465a4abf82fe2afa5c8c5d329412e2e58981bd065923f615988fd13d5) (ReplayFast.packedGroup 6 0x2c1c0f88ca106c70fac93b9140856b05fc65041f1842e0d8c5d286d7194207c415a82df02fe06145838a9d16fa06d48384363994233941d381f1042e0ad45f482df06c60da467385a7079205fc8288b0707ce2dfc61b4369994207c410b8be905de30dc1e0817f160e57c45be83ef26cd0d8e1b1821705be10746508ce503e20ad442a963b06d214f466d87a10fa6365a1b4c7b50bd6177c0a58ca106f6484c11683ef1cda5c8c2258859024e25621b1c21705be177c6508ce5074e07c40a582b517d2001c6c38d8310aa1fcc909915b19a65a4c05a907c83e310746508c6907322fa41dd8217056a0ed40f88925082d08b60bf8b0683e332841d18217076a24946348ce517d207c415a88e711d2234445088bd06d20d8c5ca831104592dfe6738ca119ca169c65a4b7d907a4c642d34b7b9942339c1a88c37133633925b9cca116c306040da4b2782ba4452590c39d075231ba0dacb2106fe167c93b85ed06a21f2c42a836f2a5e209c0da40cd814e0332590cb1315e52c5eb27957e96272154589818b160d2c4e3da859f0bd60dbc92f92772a5e209c20e81b580323f9408d81b5027600ecb0e9553162506d67f2811b028a056c1d7815d0136162417081b50fa62c5a58dc019117d2c5e6c18d7f061a365a2b2c50523ba1594b37414f829e00b2589d25d047908660738b130436086469a4b139b06087c6964a798086055c8f5929694a7294c03b8a78961f58dc47c48b7a81622da132d1ab04c92b9e04a891f28452b1e49290be958b0574a734abfa1563dc4113903e801f003c5624abb801e2d82538c00f164102ee00780ba921f003c4874a67801e4d72253c00f094d18ae007862a8cdb003c336432b801e0caa066c00f0199291e00793628ca7003c3294499801e126247cc00f11f105de0078176945f003cb894205801e0812085c00f021528ae00794b09453003cbb44a27801e5bc2512c00f2e4d040e00781029447003cba146c7801e1b1a094c00f0251287e0079640848b003c1224a1d801e455a50dc00f157528660078cfc87e7003c1f94953801e254a50ac00f295128460078b7c84fb003c13e49bf801e26fa503c00f188d281600792809403003cb4149ff801e54b24fcc00f177127a600789e893e3003cb31414d801e05324f7c00f2ba127b6007961e93c7003cb1049dd801e4f3a4ecc00f2ae9275e00791b0824b003c09249cf801e49ca4e4c00f2919048e00781229387003c6b54155801e05524dbc00f230526d6007917e8e13003c38448bf801e22fa43dc00f10f5220e0078882935f003c8ef49a9801e44e20a4c00f0291269e0079146934b003c8a4461d801e1872016c00f005912de48084b6933f181caab499d933a3e6410f9024933b08ac1118f42806f26747b98037208126764ce8225045641924cecf9904523d524cbc21b1bf525ae41496b0929f33dc78549319ef23e8c1148f5a918f4bc47a648b7a80a1dea453cc390d5e30ba447c45b0d0d206e0079184901f003c2c0857b00ca05548ac802c8f130984aae8af68e9b0ea41d18b4a8e3318f4ad946d3a64e224418197228d83028c053826f801e09ba005cced00151a06993836b232d186e4928a47074228ca013c611004d1866340880e8aaf165ca20855708e6257230bcd3d1a7e172a309d169012a05640b08ee4887f147421f85050a1a332228ec50f0a36148c661443f99a61464662433f929e47d2129d1970fed02a63da87b907f5006619f82530032061c4ca40198152184c19f859f04a60064010861b0236185c3c3813a8153184c28e833f0b3e094c054883d104610fc08487b50c32006430387ad0fc249943ba87690eba110416d8832887f0cfc12980a910461ed441e8613135a27b450b89d70c32181c08487ad24ca10fa054c0f30c260cfc2cf8a1713ae094c0548109140200643038a07239a162c3d08a0925ae27fc33b9733125e531450140a981e60cfc4d68a1713ae094c0848a070f424b5c48e88c7015205a41d494ba8c5f509c89d92d68c27094c19f851d0302268493b91d11fc9147619f89ad04a6285c2e989d70c32065c0cc86070c26284c13482a100e204cc31787c70faa1eb49eb895d088a1b044ff85910a391b0623a85231f1d18be0cc8197135a0a8409a8a130c5e1e84a308a068c5f26b40cb819d05a240dc7ad830f1de1184e19f89ad0b3e285c4eb8253032e00640cc8607033a18bc3ed87d50d0a1b044118a1b14ae45943f28135072a184c2ac8a068d830cfc31786850faa1f343ed89ad0b3e27b41298a1713ae006430386c102121104369443f8032181c21f86d38c3606640ce88b71c4e0b9c4e18fb9037a4b4c50346c1867e285c4eb80190c0e156450387a113fe26b40cb8019033a008404280771bda3912317c253067e06640cb89ad126e04d430b861b8302268230bc33f0b3e27b450b89d704a618640cb8607033a107c93b8a070f5a0edc3d08ecd072a185c41e88531436223cac246178fc2185c3da88228c2f065c0ce95048c271e84ad18fdf211d107e08d85ed0a7a1664a308fb902765abc3e38b84882b02a40b4433f8316094e0cd8199033a0cfc50689dd083e05fc4d297230c0a27e44f882e704a6249413483b51452105430982431f61184e4e481bd1365094e0ce819b067e28344ee817f134a5c8c4fc860513e20b9c0cc861305a6))) (q (ReplayFast.packedGroup 6 0xd949c54d4f8d02491a69ec12711692ee65dc8fe89a4f0bb43f04d21826204dc01749af935e572268dc937026a0d4a688c59f021d343e49b81ae9907143428c818b1905271e61c89c71869340657a8af110822bda67fc853143533061fc83d31975075e0eb8cc11dd20c447784cc1861e543a65dccc1197533f67cf8f1d0636441267dcf491dce0c6c81740efa4f21e3c077928302e128f619b8a3c99e73d74779831b20e916ee5f683950f42175c2dd4ceb90963152673cde10e623762274c5e909d13396132887e86eb0dd498a4ce38b12150c3fb4ce18f1e576266dc337066a0aa266ccd3f1a420c6c6e54cd7810e0ff48688f0f06363df261fc0190e0a26bc61f951511aa20ca669d0391de533460439522981330241564ccf807a0202666c7d30fae5bd2664d48b151531d63e0834e8be317c47b58c75211d331604383fd21b63e1c1889086998333047c283131ec1330618d830f210932ee77b8ed106223c42659d0db1f0e0c6c7894ca18b3614ba63ecf9721f20c6c78c4c7586363bfa637d0d11efa0c44840431f863e328a634c1fd25e62852631c5c12b3a0e4a18fcbed18aa2a1c61a831f1931311e3fb88f893b731144ed95bc988b146428d810293b731144ed95771847148c64449db9846276a622c103190e55dc6114c3f935e56aa57ec52315f930ae92a8ab29847148c2878c9095fb143c57e4c2182fe5c2239fcfbb0e7e3eda57ecafd02fe324260fd469183b2bbc0c08c989837040c60cc187154530566f68dfe82fb05f46434a4d949a06245814c0d866a27a2604c33d05552fee8d6863f04592fce38289f8962f0e5458b4bf18b2e5b8a5f7c8592b512fb656a8c07093f127ca334bdf983e301a24fcad5093e301a5eec5d706ed1b0600c86c095ab060456a446789364a14353846695ab2b545ee8bde89bf143437484de97c703c40164bdd97ba2f8a5f4c10d0a7a272447c806909312f8e0c18ad497bf0dfc0c38a6e97bb06241bf961695ab2b540c58ad097b31a7c1094bd38c82125a4f5c641133d23f6502816e8e531ca447e873d13d52f2650e895c9783199c30e4bbdaa1613525ddc9251b752ed664a87a1191d2a8e5da81029513062c081441d95462a241d2841c9773447c8bd4bb583162a221d7c351075d29e62cf85ed028a046c93a8fe507f602dc05e88bf2d5e04ec9609553005a1a3407887e10f664a0a10bc21714f12ece10b96e095cf085c5734613842e184a057c217015d267e10b920090fb085c4cf4839842e20e219fc217067d05a643e8168975b4c6c0b44203840605a206fc21701bd2eae10b92aa974b085caad4ba3842e508a3ffc2170ffd2e6e10b94128beb085c2fa4b95842e3b8a48fc217123d194e10b8652840b08140b44a23944605a2363c6c702d12a9e10b8aa6971f5c6c0b44b8dae2e05a25c5c2172db92e2610b96de813b085c04e4b87842e50825c0c21718312dfe10b968696fb085cb3c44bb842e12ea5bdc217231d2d7610b9524942b28540b44b13842e55ba583c21724912a7610b8be29463085c90749ef842e2fea4b7c2172819256610b896e91a3547c0b448cb842e464a107c217041d22865de816890b3085cb1d46d9842e577236bc9ef02d11b3610b95e88d97085c94446c5842e456a1f0c21707c1183610b94cc8a17085ca444477842e5052225d3cb02d1100e9e481688793501c0b443bb842e4dca1dac2171ac90e2e10b936486f7085c9864369842e4af2179c21705e50d8e10b916885eb085c8a5424b849605a2126c24d02d109261248168846f08dc0b4423b847605a2120c24102d1090e1218168848f091c0b4423f847e05a2052c0a502d108c61188168846708cc0b44201840205a20ffc1ff02d1081e103816885b3085c16c420d842e083216fc21705bd0b5e3628168859f0b5c0b442b58d9a05a2116c2170db1084e10b82128423085c10841fd8d9605a20f8c217071505060fe81688207040c6738ca102820ad4583952f228105060818ce7194205040f891bf045907c60a0810319ce1ed45f4836319ca17ac6508c6902fe2c1c8a981f1153a2d742cb895d00d20b3c8a980ad19ca1fa41bd8c3706d2328420e8363074a28c420b8d0d11ce23a42d282f5117a334c5ca89bb0f2e0ece4e4917a83e3328420e836306f630dc0a08c6902fe2c1c0a2817105ce040c67387b50b3e2c4c6d182cf08065d3c1708fbe82830dec61b8363083a339465081f118d21fa41d98b0702820b3c68643b39942046c8a041f19942107467283a503e205a41d980070206339c65083b507de08b21dac1f102d20ecc1bd8c3706d2328420e8ce5074a1f4c84d87a10c1a336a1bdcca1045a040c92f8ce686c707c40b48ce5194210741d28925076631a40818ce70f6a20f42f582b5160e0d8c54e859f2a5e49dc08d82cf07ea30dc1738a6905c25d3c6ab8fb10b12579417f95fb0fc2005c23b823c86d3040c67381f102d232841dc83c118d2376c5f44103883a205442a8ca1020633941d28006820707c40b48ca1076610746348363153a040c93b8b071196142a081c363153a20540f8816907661074518836916f60d447f28cdb07f6040c20f4369845a32821b1c185194107c665082b5160e07c41b4836318d10da6650839922820da449282b5160e07c465092771fca06d414682c720910da610b83b5056a) (q (ReplayFast.packedGroup 6 0x175c0a581a100320e540b080f90ef21a9c11788a5102103e629c86690d0a19fc33c8c7b134e01dc2c681ed08da225464385e323f2324203dd3f30fca2fb43d09209029600641ca82b3107a37f44bc898312fe260449f89351236230c451831d06420b940798351045e1ae403d8af111f630d203dc181284e518c575851f0842029c0518abb15d101663bb87750ede06c44d18bef17da0b3c12887231b3a0f640d0835104760164140828304fe0dcc03d8f871d1e3cdc7b58167064a2b6a03dc6ed17da21043cd8af1141e282c1ee8e851f063dfc7c08e8905d61934310868b00f501664d18bef0dda0b3c0d8876f0eea36743bb83d906a208ec0a58bed03420d8460f81c7050e0a341b8836b22a20e4c0ad8d4901ce35146a08d511a6234646928d090d1e193431088410f360ba407c8059011e283c42e46ed994a060457b439397da06840b083931aa63a3c51880cf0076383a1c9c84119462bc41c98a310076029c5cb86b90ab90e4e2f48d0b016632420e3c2cf17de268c0d8876f0eea36743bb83d906a208ec0a583610e461bb456f8c6317da06841c9814b02b6071a1c9cd53102e352a0e3c59f04a2256c96d813b0fc249e41c9878d0f5a17fc4ba8e0b102e21ec0e34adf97de268c37682cf17da36740d087770ede06c469c8f811a763e1c420895b1946380c35c80770aba14ac136423b97da068404383fd1a723dfc69d823b12b6380c06781e31d120a24796423b9a7634e411d4a2b9f3e21ee79b81e31c1d1e6e56f94dd186912ce3cd87e0877b0ef45a343618362165c16785dd07b24d24a3087a910f63ee45f689a317de36740d080190fa61f541b0877909a225cc19f8da701be28ac6a98d3f108e15721b0c5dd24120f6408493491f721084a3087970a7a0e5427f83611362581c5d589d327ee4d4c88a87e306e21bb42598e0f019e3a3a259c55d10823244651849b0d7212ca420c84127e1381e57b8dfd15dd32d600c8a1d06a2349a4d1c18b134605fc65a8b0b17df2fbc1674cb582fe268c1ca82b31612210c8cf8add2e7e32d24dbd2db1a4d268e1678145134606143678e07241200645f683eb175e29d44db8a9b13362a7a4d1c9a3059d381e68f8aa09347482438289a29b3b4eb45a3818714aa347e93b828d1fc9256e13189ef05611bb6652818703022a3493b8af6838f02c45f681a1172e3e7c7988e071efe1a2c02a8651102e1bb40ad895b10b6071c191832506a63d942cf92db027649e46934b979e663e640f18e0890bb0bac42e4837a1662e5c851419383263f4236cc095050220dc89786d89433065c3228a189a3b0ea4ac34b499a3e2d2468e83151a612d2618583091a312ad65a4817f1569294e6ce8a529c4f047408c966b2ca600b2712d03d1c5e41045cb8fb294fb0e9453e4c5f98be31fc1cf8c4e98bf0e941cb8c5e94fb0e5c53e4e218c0a1a7e34f8693049d3676b4590ce9a6b197c1704d1f9b3a34d41878d1e9c3f196c1d28bcc9c371ac420a4dfd8f422f726fad25f07b137ce02e802c97cf170c12b81488cc72f9c3318c9a9be302840164b6796ce0b341688c9a96cf2d141698b669bd7170c2e085410a860e3c1c883e7060523b6476853d0a86011408781970aee15b431495f5014201f445f48ed8c5209244764de7924a3dea6edc92521891d167a28f570e8a3ff26e5c3a914652bfe5f683051d99265e57f8225132d36f66a882251b3136e67668bec932f265c6fe43398fbe162419c88b4977b4e445de421f8e921cbc8009045043e3d626d9c9370ad136ae89196571409368e27f843f226207ea580c455018213da567c699092d2ab65a9818115591e1636c85ca8cd7368c3c241539d1a054c115866a8e231c44567822304563d02567d01f043e3e42335c66b1d19267681490bb043e3e82379c6f3160202d456740b1933a02c26d4ce83019e37f26d3c025002e274a6d2d775207536066c08f449b47368c111821f1f01368e79f822b2031365e31e84d119c136469a38bfc95ab2b546034d858246492c01645038a0649a26c0d341015535fe0f48d509af722fc0b1487b8f56518204fc09f269a093a315c29f0c551ede2ee887a8cdb59542e288530e0659a427a818d0cd9184e5d19260884f1edc213423b8c2608ea2d4c84b0b5115662cb855881cb212c07240278c02009a369c3ef0da52e464208b9096b320fc5ac41d3808a074a280c3510a01013633e804c8c0b4df4127433f867e0932122c60504891fe63c987f89ae700e4aa44d638332358a32bc75b0cad291e19d92f884170f94ab589a7071a082c17c861c833b06743c7861c8fd707843f5496d803225b2336c66d148d0816ab58204825315fc09449538f86254a6b7c5b52bd52d5600c812495ff38846fe47a383ba385a32dc65b0f462bfa59ccb3916aa0e6c59f4d6da29e5d1a3fcc3870ff135366a68d2d1a8a08a469a4d4d9a9a08941158d929a9b36d41138d8297c335346a288071a692a4e8e58be1152639f25f0c801100e39ea337cc7f19162f845a5866f1cc535ae03b96f69ad335a482e4d679ad635b46b38dfc9adb089c1148e009ad738e470482251ca135a61158f529acf08ac71742fb8c6a08b2160c09903360b0409182fa9acb1a3c04795509ac70244033802c95bf30ec0bf8ade9abb5104ad34d5b9b1e36442e549898f0626243bd4d558b4e) (ReplayFast.packedGroup 6 0x1dec2a191970e324b2c91742a3803209443ea87d30546169c6aa88a30fe21e34298834f07e61614032864514321354315453185320a74b1c43f38fa60a8c2d388a30f1a09446aa8019069e093c032920909aa0294b1c829f1c4e0ae2151c7d30faa14c447f93590ef60a9415183f28a631f4c3ea877b054623fc022803b1a1d0fcea5e8d0f012258b21a7c01904a21f5c3e387d50fa6169c6aa834f114616d42e4878d22de01a426a867b2c720fccaf2829f01e234a42e68937012251bc03f802c89ab006450387152b4e093c9048091014a450c06343f38fa6169c33d835287c756fc481434f8fae17ac0ad80192ad21f1c3e987d506ca160c02c865f07c616d42e085c50fe21e341a78135026204240808107000e45bcad087ad1282190c29888bf10ea56fc22a83f309aa397c0cf80030b9a2ce4bb6846321dd14c626680a087e7042409887a30a610d3e3e9858307c60d948b087c700320d4c9cf83f3069e4c2c02181228b071f4c1b291612ad2056c00c860d06a64e7c2c183f30cf618f4985824f052e010c461460d8faa1f4c3e395690fae04d409883510c1a24dc0d3916f2e1e5afa306d52f020e04040848131026a1f4c1b287d50f8e55a43eb815b003222ec2da85c10b921e348b795a10f5a093c47f86430c1a02542e6841510ea58540fd90f520c643bc39e8ab491771f4cad488bb0b9a093c6c084151999230e0918c7491771f4cb5f829b17392296500812091472e7415296be912b048c1a7487b803221d49c1417d82fa2baa434c2d900b2133242ec1a11a5918c6318863321c901b6036806b15a653aa420c0190059205e40b8f85061a3d8240bc31706124212298c019020e04042fc88bf00de1054298481190220c241888fd490233f0418b8fc4901f203c7008e0d061a37fa407c80f1c8a0c5c720480f86120c4472a47bf99ca5712175c1970336093a139c2eb04e51e8e0f68779099a093a3bcc4cb1e691c465a68b2916962d1459f87e50f424aba298c01f08aa21d429846d998aa0604570466b957e35a411482251f2114262848c930a4231da2b8c0bb296e00b221bd4611f72003cb03442faa820f6216fc2b905bd0f7634b94b487270e4c07491be87271fcc1f791bf101e57521c6c1632692052202cd19b00b10b3e429963884cf02ec9a7422f87da537a0e3c045175502c64ce81c7044608ac7a3405980b2099c42983510161016619080590eb2099c11780b10c0e18f44ff405984ce0d4402c838d059e2e0c49280b10e0a0e4a1c6c321059e0a1405888530db10c861a8826784ce0f62174cb530a322d3a11dc5730ae2528a058c3531a3e02c20f6c59f1626541c09d40b1a33602c411786030bfe016416781ed0eb218f43648ba303aa2fb40e983e117560ac20f6c22f03da190c31b8059059e09443918bed06a61f4c17481a1035e1d3411d8dbf11de27bc19042e98f36379a11dc251035e1d345c1827f07b907b60588059059e07b4335823b0e22021c0a5926c83db02c41178601059e0a1413f89410f4618e4023846d17da0d4c1f08779086e177c217883d029608bc3018059059e058c0799111026a0e343f18c1f0f7e063c0f682e88f7f1d3455688bb2d822db23d1c67f0c911c46335808702964ac211dc66b16be021a0c9c15d12b102c6143822f0c06016416780b10eda1da43b7863d0c821b246d38ba312ee2fb4181916503a624940d7808503da067a058c2cf0c520a341438281076e08bc30f8059059e094439181530cfe02c43d18b830eee1c445f681ed047606844a581928f4724945f6879b87461a2e1d493f28bc7078c793446d898e31821eed0bf1582429c7eb8bf71cad0ef67cf8f8d1e6e383c5fb8fa4875b0e641d389fc872755941b8cbed06c30e8c68e4321924a3ad456087bf1fad0c7618e8fad03b638a218ec1e903ba3842175c2eb1fb2076c72e42eb83d21e8a174c71104fe067a139c2eb1efd08be1178353059e47845f6805905d20e8c13981a11a3e05fc0c58ab285d32fb416782e903423672175cf2d03c6380a174c22f06a60b3c8f08bed059e016413983a91a3e4fca139c9251ee21ddc7bd422f86a60b3c8f08bed00b2094439184ff045e09cc68f892505d20bac0d08f7b04761d843b687731eee3dd47b9868b0c4221a4326850d0a3e257c37742eb968e143428f83bd1686519459f4273831609ca174cbed00320ba2139c2cf00b22fb48f084ff045e249400c83531a3e09cc174c7052b524b9c4ff96690fde214caf295a102125842139c2cf04e62c2c5b78c4b0786068411d4273859e0accb9f841711ce24fc11d81a116da48b4599423b80b20b3c7bd8f6d0ec21db43b98281051a0ff47bb8f731e7a054c1aa93e72a6e3592117cbed03db0b3c1d483a31946146428f850d191631fca328c94838f09cc4ce41b3878a0f0c55c407b875a01ea0b3c6cf1241016602c81159a3e099a07cd26f06a501ee0448d6d000501664d18bed059e016414582910ec21d8c3ae93ad034201ec07c80d71f2e2974a8381b281f306c4747407b859e268c5f780590e0e0a3c148807b19222bc40598bed275a06843148e89233e0b2203dc9a317de06046804059859e2fb44d18bef1b3a06843768361183e0f6402c81b1056601ec1a880f910823e5c06b80dd1d1e27bc70740f9a7e61f949048af1186a04543d88bed0f42)))) (q (q (ReplayFast.packedGroup 6 0x164e54f8a8715422a6c53687a117ba0afc90f456382b64acca2044a7908e321a20fc1850f45026e42a809b2dfa454c9048019014a028450243c19aea2fb21b4c0a504dd026e04d8127009e0d4a1a7c4f50663105421f409b82b6026a0f6c3311545026e04d81ed10aa46fc0278bed107a446c1fa8829063e304c58c89db0cf6164c19885e1125e19dc45e834f11e22fb41ca92a5262e314a1a7cc85254a322a198cc57194e2b0c64d409b90aa05143da85ed0bba257488d882707ee026a0f6c855009e20f40c587e7237e06140818bed153629ec94d898511d60e5488d83b707ee54e4536415fae3a14ba027c33102fe20f40f6804f02be21540da837703161ed40bf834f130226144b188eb06a22b740bf8bed05a6592c1db83b907822b8c56581b916f25c0436e8afd10250d3e5f695a5253606e4571415f90a605fc0f6804f02fe2fb40c5835116122c2c4cd8adc809f013c0ad88530b3e3f9408d927706a204ec1b48baf11cd013e00c811b24ee1f6c42a81b5237e20a4904824d009e057c121872882bf046c29a8537255a26ec45f8c12809f046c42a91bf2412093493b8829104e54bc42687b50032167c7f285ed0fb60b849f48729009e04ec60992c108ea14cc2c485431449013e22d824d00323f9408d81450bda04ac0af8101020e04d404d8a672bea162449b80911ba603246ea804f1a5a33d4a078d8e83db20f40f68855069e49dc08d83f3109a54bc8df83b717da18ac0c58c4317ca2d941738b1686ef05fc0c58b0883db0d3c93b811b1fca0fcc1a8836903722ebc1b582c70fb62fb43e981ed10d24fa40eb8d1b03162d921b4cfe5023649dc2f688530b3e00643ed920907f6093405b88f7017a030c45f813b18261f2c297841f00fe338a1a7d69d28d10cc641e834f06620da41bb88530fa6040c2538af117da0d44a308c35193230ac65685d70fb231540dc95310d620684837838b1eb5129e5f687970f421a821bbc331194a0da4578834f17da0e5441e8351186a48144c588bd1bfa5a7464c436986620d3c5f68395107a051493b83f3076e32643d085d706d232941bb8979127e48b461a88910d9e56da1b4c33102360d3c5f683f319321e842cf8853109a54bc5ed83df05c21b943e98fbc86630d3c5f68395107a0cc41b4927707e60edc25388530cc60d4422ed277076e0fcc2e9856308ba320456b8c2c88bb147c9c0892f0cee1174982456391c2174c2b1466391c2174c3d083510ac7327c6198c790fca1ec4b5044a786620da41f988e1023605941a78bed072a20f442a8b732b1a46fc4058c531afa35c470d8c8486d30da4429883d069e0cc45b9958d0302174c5f6839515d2202c8d98aef125e518445e87972a8a4cfc464436986620d3c2e98395107a0da4a30879703022ba457b851f1c264e021b4c18117da0e545748e070a3e222c9c0433183020cc41b4844986a22b6a1b4c33103020d3c5f6927707e60da4429884d06de20a40da8c33184e276cb65436987e60cc41a787db17da0e5441e885506d21124b248c33187657bc6fe444987e649dcadb945d1866522c61343699fca49dc00c84ff0a3214341b49209049a23dcadb4369828a59246178c310bbe2762198c181069e174c2cf80190fb62fb41ca883d06d22154224814524ee0fcc1db83310a3214342b187e5245a262c45e880d1bfa2ed46428415094e482408086808ac700646468c970bbe10544ec9208866349dc1db8fe5023600645f68331125a24bc49f8677245a327c3d0948b260a316c0798baf06d6053409d43318ba6509c2f08c9f168a158c2b0922d131a23344b48331179e0b9c5d78c528893174c5f6839515ee198ca308fb92a7e1e5c2108aeb06ee14644bc8983127e24149268449119306e4570466395de381c3d08983126a246ca1394630a1a108470c8aec86d306041a7883d0bd6214c0da85231016198c0dc814b0fe60da41b78aee8cc72fb40c08853107a0d3c0da852310162324904824d0cc65a74577466386463f941f9952f27d2321433182e1179e2c8c5a248c9864654fc5778fe52a5e0dbc9f4866305c22f3c6298c13168a06f417392d890172fb41ca87a12d96509c4978677117a4c14ad2880b01e606e43578ae1182631421a7d3f306a20fcc64e859f1fca046c93b8ca31872232442a8cab0f62056c09d88e701860d3c2868c9491cf00641fd836b029923261f98c9d24ee0edc6518bed107a214ca97836f10522f5462c89db05ce509c49688c9065a230e0de8b4a86d304242cc83688de3351410e8d2c8dd71bc45e886eb18a91e464e7813a86270c4c3c8908b061e3c7a3c8c31b06223bea189cfa31dae0c4c7b3473b949a2bba397c7910e761cbc7d047919f221c947c9437583721f6c00c830105fe22d41ba86030c1618443c9801f13c630fc3c8933d02dd1e4618087912abd22ee53388f88217052c2ef810a899b1dcc26648a3950e05fc52747f18c7248523d1cbed18aa328c5618c988cf72fb453b8a8519922a1a315c18b18cd183660a8ded1c8a0c6c6f7458381c2036c737453187ea049c63a44d589aa3be418a8f6289ab0c2c1848ed2869b0d345a0441f89d611d429743f38212107a1a7c59f24ee0edc08d80ad0bda173c2c58545142e01645d780c3016e02f41528c59192a22fc998813b107a01c46098c8b09ba31fc9608685005a) (q (ReplayFast.packedGroup 6 0x57946d08d4e805706c4015415987fa0632015c33f060a1f542cf83650056090c00c815b02b20294050841528fe00b408e92210276527429b81fb1f1e13ca015c365067e090c12683050faa0d4400c804f17da1dec0dc815b02b20294050841528fe00b4910937119a20ff40154365867e167c00c815b1ac202940508fe5232e311c538433f82b648240a583050aaa0d9431e96b3067e177c8f584d10f1a57621b2c36d241221a41a8859f009e2fb45be8cd30b4e35542ed85cd06ca215c0de94b886db21a418287d506a2167c027836d0276358408e88b7126e13ce615818b27590db618287d5009e21a43c1855524121f1c2cf8019026600ec29895530ac65a941b684f31e75158e434804f17da158c66980d51a29158e9048bed035e0c4c42e4555a41221a40278bed0bd6348c0d783132b6114c6908823c89e72fb4073815b1d920c3c3784313881e06e2182c04f06a20c140dc83131626541c3d789b68627056c18281b90626013c5f685f10b3e006443481d716fa27a4207c2c5035d0c4e182836b24ee013cb5281b928c22fb44348313196633cc162837588164eb2189c86917da06bc20c81a1058a3d3c7ad840f0f424fca182c04f06a2167c90481b102b60c141808ced116a0bfc301860b0c221ecc00f8017196a0c4cafd87870b4e13cc2f6868c8627167c2f583750b124c3c343430583622fb4904824d02b60c4c02785f128c20d442cf80190a6227a418285db0aaa33046108bed183e4fcc36c87a1063e0b9c3a08727206e0a3c8464555809e2fb42f885cd1fca0fdc8e8938b0576075a298cbed0362056c0278351003229e404383fd197513ce027835107fa021c5f68cc5075e32ca23fc1e503b2385a204d0f521de1cf4831418daa2e1c82015c59f107a0d441ea9209014a00ac18095e505fe57ec3018611003e1e1c65a402b831a056c1a883d5107a06c49048415014202941268023035e05642cf801917da32eca3f87c70faa00b43c1802b023a14bca40843d09d207146e043d58046169a0c6d27700460d4404340f1aeba5d14585402b849a1e0c29580a102b22624126801902b6092405280a102c20564910802d116e150c08c80f127ae23542e54023907a5afcb5285c90fde0634182802324120064441802b06a24d0c20a824302b60294050937128fe488401643c19bea0d4a015c83d00460064b529209014a028413783d88047006441e9639060a5afc0c683c108fe286c32187b525d25a941ea8e210eba1d8c2e485c10b6a17ac05280a10046249c2cd82571af620aa011c305107a58e43da92e92d4a06341e083d51c421d8cb5f8a1b08fe190c16d8bed0b6a15543ae89250b8217ac62f823d00461024337839f10063154628802b18a511feb5f85b50f6a286c2aa963925d25a941ea8e210eba4994324841525910f56b5f87ef032e286c441864524ca105412093708783249441e96a506e105ce583861302e636ca1a5c9dd11810c7e4308102860b0c14081831f02062184081927718310c7e610927703125c32182c30510a2212c18f8af524ee23c218fc181060b20f4b5288592412105442c8637107a5afc3f187b5063e0c1434887e12d7616ea18fc83d2d4a06341a892772686176c6108c5519462bc41e08ba9079e420a182c8590c6e20f413496bf0fde17043da96390bd60c1432189a90e121eb4330856306961f5c2998a3b2d2d0c163eb885907aa1f5c42c8637107a5a94b5f87ef0fc617043da96390bd616ec18f92c706a6278446f832f002e0c14298431f97da14dc0fd84f31a7a049c18f85db223211fa279c4f30b1118de41e96bf2d4a4824b1c82690fde270c20a85b50f6a1554473863713ba2fb43f188a306a2176c93b93430a6e07ec6108c6f18aa0f3c57848a3907a0d4c95f85bb9842228c6518c99175216ea473c9dd2341216641e96a5124a2f7c34d82b919451a6e1cb847fae0e5d220c6c8590496063216fcc0b1096301a15cc39f19d5067e62b8ca7073e2fb20c6c85911ce09a441e96bf0b8a58e434d82df014a1b4491f96f508fe536cb02818d12ee167c62282b90e3613dc95091c5033e1732473c859107a5afc3f796390032239a42cc83d2d4a5afc42c83711249239e37e8a14919334745fc83a11815125e4fa83a1142d0b7e41e85a72d7e105442c8925107a169cb5291ff099658e434987b504d2125c2439385014e167c46482df0e8923265908bec8047008c72d90c708c6432a011c0231cb21194864402388c2008a3c2c7cb04ad0d8e1b1878491170ea45f648279a0608a467c42239ff6088c81f481390261d0c58e4813a1521cf481f480da08642cc39890ba9017019c90147d98eca1d54a848a1e8f4747fc1c391ea813b17242de85c30b6e0e1404e473ba1fa058c07592ee8137026c85e400b86c6002c5d9471f9a9a351c075804302ae05742fc8a311ace0374335409b926208ac1139046809f013c04d83d88dd731e407b8a7e883f357c3d0841f0e751a0601f93908cf717a4af04215842a1c7c9894593956e1e84558441f996e326204dc04f01360d4a1cac0a104dd026e41e804f01361a0444887d310a62fb41ca8bf10cf61bac20f85928cf722449048415107a013c0c581870cf6146454046a1830e062c52a4681828a013c36783528cc72dd45318b6915862cf2315c105176117862bb85411781) (ReplayFast.packedGroup 6 0x6e60159411035642cc8a290a2832700ac06640d981b242aa0b9c02b02e62524821417380563ac47ba8db51b6e05cc7288869046640445bb889b10b6064c85581b9037f098c7e841b9805636d46db89290363077424e90b2832700ac4348eb1046640445bb889f11ca09c434781731ca213649f390b303261c8c02c86ef0e8e19447e8419390d21b7420a8da282e701c40158eb1019e39420b1c183031206d4551415f805607ac0f290b30f5e3dd20adc7590eda20ca057c02b015d054e01583a50f4242ba094c02b1a56086410b406d805601b41bd81291e6a1b2c695821909861a54562406d803200ac31e837b00da04940948d2b02be00ac1bd8d2b0c7a01b4092861d0f1a085c269822c824b00ac2a0821903361a6430e406d805601b406f84cb06f604a47a28925043234ac3078609008618f450e86790f02198405187d725a22fb424c8dca80db00ac1bd863d025234ac10c815f045a056c305860f024a1f0c3e8806d0146054a036c60f0c1601b43ec415f8d2a1a5c562415b80560dec09482191a5618f411684c3158a1e3400c861c824b1dac30780df12a6028c09241299a861a6431e8365045a132c26184d30fa604a2092c60b024a054e4e495a0825304a4380974a825300ac5d98157012a066c1bd8653033a275cb22936b284a2fb43458924824b07343ec410f8af2178207ac02b09aa1d2a058c02b124a157413683a907463fa464a8c9d08ce0c6446b408d811a0ba428f8b5a8137193c0df8670812f331c64c404f8056058a005c02b10d2093c6a38d4d0016025433c867f009e025c3298fe902ae064a005c02b10d2093c04a809b00161df43c183b507762f64429926305360f642178c1f25fe0d445f687a127e60cfc0c5973e812f1a1433f804f0fbe156c0238558801700ac0058bed00321ddc3b18059037203d43f0923113f215e42bf8097098e177c05184bd0a4e19240f88a1d170602c43528925134e0ea41ce8bc718e61ba4632409780561f843d98bed0f72074c2ba89e500b2274ca698bab012e2e0c0a984fd124a0ea48a9865a81eb06e4005877713ca1d8c2cd810f0146024404b80f4821f06e42cb859b2a9e19242cf856f0ada002c3bb8059021e00ac2db8145029607c430d8b82821f00ac2cd856f0ada002c5f681b90eee15d44f2876300b2043cb8e89d31b4e14bc0218db9024a07dc0d886db09490496015859f170624941d183a90f79043e015800b17da1ddc02c82f5170624941d18d1d0056002c3bb805905ea2e0c4928bed0752167c2cb80190ec606e408789a71d9a28f4213410f8032010c4e98527021e57fc42c8a32801700ac0dc824f1a8e35341b986490016166c09287dd0ef5049604a8bd907761c040a587070ca6057a005c02b0372093c1b98649012a35346a382eb0016010c0ab815d13a65c7489681f106c604a43fa86531aee0e0c09286f907b23484157400b805636e40dc81d71b4e2fb41278d4706e619241758095036233fc3fc800b02964bfc3ff8d6713a63fa404d821302b60d4cb97960d066e082c0b9421386a23584ae389370b2650b41e183cb1669075e0158db9049e02546a68d4705d6247c2ef84bd17e61fe42e58385001506e602791451fd1013e434804e805300ac01441b1866a0df418386110425013e01587af009e093c33c867f012a194c6a387db03622f643bf800b8056025410986111b72002c57f84c91b4d06c63d7804f0cfe1f6c015824f1b720df41758cff17da00ac0d881af0e9a33cc7bd8227158d06c601581b082b700ac5a887a102b606c60d082c5118d056e2068a60809f00ac3d7824f0cf219fc04a86531a9a351c17587cd158a1a8c30e871f0f2900ae0d8802b07b21c9c1268243014202940dc801904de23e4027815b066a1aea027c82b0492013c3ea82a31a1e0cf41fd415b82b620ac5f681d701b61832182c5992692206a0b0c03d02c1090e4348242849300ac1e040efa6320f62027c15b0e4e092439382431056013c18780ef01b6383a077c30f060a03bc2f8430f860a17c4015804f17da214466940ef805620ac0278bed07b203bc06d830e8be320ac0278e7d01b641d2182c1b100561e5c1ec83050d76056c2f843058de2013c5f6911b1a7a0c1242ec57522452166502945090a303bc1ec482b80561d7601d875c8f4f00ec0488df28f0f4c9c522475d80320f64a6a8b0e8e8f01849ec47358f4e1d1c39a45f1809e2fb419a85f0836f06dc88190ff0e5641aa3a0d57b154a210c4248a9e8e4f4824378c02b11721aee0158352861f391c1878df68d0f5ca44e341b7abfa41c4392873d20e5012602481b68cdf3c8479187251e3918de81f9455208916ee30386150da20baa2b1d0d3080e42c216fc2df10a22f7a2aaceef1dd608ac7654373898e011c1f0436d814227241c6436b8cf603221b2c63d159d0cfe6268b10862701641db83d30fe650da182c15b0be10636301860b0d0d05862cb86ba80570d44182802b248e005ca5e95e5009e0dacb528119003e56740c6859f17da06e44348161035e0c4c0d08d2f29fe5cdc182802b2bca06e42cf818d009e0dacb52886902c20c4c9238017297a06bc5f681a10f8e34bc2d381192b3a1e3c00c88ad0d0a14c42b589be82c357940dc8869248e005ca5e83731b42013c5f68da702c2365cb6981a109e50636182802b06a2))) (q (ReplayFast.packedGroup 6 0xac85443c38056393a1e0c02b20810e7601590b6872300ac823438b80563eca1c4c02b1e990e16015903e870300ac7b8437b805639321b1c02b1e0d0d1e0158e14867f00ac717430f80563aba183c02b1d510bee015839085f300ac1c442f580563fd2174c02b1c450b560158de4854700ac74f4271805642c212fc02b217109660158fd684ab00ac72b424d80564312124c02b1d69090e0159048844f089c04142179b220ea41ce8c6a83e700ac5c38b8283cb498454b802111f106de39a81b6803708a400d41d9805605441f5838e83af00ac5af41d38056132c12740078056001a0e0c019032506fe01581bf14423c020dfc1bf1da20c2c7b041bf862a47a20ddc4570b1201ac33341b9803e048499e8121051a4c9a000c64f22da216c000919c835b00ac7a291ff036206b40dc88dd07c2295c02181bb0c7a36e41be885d275a00ac1638005080e41420ddc02b1e8a06e40dd41b180563d1434c81b905f506b60158f4523fe1a640cd936b035a18d432e81250c3a06c417c81c0835b00ac7a28a9d05e606e43c087ff06e606b475a8e5701a241220d6c02b03723d1417987810ffe2a740df802b1e8a0bcc9b587230d4e4164a428d991eba41cc319803904c6193471f81e908c619c44a288810e9a06b20dfc2251c1e034474741bb8d3208b20dcc02b056a3d149b581b90362027604e87a2837300ac6de8bba836300ac5f6838b22ca01b4b0841a393722db20b9d0630436408a0b5c7ef0f75057e0158da51f6505360158853000d03ee015936d208207647b940538056014a06cc02b017e2cb2066c02b086d02fe22a89cc813722fca3f408f976202845f440838056023c82189490056020c85d80bf158e1d7c04784ed263e14d4255845b019a3dd412793010cae551c1da84c7031e026a066c02b010642ec8f8802b017e020c85d8ac70ebe4c7c04784c726023f4404890430e3a425c808825509da12ac17580cd106e39443c387a6819b00ac05f80832176023c82180fb02d502fe015808f042d026e99190a28133051c016408f90d200ac04190bb011e1d84563408f8056023c7e8808321760264728809b2156035c0d18eb0813700ac1208f75010642ec0a190111b6a36dc04d8eb1017e0224a5290a303624f0205fc02b091211f485993c32145026e02e829109da4cf204cc02b010642ec06e80cf21563ac43b18415263d023e015808321763094728808f26020332047c02b010642ec61286a91ca1020e05f802b208607cc01580831ca202fc06d9042810700ac0a68fd1011e017405f904301b2404412c868f010600fc04c86dd24865b3422d847d21662034851862501361fac25581c6829b00ac6da8db704c5023e01580bf01b24044041803f20860264758808f029a3f44a4e872d08b611f485990a30c4a4edc4a191872a0e17ca0a6c02b1d62410c808868f01321b740dd865105560b748fe40d9810608dca838082819b033c7584099813202fe8cd8082813300ac0419043013239440f5815f216608dc5c740998056020c82180991d6202fc29680891fa20784859848901b102fe0419199005604e4041804517ea410c04c86dd1b6a36dc05f90b303c23f4403096cf181253fa05fc02b010601146da8db70d19026601580830132394401580bf2336410a05fc02b03d65bb485940998056020c8cd90430122065c3d380bf013242ca05fc02b007e535408c805d010a16746da8db703c23f4442f94ff264e0d142268a4481335bb4041c02b1eea05cc0a680830132394402e802b1b6a36dcb6690b303ba06fa04cc02b03d207940ed81d6810700ac0e9824f029a05cc6da8db7019a090c0418fd1013202946b14099817e139c4059327068e02640ae9196810700ac12180cd02e606e4728808329e906e601581d3208605347ba89df247a06e2041c02b03a60334121817305d6410c124909704be1944127814d1eea36d46db805d0f4e587426b84e701321324041815d2146465c0d5837d066a21fcaf983fb12761a2440a86f4849300ac1db80db1ca21e9c99394f4848700ac06681d3049e410c175814d02e63dd436e8251052a0a640a08fd1212e102c06d8e510f4e4c9c121888d2356220445981ab05aa428c8a2880c848700ac821840b0d562aac0c083cf18a90336015817303a6093c82182eb029a090c14c816b005601743d387ff00764c9c06693ab0a4a4a82121c02b02e60534048824f208636d46db86cd05ea2b9c90181512e3a1ffc0b5c0db1ca1026604c816b07022c7a0e9c1d3029a00ac8aa8ac683a700ac7ba825103a639440b982891fa24f144468881029a0a0c0dc82131126239449590110d1e19441469097048642fc4aa896f2165090e01590a3099a42cc31384630ce5084e26380471755074e015814d02e63dd46da8db72cc221a4784803503a61c8c170828905063f448088265093a21fc8ce90b283a700ac7ba81732cc23c2401a8869029a51bc22d84892166189c3269336829b00ac0b98f750dba42ac0e98e5100ba05341219661042621a478490b3223a00d4313864d233a2224495867108b6117c04280412145090e0158217a1560384821414d80563dd40a69043049e079c0ec90b32b2a3f420a6c02b1eea598410990b303ba3f440cc828927d20cdc0a64213805636d46db803b0d19075e82190b311c63f420e9c02b0d51) (q (ReplayFast.packedGroup 6 0x1e0c449824f253a052c04a83bb082a0df4a3f852f014a227c43a976100590b3e3ea827b10a61ed4118c04528b105ae4b6837d049e18a43d1415b86fa53e438c824e8047008c1a88df48047214c13d87b5003227c402c85eb17da0d4c53482cf029a21a40b584150046056c1898e1f01963adcb368e8f1d2a3b04ae481dd0ec6068c75f415b804609ec42987b5003227c43f0835310d205ac20a814d00b20b3c2f58a6917da046c7f292772cfe0514af286f92cc2481c0ad86fd0ec608c449381a3195e0f8a0adc8530f6a17ac00c83332b7e028445f402384f6214c3da801913e21f841a9886902d610540a68059059e2fb4011802905ce056c08d8fe52cfe0514af28231286616d48b786a9014201a445f42318bd61d8c41784f101ea057456286170612367a0adc02900b24fcc70f80cb07f2200c3f995c902b61d8c75d416b90a609ec3da801913e20d4c3f091bd2ad2191411895b528823574ad98d610c1605ac176c14b0ca50b3e3da96550cda1c0c2e087f3059e0fe4b35867b1fc9068e9d183a503450b9e253851912210b7e1d2953c85731bac63c8c4f18fe2d5c63d427b8b3e37d417642698a82182c4a78936831b00642cf8790817f2ccc0c58b30812f00a405f818d0f9a09a42d3809707aa0fbc1ec426985720b7a05fc0bf194506ee0838101014202eca5b88be831b1f3465381030b4e063462b839f03022bcc40e8c18831b0f541f7831e81df1ed42f581bb145d02fe05f8029012d02fe3e68187083a212cb868a8a812f169c1a885db0b9a20f40c68d55037a1ed4ae486dd01de1f5c1ea83ed0fe62fb43cb83b70bd6052c32d9659012e1c2c38d819104d20becace924724f236842c4801724ba02fa134c3510bb6173441e8d55037a0f541db81ef057609ea0c8c7cd115222ac33b88cd24660cb418593050a9a2014651418d8b9a0d442ed8bed01de1f5c3e683d5107a579434d819f0572316417388c12716215c0de82bd05c23ec2077c7cd07aa104c077818d17da0d4c1f482b9033d063607787cd08260f543628d5e81df1f3420986370fbe03bc1ea883d04d21a0c33e8a2f27420d440c68ca70696064446488c106a2176c1ea93a10b9a20f49c5966d037a0af420a931f1a6a5bd439f41918c6e1f7c3e6841301de0f5441e82690d0619f451793a106a20bc40c6cbed031a1f341ea883d1096200440183a9033e10541f688b4831b1f341ea883d0206328c15c880110060ea41f6841507be5bd47f640ef8f9a104c31b83d501de0d445f6818d0206328c15c880107520fb420a941b07be51849648d791fb906363e6841301de06442f783510bb62fb431b83d51172316446482e7031a23061fb93f2831b06341a883010b9a176c1ea938b283606f420a85371f8522e63e68413107a0bc698c93f283232fb41a886370f9a0f5442588010752067c1f6814b082a196ca0d82f1259206447ee48b5adea0bc47f646c587ea0d4a097c12f14a118de41e87b50fc2167c077c637107a03ba31bc7cd0826067c16f82b90f7916862da85c9009d089e0d6801b8c6e006c11385268037006c2d04637800a006c83845358bbe052c36291eb05f6368400541f98106097c392853483bf07e40ef402b805618da0e1c02b0385204e01588128ac700ac2b148278056209a2aac02b0aa9088e01582228b7700ac2dd436d80560db239dc02b0e752046015881083bf00ac0ef41f9805607e2459c02b1bb5228e0158ac085d700ac175421f8056087a44fc02b1691063e015818e901f00ac407489380563882446c02b132d22260158d4c8e8b00ac3a24883805637aa430c02b1c4921760158db88d3f00ac34f438d80560e32217c02b085d216e0159194845f00ac117485980562a4a428c02b17c1082e015820a813f00ac04f48398056359a41bc02b1add20ce0158d80843300ac10c466b805619aa29fc02b0a7d00de015803686cf00ac1b3482b805620e240dc02b118d10e60158438844300ac110400f8056003a055c02b015520360158b8282d300ac0b44005805600123fcc02b15511fae01594de8fb300ac51b47d180562eb2101c02b04051f36015892480af00ac02b429380560a4a3e1c02b28f91eee01588f2885700ac2154205805608123d1c02b171d1e560158b8c8f0f00aca3d475980564bd23a6c02b21d91d2e0158f568e8f00aca3847358056505a396c02b11a11c9e01596928e3f00ac88e46f98056584237ac02b2af91bc6015956a8ddf00aca4d46e98056415a36dc02b28d51b2e01592f68d7700ac69546ab80564dd2354c02b26411a960158cf0889700ac22546a38056351a1e4c02b07911a3e0158ffc8c0b00ac302468d80564cca345c02b26a119ce01591648cc300ac4da465b8056245232bc02b1c75194e01589a48ca300ac7954649805634da319c02b1b6118960158fce8c3700ac7ea460f805642ba306c02b214d17ce0158e4a8be300ac81e45e1805642822ccc02b1f95164e015909e8aff00ac7564579805642b22b6c02b2089156e0158e528ab300ac85a45358056430a296c02b1d65149e0158f7a8a4b00ac700424f8056093a276c02b1dd5139e015907889b300ac6c144d78056361a26ac02b1b5d13360158dac893b00ac8494467805636fa21bc02b1e19109e0158f04881b00ac67c440b805636ea1c7c02b071d0f3e0158e488797) (ReplayFast.packedGroup 6 0x4bb43f095cd009a0d4c077815901f2481c249960d0afa28543cc878d261612a456240f981f21be20acc78f033a0cdc37f40f980b2343c19b81c906860294050827a81df01bc00c807b1446034c2cd8230809b00640378a2301a601ec2cd87e101124bb416b81fd056a01640118bed0e460d4407c8d6102b246f48ea9379009a124c009801501de069c56c415986a2166c3f095cd02b21be40ce92790c9615ac6ec8d5304ea341a0acc019035e09a406687ac81f3166c3f080192706040408380a110e901ee069806f03fa0b5c00c8a23056a022402c802317da03e40b487010e0e1d5c6bb819d00f6167c1a880ef04d206bc0468f9704e20c2484440ef833a00648ea93792ad2004c00a82ed1ac2502c0ac407b856a00640fe8d770f1a0b5c380819d0eae1c1cae68bed2682006411f80a105da01ec34e80ef0f9a119c56286f882d301bc0fe801901f257340698a23056a022402c802317da1e040b481bf06a614bc93883d8837f1e3c3c691bb06a2167c3058269035e1be43ac92d11e1608fc0ae8157055613bc297416980de07f400c80f901a6288c50a87ad12e6165c2ee80191f720d4c0e581690ccd03e6069806f03fa006451180f91aee08ec50a40f997da008c00c808900de0ad451180d30fc21a44693859f087601e40fe8059251a08249a08cfd0ce605ac679833503ce32cc33180f9080a06fa104d30b24ce53bc3398793014a251a0dfc3bf14a60952069c06f03fa0ad400c86850cf2285406985970f522ee2069c06f0ece1d4c34282b5011201640118bed0bfa1f54069835300f24d04339823f19b503be0778a7c8347183412a846104e103e65a38b4b16822d1459b82b90a22522a03cc1af0e8209b40e2807900523994a2e841e81a71f543ef806f0ece006433c8a150ea61a1416b82b5011201640118bed2dda034c0d7826d1ad61572069c6730f260d442a0801901a60bf405280a1005a099c08e84a902762b146cd8d171ba1034e33982ff075e007c6b08c7d02d633cc0ea808707fa11fc046406f80de1f5402c806f0f2a07fc0a080d3011200640118bed0ef61c1c14e829b052e068c07c8fe506a2021caf28415046e14bc0df932b28ee22fa0d1c0190c86131c36b879929a103e602c808901a601bc3ca877b0e0e0a7414d82452656219a037c1a300b21dec38380d30112008c5f680f90aea279400c8209028207fc14e829b052e01bc20a852f0b36124c25991bd06a222fc68780871965082612791bd0f3a082207cc0f9054a49dc20a8ca10965068e06980590d0a1d6c3d1814103460974061824484bb01643d180190cfe080450e86790c3a15045f6802301a61d6c0a081a3052a0a6434282450bd2030427596ed014a0b040438339102e08820d1c05900462fb407c81a306a2021c1fe8221055e1ce445b91d9102d068e1ec80f99fca051407c40d38112006402c802317da1e0cb6d877f0d0a19fc37d8707143a034c3d1829b053a07fc0a0829700321f7cb7680a5082a09f41ec8351010e088440b83af05fe335c4a88d590345034e02c87d50f05022600c805917da034c12e87830efe1a1433f87a32bda1bec6bb8141053628742a0803b047a0224456835105fe1eec3ea8d3284bb034c00c805917da09742cf82cf28c20d4491882ef0ef615d43f08707026a1ecc01d80a1082a14bc5ff807d04f60c045d793ab183e0bc43d088b31d86200c76342f1a7e600a40c597570e1d0bbe2cf805900321a1433f87a30402287430e84152d9a04cc2a0852f00c62462167c25d01a601643ca81410076105416786850cfe1f1429795cd0bd208f2167c0592b6a02540118bed00321dec1a884b90e0e0a6caf28fe50a5e021c03e88bf037d097606980590032022434282cf0ef5034e17787570ece07f400c8a23056a034c50a823b2b421f5c2ee89b12bb23ee466783530392542211dd2310476349a069c2ef0eae1d9c0fe82d7003201643cc80d3026a04cc65a823f0076028438c940104f5034e3b387990a8207f4416801914460ad4038802317da02242cd84750fc209743cb87190df21d042ae84190baa163c07b812f0222034c2c442ef85de0bc41a88019059d0bc602c878106a21a1404442ef80b20bbc3c0868527fa08fca3782aa85df07f400c8a23056a008c5f687070ea635dc69387990e3256d41a981350df203d42ae8029108d0b3e01d80a107b223e415284e284fb05140bb427b82922f8a122c4150a5d083e18b83151e4905ae7d3852706323b6a0b4c45706d903be0c482de8047008c00c827b10a61ed40b58353290e09f43f0820f02d250cc199877b0b6a1fbc9c295a101de0db20b4c27b10a61ed400c816b06a609f43f082ef290e008c37b8169270a05ac1a98853048a0f62107c2ef06e2083c3e6883282d3224c465816884fb214c3ea867f181a09f20b5c02304f6214c3da8019059e27fc3f089e90e0619fc3a9816b04f90b3e01188530faa0b3ca19877b0b921fbc32d95a0859f0b3c3ea802304f6214c00c870505e2040408382fb049e02541dd841510f64dc217dc7b510a604d438186fd0bd64e1403687570dbe26a415a92d1240e249c22c801d269a2b12178c853059e1bf437b827b0f6a008c3ea82f1270a067400c89a90dbe1c0c38283510bd60bec41a89f30b120c9c7f242fb8296350c17d42f18e061c142f58bed0032))))) (q (q (q (ReplayFast.packedGroup 6 0xcc8ed84d1008e18fcb4280ef2d3a15a2077c53d0bda05148d7403385de024401a934101de132c17d80a5047e00cc06d85250be60ba40d5887f01b616eca6d80ff04de0dd41e740ffa6ae1c741a382650ab500ce07784cb05f600d44e882ef26820e2419f85f1035622144399615006a13649a08389247e1f3c34a8697158a0e442f8803309da1f0c096831b01fd0bee01a8f3481df0bbc07742f1870a037419f40ef81de05643ed849085df21a412340ef81de079e07080db06f500d617780910eda1d943aa934103ce038406e838909b2135c1e0833f00762a5c02e946f0b3a00d406f8199026653fcb678a2725860d1201ad46f08b6017454b803b0782189c2b6864d01221c8c33889451102006445f8193006a13b20f3c2ef01221db43b587650eaa4d041c083850af20f2c0f380db0c4e0dec01d8a9700ba51bc22d93b7128a220400c88bf0326109c01ac9d3006a4672177c76d0ed60b3e16780e101aa15fa167c38501ae0a8a0f3c76b0eca0b3c0f380e107950b3e9a0876b01c20e02160c3850782117c2f842b98e561c941e042af868e166423186248387215486941838922070c0ac414f9496060c54041218242053a152c04f24424b040a4426d828a09b40b7420582960814229841b0b8a56ba14bc023012d09d62a184988407051402785b507de14fc057820306d1096612c87d30c3509b60a285dd0b2e013c0488be884d311340ac42078d9a085410395f284cf0c6c307425d80160ad2122d45d07b108eeb4c815883931ac40e44231988a308c643403f807e52fc9ee422b99b608d2108c3550c0907ae37a90f881271054005c4d110d2542c12781eb0126131c005814b17b21df43e7877e841f1344175420daa16093a105c3ad092d08262cd966683d7542c268800b099e07ac2a9804e83d7134400581eb0c861e343d641eb89a207ac10488691111082629e88ed231507ae26884c1099e484c2e5950b0d4601645f685ed019607ac1d18bcd1a2608ac68541ebaa161a8c00580590bda19243528095042208342179658839b17741b641c9874e020a058c0b1037f12440ac40f9828a59ec07c803b00ba07045d540f987e6051493a967b170218a4434824f23b602440df868d03a6029c08083710f9a03e400c89ed02b103e612780f9016106fe0a2967b1756041c2cf8d60836322fc0c640e981da03a406941ad8942068e55e8158833b2154003415982b2062c0ce41a1a55a064a0cec19d0046068c6168c810f6209b40d08c7f02b2061c53f83f3103a49dc63c88e10f420edc22e8b910752105435b41a382b2061c1a88a7e834306840ac419d82b206740c38a7e833b06741a88c2c833b31fc0ce893f012e0564ac6818115d20fcc93b881d18f20edca45922d189e0dbc640419d82b224b40ce83f303430604574419d812e056463c95bd284d05a67f292ad0d5202e445f415998f6067465f817f15f205a461e81a115220fcc65c8159181d05a663d816918ba05fc4488af8833b31ec0d18c7b02d231741f79277033905a663d81a302d232fc63d802302060b4c0b48cbf181e31ec65e81ad187a008c08183b907361f343f4964b1a1a23a42d288bd2aaa4c5c20a8cb0835b05a492f8cbe8343061463d416998f6068c6078c7b02d206843f683f3197206b44bc929b197906b663d893f122e0d4461e41a382fe2be20d0cc7b033b061454841698f9a0e5c6074161814a37c20acc99b197903e63b28767034503be1c2833f08c217c206fc0fb0716079c32840d38fa62172058c74b0d1e119444681c2813f2294623408d882a013441e805917da00640a0824f014a02843b587650eaa288c3e987dd0dde0d4ca308baf23b6027c05888bf005a10e42a180ed01a61994017848d19b2021467b808c81a702c4155866708a64eaa058c457039a199a04fc04d0282016412787d30eaa1bbc1a9946123b61f7400c8a2303fa1d943b586a70142029420a883d00460bb450a89a72b3a0bf4016826713da500404f8269011a06340798ac50e2213542088d8c811310dc18d88b280f70cdc3394079841e05aa036c337244a0752026c04d0c52013402c8227009a008c207806c80df43f4027406d809a2fb4011807900b20134036806f00f618f43e68bed003234bc765830b1e961f543c78d770f02132c3c790fd0c7a00641b0871901be08b44d383dc80f701343e6805900da01bc0118bed049e1a8c44481af06c206840a5807b061602247a587d5070e1dec3c182972e3a1ffc6874089858a013203dcecb04523b5a037c02300162fb40d6806f103601e60d081ae80df103c0d6406d80da19fc5f6804d003219e402c87d5001606c43e683610296082c4d383a30752328c011806f04da04943b384870d4e010c4b983530202099c64a85070d9647ac058406d809a01645f6801900f201b4127801b0ef6010c04a829b17b236ac3cd87cc80f30134005804d00b22fb400c81ad0f9a01e436486c306c228740a58d27251a082c6bb823a80f3013402c81ad00de008c5f6807b0fc2349c348859f02c210ec03c407b835a01bc0118bed0ae6291c2599461026a06bc96481c5101e06847c481eb1ea101be00c86850b3601bc03687e10966279491887b328c2287ca4f813513ed01be342824f0f06010c29583e0809b008c5f68019011201bc15a8a2305ae07f4069807b0b36) (q (ReplayFast.packedGroup 6 0x209a07fc0df09ad03be07d8083025a03bc14980db0f5e0e2c17a80fb038e12ac0f3821301fe057c135856d0e3a0012096c0fb03ce02541b995930956247c12887af01ff037c43040fb9072036c019800481f316e45de40ef867e08741744087810e05f40a740df8f9a036c019825481b314ac0ac40d18f9a001412a822701a2071c12440d7857215b439e855881170cfc07f83c0810f05ec54a40698e1213f2029c83b10a900fe32781dd265100d63da8854806703ec01a8033007e1054053886900160bac0c9801f00a603bc14982dd058a1fdc279405381f600fc019841510d20bac0c9803500ba01847f282cf09e61dc43ce80de807f03ec01a8033010e0bac066805305263f94167803b09e6307c3b8875f17fe091403480fd007e04d415285af0b62098c06f9593055500fe01d82eb00fa05242ce803f0462037c2d785b12d9d00fe01f94bd026a10ac0f087c280d30a4c297813501b1014e07d8033010e0bac0668035011613cc03494f50196202c0f380530ee214a48dc815900ee0abc19f81e1078501a607d808b09e600cc04382eb01ae010c09a810100d2358c02940d78066021c04584f301ae093c2fd87db01bd035e07c80fb0066021c17580cd0116307c2798091008a564c0e391b9297a1f0c3d180d703c210ac1978d6300ce051c04d804f0d1608aa07cc0fb0066021c17580cd0116307c2798035053e0a641278045237252f403487c3085603840f080d70ee2109c2c985470c1d035e0f2836280d303348dc8091026a22fc09b81e72dda01a424995d281170244019808705d603ec01a927702360514045945d28be02f414c80f902c2093c11a809a811703ec0488033010e0bac01a80d703ce1dc4096840d067e022c16e852f014a4ab40d8412d806a021c07d803305d6035c0f38771019a036c26c83c10116056496480fe811717b42ce92ed0f96022a06bc5ed012200eca37961d2aa6167422687cb0655021e07d803500661ddc02c87610ee621a412080a50142021c06b83f3028a04b4a37805d2c3a167443b8e190b6647343038230825b0fcc0c1886d239a1674976860703725d9206bc4f329ea202c0c74087806a21a4120814d0ee61d8402c877701f63f94279823d025a021c1bd80d705a9021e43480a1014a03ec043805f02322102096c5c7029613e41ff812d0afe12743798261078d04b606b82e719065434183408781f6021c09a8139009e16bc2d88784810f03ec7f2865b183e21a4052808501f63f9401a803304820534050823300b200640b081fb117e150c2d785b506a21f4c3e58ed9170a075c043878682430074048812081f70704019812d014a028407d8035031200cc0e0812d014202940f1877700b21dcc120818f047a0dec06b82d51ac6202c9f4833d264d08f606e838103d20f2a0f1c1e303cf079c17841e385260bac3b881e301b60f0c1ec8189140a446c0f0885f068d078e17583c1067e0a4c1ec8a05223606240f1885f071504b6434861305262eac0e380431072093c06d8b7f0aaa014c09686a114bd07962f085470739070601a83d9082a029c05188690016079407782c5058e1a845a340ef867e17c406e83850a561dc40ac8463078100d601a80ef03131a8435f40ef806a03bc01980830312061c0e08aa2831303bc01980830382040a01ac18901de00cc04180190b3e1f2c11e85ed1fca49dc6b0809123a222fc3ed80352b7d08f60c480ef0066020c27981c18fb607020c4cb61020505ee0bd8c8682fb06240be41fb829208c2077c1fb0eba1f6c00c80ef10d20b8420a8d1f019a13cc60f823d0b5e16f409a804e847b21a420a859f003200ec151813502661f4c3e58be7009e16c42c48531047a1134239843f08560f2c0ee8380854721a4050803b00c2052401688bf0a862eda077c1fb0eba00cc3ed824f054613cc17d80df09ae17ec07742a383f600cc12780950eba167c00c87db0076020c0b28fe5023606d4aa9805d1402204c3e5836a83f71d7401987db0106065c8cd81fb09e605942f68fe5023606d4aa9946f1026167423a897c83f71d7417d919b032e1d7401d81fb010a003c0cb8193237a0a8c5d58b1311963f943e18c1e8547065c0c99593237a05240508161117e026c1a894bd046a1f0c17e88550da6307a0fdc07d0c521e74120853703f60e12122c3c101aa0c3a118c04f117e02540508869049d0706168823105260f0439281c1065e15b2118c86905c209040c78289051608c4392855b019e14b2118c3c3019e0c3a0e0c73d067e078c1c540358c661cf426c403380660bbc01a829281ff118c2f8403585de00d43ae40fb83ca0f6206fc0fb01be189201ac0331fca00d49a084f305f6135c15180ef01ae22bc1c240ef81f61364151838b01ae098c1c2403380660bbc9a080ef152e015c0298067280a09149ec40ef80660bbc01a934101fe017417d84d901de08c40e0818b02060c241e0802b065e037a184c63528de16749de87c9003204643d342fb995a0b445b0423181de0e120e0c1c1046103fe02b805300ce0d44a0240ef89ae136402e96cd0782098c06f4033806a1a9c41e8033152e0174279816507e606d407789ad168e2d140c98b192d86509c5a0892f120222f430c8b4a81df00cc54b84f307e6476c01a8165036a0174177809105a6062c4d98b65117e1f4c3e14033806a) (ReplayFast.packedGroup 6 0x11bc0ac423d8d0a0562118c43102b108be21a8158845719f40ac4229890a0562113c48302b108962448158844711e40ac421d8902056203ec07d02b101fe03f8158843716540ac421388a20562105c44f02b108062cd8158822f1ec408b41fb84a22a3a0fcc84509c1058e0818af302c6001c5868af303eb0e945f641b1836239c20f7ca2b16e207a42fb416f94ce05ba0f3c5772a01079628294c683c7171c02741e1a40e013a0efc8130105076639781dd1fc21c947f141c7867654620e2c2cb1c39039e23b857711da039caa984f702b20714163821b0a1213320e2c5c30b8236246c5845f1ab5070e007822681ff12440ac81c3038a03fc71a41c588be119471941c38922056482d8e3708c241520e0c74b0d1e117c1608ff91ea106e62629572836343bc23190e0835f131c8e641918af65cea0b9c17304e1063611186aa801b0804006417d953e0e6c53d4171990a327c64c8c33191e496c5e7416b801e329462a8a87119e30d2094c37727e503566d480db01aa378a092c12501b6033c75241259bd2035471e4089801e05ac03c808881e3165c68840e181b6033c75340b5863241d2058c0592a65025e29f820a812716740ac402988aa53a2007c2970052003c65180930d0e1f341a8874117da0e7c62a8179112203c2049c00f012600a40d781250bd21f340078ca3100602c419483db037a02d4191883d02521d042cf8a69012e10041778fda812f025c5f6859f0f9a003c651880101620ca40d781bd01c24ab40b48fe507e616cc05680b9083222fc0c895db0dba21dc97e4129864648d2092c00f01620ca43e68ca319221ff441040b58646003c05883290f9a20f45f68029194632943fe8801035e0f7c15d8821192217a41a983230b3e29a44e08a3f1f7a1004ada95691ac1024e0148ca4801f00a404b817102b21a142cd80b106521f3441e8bed001e17a429492ed1c3202d434380930aba14640c38741035e23bc8de81bd1e5e0c5409a8ee0816b01042cd87b906a21f84b628a3a801f11ac00781290d0d003e05a841902fa05c40ac8125001d02d60588329031a061c3a080b5057606ba05ac0b10652060407885ed0b9e0c8c05a809717da05c40ac859b024a1f3408d92770dca0edc1fd81af082a06f42ae849b036232ac4018801032209e40f788830372546c222858914461f1c7f641b99216152c466830b065906c64a688b109bd06360588329030203c41918bed02e205642cd87cd056e0ea4478811b0dca06bc4348629162905f60c3874082e3147c0948687030203c42f687cd0826164422d812501620ca404b883d030e1d042cf83f31fca207493b8419015a0fec0b881af14d201dc97e81070202299c23584dd02fa15742a087f5082a1e7429a417d837a3f9408381012222299c408961d1c0a1b8c6fc4171816249dc1fd86870f2e49dc1db8fe5015a106408d85ed01620ca40d782bb00ee06f40c8827903de220c3e384190b3e116c46c8589032611142ae81c508d222649054129830e0d443a040f181e23402092c8231092213c52040e1946a28344218a388163025c41e804c804b19cc5f6400d8c2a1844012869f001a0384a008161064202c4050812507b20c0404d4125824a182430a8611049e009450a869f001a1a54a0081610a861a5c19080b10d8e04a40528ac50602094a092c6090d3e0034190812482b73afc06a9062825317b42f589d1279a4ef404b8da307fa070a006c0250c2a1824308824f0d8e2854300812902ae05740ad800d0a8605f42f691ae801b056c30a86090c22093c01286c7014a028450a86970d3e15c46b1843f0a6600320adc61101620c84094936f0c2a182412780250d8e285434a86970d3e0ab42258ac52de6368c2458d8a8253009430a86090c22093c3638a150d2e1a7c09496f31b46000c3fd80db1d4504a6012815b014a028409486090c2a18441278025142a16dc05280a10d8e28140618171087e14cc14f800c82fb007c2a193ab0bd246ba0adc025014a02840278145025306341ec40e1807650040a440258c120c8434f8615004a03843d38125a7f60aaa070c0b102f5009612786950d2e180430481250d762b1430a801f004a005c33089d28163052c09480e11b4e1a7c12786970d2a052c07086bb296a476c09486011e6a056c3b587650162182409281d90c2a1e9c155850107b1056e070824f029604a40268f3481c3052c094822f049e1a540ec81d70c02182430a82ed06aa1a243088251142a02940be85dd02ba5a1404b885502b62fb460f8cfb02d633cc0fa8f1501c2036c44d8c7d14ca45b436a938719f905f630486150c221804176832122222282094c24f0d2a177c20a8129009d00360f3824f0d2a1a5c34f800301b636346c5905f1ff63d4c7db8ac50062076c4e5826525aa3bb40068871165505ee1b8808a82bf118c23080370ee219aa0a7c097029d053637482290299053e42a801a829b1ba41128f8a82730cf40e841379ce61184871412f8b1e04ba096c9f702b1035e06b808281ff414c231905a81f7165c46c89c881df077c0fc40df86aa53b2045c8690115034624981588117079c04584cb01a21de404540d18ed60342045c29301be03ec07f812d01de1ebc09b808b0be2020c1e08621067e079c0e39301095615b406b88630c9a488a09bc1e704260a4a096c4d901b6))) (q (ReplayFast.packedGroup 6 0x78c27e404b80de09ac13291bd00f646f4037822304ca091413581990052012c08c813a809733dc05d402980de09ac1228265044646f4014805702060b4402582e119ee01b4058404b80ae012c014806f04d6091411180d505120a2c1438415240e14cc27e85c500a612ca06ac04b005201bc135824504ca088c8de8cf70e6a02ee1a2835280af012c014800f00de09ac1228265044646f406c92070176016402b80d50ed612ca06ac059049e0a5406a83e9024902ee05d877719ee02c403dcb9900db363c69681e919e9012e014804b001e01bc1358265237a0404084806d01b22fb490393090bfe04c402c877700f60742098c0571ac6035418b812480db10540848029001e46f49039309026201b4012413182124c242ff85330bd204043e5835103a204c40fe4029801e01bc1358265237a24dc0f78cef0eee0b840148101021204c43e581fc805301bc1358265237a24dc00781ef0eee0b84677804b048a088c01481c683fb012c0378245044616242df80a1082a215429993090e2a181c2b841c7927a1cd44be4029809601bc1328263020a14cc050801906a600b4091802881f70b843bb80bb96d602c46eb8d7f1a0902c61a294ea813f0cfc594839b165d01be8de83fd082a195403782a50bba027c0a580a1060e180c30381fd0c86093c0a0804f0bba093c8a280470a7a17a40078551020a272445d8bed08aa02c4948867301f653da058c5c505f6214c0e3885b00b6100204fc06f082a19541fe91bd008e028418386010c0e07f41278605013e011c3838139228a02c42ee853d053e17a40278551020a27245f680bb02520e7c3c282928273171c0a3857080df0a941fe85dd080a0a7c3bb800f027211b418383b90c0653b4037440587fa1ddc09c877508da0a94183868b0c8651844508551096504e61fe87770eea016400791bd054a0c1c2ff8643027251843cf81ef07ff51840c443fd882a1ab21f4c31717d90c1e0238306854b011c20a82a487830174064402b878200ac3a487370ab103860708acc87c70d240e643e1801e077c204851b0a46304466583a5190d0f766e88d9b0e6e37821ecc27902050f5641b829e879f0fbc14f43cb80b2040a1e3c41523990bb6176829e8787468c32291bd01fe160c5f643b98e9a0cbe1dc832e878300ac1e587310af10efe11e827903410db61b681be87732abc1ac8357200d0e1e1c3829e81f714f43e580fa875f006429e87b501f509d613a802c8557011c15541c7838e0c0a1d6cebd1d721c9475d430d878241a41869032873b00640768123248d0e4e32b839d1e360c547ce439194ce13da1c6cc97249a30c21c3c3eb0fa10dbe1b7829e86f7050414f411d91220a7a08cc11d02310dde3568533040209a424c4119823205821bac03b121200744e94373841605621b6c52103610dae1b583a70752300a1b5cc950746305a0dbc1b70ef6040a0b2c269014a105410081cd02ca0204099897c86cf105410e81cd29a10d8e28a851f190d0d861db83590fd60a7a1a5c4d1049d0d26109825702b10c9e02383270f4a181c066434785862f2a1a1c76503850cfe1cb839f16950cf63d38a9700ba026a08fc03b023e0202036c6030bfe01b219cc39b053d0cde394877d02050cbe17c829e85bf08f408141ed845607b214fc29f05bd078e2d981e2865746f4a1f956926a90a7e0c3829e86531f042f58d8486031284180432780820a9216fc2df053d0c7e030808485bf0c7c16f432384ae5d7c2c4430f820608f41874321801e4b5c3d080f31412024c6b0417b82f63f9218fc18b13ea1b647f2831f18a205ee0c9841500ba05ea18fc18b18b2003c0c586d907e6314c28c9427127221bc497867712022fe42e78fe5015a046c93b89f525ae1e8495380f31412518c0498015014a04ec875807100ba12b40718b3704f60acc15d8335046a1cb45008bc285bf0b7c53b40238046040a189c7070205034623180d0856b0ad40814307882a1e9216fc18b053f2cec62a830718aa0b34189829f15c63f94426952f27d230a45e281bd00460b841c58c5505be2ff2189cc55001e31b459d82cd18d60c4c614973d245a264c475964b17f90c4e62a8351060d0c3e13c830984d20a8a183c18514f50a7e0bf8c5483db082c15141b584d213ea081ca8902050686100826902b1067e9568b1a82cb0564a39829e82c70d244b841038342315c0b18bed001e040c0b28ca90fda329c0cf81b5193607b42c5948b06ce14642ef8c8882cb059464d81b58206058c1f98c1882cb003c5f681a118ae058c0b28c1b036a213461b8ca70ff257943ec41a182c6224461b8163060e4c6465487b11952284c0b1800f0206061c551927707e60edc64d8ca70bae162c3f289870a32143464481a119250c1e0b18165036a306a180c26909ed058e081818102c50bf61c9820285f7171c4c442f58b7a2f9a0bec17d150d026e0a3809a813b027411f416782a2059a178c1e9281d04862ee838c81f316bc07c4015802a0482174c00f003500060ee800085ab174428141af808e06ba11bcb7b046d0b3e313863085730b4c37342af802e2292042c45b01090aae22d8440854b116c21e4159892a0562151c48d02b10a7e2478158852f10cc0ac42798a520562135c47b02b1099623e815884c710b40ac426188ea0562129c47302b109262388158848b) (q (ReplayFast.packedGroup 6 0x8248de800d0332018402b860b039602eca7f823f06961b443c080e902c1015e010804b041202f48de800d0332287406080610c3a07542a0858900d6015c09140c18b0a15dc19140bd8042012c03d833700de46f400689370332476c11f934b0cca069c30e8c090f5218ac6b140bba37a150c29e8403017502c65b1809f8f02040a02dd1bd00f601bc49b93d700420cdc02584d123b608fc3d282a90436094c02d406b8042012c8e687a5043646f400681990c3a150403d85810b0a161c0358f0b023e056203dc415008e0084025800f237a00348e687a50a7a08ac11e807b0332287408187db12ea0f743f8407ba6f6003c03791bd054101be010804b09e6028403d8047060e086c037967111f101be05e806e80f700840258047078d01be00c81cc80db19741b9405783fe0d2a028c9a70835012e31f8639066d00d6147829b049d00a65648aeb292e2bb2010c029004206241f984f28063021c3578a328043015c0108031005201bc1358265237a00d40d786010c06181c30f8643045e01440258bed001e19cc407877701b60c32025c04b072653b45aa83e72221012e007806d0e4606a444284430096228ca6c90ff1cee0ec4638835522061d8c302406d9f3e012e3bb824f009602541374051a37a01bc132826b005200c40108035035e190c117861f0c0e18042ff827901b21c8c2f680a109520144127860506aa0e54025838307de21745628721036e00cc33a89451102236c036880f01b65044696406d835221441d84051a37a01bc1118265005200d40d786430c061ddc028927703110146007805117da19cc032c335222101466b081888097093c1be8604806b00d420a8532806b06bc0a2806f0c0e08bc01a857b0a8605ba01ac03500de08bc3218607028a00c41228223237a012c02896b101421264418817680a346f40378223048a00d4321822f0096181c0a296c711f9012e3038603001e299c05c849900962fb404491110ce5012e19d834116aa465a01ac06f0062091411181af0c0e08bc01f80a1006a126201fc6070a8616fc533819112d613f2010c06f004209e42f484c50c7e011c0d796850a7a196401f863f098a1f4c5c9403fa3b6091c03782970a7a008413c81030bd2131431f80310052003c1358265237a08fc2ee803f00da012c6b18147235d012e15c900320d638fc7ae8fbf20e63394a084021806201bc13282450c7e1314299876f0ed6011c0dc803f019617b416b8091019200840328bc8807f003c0704031808e00c401f8299033600a427184f2807f01ec263800f00de099404f8533009600c403d803f00de00a40a0804703720a7c1358051036d027e03d803f00de00a40188141008e06e414f826b04f2040c058809f01ad02c60148031008e07fc0cd829b018101ee01f806f00f608bc0d7407b805200c4141828103fe066c060403f80de0994014803103fe050414b8263007e066c03d853302721774058407b80de098c018802904d609940a0803f00b208fc0db8141053e014604f8032807f003c142829d007e012e3af80e0807f0a7c2998715013e0672018c031237a131c028803f005201bc06a823100f60a3c025405180b2014203dc53d001e14cc03d85e909ca1c3438987150c3a2154110832f0f261e3c5628b9281ab00a48de84c7006201b405d828f0142006402380c184fa13ca05dd1db049d01b698f96a900a31d5c12740318052014402c803100da13ca018c02900f601bc12284c700a2016429984fd0b8e16cc0148031035e02c60f083fe806302c4158806f237a014402c81030052003c13582650c3e18fc321862d006221541fb84f2806303bc715880710b23e947628fef221200c418b8ef4816301bc12284c700a2016429984fd0b8a040c01f800f04d60a1c058863f00a6435486c872521ad02c60378245098e014402c853309fa17142d981e7094a17a40148223035e0624a308305005e16243c5861c80a301448de824f0c7e0034263800f00de09940ca80e080a300a4028807b935a062c4d94051a37a01bc111824f23b6073401480bd09e500fe8de84c7007e0144006824f0c7e06540034051805200fc26380590a6606745d084f2807f46f426380b1007e012e025824e807f02c403d91bd098e0944007806f04d6099402c8291051614cc38a88551e9238b48138e9d1f5e00c4028803e816301ec1db800f0162006426380590a6600a41db804709e60164036890e816346f4263806f04d6003412782ad05524694050863f23b6019c4e4819520063d248168ee7204e0c549dc407b80f60edc1ac829f0de21a2c1e487d1237a131c037822306c2052c0eb85c10fea02c412782ad055253840238d6301da31a2058c3b703ae171437887d1098e00a4037824500b214cc27e80c30182058417b80bf036650b203dc3b706b20a7c37891bd098e01bc0a581d70fea012c1278059052214cc10280a1045e05dc02bc02909e5012e31f88788053003c037826b04ca46f4025893703de1ddc1708029098e14cc38a8854805301bc1358265237a012c49b800f03de1ddc170818f0052015c141828d04e601ec1ac829f0d16228203dc31d1bf6178c7a1405780de09ac13291bd009600a41228937001e07bc3bb805680db030c26385328097012c8de806f04460994122826b001e03ec145828900b200a402bc4150a66) (ReplayFast.packedGroup 6 0xac3a281c10d7608643a5868f043e025c10982690206209488a809923d5025e002801f00b30804151402b803e0b2c00284d101fe00ec26184d303ce08240fe8231046a190407c80e7094600ac085814500b1001620a80050f5e21a43ed82e8800b001415a80d90f5e0a2a002c415012e18d400f82cb03fa121c10481e7001e032c43483dd000a03c408540978fb6025c31a80ab041e1052055c333012e17ac2ef8b9d0b9206d420a40978c6a042415a80d901ae04941458b9b0116025c0558244824741d4121880720e10016165801f001e00148318523042d03c60078d9881d317ac06540ab8246003c00f828d01d207cc0788415044e02aa146c12326820a2a0f9c00f003e03a420a83bb0155048e00780d90796048ca8e81f308290a2e14582b4803f007c20a41038e4625ea028c051053d012e025810285170d0c08142898e4618ea01fc723007d0a16391931e85071c8c1bb42818e461ab2073c72301cd09e61df810284e71c8c299426ba71a040a0bdc35502f505ae1aa816a842f0d5410b420786aa081a101c203053d05f61aa817c8217042c14f4265a5220a7a005c00b0205070e0e18102811b0a7c0468102809b013408141f386aa07ca11bc355046d08561aa821484c71c8c1b2425f86aa0dc212ec7230b75096e3918b6682cf059c14f425385fa0a7a124c85b053d09164d7829e847b0d5469e42358e4627aa118c72317a5075e0eb829e845f0d545c3422b86aa2f62113c3551765088e3918f3484432e9c14f421d8a7e0a7a054c3550151083e391899e84131c8c43e420590560a7a0ffd701053d07ee1aa81fa815f02bc14f41fd8e462e920f6c6bd020507a639182e083cf1c8c5ca41e38e462ea20f0ca2902050776391956083b32e2c08141d59712040a0e9c35507a5073639191ae83974b8408141c786aa12ea0dcc72323e506d63918b5c83670d5411a41af975e0a7a0d4ca110205069e393829e833b1c8c91f4195a3f2040a0c8c9d7053d063e96f810283131bc414f41778e46536a0b7c7232929057e39184be82ab1c8ca654151a4c60a7a0a7c41b053d0536171829e82971a2c14f4147a25a040a0a0c35523fd04ee1aa8956827344d414f41318fe60a7a092c6c30205048e3b98102823f1dac081410f8eaa040a084c753020503ee382810281e31bec08140ef8e02040a076c7230e2d03a63bf810281bb1b2408140d98ed2040a06bc765020503561c7829e81a7052c14f40cf86aa0bfa065c72310a903261aa83fa81830fb414f40bd87ca0a7a05dc3eb053d01ee1f3829e80ef0d541fc406f8bd65132036d4d904bd007e00f8371014e028c43484cb00da142c01982e880db21a431481d2803f1e7400f406b8f4e017404d8908803f01b40a580a710d2132c17584bd0992074c35188892e3a4a443f9806b05d2034c3e58057003e03c412b406d8296132c2638869011618a441c86a311120534b8e87f300d60ba40af814e80d721a406c814e80b71ac40944059874204a202bc1931211014e67483a5194901461f58151054e05da025c7830d02070a018c20103d900be2b785eb0afa215412e82a2801b00840068059020600bc290851b0a4600c4146804b082a10fc643826909ea091c2e28ccb0e3e106c19c404b8096003402c8103005e1484113803105060a3420d829f00a6003c00380dd1c5a0d64730404b801a0164081802f0a42092401085c5069d00be017800d00620a0c146805902060084171829f009618fc31c805a809700bc018804b0bd602841d784152611012e0068031051a168441d402f801e0004006805910a90006006803105060a340178251004246f47cb82711fce43dc86989e72046444c44d889d0002110c87787d521f20c5c2b183aa806300bc0068059009601440188057001e00848de885500d618e4183822680d73e5c7f381dd21dd015e02b84f28063015c279806b00a2008402b800d00961e7c113802f00b2040c8de8247082a076401890e880d7012c0358415064d01ae025821d04a601f400c80a105c6011c0e68193005a0ca48e693390135015e023804b22a6017c08d8080809700bc01091bd009601440018057019e3a4c7458ebd1d763a640ed87be80af08cc0064051801a016408180210a42146c2878523036a1054661404b848e0032017c00d0512008402c8103005e14840da8330805f003413f82870332011c02c81030042091c02592dd00c20c7c049822704a6016c14f83c905f205541c785c1005e4fec08f825a805f4b740cc8119005d012e006824704fe0a1c02c81030042012c14f805b0c7219744478021001a0a1c0cc805100ae26a441d405b8e3e43341ac901f203a1c9481040578042003402c828704fe012c14f8855001e279c0034051840201b2025c415001a0084001804b050e06640238057239a086c036805080af00341448021048e016408186390ff60eb2025c00d050e0a2402c81030566008403b8075082a0c1c152841b05c6190c2e2946109f25d9c52c8a5b2cb62982006c047004201ec037804b237a082405e800d27ae003c00c806101621f4c20a91cd01420eca006c02100f60cdc02591bd001a015c02d89ab041e043a02dc021237a003403d805b009628743e5820f0f0216ea02dc05b004202f402582090645016e02b80bd00b604cc1a94057804201ec19b80bd0096)))) (q (q (ReplayFast.packedGroup 6 0x1e5c24d850517da266c54d85dd0b2e4aea028c005002a2a540078a9f0fca2a1c0298a750b56262c45e88c500c201442ec805706f21e5c7f48a9b13362fb2030c00f002a2a7c543805314ea16ac4c988eb078a29b415f964b17d9014e00881452c7a001400a805315362a7c008802315421f9409387b9152a26642f6800f076e0fc403d8a6d02fa159454c806104d2080413c802b07b2162402085430b7e0e42030c00f0a922fb2029c0150022049c3dc899904d900560089277076e0fcc08d8fe5001e008c2cf801917da014c64c8ca3194a1f940308d6106a2005419e8c3505ca48b44c5898d117a233494d832d01760f7a030c005190e49dc1db8fe5001e041c0808a670fee32442b28bd080a700441f9805316ca014c0308bed06a22db44cd80be80c3008c5b7405380222fb42cf802324ee0edc1f9811b001e0b3404b806100a633a466f84170f4223a445e929b00f61b94b9a825880c30044030806b06a23122035c3f324ee0edc5f682cd001e0e9420b88e9117a37f41a88c4280c3004404b8bed07e60184035801e812f2fb402681af072e00ca035c00500222fb400c859f07e63f942f6800f00c22fac1e88cd502d24ab405c85b1117e3584031c1ed00c600ec4e94063800a0294042802b02ca46e41b3808880c3188c4cd8be480232fb49e3806103164f1c03080110f2e51840bf8b030f422c22008d3c706a2008c030817f000a2c2457d8b0b00222b72030c005001e01845078c8714162bc42f38023194632942ec87e506a20b2461a922d0f62262c4c6898f132219dc45e890d00c6326429c809717da4c943d08dfd00d61ad490584af084a12b401585ad192204fc09e80b329ae4c742af854d022e0c2c29d4097800a003c0118ca5194648b44c588bd00c6326433b8c870bb210845f6806b8f4237f42a7830b1459018e0028a0d019901860c08af500d624b449f80611592003c0118af72ef61122030c00503022bac0318af500462bdc0358061125d01ae0028aeb0a3226840079427019a2bba031c18115ea00140c0806b1f722bbc0078aeb0a32509c49788bd00c64a6c5f64063800a003c0c08aeb0a3201ac7dc8aef284e24b449f814d15ee018c1db80bd15b648b457a4063830226840a785c500c60c4c0dd85a080c700140a787e306f606040a68af715d60f2c0078aed14861b7403182a880d7001457585190ba2003c028800d15da1b7407d849b224a4dfc57b8819103e1f8c3f683b7029d018e15680670142031a030c8bd001e1f9435c888b2b21016600285d30ba2322a02bc1f5153d0146189800c809700141ba4037804605aa018c005137900be445808a805b0e8c045402b84020c3a00fc0051995002e13a80c4800b1054434802d0056002c002801f009600bc44582c0805f006400f802b0016001405185df00a200dc06e8125038e034c02c809f005e00c402b405980a200ac0518037038e034c553812501ba006402585df001e043c0778d9b00af130c0c8403780a2007c015800b000a012c07f802d09560cdc1799507006e1ba45f683a9071227141c54051803e00ac0058005009603fc0289507049d0146015800b000a007c02580ff0d0200ac09280dd0032177c016800b003e070c35d84c300660e8406980310321012e015801f058e012c0cb819b05d628340e1874b021e147c28681ad1405012e016802b0016001400f804b1116060a025c0a70096015c051805d018e0164040404b85ba0b1400f802b01460014053804b00c201442794061805a0e84019405b8302061c5244057858e0adc00f802b0016028c2ef84a104d6018c0f080a700ae2f440e58b01062601ac0a487930329015e2ef802b0016007c250826b03c215040538063028e17a4051800f0a3e015c0e5818f03e2043c0b9405780ba015a016c02d00b60b1c651850d0a3e018c64a405b80b601843f38ca280c7007c2ef802b0016051c00781ad04d207640314061803e00ac005802d0bbe003c28f8061094206b413481d5028e018e087883280c300b4286818b1929016e00f802b0016001407f80190252016602d8fe4805b00ac0058005003e04a4360802d01fe01647f2801900b701740c94059803e04a4360802d0bbe17b46c583850146016405d81f1031a4d043a5405987321ccc10b402d856e0b1c5ea8a17194602ec0bd873280570b2c0168521003e00ac3358045031a0254002833704560eec1da805100b64172016c01f000a00ac19b802d008e016404a83bb076a08ac028805b00b2007c002802b066e0254115802d008e034c1da830107760a6c17984c1099e0bac0ef82cb1b2a41746c98fbb209a09942e5850f206a0a24192889518820e9c618405980560834016c01f000a00ac0ef82cb005a0634287809704d20daa016c02b003e0b2c00280ff00760b6c19b82eb012a0eec115829b0492016401680eb0cc1016600f800501fe018c04b402b8596001400f84d101fe02640318059003e0b2c00284d101fe0264030805d0056350c1288263037214840e282c120c23d4c8298ea31f1e3edc18b8039275248f4bb54099803e0b2c00284d101fe00ec01580950372082401685430132148448486cb013a026a04cc4d1000a007c02c8005003e150c01581410d32134c0fe857d04d2027410280ed0196003c058402b803e0b2c00284d101fe00ec269820903fa) (q (ReplayFast.packedGroup 6 0xae00d800f0faa1f4c3eb80c700be00f42a1853d0bf200aa02fc5ed08ce017c09a8bed010e28cc0518ddf0752091a02fcdd91b8a15f40688d06807b1f4c0079569007a05244068095008605f201ec7d70fa61f1c00787d500be00f412b81350101017e0638027832a05ba00dc00f0faa1f4c00d81490c7a035c058802100be18f404f86970d2a5734562802680bf053c6cd401b801e1f543e981370036017c010819280bf1f543e981930fae1f4c3ea87c7001e04dc12781b701c2025402f817b014a00643e387d705ea1f4c3ea80ff049e02540db85e909d21edc1ce893d0df22fb207fcd991bae02ac6ee405f803217fc38595cd2882272402f84e902f503860db80ff0322038209bd1bd0fa61f54ada800f01fe232c0ca40ff81fe066c0df807b011604da0cac1830329067631e809e833706c40df40d9a46e0362076c63f01da035c0d140038006044c71a41978f6a07fa0cac17b004209a409640e984d205ea008c0e9002100a64fd8010800b00440028028807f00fc0084193800a0f840084191800a0a14008418f80220014141418d800a1e920c1c005050200420bec00513a505ee008800504e505de0088005068d05ce002851d002105c60ef801082df0db40084087800a021a0b4c005047200420b2c66f0021058e008800504b9057e15c801082ab096c00840cd800a03320a7cce70021052600282230021051e2d480108283004400288a681cb0394008413f896e004209ecb59002104e60fc8010824b2c94008411f8ea2004208bd4570021044e0f48010821f00145728010821700140f180108213004400281dc820f004400281cc820700148dc4101800a067400840fbac7e004207cc011000a05da079c967002103c6008800502dd03be00294d081db057c00840e7800a055400840dd89b6004206cd27d0021035e0088005275d032e5cf8010818f001490340c585a2004205fc2cb002102f6169801081731b8400840b38d660042055c73d0021029e358801081471abc008409f800a489c008409d800a2a5204dc005180102660028c84812f00145754091800a2bea046c005190d022e3a1801080ff144c008407b8e920042039c517002101ae28d801080c7148c008405781da0042029c5210021014641f8010809b0014645404b800a2a0201bc74f002100ce15e8010805f0b0c008402d81960042011c0050022088c0e440118022061c0168bed0046326401b8072804700b40089581000a00cc3d585dd0096029405080230bd200bc0168a0d140a0134a1e8557004206a2026c105117500de0028011005a328c0178071190e00cc3cb800f260e2b0c48e886512ca047461a4023804600b4652800500e62fb402580a5014200b4648802f00e2283464380330f2e00440078ca3006e32642c780f7260e2b0c489891d120e219413781e5256e04e201bc00500e600b4648804b190e00cc00785dd0f56013461a803707a22f441c380631b423382026d64700f600b41db83f107ea32943f68050806f00445f6802d025600da025c005005a321c65186b9005e00cc3cb80110256003c5f683a92982020c4c1863d045a241434b869313aa32440258052805f00b4651802f0066015c3e9804c80af01ac01980570b2e14f4016800f06562d1c3e987d51a0e06940f7406b805a01ac008405780661f4c002802d1946004464c8bed254a244c4838023194a321c007804d17a20794648827906c601d42118e710042399a019cbed005a00cc02b8b4680e700b4ac0801080af00b40198ca30022015c64c92a5123a21940078ac301ee163c0898c3502f204745784057805a00cc008805700d701cc5a34063a37a023202bcfe9176200142a88bed020a04342ee853d005a00cc5068c87194600440bc8af10bda05145aa8057237a023c0508163117623e462383c1101d015e00286b907522fec041405387b2068a028c005005a003c5e88c87194a15946484033830e0042016c185002100ae2bb8d051b8603446eb40158a860582008c02d002a498400c801d00260044016805d11f10056016801500222074015813500a23f9402e80190b3e046c2f6835100761e9cb0e9553012253fc042827b055e0f2c0d7804d05be06cc019824f067e047c7c74051800a3f9402e801907e6046c2f6816900c226ec06185b100c500ae0028051005a00447f2805d002a207400c83f3023617b400784ff0a32147c1738c8b190a01fc1a881691376030c01587a1039e0d342d889d329a205947f8402d802a00440168fe507e6167c00c881d1ac20d4408080ad01e6041c03087f7031600140298815002a003c17381710c5e509c9fa964d192900b60168051132a004405080a504de28140358a730f7209b402b8bec80d700140508011028a00542d18051132a029447e80ad04de0edc540851900a6003c3d8922d1722263c2af8591121a09e4a8d8a8280c3046c4dd819e805b00b45f64057800a0edc02980150022003c5408a8b150a14642c5948b172201ec3d88a72805b00b404583a91515014e029805100462a32029c05100a6008c655405397da0014007801107e601440118c9f002a323428c9427127221bc49786771fca02b4a458321035e01c45eb80e305762d32028c18b002b0054028802315410146002801500a629d454a8a9f0bb22a1c2d5898b1202015c02883791532) (ReplayFast.packedGroup 6 0x14094403b802a01cc007817b0302061c01490f5005a034c101802b825200ec0158ad08077016c32d8aee8053005400b80a3021e05a41b78caa804f0054223849b00fe17542c68423112e12d2011c18301d10086098837b0182035200bc0150042005c007806b0046009c5428a870302509c524892d028a24fc06582770d9e29aa013c01700462a1c01d8029020a043400b8023132a00840c0802714922a0c09389bb117500ee00b802314de29cc01d80150042005c0118815001e09dc4c588bd00520414086899516aa032462380a1294e2a2a01dc023001e008400b8a4911a628ca014c5dd0046005c02781452c25008e01180190199008e01480230063002c6514023802a01ac00780210302009ca13858b125a24fc0118031021e2bd46b88ad0806320540078021028a3f9436780c30719008e00a806b004500a600a8021193206040138aef191e3f940618bcf027a3272013c0150ba2126c06e4021804e00a401081af025100a601080d3004e196c0d78c1d002a0084028802706a21f942ec80a3035e00a4404814712f230d4a478af080531e845f64027802e006c5454025830608ec0bd4021804213fc013802386a2009c00780250046328a012c0150ba200945ea8c3903021ec41ed8af502720fcc2c58c9c804b00542e880a30fca00945df80291316264445e89351012509c3cb9461179d00a63d892050bca4a1c5644025804a0052013c015002e2a2c5358a87004b02e4017812501ca25842b0893f01f5008600a8815005a003c035801f8226057c8314003802a01ac062879f0005005e00a95ad003e005c08e945d027a061c5e84017802a007c0518815001e00b4ad6812b004a00840c38016804b007c00781870047005461a8bd1005e5dec05c80d8804300540358221017605440bd8189016e43d40a48368803f061c651401782d6301a00ac00b009a002c0c5801e8017006c24f801b0046005c3e5800b0fba001c7f4946100220e943ed8bb10042005400c82ef011e020c0518086802b17740b881570211002e00b87dd0032005c00d80230016005400887db0e6a065412b80a501010056008859f0fb6060c00a400b8036005c00c800703161f74016802502e601ac029817f030a024404e952f1fca1f6c13481a10612010403e81331376002a012c3a5031602f40a9838502fe06145818a9b2a5e044a00dc017002220f4003802d0fb61f743e5802700522b5464c87a1011a01ac2ec810b003600640128031030605ec0ca801504d201c454387350b1203dc088812e80631e84046806b0216006c30790df073e108c0a6830917a203cc6484029804e02340358007002e1f6c3ee87cb15aa042c00d8011003200a2013c007002e20f401687db0fba1f2c56a80110032018c0c380310146006c01380298a7a3fa45d8810d004200a41f14027800e005c41e802d15aa061c018802700562a12013c007002e20f401687db0fba1f2c56a81870062028c00d806300220064013892f284e4e040c08015004a2bbc0df83092a5e0f5a013c017000e20f401687db0fba1f2c56a81870062028c00d806300b2004400c890100562d140aa8117002a00ec210802705aa323a00ac17b032a09a403e8133002a162201dc309248a323a018c0630096518404c948b06de060404b40258206476c041802507520082015c7a1014601cca1390eb125d006e0a4801a805300c40c686470049009e08180250c7e0aac0764025810643cc18b8f9080370ea40414017801e006c00b81491116020a00bc01b000e00ac00b82ef0049005e015801b000e005c012c08322160fa47d24017800e005c015803d004a439c30683e91f1900960038017005600f402380251f3e3e9c03d80291f2d00960038017005600f401d8047018a039c16780390356221c47a802708521514024815d026a1cec0124027814a014c02481351212499c02e802702b501260448bec8077005c01580070076011e121907507d23d7201dc03b007b18fc01080d7016100ee05e800702de009c06d8e7d1cce383c12a8317013630144f28423025900ae00b80070056092c036402b800e006c12091bd2682442c091807b03d600a60138bed0f42055200dc017000e1a9c053806d0156048c1208007002e1a9c03680a7014a028405581230036044a013d3550306086a00bc007002e1a9c05380a3004e048c04581eb00425bb412780bd018a026c0bb837b073e1fe429385670c19009ea8e8017014e044c05080a50037028c00c800717da006c1cf83a502ce043c0c0808c8037093429387a10636026421b9461020a311c043401797da001c00d910b049a03e407381010c6a1a6434a80168037001c01380f901ce040431a86990d2a005c233840b268219cc29390fd0636041c21b80df0035005e00c839f05da075c19a9111060601e400b91d2804f020c18b83191f4a0124790401b829601941ea400780360bbc014802b0036003c3ea87d3007659648c880ef000e009c406814303ee2fb40b2825104fe0c541de403b80321f543e987d70f5651042ee8047031a048402780070426034c12f802102b100a601580190f8e1f5c01494410bba010417a804e8053003c00d802b007a59640ce80190f8e1f543e987d70b4200ec08980fd0cbe0bd402785af04ae1624042820b04c209a402b8173005100f62d885c3009d))) (q (ReplayFast.packedGroup 5 0x80405e800f04d201bc2a085bf1b32554c01f8068805f00540028017017a003c0a480b320e2020c0168399015e00a200bc00b0252005c0154021803e08941148029005601846b0401f8056002c0948015004209a4049800f00d617a40308fe524ee046c35480c30b6216cc00f8589238e00b2010c005093e001400580150056003c03580bd0042008c016802f268200c41d18397237a09041b78fb9160a414a018c015070a020c0598240805f001400a802b017a01ac00780230b3e00b400c802f070a13341c082ef010602cc050811900de115445f84270fa6099a017c005002a002c05e806b001e008c016839706de04a2011c00504e2418c1d182411f2e0c5c011402b800a002c0c587e6804b001400a806b017a052405982d920b9008e00390f8804305fc002401d850e044a00dc4070009004e0c58005800a004c01480179a3e044a009c00b0f7900160058129002a00840098ca300e6302c0b18005174251741fb9327228605ec0678b55008a03d2009c013002e00ba009c01715e2004c0bc8351150d005e00a801700260fd40af806b024e1ee4007802d003e36640124017802e004c1a8801b1465005eb238013802600f41ef800500561ed400b801d0292058c011802f80164fc2011c0a50729007612780950429005e00a8013007a0f7c03987b50056001403b815f02c600c400b824f20ba364c1178095014a063a00bc01502c60524353800500ee057c009803d07be01cc00787b5005602840528a0511f209b40568033030e509c4978939126604fc437896301c6047c038805505e219a40ca8f52802700540158005002601dc05480c900d6057c00780171f6e355c7df8183004605ec012882904025b1c0b681630932129405281490421005e01580050276074407c824e802700ac0028017005e066409d81d1039e019c12785ff002600740af803b04fa2f5c3c481fa805f057c01787b5000a0e2c7da81d306b20d5c7d48fb1040e08f40ba403b8f6a03c2015c02b006200ea01ec01717ae2d340de8c3a8077057c9a08005046e020c7ff835b036640d2019cbcf168a06f46194031802a028c0a088c317a900ae0af8005046e00ac0d98746805f001400b8bd7169a032461d8033079a3ed2015d4190bea4f6c0ca83c2800b00c40028149004208fc0d38029801604a2010c017001632aa002c005004208840cb80170dd9008600a800f002e00840168cab17ae028c017811320e1008600a800f01a600a4101802080530874069804302ba094c00a800f004306040154005802a003c03980d302f606040c380291b8e372487a802d0262087401d8b27008605740be82530042) (q (ReplayFast.packedGroup 4 0x4ac03a800300610016009802f005200041f98183003e004c01d802700650006010801b04822fb400c8001005a1ed41008011000e05ec0b980210fa600140058009099a183c18887db09ce0d24075816080130004016801b00420022005c00702e605ec000802d003600841c08009802e05340894005800a0e047ca83191da500160028267084d001618b83151e2d000600080090042003c00d800702f609040b98113001a00d400240018012001c00781730042006c31f80d70002044a004c0210036091c003817b001e05cc010801b04823e5c870803904e2373c6e682b321ea005402082330046408c6b9887f110a46ac8c3844300161b6c4f3835f06ba248c4358961001201c400e80e31d9e3f9a004c2b31ce206fc3349167006e3f9c0ed80088037001c0b9800f008605ec1c29063003600a4015802d20960f3c00b837e804300fc0a4808300425864003803d029202fc01f817b20ba045401240058ac6001200ac4ad0029010e05e80048017002c1d840418962005201fc0b3002900f603580148077002c66a403380163372018c00b16d900be0058a9e80430e8c0024017872e0012003c00b0252001c0618fe50055001e002802f0142005c0b180a5140a008400f80bd001e0654018802d048600ac0308ef3000e02d41bf4031800a) (ReplayFast.packedGroup 0 0xa061c0008183000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41059 : (runProg 6 (evenMask 217) (s41059,get4 s41059 0) p41059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h92 h96 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3171,Z7575,(R u1 Z3 1)⟩,⟨Z1072,(R Z4558 u96 96),Z1072,Z1072⟩,⟨(R Z1623 u96 96),(R (R Z5609 u90 90) u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2507 113),Z6784,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3489,Z7706,(R (R Z188 u72 72) u84 84)⟩,⟨Z1176,(R Z5013 u96 96),Z1176,Z1176⟩,⟨Z1878,(R Z5760 u96 96),Z1878,Z1878⟩,⟨Z2666,Z7069,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z486 78),Z3672,Z7846,(R u78 Z486 78)⟩,⟨(R Z1302 u90 90),Z5297,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,Z6012,Z2050,Z2050⟩,⟨Z2820,Z7257,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3877,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1506,(R (R Z5438 u90 90) u112 112),Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6457,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,Z7464,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3237,Z7620,(R u65 Z26 65)⟩,⟨Z1102,(R Z4602 u112 112),Z1102,Z1102⟩,⟨Z1731,(R (R Z5646 u90 90) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z6806,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3528,Z7777,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1192,(R Z5050 u112 112),Z1192,Z1192⟩,⟨(R u109 Z1918 109),(R (R Z5779 u96 96) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7110,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3718,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1333 u28 28),(R Z5336 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u8 Z2068 8),Z6212,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2839,Z7289,Z2839,Z2839⟩⟩,⟨⟨Z894,(R Z4214 u96 96),Z894,Z894⟩,⟨Z1528,(R Z5472 u96 96),Z1528,Z1528⟩,⟨(R u45 Z2299 45),Z6528,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2965,Z7483,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3267,Z7655,(R u65 Z65 65)⟩,⟨(R u70 Z1133 70),(R Z4730 u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1781,(R Z5691 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z6830,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z345,Z3559,Z7794,Z345⟩,⟨Z1210,(R Z5220 u126 126),Z1210,Z1210⟩,⟨(R u70 Z1976 70),(R Z5816 u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2759,Z7166,Z2759,Z2759⟩⟩,⟨⟨(R u45 Z634 45),Z3773,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1393 92),(R (R Z5374 u84 84) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6330,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2855,Z7417,Z2855,Z2855⟩⟩,⟨⟨Z958,(R Z4352 u112 112),Z958,Z958⟩,⟨Z1577,(R Z5527 u112 112),Z1577,Z1577⟩,⟨(R u109 Z2323 109),Z6602,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3044 107),Z7513,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,Z7676,(R u65 Z117 65)⟩,⟨Z1156,(R (R Z4950 u84 84) u126 126),Z1156,Z1156⟩,⟨Z1850,(R Z5727 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6862,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3606,Z7822,(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z5258 u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2021,(R Z5858 u126 126),Z2021,Z2021⟩,⟨Z2796,Z7209,Z2796,Z2796⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3826,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1477,(R Z5399 u84 84),Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z6398,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2875,Z7436,Z2875,Z2875⟩⟩,⟨⟨Z996,(R (R Z4452 u90 90) u112 112),Z996,Z996⟩,⟨Z1593,(R Z5570 u126 126),Z1593,Z1593⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6708,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3099 124),Z7553,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3179,Z7597,(R u1 Z8 1)⟩,⟨Z1082,(R Z4568 u96 96),Z1082,Z1082⟩,⟨Z1629,(R (R Z5613 u90 90) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2511 113),Z6789,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3496,Z7722,(R (R Z192 u72 72) u84 84)⟩,⟨Z1180,(R Z5017 u96 96),Z1180,Z1180⟩,⟨Z1882,(R Z5764 u96 96),Z1882,Z1882⟩,⟨Z2681,Z7074,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z498 78),Z3682,Z7850,(R u78 Z498 78)⟩,⟨Z1312,(R (R Z5305 u112 112) u126 126),Z1312,Z1312⟩,⟨(R u8 Z2056 8),Z6110,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2827,Z7261,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z796 16),Z3881,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1513,(R Z5449 u112 112),Z1513,Z1513⟩,⟨(R u107 Z2241 107),Z6466,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2916,Z7469,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3246,Z7627,(R u65 Z30 65)⟩,⟨Z1110,(R Z4656 u112 112),Z1110,Z1110⟩,⟨Z1755,(R Z5658 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6813,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3538,Z7782,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1196,(R Z5197 u84 84),Z1196,Z1196⟩,⟨Z1939,(R Z5785 u96 96),Z1939,Z1939⟩,⟨Z2736,Z7137,Z2736,Z2736⟩⟩,⟨⟨(R u107 Z558 107),Z3739,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1377,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1377,Z1377⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨Z2843,Z7399,Z2843,Z2843⟩⟩,⟨⟨Z905,(R Z4246 u126 126),Z905,Z905⟩,⟨Z1537,(R Z5499 u112 112),Z1537,Z1537⟩,⟨(R u45 Z2310 45),Z6574,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2975 124),Z7489,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3274,Z7659,(R u65 Z69 65)⟩,⟨(R u70 Z1138 70),(R Z4927 u96 96),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u43 Z1801 43),(R (R Z5700 u112 112) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z6848,Z2574,Z2574⟩⟩,⟨⟨(R Z349 u72 72),Z3572,Z7798,(R Z349 u72 72)⟩,⟨Z1216,(R Z5225 u96 96),Z1216,Z1216⟩,⟨(R u70 Z1984 70),(R Z5828 u112 112),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2772,Z7189,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3799,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1399,(R (R Z5378 u84 84) u96 96),Z1399,Z1399⟩,⟨Z2176,Z6338,Z2176,Z2176⟩,⟨Z2859,Z7422,Z2859,Z2859⟩⟩,⟨⟨Z979,(R Z4402 u112 112),Z979,Z979⟩,⟨Z1581,Z5541,Z1581,Z1581⟩,⟨(R u109 Z2327 109),Z6660,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3083 124),Z7531,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,Z7680,(R u65 Z127 65)⟩,⟨Z1160,(R Z4964 u126 126),Z1160,Z1160⟩,⟨Z1859,(R Z5743 u112 112),Z1859,Z1859⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3615,Z7833,(R u65 Z434 65)⟩,⟨Z1257,(R Z5268 u96 96),Z1257,Z1257⟩,⟨Z2028,(R (R Z5868 u112 112) u126 126),Z2028,Z2028⟩,⟨Z2807,Z7227,Z2807,Z2807⟩⟩,⟨⟨Z750,Z3835,Z750,Z750⟩,⟨Z1490,(R Z5407 u84 84),Z1490,Z1490⟩,⟨(R u43 Z2224 43),Z6414,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,Z7442,Z2879,Z2879⟩⟩,⟨⟨Z1005,(R Z4466 u90 90),Z1005,Z1005⟩,⟨Z1611,(R Z5577 u112 112),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6746,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3115 45),Z7558,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3183,Z7601,(R u1 Z18 1)⟩,⟨Z1091,(R (R Z4572 u96 96) u112 112),Z1091,Z1091⟩,⟨(R u16 Z1639 16),(R (R Z5627 u90 90) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),Z6793,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3503,Z7769,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1184,(R Z5024 u112 112),Z1184,Z1184⟩,⟨Z1886,(R (R Z5769 u96 96) u112 112),Z1886,Z1886⟩,⟨(R u49 Z2700 49),Z7086,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z512,Z3688,Z512,Z512⟩,⟨Z1316,(R Z5312 u126 126),Z1316,Z1316⟩,⟨Z2060,Z6136,Z2060,Z2060⟩,⟨Z2831,Z7270,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3885,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1517,(R Z5462 u126 126),Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z6476,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),Z7475,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3255,Z7634,(R u1 Z38 1)⟩,⟨Z1122,(R Z4694 u112 112),Z1122,Z1122⟩,⟨Z1771,(R Z5665 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z6821,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3543,Z7786,(R u8 Z308 8)⟩,⟨Z1200,(R Z5202 u84 84),Z1200,Z1200⟩,⟨Z1960,(R Z5791 u112 112),Z1960,Z1960⟩,⟨Z2749,Z7141,Z2749,Z2749⟩⟩,⟨⟨(R u92 Z594 92),Z3760,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1383 u28 28),(R (R Z5353 u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2098 u72 72),Z6306,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2847,Z7406,Z2847,Z2847⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z4278 u84 84),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R Z1544 u14 14),(R Z5508 u126 126),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3018 43),Z7501,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3284,Z7666,(R u1 Z89 1)⟩,⟨Z1148,(R Z4935 u126 126),Z1148,Z1148⟩,⟨(R u107 Z1819 107),(R Z5709 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z6852,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3589,Z7806,(R u8 Z359 8)⟩,⟨(R u8 Z1220 8),(R (R Z5237 u90 90) u96 96),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u70 Z1988 70),(R Z5837 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2781 u126 126),Z7194,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z3813,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5384 u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2196,Z6346,Z2196,Z2196⟩,⟨Z2866,Z7427,Z2866,Z2866⟩⟩,⟨⟨(R Z984 u84 84),(R Z4416 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1585,(R (R Z5546 u96 96) u112 112),Z1585,Z1585⟩,⟨(R u45 Z2331 45),Z6672,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3090 124),Z7535,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7684,Z141⟩,⟨Z1164,(R (R Z4986 u90 90) u112 112),Z1164,Z1164⟩,⟨Z1866,Z5749,Z1866,Z1866⟩,⟨Z2651,Z6873,Z2651,Z2651⟩⟩,⟨⟨Z455,Z3633,Z7837,Z455⟩,⟨Z1276,(R (R Z5272 u96 96) u112 112),Z1276,Z1276⟩,⟨Z2038,Z5976,Z2038,Z2038⟩,⟨Z2811,Z7236,Z2811,Z2811⟩⟩,⟨⟨(R Z773 u80 80),Z3854,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1496,(R (R Z5413 u84 84) u126 126),Z1496,Z1496⟩,⟨(R u107 Z2228 107),Z6426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,Z7455,Z2883,Z2883⟩⟩,⟨⟨Z1044,(R Z4494 u112 112),Z1044,Z1044⟩,⟨Z1615,(R Z5586 u126 126),Z1615,Z1615⟩,⟨Z2456,Z6755,Z2456,Z2456⟩,⟨(R u109 Z3145 109),Z7566,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3232,Z7608,(R u65 Z22 65)⟩,⟨Z1096,(R (R Z4584 u96 96) u126 126),Z1096,Z1096⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5638 u90 90) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6800,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,Z7773,(R u65 Z232 65)⟩,⟨Z1188,(R Z5037 u112 112),Z1188,Z1188⟩,⟨Z1890,(R (R Z5774 u96 96) u112 112),Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z7101,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3712,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1326,(R (R Z5330 u84 84) u96 96),Z1326,Z1326⟩,⟨(R u8 Z2064 8),Z6174,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2835,Z7282,Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4102 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1521,(R Z5467 u96 96),Z1521,Z1521⟩,⟨(R u107 Z2272 107),Z6490,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2952,Z7479,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3262,Z7642,(R u1 Z45 1)⟩,⟨Z1128,(R Z4706 u112 112),Z1128,Z1128⟩,⟨Z1775,(R (R Z5670 u96 96) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2551 113),Z6825,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z341,Z3551,Z7790,Z341⟩,⟨Z1206,(R Z5207 u84 84),Z1206,Z1206⟩,⟨(R Z1967 u6 6),(R Z5802 u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2754,Z7158,Z2754,Z2754⟩⟩,⟨⟨(R u92 Z611 92),Z3764,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1389 92),(R Z5364 u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6318,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2851,Z7411,Z2851,Z2851⟩⟩,⟨⟨(R Z934 u90 90),(R Z4310 u84 84),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1573,(R (R Z5519 u90 90) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2319 109),Z6597,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7507,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,Z7672,(R u1 Z100 1)⟩,⟨Z1152,(R Z4944 u84 84),Z1152,Z1152⟩,⟨Z1833,(R (R Z5715 u96 96) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6856,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3598,Z7816,(R u8 Z363 8)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5247,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2006,(R Z5852 u126 126),Z2006,Z2006⟩,⟨(R Z2785 u126 126),Z7200,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3820,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1468,(R Z5390 u84 84),Z1468,Z1468⟩,⟨Z2204,Z6356,Z2204,Z2204⟩,⟨Z2870,Z7431,Z2870,Z2870⟩⟩,⟨⟨Z990,(R (R Z4432 u90 90) u96 96),Z990,Z990⟩,⟨Z1589,(R Z5554 u112 112),Z1589,Z1589⟩,⟨(R u45 Z2337 45),Z6688,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3095 124),Z7541,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z161,Z3439,Z7699,Z161⟩,⟨Z1169,Z5003,Z1169,Z1169⟩,⟨Z1874,(R Z5755 u96 96),Z1874,Z1874⟩,⟨(R u124 Z2659 124),Z6879,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z479,Z3652,Z7842,Z479⟩,⟨Z1293,(R Z5280 u112 112),Z1293,Z1293⟩,⟨Z2046,Z5994,Z2046,Z2046⟩,⟨Z2816,Z7242,Z2816,Z2816⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3873,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1500,(R Z5421 u96 96),Z1500,Z1500⟩,⟨(R u107 Z2233 107),Z6438,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2887,Z7459,Z2887,Z2887⟩⟩,⟨⟨Z1067,(R Z4534 u112 112),Z1067,Z1067⟩,⟨(R Z1619 u96 96),(R (R Z5598 u90 90) u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2496 49),Z6779,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3153 u126 126),Z7571,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3173,Z7577,(R u1 Z4 1)⟩,⟨Z1076,(R Z4562 u96 96),Z1076,Z1076⟩,⟨Z1624,(R (R Z5610 u90 90) u96 96),Z1624,Z1624⟩,⟨(R u113 Z2508 113),Z6785,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3491,Z7708,(R Z189 u72 72)⟩,⟨Z1177,(R Z5014 u96 96),Z1177,Z1177⟩,⟨Z1879,(R Z5761 u96 96),Z1879,Z1879⟩,⟨(R u124 Z2668 124),Z7070,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z489,Z3675,Z7847,Z489⟩,⟨(R Z1304 u90 90),(R Z5298 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,Z6014,Z2051,Z2051⟩,⟨Z2821,Z7258,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z787 16),Z3878,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1507,(R Z5439 u90 90),Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6458,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,Z7465,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3238,Z7622,(R u65 Z27 65)⟩,⟨Z1104,(R Z4604 u112 112),Z1104,Z1104⟩,⟨Z1742,(R (R Z5648 u90 90) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z6809,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3531,Z7778,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1193,(R Z5052 u126 126),Z1193,Z1193⟩,⟨(R u109 Z1924 109),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),Z7112,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3719,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,(R (R Z5338 u84 84) u126 126),Z1360,Z1360⟩,⟨(R u8 Z2069 8),Z6232,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,Z7291,Z2840,Z2840⟩⟩,⟨⟨Z895,(R Z4216 u96 96),Z895,Z895⟩,⟨Z1530,Z5473,Z1530,Z1530⟩,⟨(R u45 Z2300 45),Z6530,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2968 u60 60),Z7484,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3268,Z7656,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1135 70),(R Z4732 u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1782,(R Z5693 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z346,Z3566,Z7795,Z346⟩,⟨(R u8 Z1211 8),(R Z5222 u90 90),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u70 Z1979 70),(R Z5818 u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2763,Z7168,Z2763,Z2763⟩⟩,⟨⟨(R u45 Z638 45),Z3793,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u92 Z1394 92),(R (R Z5375 u84 84) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6332,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7418,Z2856,Z2856⟩⟩,⟨⟨Z959,(R Z4382 u96 96),Z959,Z959⟩,⟨Z1578,(R Z5532 u96 96),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z6650,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3079 124),Z7516,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,Z7677,(R u65 Z118 65)⟩,⟨Z1157,(R Z4951 u84 84),Z1157,Z1157⟩,⟨Z1853,(R Z5733 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6863,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3608,Z7823,(R u8 (R Z376 u6 6) 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5263 u112 112),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2022,(R Z5862 u126 126),Z2022,Z2022⟩,⟨Z2797,Z7215,Z2797,Z2797⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3829,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1487,(R (R Z5401 u84 84) u126 126),Z1487,Z1487⟩,⟨(R u43 Z2214 43),Z6402,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,Z7438,Z2876,Z2876⟩⟩,⟨⟨Z999,(R Z4456 u90 90),Z999,Z999⟩,⟨Z1594,Z5571,Z1594,Z1594⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6733,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,Z7554,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3180,Z7598,(R u1 Z9 1)⟩,⟨Z1083,(R (R Z4569 u96 96) u112 112),Z1083,Z1083⟩,⟨(R u16 Z1633 16),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),Z6790,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3498,Z7728,(R (R Z193 u72 72) u84 84)⟩,⟨Z1181,(R (R Z5019 u96 96) u126 126),Z1181,Z1181⟩,⟨Z1883,(R (R Z5766 u96 96) u126 126),Z1883,Z1883⟩,⟨(R u49 Z2682 49),Z7076,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z3683,Z7851,Z500⟩,⟨Z1313,(R Z5306 u112 112),Z1313,Z1313⟩,⟨Z2057,Z6112,Z2057,Z2057⟩,⟨Z2828,Z7263,Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3882,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1514,(R Z5452 u126 126),Z1514,Z1514⟩,⟨(R u43 Z2243 43),Z6470,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),Z7470,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3248,Z7629,(R u65 Z32 65)⟩,⟨Z1113,(R Z4674 u112 112),Z1113,Z1113⟩,⟨Z1756,Z5662,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6815,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3539,Z7783,(R (R u70 Z296 70) u72 72)⟩,⟨Z1197,(R (R Z5198 u84 84) u96 96),Z1197,Z1197⟩,⟨Z1943,(R (R Z5788 u96 96) u126 126),Z1943,Z1943⟩,⟨Z2743,Z7138,Z2743,Z2743⟩⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨Z1378,(R (R Z5346 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2087,Z6300,Z2087,Z2087⟩,⟨Z2844,Z7402,Z2844,Z2844⟩⟩,⟨⟨Z906,(R Z4248 u126 126),Z906,Z906⟩,⟨(R Z1540 u14 14),(R (R Z5501 u112 112) u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2311 45),Z6576,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z2986 124),Z7492,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3278,Z7661,(R u65 Z70 65)⟩,⟨(R u70 Z1140 70),Z4929,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u43 Z1802 43),(R Z5701 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z6849,Z2575,Z2575⟩⟩,⟨⟨(R Z350 u72 72),Z3574,Z7803,(R Z350 u72 72)⟩,⟨(R u8 Z1217 8),(R Z5230 u112 112),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u70 Z1985 70),(R (R Z5830 u112 112) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2773,Z7190,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3800,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1401,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1401,Z1401⟩,⟨Z2177,Z6340,Z2177,Z2177⟩,⟨Z2860,Z7423,Z2860,Z2860⟩⟩,⟨⟨Z980,(R Z4404 u112 112),Z980,Z980⟩,⟨Z1582,(R Z5543 u96 96),Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6668,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7532,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,Z7681,(R u65 Z128 65)⟩,⟨Z1161,(R Z4969 u96 96),Z1161,Z1161⟩,⟨Z1862,(R (R Z5745 u112 112) u126 126),Z1862,Z1862⟩,⟨Z2647,Z6870,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3619,Z7834,(R u65 Z440 65)⟩,⟨Z1258,(R Z5269 u96 96),Z1258,Z1258⟩,⟨Z2029,(R Z5871 u126 126),Z2029,Z2029⟩,⟨Z2808,Z7229,Z2808,Z2808⟩⟩,⟨⟨Z764,Z3837,Z764,Z764⟩,⟨Z1493,(R (R Z5408 u84 84) u112 112),Z1493,Z1493⟩,⟨(R u43 Z2225 43),Z6416,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,Z7443,Z2880,Z2880⟩⟩,⟨⟨Z1008,(R Z4468 u90 90),Z1008,Z1008⟩,⟨Z1612,(R (R Z5579 u112 112) u126 126),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6747,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3117 45),Z7560,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3184,Z7602,(R u65 Z19 65)⟩,⟨Z1093,(R Z4574 u96 96),Z1093,Z1093⟩,⟨(R u16 Z1641 16),(R (R Z5630 u90 90) u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2516 113),Z6794,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3506,Z7770,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1185,(R Z5027 u126 126),Z1185,Z1185⟩,⟨Z1887,(R Z5770 u96 96),Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z7089,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3707,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1317,(R (R Z5317 u84 84) u96 96),Z1317,Z1317⟩,⟨Z2061,Z6156,Z2061,Z2061⟩,⟨Z2832,Z7271,Z2832,Z2832⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3886,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,(R Z5464 u96 96),Z1518,Z1518⟩,⟨(R u43 Z2249 43),Z6478,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),Z7476,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3258,Z7638,(R u1 Z39 1)⟩,⟨(R u70 Z1124 70),(R Z4696 u112 112),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1772,(R Z5666 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6822,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3545,Z7787,(R u8 Z309 8)⟩,⟨Z1201,(R (R Z5203 u84 84) u112 112),Z1201,Z1201⟩,⟨Z1964,Z5792,Z1964,Z1964⟩,⟨Z2750,Z7142,Z2750,Z2750⟩⟩,⟨⟨(R u92 Z599 92),Z3761,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1385 u28 28),(R (R Z5358 u84 84) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6308,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2848,Z7407,Z2848,Z2848⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z4294 u84 84) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u78 Z1553 78),(R Z5509 u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7503,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3295 124),Z7667,(R u1 Z90 1)⟩,⟨Z1149,(R Z4941 u84 84),Z1149,Z1149⟩,⟨(R u107 Z1827 107),(R Z5711 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3591,Z7807,(R u8 Z360 8)⟩,⟨(R u8 Z1221 8),(R Z5241 u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u70 Z1989 70),(R Z5843 u112 112),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2782 u126 126),Z7196,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z3816,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),(R (R Z5385 u84 84) u112 112),(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96)⟩,⟨Z2201,Z6348,Z2201,Z2201⟩,⟨Z2867,Z7428,Z2867,Z2867⟩⟩,⟨⟨(R Z985 u84 84),(R Z4422 u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1586,(R Z5547 u96 96),Z1586,Z1586⟩,⟨(R u45 Z2332 45),Z6674,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7536,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3417,Z7686,(R u8 Z158 8)⟩,⟨Z1165,(R Z4992 u96 96),Z1165,Z1165⟩,⟨Z1867,(R Z5752 u126 126),Z1867,Z1867⟩,⟨(R Z2652 u60 60),Z6874,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z459,Z3635,Z7838,Z459⟩,⟨Z1278,(R Z5273 u96 96),Z1278,Z1278⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨Z2812,Z7237,Z2812,Z2812⟩⟩,⟨⟨(R Z774 u80 80),Z3861,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1497,(R Z5414 u84 84),Z1497,Z1497⟩,⟨(R u107 Z2229 107),Z6430,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2884,Z7456,Z2884,Z2884⟩⟩,⟨⟨Z1063,(R Z4496 u112 112),Z1063,Z1063⟩,⟨Z1616,(R (R Z5588 u90 90) u96 96),Z1616,Z1616⟩,⟨(R u49 Z2490 49),Z6758,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3147 109),Z7567,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3234,Z7611,(R u65 Z23 65)⟩,⟨Z1097,(R Z4586 u96 96),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5641 u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z6801,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,Z7774,(R u65 Z233 65)⟩,⟨Z1189,(R Z5042 u112 112),Z1189,Z1189⟩,⟨(R u45 Z1892 45),(R Z5775 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7103,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3713,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1327,(R Z5332 u84 84),Z1327,Z1327⟩,⟨(R u8 Z2065 8),Z6182,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2836,Z7285,Z2836,Z2836⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4104 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1523,(R (R Z5468 u96 96) u112 112),Z1523,Z1523⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6492,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2953,Z7480,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3263,Z7652,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1129 70),(R Z4708 u112 112),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1778,(R Z5671 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z6826,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z342,Z3553,Z7791,Z342⟩,⟨(R u8 Z1207 8),(R Z5209 u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1969 u6 6),(R Z5807 u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2755,Z7159,Z2755,Z2755⟩⟩,⟨⟨(R Z613 u80 80),Z3765,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1390 92),(R (R Z5368 u84 84) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6320,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,Z7412,Z2852,Z2852⟩⟩,⟨⟨Z936,(R Z4330 u96 96),Z936,Z936⟩,⟨Z1574,(R Z5520 u90 90),Z1574,Z1574⟩,⟨(R u109 Z2320 109),Z6598,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),Z7508,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3322,Z7673,(R u1 Z104 1)⟩,⟨Z1153,(R Z4945 u84 84),Z1153,Z1153⟩,⟨Z1837,(R Z5716 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6857,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3599,Z7817,(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5248 u96 96),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2017,(R Z5853 u112 112),Z2017,Z2017⟩,⟨(R Z2786 u126 126),Z7201,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3821,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1471,(R (R Z5392 u84 84) u112 112),Z1471,Z1471⟩,⟨Z2205,Z6366,Z2205,Z2205⟩,⟨Z2872,Z7432,Z2872,Z2872⟩⟩,⟨⟨Z992,(R (R Z4449 u90 90) u112 112),Z992,Z992⟩,⟨Z1590,(R Z5561 u112 112),Z1590,Z1590⟩,⟨(R u109 Z2360 109),Z6690,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7542,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨Z165,Z3465,Z7700,Z165⟩,⟨Z1170,(R Z5007 u112 112),Z1170,Z1170⟩,⟨Z1875,(R (R Z5756 u96 96) u112 112),Z1875,Z1875⟩,⟨Z2660,Z6880,Z2660,Z2660⟩⟩,⟨⟨(R Z480 u14 14),Z3653,Z7843,(R Z480 u14 14)⟩,⟨Z1296,(R Z5287 u112 112),Z1296,Z1296⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨Z2817,Z7244,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z783 16),Z3874,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1501,(R Z5426 u112 112),Z1501,Z1501⟩,⟨(R u107 Z2234 107),Z6442,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,Z7460,Z2888,Z2888⟩⟩,⟨⟨Z1068,(R Z4536 u112 112),Z1068,Z1068⟩,⟨(R Z1620 u96 96),(R Z5602 u90 90),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2499 49),Z6780,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3160,Z7572,Z3160,Z3160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3174,Z7584,(R u1 Z5 1)⟩,⟨Z1077,(R Z4564 u96 96),Z1077,Z1077⟩,⟨Z1627,(R (R Z5611 u90 90) u96 96),Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z6787,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3493,Z7710,(R (R Z190 u72 72) u84 84)⟩,⟨Z1178,(R Z5015 u96 96),Z1178,Z1178⟩,⟨Z1880,(R Z5762 u96 96),Z1880,Z1880⟩,⟨(R u124 Z2671 124),Z7071,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3677,Z7848,(R u78 Z492 78)⟩,⟨(R Z1305 u90 90),(R Z5301 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2053 8),Z6026,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2822,Z7259,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3879,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1509,(R (R Z5441 u90 90) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6459,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,Z7466,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3239,Z7623,(R u65 Z28 65)⟩,⟨Z1106,(R Z4630 u112 112),Z1106,Z1106⟩,⟨Z1749,(R (R Z5652 u90 90) u126 126),Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6810,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3534,Z7779,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1194,(R Z5056 u126 126),Z1194,Z1194⟩,⟨(R u109 Z1930 109),(R (R Z5782 u96 96) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z7116,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z3733,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,(R Z5339 u84 84),Z1371,Z1371⟩,⟨Z2076,Z6294,Z2076,Z2076⟩,⟨Z2841,Z7292,Z2841,Z2841⟩⟩,⟨⟨Z896,(R Z4234 u112 112),Z896,Z896⟩,⟨Z1532,(R Z5483 u112 112),Z1532,Z1532⟩,⟨(R u45 Z2301 45),Z6532,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2971,Z7485,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3272,Z7657,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1136,(R Z4921 u84 84),Z1136,Z1136⟩,⟨Z1784,(R Z5696 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6837,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3569,Z7796,(R Z347 u72 72)⟩,⟨(R u8 Z1213 8),Z5223,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1981,Z5819,Z1981,Z1981⟩,⟨Z2764,Z7169,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3794,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u92 Z1395 92),(R (R Z5376 u84 84) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2155,Z6334,Z2155,Z2155⟩,⟨Z2857,Z7419,Z2857,Z2857⟩⟩,⟨⟨Z960,(R Z4384 u96 96),Z960,Z960⟩,⟨Z1579,(R Z5537 u112 112),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z6652,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3080 124),Z7520,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,Z7678,(R u65 Z125 65)⟩,⟨Z1158,(R Z4956 u96 96),Z1158,Z1158⟩,⟨Z1856,(R Z5736 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6867,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3613,Z7825,Z406⟩,⟨Z1254,Z5264,Z1254,Z1254⟩,⟨Z2025,(R (R Z5864 u112 112) u126 126),Z2025,Z2025⟩,⟨Z2801,Z7223,Z2801,Z2801⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨Z1488,(R (R Z5403 u84 84) u112 112),Z1488,Z1488⟩,⟨(R u43 Z2222 43),Z6404,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,Z7439,Z2877,Z2877⟩⟩,⟨⟨Z1001,(R (R Z4462 u90 90) u126 126),Z1001,Z1001⟩,⟨Z1609,(R Z5572 u112 112),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6739,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),Z7555,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3181,Z7599,(R u1 Z12 1)⟩,⟨Z1089,(R (R Z4570 u96 96) u112 112),Z1089,Z1089⟩,⟨Z1634,(R (R Z5616 u90 90) u96 96),Z1634,Z1634⟩,⟨(R u113 Z2513 113),Z6791,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3500,Z7730,Z194⟩,⟨Z1182,(R Z5020 u96 96),Z1182,Z1182⟩,⟨Z1884,(R Z5767 u96 96),Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z7078,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3684,Z7852,(R u78 Z503 78)⟩,⟨Z1314,(R Z5308 u126 126),Z1314,Z1314⟩,⟨(R u8 Z2058 8),Z6118,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2829,Z7264,Z2829,Z2829⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z3883,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1515,(R Z5454 u96 96),Z1515,Z1515⟩,⟨(R u43 Z2244 43),Z6472,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),Z7473,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3250,Z7631,(R u65 Z34 65)⟩,⟨(R Z1116 u6 6),(R Z4675 u112 112),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1768,(R Z5663 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z6817,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3540,Z7784,Z300⟩,⟨Z1198,(R Z5199 u84 84),Z1198,Z1198⟩,⟨Z1949,Z5789,Z1949,Z1949⟩,⟨Z2744,Z7139,Z2744,Z2744⟩⟩,⟨⟨(R u16 Z576 16),Z3758,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1381 u28 28),(R (R (R Z5347 u84 84) u90 90) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2096 u112 112),Z6302,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2845,Z7403,Z2845,Z2845⟩⟩,⟨⟨Z907,(R (R Z4274 u84 84) u96 96),Z907,Z907⟩,⟨Z1541,(R Z5502 u112 112),Z1541,Z1541⟩,⟨(R u45 Z2312 45),Z6578,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7496,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3279,Z7663,(R u65 Z71 65)⟩,⟨(R u70 Z1141 70),Z4931,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u107 Z1815 107),(R Z5707 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6850,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3575,Z7804,(R Z351 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5233 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1986,(R Z5831 u112 112),Z1986,Z1986⟩,⟨Z2776,Z7191,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z657 109),Z3810,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1403,(R (R Z5381 u84 84) u96 96),Z1403,Z1403⟩,⟨Z2178,Z6342,Z2178,Z2178⟩,⟨Z2864,Z7425,Z2864,Z2864⟩⟩,⟨⟨Z981,Z4408,Z981,Z981⟩,⟨Z1583,(R Z5544 u96 96),Z1583,Z1583⟩,⟨Z2329,Z6669,Z2329,Z2329⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7533,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,Z7682,(R u65 Z130 65)⟩,⟨Z1162,(R Z4974 u112 112),Z1162,Z1162⟩,⟨Z1863,(R Z5746 u112 112),Z1863,Z1863⟩,⟨(R Z2649 u60 60),Z6871,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3620,Z7835,(R u65 Z446 65)⟩,⟨Z1267,(R Z5270 u96 96),Z1267,Z1267⟩,⟨Z2032,Z5970,Z2032,Z2032⟩,⟨Z2809,Z7232,Z2809,Z2809⟩⟩,⟨⟨Z767,Z3845,Z767,Z767⟩,⟨Z1494,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2226 107),Z6418,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,Z7453,Z2881,Z2881⟩⟩,⟨⟨(R Z1015 u28 28),(R Z4474 u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1613,(R Z5580 u112 112),Z1613,Z1613⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6749,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3121 45),Z7562,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z7603,(R u65 Z20 65)⟩,⟨Z1094,(R Z4576 u96 96),Z1094,Z1094⟩,⟨(R u16 Z1645 16),(R (R Z5633 u90 90) u112 112),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3508,Z7771,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1186,(R Z5031 u112 112),Z1186,Z1186⟩,⟨Z1888,(R (R Z5772 u96 96) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7094,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3708,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1324,(R (R Z5322 u84 84) u112 112),Z1324,Z1324⟩,⟨(R u8 Z2062 8),Z6166,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2833,Z7277,Z2833,Z2833⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4082 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,(R Z5465 u96 96),Z1519,Z1519⟩,⟨(R u107 Z2270 107),Z6480,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2942,Z7477,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3260,Z7639,(R u1 Z43 1)⟩,⟨Z1125,(R (R Z4702 u112 112) u126 126),Z1125,Z1125⟩,⟨Z1773,(R (R Z5667 u96 96) u112 112),Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z6823,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3546,Z7788,(R u8 Z310 8)⟩,⟨Z1203,(R Z5204 u84 84),Z1203,Z1203⟩,⟨(R Z1965 u6 6),(R Z5794 u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2751,Z7144,Z2751,Z2751⟩⟩,⟨⟨(R u92 Z605 92),Z3762,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1387 92),(R Z5362 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6314,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2849,Z7408,Z2849,Z2849⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4296 u84 84) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5511 u90 90) u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7504,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z3314 u96 96) u112 112) u126 126),Z7668,(R u1 Z91 1)⟩,⟨Z1150,(R (R Z4942 u84 84) u96 96),Z1150,Z1150⟩,⟨(R u107 Z1828 107),(R (R Z5712 u96 96) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3593,Z7811,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1223,(R (R Z5242 u90 90) u112 112),Z1223,Z1223⟩,⟨Z1990,(R (R Z5845 u112 112) u126 126),Z1990,Z1990⟩,⟨Z2783,Z7197,Z2783,Z2783⟩⟩,⟨⟨(R u109 Z664 109),Z3817,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,(R (R Z5388 u84 84) u126 126),Z1466,Z1466⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨Z2868,Z7429,Z2868,Z2868⟩⟩,⟨⟨(R Z986 u84 84),(R Z4424 u90 90),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1587,(R (R Z5549 u96 96) u126 126),Z1587,Z1587⟩,⟨(R u45 Z2334 45),Z6678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7537,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3418,Z7687,(R u8 Z159 8)⟩,⟨Z1166,(R Z4997 u112 112),Z1166,Z1166⟩,⟨Z1870,(R Z5753 u96 96),Z1870,Z1870⟩,⟨(R Z2653 u60 60),Z6875,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z469,Z3639,Z7839,Z469⟩,⟨Z1279,(R (R Z5275 u96 96) u126 126),Z1279,Z1279⟩,⟨Z2043,Z5982,Z2043,Z2043⟩,⟨Z2813,Z7239,Z2813,Z2813⟩⟩,⟨⟨(R Z775 u80 80),Z3866,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1498,(R (R Z5417 u84 84) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2230 107),Z6434,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,Z7457,Z2885,Z2885⟩⟩,⟨⟨Z1064,(R Z4514 u96 96),Z1064,Z1064⟩,⟨Z1617,(R (R Z5593 u90 90) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2491 49),Z6762,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3150 109),Z7569,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3235,Z7618,(R u65 Z24 65)⟩,⟨Z1099,(R Z4588 u96 96),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5643 u90 90) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z6803,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3522,Z7775,(R u65 Z237 65)⟩,⟨Z1190,(R Z5047 u112 112),Z1190,Z1190⟩,⟨(R u45 Z1899 45),(R (R Z5777 u96 96) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),Z7106,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3715,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1329 u28 28),(R Z5333 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2066,Z6190,Z2066,Z2066⟩,⟨Z2837,Z7286,Z2837,Z2837⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4192 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1524,(R Z5469 u96 96),Z1524,Z1524⟩,⟨(R u107 Z2277 107),Z6498,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2956,Z7481,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,Z7653,(R u65 Z63 65)⟩,⟨Z1130,(R Z4714 u126 126),Z1130,Z1130⟩,⟨Z1779,(R Z5675 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z6827,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3555,Z7792,Z343⟩,⟨Z1208,(R Z5212 u96 96),Z1208,Z1208⟩,⟨(R u70 Z1973 70),(R (R Z5809 u112 112) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2756,Z7160,Z2756,Z2756⟩⟩,⟨⟨(R u45 Z631 45),Z3767,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u92 Z1391 92),(R Z5372 u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6326,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z7414,Z2853,Z2853⟩⟩,⟨⟨Z941,(R Z4332 u96 96),Z941,Z941⟩,⟨Z1575,Z5521,Z1575,Z1575⟩,⟨(R u109 Z2321 109),Z6599,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3041 107),Z7510,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z7674,(R u65 Z115 65)⟩,⟨Z1154,(R Z4946 u84 84),Z1154,Z1154⟩,⟨Z1838,(R Z5720 u112 112),Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6858,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3601,Z7819,(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5253 u112 112),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2018,(R (R Z5855 u112 112) u126 126),Z2018,Z2018⟩,⟨Z2787,Z7203,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3823,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1474,(R Z5393 u84 84),Z1474,Z1474⟩,⟨Z2206,Z6368,Z2206,Z2206⟩,⟨Z2873,Z7433,Z2873,Z2873⟩⟩,⟨⟨Z993,(R (R Z4450 u90 90) u112 112),Z993,Z993⟩,⟨Z1591,Z5562,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6698,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7550,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨Z176,Z3469,Z7703,Z176⟩,⟨Z1173,(R Z5010 u126 126),Z1173,Z1173⟩,⟨Z1876,(R Z5757 u96 96),Z1876,Z1876⟩,⟨(R u124 Z2662 124),Z6883,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z484 u14 14),Z3654,Z7844,(R Z484 u14 14)⟩,⟨Z1299,(R Z5293 u112 112),Z1299,Z1299⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,⟨Z2818,Z7246,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z784 16),Z3875,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1503,(R Z5429 u126 126),Z1503,Z1503⟩,⟨(R u107 Z2235 107),Z6446,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,Z7462,Z2889,Z2889⟩⟩,⟨⟨Z1070,(R Z4546 u126 126),Z1070,Z1070⟩,⟨(R Z1621 u96 96),(R (R Z5603 u90 90) u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2505 49),Z6781,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3162,Z7573,Z3162,Z3162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3176,Z7587,(R u1 Z7 1)⟩,⟨Z1078,(R Z4566 u96 96),Z1078,Z1078⟩,⟨(R u16 Z1628 16),(R (R (R Z5612 u90 90) u96 96) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3495,Z7711,(R Z191 u84 84)⟩,⟨Z1179,(R (R Z5016 u96 96) u112 112),Z1179,Z1179⟩,⟨Z1881,(R (R Z5763 u96 96) u112 112),Z1881,Z1881⟩,⟨(R Z2677 u84 84),Z7073,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u78 Z496 78),Z3680,Z7849,(R u78 Z496 78)⟩,⟨Z1306,(R Z5303 u112 112),Z1306,Z1306⟩,⟨Z2054,Z6028,Z2054,Z2054⟩,⟨Z2823,Z7260,Z2823,Z2823⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3880,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1510,(R Z5444 u96 96),Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6460,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2902 49),Z7467,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3241,Z7626,(R u65 Z29 65)⟩,⟨Z1108,(R Z4632 u112 112),Z1108,Z1108⟩,⟨Z1754,(R Z5653 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3536,Z7781,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1195,(R (R Z5195 u84 84) u90 90),Z1195,Z1195⟩,⟨(R u109 Z1931 109),(R (R Z5784 u96 96) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z7117,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z3735,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1374,(R (R Z5341 u84 84) u90 90),Z1374,Z1374⟩,⟨Z2078,Z6296,Z2078,Z2078⟩,⟨Z2842,Z7398,Z2842,Z2842⟩⟩,⟨⟨Z904,(R Z4236 u112 112),Z904,Z904⟩,⟨Z1534,(R Z5489 u112 112),Z1534,Z1534⟩,⟨(R u45 Z2309 45),Z6572,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2972 u60 60),Z7488,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3273,Z7658,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1137 70),Z4926,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u43 Z1789 43),(R Z5698 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z6838,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3570,Z7797,(R Z348 u72 72)⟩,⟨(R u8 Z1215 8),Z5224,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1982 70),(R Z5823 u112 112),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2770,Z7172,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3795,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1397,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1397,Z1397⟩,⟨Z2175,Z6336,Z2175,Z2175⟩,⟨Z2858,Z7420,Z2858,Z2858⟩⟩,⟨⟨Z962,Z4390,Z962,Z962⟩,⟨Z1580,(R Z5540 u126 126),Z1580,Z1580⟩,⟨(R u109 Z2326 109),Z6658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7521,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z7679,(R u65 Z126 65)⟩,⟨Z1159,(R Z4961 u112 112),Z1159,Z1159⟩,⟨Z1858,(R Z5738 u112 112),Z1858,Z1858⟩,⟨Z2626,Z6868,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z3614,Z7832,(R u1 Z414 1)⟩,⟨Z1255,Z5267,Z1255,Z1255⟩,⟨Z2026,(R Z5865 u112 112),Z2026,Z2026⟩,⟨Z2804,Z7226,Z2804,Z2804⟩⟩,⟨⟨(R u16 Z732 16),Z3831,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1489,(R Z5404 u84 84),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z6406,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,Z7440,Z2878,Z2878⟩⟩,⟨⟨Z1002,(R (R Z4464 u90 90) u126 126),Z1002,Z1002⟩,⟨Z1610,Z5573,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3111 45),Z7556,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3182,Z7600,(R u1 Z16 1)⟩,⟨Z1090,(R (R Z4571 u96 96) u112 112),Z1090,Z1090⟩,⟨(R u16 Z1635 16),(R (R Z5620 u90 90) u112 112),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2514 113),Z6792,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,Z7732,(R u1 Z206 1)⟩,⟨Z1183,Z5023,Z1183,Z1183⟩,⟨Z1885,(R Z5768 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7081,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3686,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1315,Z5309,Z1315,Z1315⟩,⟨(R u8 Z2059 8),Z6134,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2830,Z7266,Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3884,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1516,(R Z5459 u112 112),Z1516,Z1516⟩,⟨(R u43 Z2246 43),Z6474,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),Z7474,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3252,Z7632,Z35⟩,⟨(R Z1121 u6 6),(R Z4676 u112 112),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1769,(R Z5664 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z6820,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3542,Z7785,(R u8 Z307 8)⟩,⟨Z1199,(R Z5201 u84 84),Z1199,Z1199⟩,⟨Z1955,Z5790,Z1955,Z1955⟩,⟨Z2748,Z7140,Z2748,Z2748⟩⟩,⟨⟨(R Z589 u28 28),Z3759,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1382 u28 28),(R (R (R Z5350 u84 84) u90 90) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6304,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2846,Z7405,Z2846,Z2846⟩⟩,⟨⟨Z908,(R (R Z4276 u84 84) u96 96),Z908,Z908⟩,⟨(R Z1543 u14 14),(R Z5504 u126 126),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3011 43),Z7500,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z88,Z3280,Z7664,Z88⟩,⟨Z1143,(R Z4932 u112 112),Z1143,Z1143⟩,⟨(R u107 Z1818 107),(R Z5708 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z6851,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3579,Z7805,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1219,Z5234,Z1219,Z1219⟩,⟨(R u70 Z1987 70),(R Z5833 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2779,Z7193,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z659 109),Z3811,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1412,(R Z5382 u84 84),Z1412,Z1412⟩,⟨Z2180,Z6344,Z2180,Z2180⟩,⟨Z2865,Z7426,Z2865,Z2865⟩⟩,⟨⟨(R Z983 u84 84),(R Z4414 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1584,(R Z5545 u96 96),Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z6671,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3089 124),Z7534,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z139,Z3399,Z7683,Z139⟩,⟨Z1163,(R (R Z4981 u90 90) u96 96),Z1163,Z1163⟩,⟨Z1864,(R Z5748 u126 126),Z1864,Z1864⟩,⟨(R Z2650 u60 60),Z6872,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3632,Z7836,(R u65 Z449 65)⟩,⟨Z1275,(R Z5271 u96 96),Z1275,Z1275⟩,⟨Z2035,Z5972,Z2035,Z2035⟩,⟨Z2810,Z7234,Z2810,Z2810⟩⟩,⟨⟨(R Z772 u80 80),Z3847,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1495,(R (R Z5411 u84 84) u112 112),Z1495,Z1495⟩,⟨(R u107 Z2227 107),Z6422,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,Z7454,Z2882,Z2882⟩⟩,⟨⟨Z1042,(R Z4476 u96 96),Z1042,Z1042⟩,⟨Z1614,(R Z5582 u126 126),Z1614,Z1614⟩,⟨(R u16 Z2455 16),Z6753,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 Z3143 109),Z7563,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3220,Z7604,(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4582 u96 96) u126 126),Z1095,Z1095⟩,⟨(R Z1647 u28 28),(R (R Z5636 u90 90) u126 126),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3517,Z7772,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1187,Z5032,Z1187,Z1187⟩,⟨Z1889,(R Z5773 u96 96),Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z7098,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3710,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1325,(R (R Z5327 u84 84) u90 90),Z1325,Z1325⟩,⟨Z2063,Z6168,Z2063,Z2063⟩,⟨Z2834,Z7281,Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4084 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1520,(R Z5466 u96 96),Z1520,Z1520⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6486,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2946,Z7478,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3261,Z7641,(R u1 Z44 1)⟩,⟨(R u70 Z1127 70),(R (R Z4704 u112 112) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1774,(R Z5668 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6824,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3547,Z7789,Z340⟩,⟨(R u8 Z1204 8),(R (R Z5206 u84 84) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1966 u6 6),Z5798,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2753,Z7151,Z2753,Z2753⟩⟩,⟨⟨(R u92 Z607 92),Z3763,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1388 92),(R (R Z5363 u84 84) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6316,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2850,Z7410,Z2850,Z2850⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z4308 u84 84) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1572,(R (R Z5516 u90 90) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7506,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,Z7669,(R u1 Z92 1)⟩,⟨Z1151,(R Z4943 u84 84),Z1151,Z1151⟩,⟨(R u107 Z1830 107),(R Z5713 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z6855,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3596,Z7814,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1231,(R Z5246 u90 90),Z1231,Z1231⟩,⟨Z1996,(R Z5846 u112 112),Z1996,Z1996⟩,⟨(R Z2784 u126 126),Z7198,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3818,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1467,(R Z5389 u84 84),Z1467,Z1467⟩,⟨Z2203,Z6354,Z2203,Z2203⟩,⟨Z2869,Z7430,Z2869,Z2869⟩⟩,⟨⟨Z988,(R (R Z4430 u90 90) u96 96),Z988,Z988⟩,⟨Z1588,(R Z5550 u96 96),Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z6686,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7538,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3433,Z7697,(R u8 Z160 8)⟩,⟨Z1167,(R Z5002 u96 96),Z1167,Z1167⟩,⟨Z1873,(R Z5754 u96 96),Z1873,Z1873⟩,⟨(R Z2654 u60 60),Z6877,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z475,Z3641,Z7841,Z475⟩,⟨Z1292,(R Z5276 u96 96),Z1292,Z1292⟩,⟨Z2044,Z5984,Z2044,Z2044⟩,⟨Z2815,Z7240,Z2815,Z2815⟩⟩,⟨⟨Z776,Z3868,Z776,Z776⟩,⟨Z1499,(R Z5418 u90 90),Z1499,Z1499⟩,⟨(R u107 Z2232 107),Z6436,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2886,Z7458,Z2886,Z2886⟩⟩,⟨⟨Z1065,(R Z4516 u96 96),Z1065,Z1065⟩,⟨Z1618,(R (R Z5596 u90 90) u126 126),Z1618,Z1618⟩,⟨(R u49 Z2495 49),Z6763,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3151 109),Z7570,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3236,Z7619,(R u65 Z25 65)⟩,⟨Z1100,Z4590,Z1100,Z1100⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5645 u90 90) u112 112) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z6805,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3525,Z7776,(R u65 Z239 65)⟩,⟨Z1191,(R (R Z5049 u112 112) u126 126),Z1191,Z1191⟩,⟨(R u45 Z1904 45),(R Z5778 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),Z7109,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3716,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1330 u28 28),(R (R Z5335 u84 84) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u8 Z2067 8),Z6198,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2838,Z7288,Z2838,Z2838⟩⟩,⟨⟨Z883,(R Z4204 u90 90),Z883,Z883⟩,⟨Z1526,(R (R Z5471 u96 96) u126 126),Z1526,Z1526⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6510,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2963,Z7482,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3266,Z7654,(R u65 Z64 65)⟩,⟨(R u70 Z1131 70),(R Z4716 u126 126),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1780,(R Z5682 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z6828,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z344,Z3557,Z7793,Z344⟩,⟨(R u8 Z1209 8),(R Z5217 u112 112),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1975,(R Z5810 u112 112),Z1975,Z1975⟩,⟨Z2757,Z7162,Z2757,Z2757⟩⟩,⟨⟨(R u45 Z633 45),Z3769,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u92 Z1392 92),(R (R Z5373 u84 84) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6328,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2854,Z7415,Z2854,Z2854⟩⟩,⟨⟨Z957,(R Z4350 u112 112),Z957,Z957⟩,⟨Z1576,(R Z5522 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2322 109),Z6600,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),Z7511,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z7675,(R u65 Z116 65)⟩,⟨Z1155,(R (R Z4947 u84 84) u112 112),Z1155,Z1155⟩,⟨Z1849,(R Z5723 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z6860,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3602,Z7821,(R u8 Z372 8)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5257,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2020,(R Z5856 u112 112),Z2020,Z2020⟩,⟨Z2795,Z7206,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z716 78),Z3825,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1475,(R (R Z5398 u84 84) u112 112),Z1475,Z1475⟩,⟨(R u43 Z2212 43),Z6384,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,Z7435,Z2874,Z2874⟩⟩,⟨⟨Z995,(R (R Z4451 u90 90) u112 112),Z995,Z995⟩,⟨Z1592,(R Z5567 u112 112),Z1592,Z1592⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6700,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7552,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨Z182,Z3488,Z7704,Z182⟩,⟨Z1175,(R Z5012 u96 96),Z1175,Z1175⟩,⟨Z1877,(R (R Z5759 u96 96) u126 126),Z1877,Z1877⟩,⟨(R u124 Z2665 124),Z7044,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z485 u14 14),Z3671,Z7845,(R Z485 u14 14)⟩,⟨(R Z1301 u90 90),(R Z5296 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,Z6010,Z2049,Z2049⟩,⟨Z2819,Z7247,Z2819,Z2819⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3876,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1505,(R (R Z5433 u90 90) u96 96),Z1505,Z1505⟩,⟨(R u107 Z2236 107),Z6450,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,Z7463,Z2890,Z2890⟩⟩,⟨⟨Z1071,(R Z4554 u96 96),Z1071,Z1071⟩,⟨(R Z1622 u96 96),(R (R Z5608 u90 90) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2506 113),Z6782,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3169,Z7574,Z3169,Z3169⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41059 ok41059)
