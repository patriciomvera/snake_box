import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29036 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 33619041470) (lf 16378886649904) (lf 5639)) (node (lf 30249665169) (lf 17343120734272) (lf 30249665169) (lf 30249665169)) (node (lf 8202769947) (lf 8880641096588332) (lf 8202769947) (lf 8202769947)) (node (lf 65385173) (lf 7331836686534664) (lf 65385173) (lf 65385173))) (node (node (lf 22722974343) (lf 199979) (lf 22722974343) (lf 22722974343)) (node (lf 24876765863) (lf 8738937776406544) (lf 24876765863) (lf 24876765863)) (node (lf 25952346272) (lf 8880642975636538) (lf 25952346272) (lf 25952346272)) (node (lf 117411) (lf 24724402188) (lf 117411) (lf 117411))) (node (node (lf 9575653213215756) (lf 199017) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8468586027) (lf 8881050729097240) (lf 8468586027) (lf 8468586027)) (node (lf 104011) (lf 55343116) (lf 104011) (lf 104011)) (node (lf 28628523) (lf 15962005884942) (lf 28628523) (lf 28628523))) (node (node (lf 29167530645) (lf 13216058474526) (lf 29167530645) (lf 29167530645)) (node (lf 48581269) (lf 7049403930012712) (lf 48581269) (lf 48581269)) (node (lf 30253883085) (lf 12112894105608) (lf 30253883085) (lf 30253883085)) (node (lf 8883537143515348) (lf 15964957603876) (lf 8883537143515348) (lf 8883537143515348)))) (node (node (node (lf 99979) (lf 201987) (lf 14317570269234) (lf 99979)) (node (lf 45437605) (lf 15421668114516) (lf 45437605) (lf 45437605)) (node (lf 16794286651) (lf 17342305170478) (lf 16794286651) (lf 16794286651)) (node (lf 128733) (lf 12114504722444) (lf 128733) (lf 128733))) (node (node (lf 11279883) (lf 205113) (lf 11279883) (lf 11279883)) (node (lf 8174891678910600) (lf 8881874289082384) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 30789702341) (lf 8880643780942912) (lf 30789702341) (lf 30789702341)) (node (lf 27576869) (lf 31166877708) (lf 27576869) (lf 27576869))) (node (node (lf 75283) (lf 214393) (lf 75283) (lf 75283)) (node (lf 14914706983) (lf 12528165346334) (lf 14914706983) (lf 14914706983)) (node (lf 5984586550283113484) (lf 14522670142502) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29150799) (lf 22322116646) (lf 29150799) (lf 29150799))) (node (node (lf 79499) (lf 26217569324) (lf 79499) (lf 79499)) (node (lf 24878343847) (lf 8880228242853928) (lf 24878343847) (lf 24878343847)) (node (lf 42515) (lf 9776447626248) (lf 42515) (lf 42515)) (node (lf 31779385) (lf 12116936384550) (lf 31779385) (lf 31779385)))) (node (node (node (lf 51712645) (lf 211217) (lf 16380765699132) (lf 51712645)) (node (lf 5299825684776764422) (lf 7892176377756688) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471207455) (lf 7049680686969910) (lf 8471207455) (lf 8471207455)) (node (lf 59095765) (lf 13491046991884) (lf 59095765) (lf 59095765))) (node (node (lf 4165213707) (lf 214345) (lf 4165213707) (lf 4165213707)) (node (lf 16105367230114) (lf 7893139524179992) (lf 16105367230114) (lf 16105367230114)) (node (lf 52792967) (lf 7895895282591820) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 7329638468569102) (lf 27577895) (lf 27577895))) (node (node (lf 40184453) (lf 12526289710096) (lf 40184453) (lf 40184453)) (node (lf 12868113) (lf 8738939655454750) (lf 12868113) (lf 12868113)) (node (lf 32132931271) (lf 14524551819312) (lf 32132931271) (lf 32132931271)) (node (lf 28627537) (lf 16792290388024) (lf 28627537) (lf 28627537))) (node (node (lf 10069194215795726) (lf 26221245486) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8668436978551958) (lf 14591636560940) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8599858840176788) (lf 6485350165793800) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32302651) (lf 14315959656486) (lf 32302651) (lf 32302651)))) (node (node (node (lf 43855495) (lf 217375) (lf 16793084155966) (lf 43855495)) (node (lf 14107824679) (lf 7893138450438160) (lf 14107824679) (lf 14107824679)) (node (lf 8740698673) (lf 8880642438765622) (lf 8740698673) (lf 8740698673)) (node (lf 30255981217) (lf 22845346828) (lf 30255981217) (lf 30255981217))) (node (node (lf 7258857692533894) (lf 210263) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6588484109) (lf 8879264022688792) (lf 6588484109) (lf 6588484109)) (node (lf 28104298181) (lf 14522662278152) (lf 28104298181) (lf 28104298181)) (node (lf 16267907625) (lf 8385994272825358) (lf 16267907625) (lf 16267907625))) (node (node (lf 41758343) (lf 26212326424) (lf 41758343) (lf 41758343)) (node (lf 10770410849977362) (lf 11842310658088) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 21274185) (lf 31193878588) (lf 21274185) (lf 21274185)) (node (lf 16271074901) (lf 11429460593700) (lf 16271074901) (lf 16271074901))) (node (node (lf 42286737) (lf 13426116558906) (lf 42286737) (lf 42286737)) (node (lf 33468804777) (lf 7261197895761964) (lf 33468804777) (lf 33468804777)) (node (lf 126663) (lf 12662653087752) (lf 126663) (lf 126663)) (node (lf 32815677) (lf 22845356074) (lf 32815677) (lf 32815677))))) (node (node (node (node (lf 4650039322884967428) (lf 64097) (lf 8177091625394224) (lf 4650039322884967428)) (node (lf 22051) (lf 15420057501768) (lf 22051) (lf 22051)) (node (lf 5660817894048289818) (lf 8741140557774892) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093657) (lf 14311933124616) (lf 59093657) (lf 59093657))) (node (node (lf 27017945737) (lf 220463) (lf 27017945737) (lf 27017945737)) (node (lf 24876765861) (lf 8739487532224528) (lf 24876765861) (lf 24876765861)) (node (lf 102083) (lf 8883529193680954) (lf 102083) (lf 102083)) (node (lf 118435) (lf 27938289676) (lf 118435) (lf 118435))) (node (node (lf 23794622089) (lf 207213) (lf 23794622089) (lf 23794622089)) (node (lf 6589009423) (lf 6063278089326622) (lf 6589009423) (lf 6589009423)) (node (lf 53843595) (lf 55367692) (lf 53843595) (lf 53843595)) (node (lf 62772939) (lf 12114507882516) (lf 62772939) (lf 62772939))) (node (node (lf 29173826201) (lf 15415081746462) (lf 29173826201) (lf 29173826201)) (node (lf 24742807700) (lf 8878991292263464) (lf 24742807700) (lf 24742807700)) (node (lf 30253883025) (lf 15961199482888) (lf 30253883025) (lf 30253883025)) (node (lf 65400563) (lf 13078740630564) (lf 65400563) (lf 65400563)))) (node (node (node (lf 3412485) (lf 209815) (lf 24724404280) (lf 3412485)) (node (lf 60117669) (lf 17072546181216) (lf 60117669) (lf 60117669)) (node (lf 21732014455354) (lf 17344184225838) (lf 21732014455354) (lf 21732014455354)) (node (lf 108187) (lf 22053668876) (lf 108187) (lf 108187))) (node (node (lf 53288587) (lf 205117) (lf 53288587) (lf 53288587)) (node (lf 87595) (lf 8736602387921944) (lf 87595) (lf 87595)) (node (lf 7473132551373956) (lf 8741143242129472) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722629) (lf 32779589644) (lf 30722629) (lf 30722629))) (node (node (lf 40708755) (lf 201607) (lf 40708755) (lf 40708755)) (node (lf 5444222897855679502) (lf 17063668112414) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15146256012484) (lf 16795915839526) (lf 15146256012484) (lf 15146256012484)) (node (lf 32139496654) (lf 15965240741926) (lf 32139496654) (lf 32139496654))) (node (node (lf 49102491) (lf 13217242578988) (lf 49102491) (lf 49102491)) (node (lf 25684176535) (lf 7895478133890088) (lf 25684176535) (lf 25684176535)) (node (lf 108179) (lf 11291504691208) (lf 108179) (lf 108179)) (node (lf 33484559065) (lf 8175441015762982) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 69127) (lf 212243) (lf 15970863194172) (lf 69127)) (node (lf 15828072088710) (lf 11564211523600) (lf 15828072088710) (lf 15828072088710)) (node (lf 25954186911) (lf 8879268049220662) (lf 25954186911) (lf 25954186911)) (node (lf 58043085) (lf 12116920650764) (lf 58043085) (lf 58043085))) (node (node (lf 10615529999) (lf 212301) (lf 10615529999) (lf 10615529999)) (node (lf 88621) (lf 13764315339800) (lf 88621) (lf 88621)) (node (lf 102985) (lf 8881882342146124) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 6485350971100174) (lf 61198023) (lf 61198023))) (node (node (lf 76421) (lf 13426105548816) (lf 76421) (lf 76421)) (node (lf 17064465) (lf 8880226900676638) (lf 17064465) (lf 17064465)) (node (lf 32132404879) (lf 15971284734000) (lf 32132404879) (lf 32132404879)) (node (lf 28615217) (lf 15968461967422) (lf 28615217) (lf 28615217))) (node (node (lf 5155429569463331854) (lf 28505319470) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664849433) (lf 6556823253969964) (lf 7664849433) (lf 7664849433)) (node (lf 61017) (lf 8596412506852360) (lf 61017) (lf 61017)) (node (lf 66451179) (lf 12117460672554) (lf 66451179) (lf 66451179)))) (node (node (node (lf 5507387911) (lf 199973) (lf 15969253642308) (lf 5507387911)) (node (lf 14105727525) (lf 13213483686928) (lf 14105727525) (lf 14105727525)) (node (lf 8740172337) (lf 8881879389356086) (lf 8740172337) (lf 8740172337)) (node (lf 30256767136) (lf 13492657610764) (lf 30256767136) (lf 30256767136))) (node (node (lf 14177456166022) (lf 221531) (lf 14177456166022) (lf 14177456166022)) (node (lf 14642600461) (lf 8879676339552280) (lf 14642600461) (lf 14642600461)) (node (lf 31327621829) (lf 14311926571016) (lf 31327621829) (lf 31327621829)) (node (lf 31333388969) (lf 14312731080718) (lf 31333388969) (lf 31333388969))) (node (node (lf 78361) (lf 13770107686936) (lf 78361) (lf 78361)) (node (lf 49114803) (lf 7189454224644136) (lf 49114803) (lf 49114803)) (node (lf 21274129) (lf 14527776727102) (lf 21274129) (lf 21274129)) (node (lf 13097123365570644) (lf 11704338502692) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 25946308249) (lf 14594750326842) (lf 25946308249) (lf 25946308249)) (node (lf 65372857) (lf 8879679023906860) (lf 65372857) (lf 65372857)) (node (lf 111193) (lf 8386543223336968) (lf 111193) (lf 111193)) (node (lf 34022746332) (lf 14316496527402) (lf 34022746332) (lf 34022746332))))) (node (node (node (node (lf 83589) (lf 62017) (lf 8389847126954032) (lf 83589)) (node (lf 87715) (lf 14183643782220) (lf 87715) (lf 87715)) (node (lf 33738815147) (lf 13218583964718) (lf 33738815147) (lf 33738815147)) (node (lf 8741146621743256) (lf 8600947992350728) (lf 8741146621743256) (lf 8741146621743256))) (node (node (lf 7047339141565572) (lf 199987) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31321313957) (lf 8880499899537424) (lf 31321313957) (lf 31321313957)) (node (lf 13578310213) (lf 8739493974675520) (lf 13578310213) (lf 13578310213)) (node (lf 124611) (lf 32779565068) (lf 124611) (lf 124611))) (node (node (lf 28097979023) (lf 218023) (lf 28097979023) (lf 28097979023)) (node (lf 14911036943) (lf 8737290388000798) (lf 14911036943) (lf 14911036943)) (node (lf 10354461197) (lf 14312731877390) (lf 10354461197) (lf 10354461197)) (node (lf 17211874710698) (lf 11704364717092) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 7612490269928584) (lf 17343522076702) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 32797444244) (lf 7190828614189096) (lf 32797444244) (lf 32797444244)) (node (lf 30253879953) (lf 5780013451320328) (lf 30253879953) (lf 30253879953)) (node (lf 126707) (lf 15964958674980) (lf 126707) (lf 126707)))) (node (node (node (lf 5511685) (lf 208137) (lf 8176268065409080) (lf 5511685)) (node (lf 85543) (lf 17350626701379) (lf 85543) (lf 85543)) (node (lf 8740697655) (lf 17070110579758) (lf 8740697655) (lf 8740697655)) (node (lf 17209452237978) (lf 25543343116) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 10339228171) (lf 209815) (lf 10339228171) (lf 10339228171)) (node (lf 5372023466279846922) (lf 6766964731039768) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101959) (lf 7895344989902920) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 21512091662) (lf 61196997) (lf 61196997))) (node (node (lf 76309) (lf 10464705392656) (lf 76309) (lf 76309)) (node (lf 12869165) (lf 7893827524258846) (lf 12869165) (lf 12869165)) (node (lf 29582531268) (lf 28364535850) (lf 29582531268) (lf 29582531268)) (node (lf 29153841) (lf 15966582919216) (lf 29153841) (lf 29153841))) (node (node (lf 58016405) (lf 14044990838828) (lf 58016405) (lf 58016405)) (node (lf 25683650199) (lf 8881877510307880) (lf 25683650199) (lf 25683650199)) (node (lf 6128983214411523140) (lf 13078211099656) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17144231350488) (lf 14315952306214) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 10235399) (lf 211225) (lf 16386402865212) (lf 10235399)) (node (lf 6587436581) (lf 7048438636105744) (lf 6587436581) (lf 6587436581)) (node (lf 50691743) (lf 8879680366084150) (lf 50691743) (lf 50691743)) (node (lf 113357) (lf 22308473868) (lf 113357) (lf 113357))) (node (node (lf 10615537167) (lf 213327) (lf 10615537167) (lf 10615537167)) (node (lf 14642600491) (lf 7049401782529048) (lf 14642600491) (lf 14642600491)) (node (lf 14114132549) (lf 8881882610581582) (lf 14114132549) (lf 14114132549)) (node (lf 64868007) (lf 11426520386574) (lf 64868007) (lf 64868007))) (node (node (lf 14430743) (lf 15412515341840) (lf 14430743) (lf 14430743)) (node (lf 25950509713) (lf 7895476791712798) (lf 25950509713) (lf 25950509713)) (node (lf 16383207115918) (lf 14526162962482) (lf 16383207115918) (lf 16383207115918)) (node (lf 41521) (lf 15969267273796) (lf 41521) (lf 41521))) (node (node (lf 25677872783) (lf 33874049070) (lf 25677872783) (lf 25677872783)) (node (lf 16255308313) (lf 8738254339730476) (lf 16255308313) (lf 16255308313)) (node (lf 6165082517612825622) (lf 6486037360566280) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128699) (lf 12667216490538) (lf 128699) (lf 128699)))) (node (node (node (lf 9804452357) (lf 208165) (lf 16383181641808) (lf 9804452357)) (node (lf 7663276553) (lf 7893825645210640) (lf 7663276553) (lf 7663276553)) (node (lf 25954185905) (lf 7472306008916026) (lf 25954185905) (lf 25954185905)) (node (lf 54887) (lf 16378886643724) (lf 54887) (lf 54887))) (node (node (lf 10876100109) (lf 215393) (lf 10876100109) (lf 10876100109)) (node (lf 14645746189) (lf 8880226095370264) (lf 14645746189) (lf 14645746189)) (node (lf 31329723081) (lf 16795907975176) (lf 31329723081) (lf 31329723081)) (node (lf 33481396905) (lf 7331425174977550) (lf 33481396905) (lf 33481396905))) (node (node (lf 9857679021583380) (lf 15415080173592) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 63796915) (lf 8878304097490984) (lf 63796915) (lf 63796915)) (node (lf 25469517) (lf 16795923703876) (lf 25469517) (lf 25469517)) (node (lf 64349909) (lf 7330466055086116) (lf 64349909) (lf 64349909))) (node (node (lf 50676377) (lf 17343529416762) (lf 50676377) (lf 50676377)) (node (lf 33470902953) (lf 8880228779724844) (lf 33470902953) (lf 33470902953)) (node (lf 23374361) (lf 15961199507464) (lf 23374361) (lf 23374361)) (node (lf 65924847) (lf 6908804953305136) (lf 65924847) (lf 65924847))))) (node (node (node (node (lf 83591) (lf 197891) (lf 14317562918962) (lf 83591)) (node (lf 10280714513697314) (lf 14596229081166) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17205419664538) (lf 17341768297518) (lf 17205419664538) (lf 17205419664538)) (node (lf 38427) (lf 19074653196) (lf 38427) (lf 38427))) (node (node (lf 7048439728771716) (lf 210231) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31319216777) (lf 7895887229528080) (lf 31319216777) (lf 31319216777)) (node (lf 5840188786643076100) (lf 8739768852584512) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117349) (lf 26335021068) (lf 117349) (lf 117349))) (node (node (lf 28097987217) (lf 203659) (lf 28097987217) (lf 28097987217)) (node (lf 8468059663) (lf 7189452882466846) (lf 8468059663) (lf 8468059663)) (node (lf 12502469133) (lf 28374548560) (lf 12502469133) (lf 12502469133)) (node (lf 28613165) (lf 14315704852516) (lf 28613165) (lf 28613165))) (node (node (lf 8140299) (lf 15415754145832) (lf 8140299) (lf 8140299)) (node (lf 8470687271) (lf 8738940997632040) (lf 8470687271) (lf 8470687271)) (node (lf 15421268398224) (lf 6694807132445704) (lf 15421268398224) (lf 15421268398224)) (node (lf 64868023) (lf 6697147621204006) (lf 64868023) (lf 64868023)))) (node (node (node (lf 18098693) (lf 203021) (lf 15967643029560) (lf 18098693)) (node (lf 5298136284355380230) (lf 7891764060893200) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740695583) (lf 17072526508078) (lf 8740695583) (lf 8740695583)) (node (lf 32817757) (lf 12116652214284) (lf 32817757) (lf 32817757))) (node (node (lf 9434636550935556) (lf 209221) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 31590275755) (lf 11840163174424) (lf 31590275755) (lf 31590275755)) (node (lf 20745735) (lf 8741144315871304) (lf 20745735) (lf 20745735)) (node (lf 60132005) (lf 21512116238) (lf 60132005) (lf 60132005))) (node (node (lf 18977855382532) (lf 11566787350544) (lf 18977855382532) (lf 18977855382532)) (node (lf 8737021457) (lf 7894102402167838) (lf 8737021457) (lf 8737021457)) (node (lf 6020685853485732878) (lf 15971283161130) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 56913) (lf 14318389207096) (lf 56913) (lf 56913))) (node (node (lf 57753754) (lf 17340436379692) (lf 57753754) (lf 57753754)) (node (lf 6697699689188502) (lf 13217241783340) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 32939281045) (lf 11288263542792) (lf 32939281045) (lf 32939281045)) (node (lf 17144228196536) (lf 13079009066022) (lf 17144228196536) (lf 17144228196536)))) (node (node (node (lf 52236935) (lf 220441) (lf 7331843934292030) (lf 52236935)) (node (lf 7663276583) (lf 8878025998356496) (lf 7663276583) (lf 7663276583)) (node (lf 50163359) (lf 8880230121902134) (lf 50163359) (lf 50163359)) (node (lf 48671) (lf 22832763916) (lf 48671) (lf 48671))) (node (node (lf 21378702983) (lf 211285) (lf 21378702983) (lf 21378702983)) (node (lf 8199099917) (lf 8878989144779800) (lf 8199099917) (lf 8199099917)) (node (lf 5912387943877872708) (lf 8883532683341908) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577929) (lf 6697144399978510) (lf 27577929) (lf 27577929))) (node (node (lf 40185479) (lf 17339223439376) (lf 40185479) (lf 40185479)) (node (lf 25816291472) (lf 8881051534403614) (lf 25816291472) (lf 25816291472)) (node (lf 13040393805) (lf 14526164535352) (lf 13040393805) (lf 13040393805)) (node (lf 30729779) (lf 16795511613520) (lf 30729779) (lf 30729779))) (node (node (lf 13078217176206) (lf 15417633194038) (lf 13078217176206) (lf 13078217176206)) (node (lf 48590489) (lf 8738529217639468) (lf 48590489) (lf 48590489)) (node (lf 111255) (lf 8174887233413128) (lf 111255) (lf 111255)) (node (lf 32831037) (lf 13079533877290) (lf 32831037) (lf 32831037)))) (node (node (node (lf 9808654857) (lf 204071) (lf 8601373194116200) (lf 9808654857)) (node (lf 23800925861) (lf 8879262948946960) (lf 23800925861) (lf 23800925861)) (node (lf 25953923248) (lf 7895068232945722) (lf 25953923248) (lf 25953923248)) (node (lf 118501) (lf 24711819276) (lf 118501) (lf 118501))) (node (node (lf 6581131785) (lf 197987) (lf 6581131785) (lf 6581131785)) (node (lf 46226090) (lf 7895475986406424) (lf 46226090) (lf 46226090)) (node (lf 8177095005538440) (lf 28364526604) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8741766846058664) (lf 7331837491841038) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 24872563351) (lf 13422887981086) (lf 24872563351) (lf 24872563351)) (node (lf 64320179) (lf 17065010289704) (lf 64320179) (lf 64320179)) (node (lf 13040390673) (lf 16798746208360) (lf 13040390673) (lf 13040390673)) (node (lf 65399525) (lf 12666423767076) (lf 65399525) (lf 65399525))) (node (node (lf 59081377) (lf 14594751899712) (lf 59081377) (lf 59081377)) (node (lf 95803) (lf 8739766168229932) (lf 95803) (lf 95803)) (node (lf 23368217) (lf 6909211901459464) (lf 23368217) (lf 23368217)) (node (lf 65662190) (lf 13492657616944) (lf 65662190) (lf 65662190)))))) (node (node (node (node (node (lf 9735) (lf 64121) (lf 16791205083184) (lf 9735)) (node (lf 7894515137982608) (lf 17343530989632) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 16524801579) (lf 7895890987624492) (lf 16524801579) (lf 16524801579)) (node (lf 56994457) (lf 8176261622958088) (lf 56994457) (lf 56994457))) (node (node (lf 22720877189) (lf 203051) (lf 22720877189) (lf 22720877189)) (node (lf 23800925833) (lf 8879675265810448) (lf 23800925833) (lf 23800925833)) (node (lf 35395) (lf 8881055292500026) (lf 35395) (lf 35395)) (node (lf 120551) (lf 16792278822924) (lf 120551) (lf 120551))) (node (node (lf 9575653213215752) (lf 201065) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 6589011471) (lf 8741137873420312) (lf 6589011471) (lf 6589011471)) (node (lf 20748875) (lf 28371355660) (lf 20748875) (lf 20748875)) (node (lf 29152811) (lf 8389842563551246) (lf 29152811) (lf 29152811))) (node (node (lf 24870464137) (lf 13426109218846) (lf 24870464137) (lf 24870464137)) (node (lf 64320165) (lf 7190141419416616) (lf 64320165) (lf 64320165)) (node (lf 28105874065) (lf 18269345800) (lf 28105874065) (lf 28105874065)) (node (lf 126583) (lf 22040049700) (lf 126583) (lf 126583)))) (node (node (node (lf 99987) (lf 203659) (lf 13493731358776) (lf 99987)) (node (lf 23264053893) (lf 17070935568468) (lf 23264053893) (lf 23264053893)) (node (lf 16793237037) (lf 15418957791278) (lf 16793237037) (lf 16793237037)) (node (lf 113307) (lf 12664262633484) (lf 113307) (lf 113307))) (node (node (lf 4794436536768141323) (lf 212283) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 8175441434724488) (lf 8883523556536336) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 27567426181) (lf 7895893671979072) (lf 27567426181) (lf 27567426181)) (node (lf 30726757) (lf 16386402865164) (lf 30726757) (lf 30726757))) (node (node (lf 13380115) (lf 215971) (lf 13380115) (lf 13380115)) (node (lf 14910508559) (lf 12803044301854) (lf 14910508559) (lf 14910508559)) (node (lf 5984586550283110412) (lf 28363487270) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29138479) (lf 13079022697510) (lf 29138479) (lf 29138479))) (node (node (lf 95899) (lf 13425307579436) (lf 95899) (lf 95899)) (node (lf 24878343831) (lf 7895340694935592) (lf 24878343831) (lf 24878343831)) (node (lf 109267) (lf 8383657005292552) (lf 109267) (lf 109267)) (node (lf 16271069753) (lf 8597103728156710) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 43330181) (lf 215313) (lf 14319978842172) (lf 43330181)) (node (lf 31052354215) (lf 8736601314180112) (lf 31052354215) (lf 31052354215)) (node (lf 8470158879) (lf 7190418176373814) (lf 8470158879) (lf 8470158879)) (node (lf 59095757) (lf 14315683858444) (lf 59095757) (lf 59095757))) (node (node (lf 4165213703) (lf 216393) (lf 4165213703) (lf 4165213703)) (node (lf 16103487915146) (lf 8737564460603416) (lf 16103487915146) (lf 16103487915146)) (node (lf 60661447) (lf 8740320219015244) (lf 60661447) (lf 60661447)) (node (lf 29150759) (lf 11289081432078) (lf 29150759) (lf 29150759))) (node (node (lf 78485) (lf 12801167619088) (lf 78485) (lf 78485)) (node (lf 8737018385) (lf 8879677144858654) (lf 8737018385) (lf 8737018385)) (node (lf 28105870991) (lf 28366108720) (lf 28105870991) (lf 28105870991)) (node (lf 28627505) (lf 25543343164) (lf 28627505) (lf 28627505))) (node (node (lf 10069198377858070) (lf 26222821422) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 94777) (lf 15416273427500) (lf 94777) (lf 94777)) (node (lf 8600133718083732) (lf 11425702497288) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32298555) (lf 16377544497190) (lf 32298555) (lf 32298555)))) (node (node (node (lf 52252295) (lf 218399) (lf 8177094309748804) (lf 52252295)) (node (lf 14103629321) (lf 8737563386861584) (lf 14103629321) (lf 14103629321)) (node (lf 17071677) (lf 8740317266225206) (lf 17071677) (lf 17071677)) (node (lf 30256771280) (lf 16790399767564) (lf 30256771280) (lf 30256771280))) (node (node (lf 14175577117830) (lf 214359) (lf 14175577117830) (lf 14175577117830)) (node (lf 14642600485) (lf 7261195211407384) (lf 14642600485) (lf 14642600485)) (node (lf 31325523653) (lf 14523467587592) (lf 31325523653) (lf 31325523653)) (node (lf 6489412817325690920) (lf 6697281838933006) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 48053911) (lf 13424765463576) (lf 48053911) (lf 48053911)) (node (lf 10774259678340642) (lf 6556135522326568) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 10892382737) (lf 55367740) (lf 10892382737) (lf 10892382737)) (node (lf 16808995413) (lf 6696460157996068) (lf 16808995413) (lf 16808995413))) (node (node (lf 50676383) (lf 13768902611002) (lf 50676383) (lf 50676383)) (node (lf 33468804761) (lf 7472304129867820) (lf 33468804761) (lf 33468804761)) (node (lf 102039) (lf 6697693350490120) (lf 102039) (lf 102039)) (node (lf 16807942717) (lf 16378081343530) (lf 16807942717) (lf 16807942717))))) (node (node (node (node (lf 69253) (lf 64065) (lf 14317301833776) (lf 69253)) (node (lf 26147) (lf 17069324955720) (lf 26147) (lf 26147)) (node (lf 5660817893911712794) (lf 8881878047178796) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65385161) (lf 8388192490790920) (lf 65385161) (lf 65385161))) (node (node (lf 27022140041) (lf 198961) (lf 27022140041) (lf 27022140041)) (node (lf 23800924809) (lf 8880225021628432) (lf 23800924809) (lf 23800924809)) (node (lf 104131) (lf 7191381591232576) (lf 104131) (lf 104131)) (node (lf 124651) (lf 31165806604) (lf 124651) (lf 124651))) (node (node (lf 28089589385) (lf 209261) (lf 28089589385) (lf 28089589385)) (node (lf 14911036967) (lf 6766965536346142) (lf 14911036967) (lf 14911036967)) (node (lf 54367883) (lf 32804497420) (lf 54367883) (lf 54367883)) (node (lf 62772907) (lf 12114520465428) (lf 62772907) (lf 62772907))) (node (node (lf 6484940155332744) (lf 15419376713758) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 32797451428) (lf 7049678807921704) (lf 32797451428) (lf 32797451428)) (node (lf 30253882057) (lf 18281928712) (lf 30253882057) (lf 30253882057)) (node (lf 127735) (lf 7331840444631076) (lf 127735) (lf 127735)))) (node (node (node (lf 5509637) (lf 222127) (lf 16792278825016) (lf 5509637)) (node (lf 45435525) (lf 17347415701600) (lf 45435525) (lf 45435525)) (node (lf 21732013667372) (lf 15420568410158) (lf 21732013667372) (lf 21732013667372)) (node (lf 128715) (lf 22322105356) (lf 128715) (lf 128715))) (node (node (lf 44906123) (lf 207165) (lf 44906123) (lf 44906123)) (node (lf 7931189803) (lf 8877339877325848) (lf 7931189803) (lf 7931189803)) (node (lf 8036082504795268) (lf 8881880731533376) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722597) (lf 7328538956933134) (lf 30722597) (lf 30722597))) (node (node (lf 47000211) (lf 213919) (lf 47000211) (lf 47000211)) (node (lf 90673) (lf 17338547067934) (lf 90673) (lf 90673)) (node (lf 27971130564) (lf 14523476500522) (lf 27971130564) (lf 27971130564)) (node (lf 29153897) (lf 22322141222) (lf 29153897) (lf 29153897))) (node (node (lf 49100435) (lf 13426112888876) (lf 49100435) (lf 49100435)) (node (lf 33201943223) (lf 8880640559717416) (lf 33201943223) (lf 33201943223)) (node (lf 109141) (lf 12116138418184) (lf 109141) (lf 109141)) (node (lf 33484559033) (lf 12666692202534) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 3936775) (lf 198933) (lf 27945639996) (lf 3936775)) (node (lf 8104935117636742) (lf 6415119933788176) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50691771) (lf 7190830493237302) (lf 50691771) (lf 50691771)) (node (lf 66435797) (lf 22295890956) (lf 66435797) (lf 66435797))) (node (node (lf 6316367371) (lf 216397) (lf 6316367371) (lf 6316367371)) (node (lf 6588487205) (lf 15413589072920) (lf 6588487205) (lf 6588487205)) (node (lf 14112034373) (lf 8883531609600076) (lf 14112034373) (lf 14112034373)) (node (lf 61197991) (lf 11426507803662) (lf 61197991) (lf 61197991))) (node (node (lf 109205) (lf 13763241608720) (lf 109205) (lf 109205)) (node (lf 5478632320136138768) (lf 7895339352758302) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 16383207118022) (lf 28366133296) (lf 16383207118022) (lf 16383207118022)) (node (lf 53841) (lf 25543366718) (lf 53841) (lf 53841))) (node (node (lf 21650814607) (lf 30115938350) (lf 21650814607) (lf 21650814607)) (node (lf 16255315497) (lf 6767929488075820) (lf 16255315497) (lf 16255315497)) (node (lf 45591) (lf 6485625043702792) (lf 45591) (lf 45591)) (node (lf 66451131) (lf 12117473255466) (lf 66451131) (lf 66451131)))) (node (node (node (lf 9804452359) (lf 202021) (lf 16793889462340) (lf 9804452359)) (node (lf 7661177353) (lf 15412515331088) (lf 7661177353) (lf 7661177353)) (node (lf 17070649) (lf 8883528656810038) (lf 17070649) (lf 17070649)) (node (lf 30255718560) (lf 14317294477324) (lf 30255718560) (lf 30255718560))) (node (node (lf 74257) (lf 207763) (lf 74257) (lf 74257)) (node (lf 8199096845) (lf 7472851201331224) (lf 8199096845) (lf 8199096845)) (node (lf 28104297097) (lf 14527762571272) (lf 28104297097) (lf 28104297097)) (node (lf 33481411273) (lf 15962004813838) (lf 33481411273) (lf 33481411273))) (node (node (lf 7656974857) (lf 14044985595928) (lf 7656974857) (lf 7656974857)) (node (lf 48064147) (lf 7470929203451944) (lf 48064147) (lf 48064147)) (node (lf 13040392777) (lf 14527778299972) (lf 13040392777) (lf 13040392777)) (node (lf 13097123769010260) (lf 6696735035905060) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 25946308241) (lf 15419384053818) (lf 25946308241) (lf 25946308241)) (node (lf 48583321) (lf 7191378906877996) (lf 48583321) (lf 48583321)) (node (lf 25473621) (lf 8597649457442824) (lf 25473621) (lf 25473621)) (node (lf 66450652) (lf 15965763981354) (lf 66450652) (lf 66450652))))) (node (node (node (node (lf 99973) (lf 31769153) (lf 16378886674480) (lf 99973)) (node (lf 91811) (lf 15420594372684) (lf 91811) (lf 91811)) (node (lf 33737762475) (lf 14180660309038) (lf 33737762475) (lf 33737762475)) (node (lf 48733) (lf 11289062546444) (lf 48733) (lf 48733))) (node (node (lf 7048438653193348) (lf 202035) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31317117577) (lf 7895474912664592) (lf 31317117577) (lf 31317117577)) (node (lf 11427678725) (lf 8880231464079424) (lf 11427678725) (lf 11427678725)) (node (lf 124579) (lf 14319173532684) (lf 124579) (lf 124579))) (node (node (lf 23798817417) (lf 199029) (lf 23798817417) (lf 23798817417)) (node (lf 8468059687) (lf 8878027877404702) (lf 8468059687) (lf 8468059687)) (node (lf 14651005509) (lf 28357220366) (lf 14651005509) (lf 14651005509)) (node (lf 28628557) (lf 12666437398564) (lf 28628557) (lf 28628557))) (node (node (lf 7612490269927560) (lf 13425306530856) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 93751) (lf 7261197358891048) (lf 93751) (lf 93751)) (node (lf 15421268400328) (lf 6202225919532040) (lf 15421268400328) (lf 15421268400328)) (node (lf 64874167) (lf 11704606938150) (lf 64874167) (lf 64874167)))) (node (node (node (lf 9705989) (lf 212235) (lf 13493741848632) (lf 9705989)) (node (lf 7394316839) (lf 17350645315704) (lf 7394316839) (lf 7394316839)) (node (lf 8740697647) (lf 17344989535278) (lf 8740697647) (lf 8740697647)) (node (lf 113245) (lf 27959271436) (lf 113245) (lf 113245))) (node (node (lf 10339228165) (lf 222127) (lf 10339228165) (lf 10339228165)) (node (lf 5372024290913567754) (lf 7892864646271000) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 20746823) (lf 7895482428857416) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 13078212672526) (lf 61196965) (lf 61196965))) (node (node (lf 11415071251) (lf 13420736819216) (lf 11415071251) (lf 11415071251)) (node (lf 8737021481) (lf 8738252460682270) (lf 8737021481) (lf 8737021481)) (node (lf 106063) (lf 14525355555882) (lf 106063) (lf 106063)) (node (lf 56937) (lf 23664318512) (lf 56937) (lf 56937))) (node (node (lf 42022036) (lf 14594746656812) (lf 42022036) (lf 42022036)) (node (lf 33201942195) (lf 8883526777761832) (lf 33201942195) (lf 33201942195)) (node (lf 6128138514200037396) (lf 14315161690120) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17144231350456) (lf 15965226039334) (lf 17144231350456) (lf 17144231350456)))) (node (node (node (lf 37556871) (lf 213273) (lf 16798721298492) (lf 37556871)) (node (lf 7661178405) (lf 7259544870211600) (lf 7661178405) (lf 7661178405)) (node (lf 25684700831) (lf 7191380249055286) (lf 25684700831) (lf 25684700831)) (node (lf 129757) (lf 16377544461324) (lf 129757) (lf 129757))) (node (node (lf 4866635143709463558) (lf 215375) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8199099941) (lf 7190139271932952) (lf 8199099941) (lf 8199099941)) (node (lf 10890807817) (lf 8883531878035534) (lf 10890807817) (lf 10890807817)) (node (lf 60657319) (lf 11701385712654) (lf 60657319) (lf 60657319))) (node (node (lf 8138259) (lf 15419373043728) (lf 8138259) (lf 8138259)) (node (lf 25950507665) (lf 8739901728136222) (lf 25950507665) (lf 25950507665)) (node (lf 16383071587470) (lf 28366657586) (lf 16383071587470) (lf 16383071587470)) (node (lf 12955422593949744) (lf 26348673092) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 25677344399) (lf 13425310200886) (lf 25677344399) (lf 25677344399)) (node (lf 10985778093510680) (lf 8878991829134380) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 111315) (lf 12112897269768) (lf 111315) (lf 111315)) (node (lf 65922747) (lf 8175441552633898) (lf 65922747) (lf 65922747)))) (node (node (node (lf 5509489161) (lf 197927) (lf 16795500075088) (lf 5509489161)) (node (lf 14107828777) (lf 8738250581634064) (lf 14107828777) (lf 14107828777)) (node (lf 25954185889) (lf 7894518477127738) (lf 25954185889) (lf 25954185889)) (node (lf 58987) (lf 16791205077004) (lf 58987) (lf 58987))) (node (node (lf 6581132809) (lf 217441) (lf 6581132809) (lf 6581132809)) (node (lf 23801976485) (lf 7895338547451928) (lf 23801976485) (lf 23801976485)) (node (lf 31327621769) (lf 55394316) (lf 31327621769) (lf 31327621769)) (node (lf 17073763371208) (lf 8175850111400974) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 5047131659050690568) (lf 15419375140888) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8527424342803602) (lf 13216704912424) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040392721) (lf 27945641552) (lf 13040392721) (lf 13040392721)) (node (lf 34022484693) (lf 12116667949092) (lf 34022484693) (lf 34022484693))) (node (node (lf 59064985) (lf 13770118172736) (lf 59064985) (lf 59064985)) (node (lf 33470902937) (lf 7262022529488940) (lf 33470902937) (lf 33470902937)) (node (lf 31769177) (lf 18281953288) (lf 31769177) (lf 31769177)) (node (lf 65924799) (lf 7331017421516848) (lf 65924799) (lf 65924799))))) (node (node (node (node (lf 99975) (lf 199555) (lf 15966836652082) (lf 99975)) (node (lf 5263725831013024772) (lf 15420862808142) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17205419660442) (lf 13219120837678) (lf 17205419660442) (lf 17205419660442)) (node (lf 6237280849675981850) (lf 14312731057164) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 71179) (lf 213303) (lf 71179) (lf 71179)) (node (lf 31321313929) (lf 8740312165951504) (lf 31321313929) (lf 31321313929)) (node (lf 5840189336398889988) (lf 8880506341988416) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28627557) (lf 15970863194124) (lf 28627557) (lf 28627557))) (node (node (lf 12116140825736) (lf 205175) (lf 12116140825736) (lf 12116140825736)) (node (lf 14914706987) (lf 7893140329486366) (lf 14914706987) (lf 14914706987)) (node (lf 14649952781) (lf 14522669618212) (lf 14649952781) (lf 14649952781)) (node (lf 6561611424266754092) (lf 15964972306468) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 15482395) (lf 15419379335208) (lf 15482395) (lf 15482395)) (node (lf 15988453943) (lf 8879678487035944) (lf 15988453943) (lf 15988453943)) (node (lf 15421267873936) (lf 6905913366551560) (lf 15421267873936) (lf 15421267873936)) (node (lf 127609) (lf 6908253855309862) (lf 127609) (lf 127609)))) (node (node (node (lf 18106885) (lf 206093) (lf 16792278849592) (lf 18106885)) (node (lf 5299825684777029154) (lf 8736188997316624) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740691487) (lf 17347405463598) (lf 8740691487) (lf 8740691487)) (node (lf 24422989) (lf 12666410125324) (lf 24422989) (lf 24422989))) (node (node (lf 9434640309031940) (lf 206151) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 31586604683) (lf 6767239608948760) (lf 31586604683) (lf 31586604683)) (node (lf 5876288089845695494) (lf 8881881805275208) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 16798750967972) (lf 16376747580430) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 18977856170500) (lf 13422884311056) (lf 18977856170500) (lf 18977856170500)) (node (lf 17064495) (lf 8879264827995166) (lf 17064495) (lf 17064495)) (node (lf 6020685853485730830) (lf 28364560426) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 56881) (lf 15967656661048) (lf 56881) (lf 56881))) (node (node (lf 57750676) (lf 17343525746732) (lf 57750676) (lf 57750676)) (node (lf 8668436978558118) (lf 13766999694380) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600134121530564) (lf 6907425195051016) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17143959761080) (lf 8598065800838182) (lf 17143959761080) (lf 17143959761080)))) (node (node (node (lf 39657095) (lf 210207) (lf 8176268870715454) (lf 39657095)) (node (lf 6587436553) (lf 11839089432592) (lf 6587436553) (lf 6587436553)) (node (lf 13219823971486) (lf 8739767510407222) (lf 13219823971486) (lf 13219823971486)) (node (lf 115297) (lf 13079533868044) (lf 115297) (lf 115297))) (node (node (lf 27821153927) (lf 212309) (lf 27821153927) (lf 27821153927)) (node (lf 14645746219) (lf 6768201681630232) (lf 14645746219) (lf 14645746219)) (node (lf 5911824443228325896) (lf 8883534293954656) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31773257) (lf 6908250634084366) (lf 31773257) (lf 31773257))) (node (node (lf 48050839) (lf 17336668030480) (lf 48050839) (lf 48050839)) (node (lf 25816289424) (lf 8741138678726686) (lf 25816289424) (lf 25816289424)) (node (lf 21274189) (lf 28368230456) (lf 21274189) (lf 21274189)) (node (lf 64349875) (lf 31180511336) (lf 64349875) (lf 64349875))) (node (node (lf 13078217174158) (lf 15419383005238) (lf 13078217174158) (lf 13078217174158)) (node (lf 65368759) (lf 8879266707043372) (lf 65368759) (lf 65368759)) (node (lf 108231) (lf 12112909852680) (lf 108231) (lf 108231)) (node (lf 32828013) (lf 13491852310570) (lf 32828013) (lf 32828013)))) (node (node (node (lf 4758337232222555140) (lf 207143) (lf 16799526607980) (lf 4758337232222555140)) (node (lf 24874667685) (lf 7050087903559696) (lf 24874667685) (lf 24874667685)) (node (lf 25953923232) (lf 8739493169369146) (lf 25953923232) (lf 25953923232)) (node (lf 120549) (lf 13493731356684) (lf 120549) (lf 120549))) (node (node (lf 10876099081) (lf 204131) (lf 10876099081) (lf 10876099081)) (node (lf 45438116) (lf 8880638412233752) (lf 45438116) (lf 45438116)) (node (lf 8177644761352328) (lf 28366102540) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17073763356840) (lf 8177087061991438) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 24870465161) (lf 13423424854046) (lf 24870465161) (lf 24870465161)) (node (lf 47008405) (lf 17339889245224) (lf 47008405) (lf 47008405)) (node (lf 21271057) (lf 31999188076) (lf 21271057) (lf 21271057)) (node (lf 65399509) (lf 13078728570916) (lf 65399509) (lf 65399509))) (node (node (lf 25946305169) (lf 15418975371328) (lf 25946305169) (lf 25946305169)) (node (lf 8471737907) (lf 8880503657633836) (lf 8471737907) (lf 8471737907)) (node (lf 31765017) (lf 7331424369671176) (lf 31765017) (lf 31765017)) (node (lf 65662142) (lf 14317294483504) (lf 65662142) (lf 65662142)))))) (node (node (node (node (node (lf 9739) (lf 32830049) (lf 7331842055243824) (lf 9739)) (node (lf 18979) (lf 14045667956808) (lf 18979) (lf 18979)) (node (lf 8471209515) (lf 8740315924047916) (lf 8471209515) (lf 8471209515)) (node (lf 59093705) (lf 13487299397640) (lf 59093705) (lf 59093705))) (node (node (lf 27022135941) (lf 207147) (lf 27022135941) (lf 27022135941)) (node (lf 31319216807) (lf 7191375148781584) (lf 31319216807) (lf 31319216807)) (node (lf 36419) (lf 8741142436823098) (lf 36419) (lf 36419)) (node (lf 124647) (lf 25517651980) (lf 124647) (lf 124647))) (node (node (lf 9575653213214728) (lf 209257) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 14911036971) (lf 8881875362824216) (lf 14911036971) (lf 14911036971)) (node (lf 54368971) (lf 28374507532) (lf 54368971) (lf 54368971)) (node (lf 28087851) (lf 16374323271694) (lf 28087851) (lf 28087851))) (node (node (lf 24872563337) (lf 13770109259806) (lf 24872563337) (lf 24872563337)) (node (lf 64320149) (lf 7893828866436136) (lf 64320149) (lf 64320149)) (node (lf 30253883081) (lf 13487288883208) (lf 30253883081) (lf 30253883081)) (node (lf 31780407) (lf 16377276037156) (lf 31780407) (lf 31780407)))) (node (node (node (lf 6836920372497540) (lf 205711) (lf 14318368225336) (lf 6836920372497540)) (node (lf 30781297317) (lf 17345813477460) (lf 30781297317) (lf 30781297317)) (node (lf 21723960603692) (lf 17068231524398) (lf 21723960603692) (lf 21723960603692)) (node (lf 108235) (lf 19879962636) (lf 108235) (lf 108235))) (node (node (lf 40705675) (lf 198973) (lf 40705675) (lf 40705675)) (node (lf 8175442375036040) (lf 6766277536267288) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 30791801541) (lf 8740318608402496) (lf 30791801541) (lf 30791801541)) (node (lf 28625477) (lf 16798721298444) (lf 28625477) (lf 28625477))) (node (node (lf 4938833749578622995) (lf 221561) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 14914706959) (lf 13215362735134) (lf 14914706959) (lf 14914706959)) (node (lf 28105348805) (lf 14526159816742) (lf 28105348805) (lf 28105348805)) (node (lf 62772943) (lf 13491339560998) (lf 62772943) (lf 62772943))) (node (node (lf 41760403) (lf 13217241782307) (lf 41760403) (lf 41760403)) (node (lf 33200369331) (lf 8739765631359016) (lf 33200369331) (lf 33200369331)) (node (lf 108227) (lf 10188751906824) (lf 108227) (lf 108227)) (node (lf 31773241) (lf 12666679619622) (lf 31773241) (lf 31773241)))) (node (node (node (lf 51718789) (lf 216337) (lf 15969252575292) (lf 51718789)) (node (lf 12529537205382) (lf 8877338803584016) (lf 12529537205382) (lf 12529537205382)) (node (lf 11193036840655902) (lf 7894105623393334) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 66437853) (lf 15964957591564) (lf 66437853) (lf 66437853))) (node (node (lf 6316368399) (lf 221513) (lf 6316368399) (lf 6316368399)) (node (lf 8245948021818506) (lf 8878301950007320) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54365831) (lf 8881057708419148) (lf 54365831) (lf 54365831)) (node (lf 62771943) (lf 5992769758186510) (lf 62771943) (lf 62771943))) (node (node (lf 55915157) (lf 13425300239376) (lf 55915157) (lf 55915157)) (node (lf 17064489) (lf 7895064474849310) (lf 17064489) (lf 17064489)) (node (lf 32132931215) (lf 14526162438192) (lf 32132931215) (lf 32132931215)) (node (lf 55889) (lf 41998396) (lf 55889) (lf 55889))) (node (node (lf 10069198377858062) (lf 26894700590) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8739122713) (lf 17065547160620) (lf 8739122713) (lf 8739122713)) (node (lf 48729) (lf 7329775102217224) (lf 48729) (lf 48729)) (node (lf 129787) (lf 16789862930470) (lf 129787) (lf 129787)))) (node (node (node (lf 6977933276680327) (lf 220447) (lf 14319986188356) (lf 6977933276680327)) (node (lf 7663276581) (lf 8878300876265488) (lf 7663276581) (lf 7663276581)) (node (lf 8740696625) (lf 8881054755629110) (lf 8740696625) (lf 8740696625)) (node (lf 15491466895520) (lf 12668020744204) (lf 15491466895520) (lf 15491466895520))) (node (node (lf 14177456430730) (lf 217431) (lf 14177456430730) (lf 14177456430730)) (node (lf 8200149517) (lf 7894513913724952) (lf 8200149517) (lf 8200149517)) (node (lf 31327621831) (lf 28355622920) (lf 31327621831) (lf 31327621831)) (node (lf 33481412297) (lf 6697694155796494) (lf 33481412297) (lf 33481412297))) (node (node (lf 48049799) (lf 13425302336536) (lf 48049799) (lf 48049799)) (node (lf 10774259140674578) (lf 6767241756432424) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 25469519) (lf 31999188028) (lf 25469519) (lf 25469519)) (node (lf 13097123769017444) (lf 7329778860313636) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 59064991) (lf 13770116599866) (lf 59064991) (lf 59064991)) (node (lf 50688681) (lf 7894516598079532) (lf 50688681) (lf 50688681)) (node (lf 126615) (lf 7331012052807688) (lf 126615) (lf 126615)) (node (lf 34022746332) (lf 16790399776810) (lf 34022746332) (lf 34022746332))))) (node (node (node (node (lf 71301) (lf 32817729) (lf 8388197859500080) (lf 71301)) (node (lf 84643) (lf 17344194476104) (lf 84643) (lf 84643)) (node (lf 25684698795) (lf 8883527314632748) (lf 25684698795) (lf 25684698795)) (node (lf 56988313) (lf 8599298724896776) (lf 56988313) (lf 56988313))) (node (node (lf 27022144137) (lf 201009) (lf 27022144137) (lf 27022144137)) (node (lf 31319216805) (lf 7262018771392528) (lf 31319216805) (lf 31319216805)) (node (lf 100933) (lf 7261750335934528) (lf 100933) (lf 100933)) (node (lf 120515) (lf 28342284) (lf 120515) (lf 120515))) (node (node (lf 23798817423) (lf 205711) (lf 23798817423) (lf 23798817423)) (node (lf 8468585999) (lf 7048440515153950) (lf 8468585999) (lf 8468585999)) (node (lf 8247326714725514) (lf 14522663851022) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65918635) (lf 12664276283412) (lf 65918635) (lf 65918635))) (node (node (lf 7612490269928596) (lf 17068644167710) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 32797451412) (lf 7894103744345128) (lf 32797451412) (lf 32797451412)) (node (lf 28105347729) (lf 16373517916168) (lf 28105347729) (lf 28105347729)) (node (lf 65400551) (lf 8177090014781476) (lf 65400551) (lf 65400551)))) (node (node (node (lf 9703941) (lf 200969) (lf 7331430812122168) (lf 9703941)) (node (lf 60119717) (lf 17347424090208) (lf 60119717) (lf 60119717)) (node (lf 21732014455340) (lf 17069842143278) (lf 21732014455340) (lf 21732014455340)) (node (lf 104091) (lf 22858978316) (lf 104091) (lf 104091))) (node (node (lf 53302923) (lf 208189) (lf 53302923) (lf 53302923)) (node (lf 5370334616419582986) (lf 6063277284020248) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036632260609156) (lf 8883529998987328) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 26511909) (lf 11428945218574) (lf 26511909) (lf 26511909))) (node (node (lf 47001235) (lf 211867) (lf 47001235) (lf 47001235)) (node (lf 6589012521) (lf 6556821374921758) (lf 6589012521) (lf 6589012521)) (node (lf 29582531274) (lf 14523744937002) (lf 29582531274) (lf 29582531274)) (node (lf 56941) (lf 22858987562) (lf 56941) (lf 56941))) (node (node (lf 49100427) (lf 13770112929836) (lf 49100427) (lf 49100427)) (node (lf 24878337687) (lf 8881052876580904) (lf 24878337687) (lf 24878337687)) (node (lf 15727897109) (lf 12665894236168) (lf 15727897109) (lf 15727897109)) (node (lf 33484550841) (lf 8597653483974694) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 10228231) (lf 202005) (lf 16383181627452) (lf 10228231)) (node (lf 15829951136902) (lf 6555857423192080) (lf 15829951136902) (lf 15829951136902)) (node (lf 25954184863) (lf 7894517940256822) (lf 25954184863) (lf 25954184863)) (node (lf 113365) (lf 13078996995084) (lf 113365) (lf 113365))) (node (node (lf 10611334667) (lf 221517) (lf 10611334667) (lf 10611334667)) (node (lf 8200149547) (lf 17062862806040) (lf 8200149547) (lf 8200149547)) (node (lf 9816541705) (lf 8881057976854606) (lf 9816541705) (lf 9816541705)) (node (lf 64872167) (lf 6696457205206030) (lf 64872167) (lf 64872167))) (node (node (lf 77335) (lf 13770105589776) (lf 77335) (lf 77335)) (node (lf 25950509737) (lf 8739764289181726) (lf 25950509737) (lf 25950509737)) (node (lf 14321487285390) (lf 16795918460976) (lf 14321487285390) (lf 14321487285390)) (node (lf 53809) (lf 16793095694398) (lf 53809) (lf 53809))) (node (node (lf 21650812559) (lf 33337176110) (lf 21650812559) (lf 21650812559)) (node (lf 16255315481) (lf 7190141956287532) (lf 16255315481) (lf 16255315481)) (node (lf 42567) (lf 11700580406280) (lf 42567) (lf 42567)) (node (lf 128755) (lf 8597104265027626) (lf 128755) (lf 128755)))) (node (node (node (lf 3359904261) (lf 204069) (lf 15970864255056) (lf 3359904261)) (node (lf 14107824677) (lf 17061789064208) (lf 14107824677) (lf 14107824677)) (node (lf 17070641) (lf 7050093540704314) (lf 17070641) (lf 17070641)) (node (lf 52837) (lf 15966568210444) (lf 52837) (lf 52837))) (node (node (lf 2285640201) (lf 211297) (lf 2285640201) (lf 2285640201)) (node (lf 14645746213) (lf 7895063669542936) (lf 14645746213) (lf 14645746213)) (node (lf 31329718981) (lf 14311929716744) (lf 31329718981) (lf 31329718981)) (node (lf 33481411241) (lf 19087259662) (lf 33481411241) (lf 33481411241))) (node (node (lf 9855475836790792) (lf 14182424550424) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 63794867) (lf 7893141671663656) (lf 63794867) (lf 63794867)) (node (lf 21273161) (lf 15971289976900) (lf 21273161) (lf 21273161)) (node (lf 33484564181) (lf 11704351085604) (lf 33484564181) (lf 33484564181))) (node (node (lf 30249665183) (lf 17068651507770) (lf 30249665183) (lf 30249665183)) (node (lf 65368745) (lf 7895066353897516) (lf 65368745) (lf 65368745)) (node (lf 23374409) (lf 13487288907784) (lf 23374409) (lf 23374409)) (node (lf 34022746332) (lf 8600952555753514) (lf 34022746332) (lf 34022746332))))) (node (node (node (node (lf 71303) (lf 49729) (lf 16791205107760) (lf 71303)) (node (lf 84517) (lf 17069861826636) (lf 84517) (lf 84517)) (node (lf 13081846043802) (lf 15417615608878) (lf 13081846043802) (lf 13081846043802)) (node (lf 47691) (lf 11426502024204) (lf 47691) (lf 47691))) (node (node (lf 7048439726935172) (lf 205107) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 24876765833) (lf 8739899849088016) (lf 24876765833) (lf 24876765833)) (node (lf 13578312261) (lf 7473131447949376) (lf 13578312261) (lf 13578312261)) (node (lf 100003) (lf 25529711628) (lf 100003) (lf 100003))) (node (node (lf 28093784713) (lf 202101) (lf 28093784713) (lf 28093784713)) (node (lf 6319525391) (lf 11840968480798) (lf 6319525391) (lf 6319525391)) (node (lf 10891856397) (lf 28364587050) (lf 10891856397) (lf 10891856397)) (node (lf 32823885) (lf 22053681188) (lf 32823885) (lf 32823885))) (node (node (lf 79387) (lf 13770111881256) (lf 79387) (lf 79387)) (node (lf 8470687283) (lf 7472303592996904) (lf 8470687283) (lf 8470687283)) (node (lf 14390073069712) (lf 6483700898339848) (lf 14390073069712) (lf 14390073069712)) (node (lf 126695) (lf 6486041387098150) (lf 126695) (lf 126695)))) (node (node (node (lf 18094597) (lf 198925) (lf 8177092699136056) (lf 18094597)) (node (lf 7394315783) (lf 5921439209238544) (lf 7394315783) (lf 7394315783)) (node (lf 8740697631) (lf 15421642156078) (lf 8740697631) (lf 8740697631)) (node (lf 25475669) (lf 41998348) (lf 25475669) (lf 25475669))) (node (node (lf 10346570253) (lf 202053) (lf 10346570253) (lf 10346570253)) (node (lf 5372024291182003210) (lf 8737289582694424) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 19172871) (lf 7895894745720904) (lf 19172871) (lf 19172871)) (node (lf 64342725) (lf 14315163262990) (lf 64342725) (lf 64342725))) (node (node (lf 11415071237) (lf 10877022256144) (lf 11415071237) (lf 11415071237)) (node (lf 6589010449) (lf 8878989950086174) (lf 6589010449) (lf 6589010449)) (node (lf 6020685853485732934) (lf 14526160865322) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29151825) (lf 24738035768) (lf 29151825) (lf 29151825))) (node (node (lf 29569922196) (lf 15416291016748) (lf 29569922196) (lf 29569922196)) (node (lf 25683644055) (lf 12530044394540) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523092) (lf 15964429144072) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17144231342264) (lf 22308485158) (lf 17144231342264) (lf 17144231342264)))) (node (node (node (lf 39654023) (lf 214297) (lf 31972710460) (lf 39654023)) (node (lf 5513169417) (lf 7892863572529168) (lf 5513169417) (lf 5513169417)) (node (lf 50165431) (lf 7895067696074806) (lf 50165431) (lf 50165431)) (node (lf 49759) (lf 12117457523724) (lf 49759) (lf 49759))) (node (node (lf 21378702987) (lf 216399) (lf 21378702987) (lf 21378702987)) (node (lf 6051088909) (lf 7893826718952472) (lf 6051088909) (lf 6051088909)) (node (lf 14112033289) (lf 8741145926484052) (lf 14112033289) (lf 14112033289)) (node (lf 8671741968485542) (lf 7330050785432590) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14433815) (lf 17061789074960) (lf 14433815) (lf 14433815)) (node (lf 25816291496) (lf 8880639217540126) (lf 25816291496) (lf 25816291496)) (node (lf 107089) (lf 16795918985266) (lf 107089) (lf 107089)) (node (lf 124531) (lf 15970877886544) (lf 124531) (lf 124531))) (node (node (lf 11016497343630) (lf 13426115510326) (lf 11016497343630) (lf 11016497343630)) (node (lf 50688695) (lf 6768204365984812) (lf 50688695) (lf 50688695)) (node (lf 111303) (lf 6908249828777992) (lf 111303) (lf 111303)) (node (lf 65918651) (lf 12667229073450) (lf 65918651) (lf 65918651)))) (node (node (node (lf 9804456457) (lf 200999) (lf 16386402867304) (lf 9804456457)) (node (lf 14105727497) (lf 8878988071037968) (lf 14105727497) (lf 14105727497)) (node (lf 25954181793) (lf 8738943413551162) (lf 25954181793) (lf 25954181793)) (node (lf 58947) (lf 23906509836) (lf 58947) (lf 58947))) (node (node (lf 10876100105) (lf 220075) (lf 10876100105) (lf 10876100105)) (node (lf 23667758244) (lf 8739763483875352) (lf 23667758244) (lf 23667758244)) (node (lf 8177645701663940) (lf 28362950668) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17073763371176) (lf 13075787840526) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 9857679021583368) (lf 17068642594840) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 48588453) (lf 13766462823464) (lf 48588453) (lf 48588453)) (node (lf 21273105) (lf 28374521936) (lf 21273105) (lf 21273105)) (node (lf 66450165) (lf 12254094320676) (lf 66450165) (lf 66450165))) (node (node (lf 50676369) (lf 14044996081728) (lf 50676369) (lf 50676369)) (node (lf 33468797593) (lf 7473128763594796) (lf 33468797593) (lf 33468797593)) (node (lf 25473561) (lf 16373517940744) (lf 25473561) (lf 25473561)) (node (lf 65920703) (lf 8175442357940272) (lf 65920703) (lf 65920703))))) (node (node (node (node (lf 75403) (lf 199939) (lf 23919097906) (lf 75403)) (node (lf 10280713976038404) (lf 17070130262094) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17205014647962) (lf 13768878748718) (lf 17205014647962) (lf 17205014647962)) (node (lf 113363) (lf 19087236108) (lf 113363) (lf 113363))) (node (node (lf 3938827) (lf 214327) (lf 3938827) (lf 3938827)) (node (lf 6486041818646664) (lf 8881049655355408) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 5840189336935760900) (lf 7895481355115584) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30724709) (lf 27945639948) (lf 30724709) (lf 30724709))) (node (node (lf 14315164081288) (lf 211321) (lf 14315164081288) (lf 14315164081288)) (node (lf 14910510607) (lf 8737565265909790) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113540) (lf 28362962980) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 122479) (lf 22053705764) (lf 122479) (lf 122479))) (node (node (lf 81563) (lf 17339899508776) (lf 81563) (lf 81563)) (node (lf 5588619561984091158) (lf 7895065817026600) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 43603) (lf 7328125834763272) (lf 43603) (lf 43603)) (node (lf 31780457) (lf 7330466323521574) (lf 31780457) (lf 31780457)))) (node (node (node (lf 39129733) (lf 208141) (lf 14319173532732) (lf 39129733)) (node (lf 5299825134215644166) (lf 8876926486720528) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471211567) (lf 17350626701358) (lf 8471211567) (lf 8471211567)) (node (lf 32815701) (lf 22027454476) (lf 32815701) (lf 32815701))) (node (node (lf 9434640309819908) (lf 211273) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 31590274699) (lf 7048714587756568) (lf 31590274699) (lf 31590274699)) (node (lf 54366919) (lf 8883531072729160) (lf 54366919) (lf 54366919)) (node (lf 118375) (lf 11289068849166) (lf 118375) (lf 118375))) (node (node (lf 76435) (lf 19344940048) (lf 76435) (lf 76435)) (node (lf 12869137) (lf 7472302250819614) (lf 12869137) (lf 12869137)) (node (lf 32132931275) (lf 16795916888106) (lf 32132931275) (lf 32132931275)) (node (lf 29139505) (lf 24738060344) (lf 29139505) (lf 29139505))) (node (node (lf 57753748) (lf 25007256622) (lf 57753748) (lf 57753748)) (node (lf 8668436978558102) (lf 14041878649900) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 7755433910044820) (lf 7329637663262728) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128635) (lf 7331840713066534) (lf 128635) (lf 128635)))) (node (node (node (lf 43851399) (lf 213279) (lf 8177093504442430) (lf 43851399)) (node (lf 14105727527) (lf 6767238535206928) (lf 14105727527) (lf 14105727527)) (node (lf 98881) (lf 8880504999811126) (lf 98881) (lf 98881)) (node (lf 12391577405141072) (lf 14316489167884) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27824824975) (lf 217429) (lf 27824824975) (lf 27824824975)) (node (lf 14641550861) (lf 7894101596861464) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877872648) (lf 28355598344) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31773225) (lf 7330463102296078) (lf 31773225) (lf 31773225))) (node (node (lf 41758355) (lf 17343518406672) (lf 41758355) (lf 41758355)) (node (lf 13217941246096) (lf 8881876168130590) (lf 13217941246096) (lf 13217941246096)) (node (lf 10892384785) (lf 16795920558136) (lf 10892384785) (lf 10892384785)) (node (lf 8813030826419378) (lf 16798732839016) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 13078081645710) (lf 17068650459190) (lf 13078081645710) (lf 13078081645710)) (node (lf 33470902967) (lf 7050091661656108) (lf 33470902967) (lf 33470902967)) (node (lf 126675) (lf 8385993467518984) (lf 126675) (lf 126675)) (node (lf 32827965) (lf 14316489177130) (lf 32827965) (lf 32827965)))) (node (node (node (lf 4758337233296296964) (lf 208167) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 22726658697) (lf 7472300371771408) (lf 22726658697) (lf 22726658697)) (node (lf 25953919136) (lf 8880230658773050) (lf 25953919136) (lf 25953919136)) (node (lf 124645) (lf 14318368223244) (lf 124645) (lf 124645))) (node (node (lf 10884489741) (lf 207203) (lf 10884489741) (lf 10884489741)) (node (lf 46226084) (lf 7895888303269912) (lf 46226084) (lf 46226084)) (node (lf 8177645701663880) (lf 28366627852) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17073762832552) (lf 14312738430990) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 21649238665) (lf 26213899294) (lf 21649238665) (lf 21649238665)) (node (lf 64317093) (lf 6556822717099048) (lf 64317093) (lf 64317093)) (node (lf 25469457) (lf 32804497516) (lf 25469457) (lf 25469457)) (node (lf 66448085) (lf 13491047004196) (lf 66448085) (lf 66448085))) (node (node (lf 30241272465) (lf 15419385626688) (lf 30241272465) (lf 30241272465)) (node (lf 8471737899) (lf 7895478670761004) (lf 8471737899) (lf 8471737899)) (node (lf 59093717) (lf 8175849306094600) (lf 59093717) (lf 59093717)) (node (lf 65658046) (lf 15966568216624) (lf 65658046) (lf 65658046)))))) (node (node (node (node (node (lf 34315) (lf 32830017) (lf 13492668106800) (lf 34315)) (node (lf 20003) (lf 14183106911304) (lf 20003) (lf 20003)) (node (lf 16524273195) (lf 8881053413451820) (lf 16524273195) (lf 16524273195)) (node (lf 65389273) (lf 8177086256685064) (lf 65389273) (lf 65389273))) (node (node (lf 22722978441) (lf 216367) (lf 22722978441) (lf 22722978441)) (node (lf 31321313959) (lf 7895062595801104) (lf 31321313959) (lf 31321313959)) (node (lf 101059) (lf 8881879926227002) (lf 101059) (lf 101059)) (node (lf 118467) (lf 26324531212) (lf 118467) (lf 118467))) (node (node (lf 21647138441) (lf 203117) (lf 21647138441) (lf 21647138441)) (node (lf 8468586023) (lf 8883524630278168) (lf 8468586023) (lf 8468586023)) (node (lf 61709003) (lf 31193878540) (lf 61709003) (lf 61709003)) (node (lf 65920747) (lf 14315164835860) (lf 65920747) (lf 65920747))) (node (node (lf 29167530633) (lf 14182426123294) (lf 29167530633) (lf 29167530633)) (node (lf 64309909) (lf 8738253802859560) (lf 64309909) (lf 64309909)) (node (lf 28105872017) (lf 14311925749768) (lf 28105872017) (lf 28105872017)) (node (lf 13167217500277814) (lf 7331428127767588) (lf 13167217500277814) (lf 13167217500277814)))) (node (node (node (lf 68101) (lf 206083) (lf 15967641958456) (lf 68101)) (node (lf 44386949) (lf 17072537792608) (lf 44386949) (lf 44386949)) (node (lf 11126791401141292) (lf 17343110479918) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 128723) (lf 19892545548) (lf 128723) (lf 128723))) (node (node (lf 44899979) (lf 203069) (lf 44899979) (lf 44899979)) (node (lf 8175442375035016) (lf 7892177451498520) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8036632798268098) (lf 8881056097806400) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625445) (lf 31972710412) (lf 28625445) (lf 28625445))) (node (node (lf 39660179) (lf 199555) (lf 39660179) (lf 39660179)) (node (lf 5444222897855681550) (lf 15414394379294) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15146256012484) (lf 28363511846) (lf 15146256012484) (lf 15146256012484)) (node (lf 62770895) (lf 14315973287974) (lf 62770895) (lf 62770895))) (node (node (lf 41760395) (lf 13217267744812) (lf 41760395) (lf 41760395)) (node (lf 25684176551) (lf 8880503120762920) (lf 25684176551) (lf 25684176551)) (node (lf 124627) (lf 7328538151626760) (lf 124627) (lf 124627)) (node (lf 6777679273082794040) (lf 7331016079339558) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 51726981) (lf 220433) (lf 26335021116) (lf 51726981)) (node (lf 15829951401634) (lf 6063276210278416) (lf 15829951401634) (lf 15829951401634)) (node (lf 25954186935) (lf 8738530559816758) (lf 25954186935) (lf 25954186935)) (node (lf 115421) (lf 22040037388) (lf 115421) (lf 115421))) (node (node (lf 10611335695) (lf 211277) (lf 10611335695) (lf 10611335695)) (node (lf 16105366963338) (lf 13214557428760) (lf 16105366963338) (lf 16105366963338)) (node (lf 8106588688450694) (lf 8741144852742220) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64869095) (lf 6274244736994318) (lf 64869095) (lf 64869095))) (node (node (lf 55915157) (lf 13213484482576) (lf 55915157) (lf 55915157)) (node (lf 12866065) (lf 8739489411272734) (lf 12866065) (lf 12866065)) (node (lf 32132404935) (lf 14527773057072) (lf 32132404935) (lf 32132404935)) (node (lf 55857) (lf 14319194513470) (lf 55857) (lf 55857))) (node (node (lf 10069198377856014) (lf 27431573550) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16257413687) (lf 17340426116140) (lf 16257413687) (lf 16257413687)) (node (lf 45639) (lf 8174200038640648) (lf 45639) (lf 45639)) (node (lf 66451187) (lf 6486041923969066) (lf 66451187) (lf 66451187)))) (node (node (node (lf 70153) (lf 198949) (lf 8388200543854660) (lf 70153)) (node (lf 6587435529) (lf 12801165253648) (lf 6587435529) (lf 6587435529)) (node (lf 17071673) (lf 8741141899952182) (lf 17071673) (lf 17071673)) (node (lf 30256771232) (lf 23638073356) (lf 30256771232) (lf 30256771232))) (node (node (lf 14177456430726) (lf 212315) (lf 14177456430726) (lf 14177456430726)) (node (lf 14645748269) (lf 8738938850148376) (lf 14645748269) (lf 14645748269)) (node (lf 29180138181) (lf 14526151952392) (lf 29180138181) (lf 29180138181)) (node (lf 33481412265) (lf 6908800389902350) (lf 33481412265) (lf 33481412265))) (node (node (lf 6414433838244998) (lf 13426107645976) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10774259677545490) (lf 7048716735240232) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 13040393745) (lf 32804497468) (lf 13040393745) (lf 13040393745)) (node (lf 13096848487663700) (lf 6204153822991396) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 21650813585) (lf 14044994508858) (lf 21650813585) (lf 21650813585)) (node (lf 50688665) (lf 8738941534502956) (lf 50688665) (lf 50688665)) (node (lf 16934037458070) (lf 8175436989231112) (lf 16934037458070) (lf 16934037458070)) (node (lf 66450676) (lf 13079545936938) (lf 66450676) (lf 66450676))))) (node (node (node (node (lf 75397) (lf 62049) (lf 15966569287728) (lf 75397)) (node (lf 85667) (lf 17344202864712) (lf 85667) (lf 85667)) (node (lf 25684694683) (lf 12806265531438) (lf 25684694683) (lf 25684694683)) (node (lf 65385113) (lf 15961200578568) (lf 65385113) (lf 65385113))) (node (node (lf 5921439234722948) (lf 197939) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 24874666633) (lf 7895337473710096) (lf 24874666633) (lf 24874666633)) (node (lf 11428729413) (lf 7895069038252096) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 31972685836) (lf 120483) (lf 120483))) (node (node (lf 28093784719) (lf 216433) (lf 28093784719) (lf 28093784719)) (node (lf 14914708015) (lf 7892865451577374) (lf 14914708015) (lf 14914708015)) (node (lf 105037) (lf 28357195790) (lf 105037) (lf 105037)) (node (lf 61707947) (lf 19892566036) (lf 61707947) (lf 61707947))) (node (node (lf 7612489329617032) (lf 17339227109406) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 32795871380) (lf 8879266170172456) (lf 32795871380) (lf 32795871380)) (node (lf 30253882001) (lf 11014210853896) (lf 30253882001) (lf 30253882001)) (node (lf 65400503) (lf 14315691221028) (lf 65400503) (lf 65400503)))) (node (node (node (lf 18092549) (lf 206089) (lf 7331843128985656) (lf 18092549)) (node (lf 8033879178167428) (lf 17350626701347) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 97855) (lf 15420836846638) (lf 97855) (lf 97855)) (node (lf 128667) (lf 41973772) (lf 128667) (lf 128667))) (node (node (lf 13904191757451) (lf 197951) (lf 13904191757451) (lf 13904191757451)) (node (lf 5372024291182269986) (lf 11565285265432) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632797480068) (lf 7262026287585352) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 12665895809038) (lf 64344805) (lf 64344805))) (node (node (lf 7400970914441363) (lf 209281) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 6589012497) (lf 6767927609027614) (lf 6589012497) (lf 6589012497)) (node (lf 29581743300) (lf 14524550246442) (lf 29581743300) (lf 29581743300)) (node (lf 29153873) (lf 22859012138) (lf 29153873) (lf 29153873))) (node (node (lf 42284693) (lf 14041901471788) (lf 42284693) (lf 42284693)) (node (lf 25683650215) (lf 8741140020903976) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 21510518792) (lf 15725791765) (lf 15725791765)) (node (lf 33481405113) (lf 13078997006374) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 10231303) (lf 205077) (lf 31166877756) (lf 10231303)) (node (lf 86569) (lf 6766963657297936) (lf 86569) (lf 86569)) (node (lf 50691767) (lf 8738942876680246) (lf 50691767) (lf 50691767)) (node (lf 66435789) (lf 14315952294924) (lf 66435789) (lf 66435789))) (node (node (lf 10611334663) (lf 210255) (lf 10611334663) (lf 10611334663)) (node (lf 6588487181) (lf 17337741761560) (lf 6588487181) (lf 6588487181)) (node (lf 14112034313) (lf 8741145121177678) (lf 14112034313) (lf 14112034313)) (node (lf 62770855) (lf 7329775907523598) (lf 62770855) (lf 62770855))) (node (node (lf 8139287) (lf 15415078076432) (lf 8139287) (lf 8139287)) (node (lf 23801975441) (lf 8880501778585630) (lf 23801975441) (lf 23801975441)) (node (lf 16383207117966) (lf 28366633010) (lf 16383207117966) (lf 16383207117966)) (node (lf 27566641) (lf 14319999819844) (lf 27566641) (lf 27566641))) (node (node (lf 25677872791) (lf 33865660462) (lf 25677872791) (lf 25677872791)) (node (lf 8739115545) (lf 7893829403307052) (lf 8739115545) (lf 8739115545)) (node (lf 36375) (lf 7330049980126216) (lf 36375) (lf 36375)) (node (lf 128747) (lf 12254912209962) (lf 128747) (lf 128747)))) (node (node (node (lf 5509485061) (lf 207141) (lf 8389851421921360) (lf 5509485061)) (node (lf 14103628297) (lf 17336668019728) (lf 14103628297) (lf 14103628297)) (node (lf 17068593) (lf 7190831030108218) (lf 17068593) (lf 17068593)) (node (lf 54885) (lf 23650656268) (lf 54885) (lf 54885))) (node (node (lf 6581132813) (lf 213345) (lf 6581132813) (lf 6581132813)) (node (lf 14641547789) (lf 8739488605966360) (lf 14641547789) (lf 14641547789)) (node (lf 31325522569) (lf 28355647496) (lf 31325522569) (lf 31325522569)) (node (lf 31332864681) (lf 16374323247118) (lf 31332864681) (lf 31332864681))) (node (node (lf 9857674860046344) (lf 14594741413912) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49112723) (lf 8737566608087080) (lf 49112723) (lf 49112723)) (node (lf 10891858449) (lf 28371376196) (lf 10891858449) (lf 10891858449)) (node (lf 65399539) (lf 12116655366180) (lf 65399539) (lf 65399539))) (node (node (lf 42283665) (lf 17342315427898) (lf 42283665) (lf 42283665)) (node (lf 65368729) (lf 8739491290320940) (lf 65368729) (lf 65368729)) (node (lf 31765077) (lf 14311925774344) (lf 31765077) (lf 31765077)) (node (lf 66447580) (lf 16790399801386) (lf 66447580) (lf 66447580))))) (node (node (node (node (lf 75399) (lf 26404953571392) (lf 12668302815282) (lf 75399)) (node (lf 10276865685341188) (lf 17344739735628) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17205419664554) (lf 17066889341998) (lf 17205419664554) (lf 17205419664554)) (node (lf 47643) (lf 12113699413004) (lf 47643) (lf 47643))) (node (node (lf 7048439728771718) (lf 208179) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31321318057) (lf 8880637338491920) (lf 31321318057) (lf 31321318057)) (node (lf 11428727301) (lf 7895343916161088) (lf 11428727301) (lf 11428727301)) (node (lf 8530729332999330) (lf 14319978842124) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 28097979017) (lf 205173) (lf 28097979017) (lf 28097979017)) (node (lf 14910510631) (lf 6767240414255134) (lf 14910510631) (lf 14910510631)) (node (lf 14651005453) (lf 28371402820) (lf 14651005453) (lf 14651005453)) (node (lf 32823853) (lf 13078754262052) (lf 32823853) (lf 32823853))) (node (node (lf 8140307) (lf 14182428744744) (lf 8140307) (lf 8140307)) (node (lf 7664854567) (lf 7894516061208616) (lf 7664854567) (lf 7664854567)) (node (lf 15421268400272) (lf 9776435043336) (lf 15421268400272) (lf 15421268400272)) (node (lf 126647) (lf 12116923801638) (lf 126647) (lf 126647)))) (node (node (node (lf 9710085) (lf 199949) (lf 14318375575608) (lf 9710085)) (node (lf 13838868007) (lf 7188076613873680) (lf 13838868007) (lf 13838868007)) (node (lf 8740695599) (lf 17345794844718) (lf 8740695599) (lf 8740695599)) (node (lf 25475661) (lf 11704333781004) (lf 25475661) (lf 25475661))) (node (node (lf 9432437527680004) (lf 206149) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 25144153739) (lf 8878027072098328) (lf 25144153739) (lf 25144153739)) (node (lf 27041351) (lf 8881057171548232) (lf 27041351) (lf 27041351)) (node (lf 64342693) (lf 15964430716942) (lf 64342693) (lf 64342693))) (node (node (lf 18969802318852) (lf 13421542128656) (lf 18969802318852) (lf 18969802318852)) (node (lf 12869161) (lf 6768202486936606) (lf 12869161) (lf 12869161)) (node (lf 6020121941324106766) (lf 14527771484202) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29151793) (lf 13493755480120) (lf 29151793) (lf 29151793))) (node (node (lf 29569922196) (lf 15419380383788) (lf 29569922196) (lf 29569922196)) (node (lf 33201942183) (lf 12804923350060) (lf 33201942183) (lf 33201942183)) (node (lf 6128982939130169364) (lf 6203737748031496) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8777846451450040) (lf 16377544472614) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 43848327) (lf 217369) (lf 32779589692) (lf 43848327)) (node (lf 14103629349) (lf 8737288508952592) (lf 14103629349) (lf 14103629349)) (node (lf 50165407) (lf 8739492632498230) (lf 50165407) (lf 50165407)) (node (lf 48719) (lf 12667215434764) (lf 48719) (lf 48719))) (node (node (lf 27821153931) (lf 221519) (lf 27821153931) (lf 27821153931)) (node (lf 14641550885) (lf 8738251655375896) (lf 14641550885) (lf 14641550885)) (node (lf 14114132489) (lf 8881883415887956) (lf 14114132489) (lf 14114132489)) (node (lf 119401) (lf 12113702576142) (lf 119401) (lf 119401))) (node (node (lf 41759383) (lf 17068640497680) (lf 41759383) (lf 41759383)) (node (lf 23801712784) (lf 7895889108576286) (lf 23801712784) (lf 23801712784)) (node (lf 10892384841) (lf 28368205880) (lf 10892384841) (lf 10892384841)) (node (lf 31255155) (lf 27959285840) (lf 31255155) (lf 31255155))) (node (node (lf 13078217176214) (lf 14182432414774) (lf 13078217176214) (lf 13078217176214)) (node (lf 48590505) (lf 7894104281216044) (lf 48590505) (lf 48590505)) (node (lf 126681) (lf 7330462296989704) (lf 126681) (lf 126681)) (node (lf 129661) (lf 8597654020845610) (lf 129661) (lf 129661)))) (node (node (node (lf 9808650761) (lf 202023) (lf 16798721300584) (lf 9808650761)) (node (lf 14107824649) (lf 7894100523119632) (lf 14107824649) (lf 14107824649)) (node (lf 25952608929) (lf 8879680902955066) (lf 25952608929) (lf 25952608929)) (node (lf 6381115388755739682) (lf 14317562913804) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10884489743) (lf 221537) (lf 10884489743) (lf 10884489743)) (node (lf 23667758244) (lf 8880500973279256) (lf 23667758244) (lf 23667758244)) (node (lf 7614145052117128) (lf 28363475980) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16042568028328) (lf 8386956345506830) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9857679021582344) (lf 17343520503832) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 48588437) (lf 15415736556584) (lf 48588437) (lf 48588437)) (node (lf 25469513) (lf 31193880680) (lf 25469513) (lf 25469513)) (node (lf 33484557013) (lf 12666411184164) (lf 33484557013) (lf 33484557013))) (node (node (lf 59064977) (lf 14182435036224) (lf 59064977) (lf 59064977)) (node (lf 8738943295639704) (lf 7895341231806508) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 31765065) (lf 16785836374024) (lf 31765065) (lf 31765065)) (node (lf 64872127) (lf 12668034379824) (lf 64872127) (lf 64872127))))) (node (node (node (node (lf 83595) (lf 201607) (lf 13080619678770) (lf 83595)) (node (lf 10280714512909316) (lf 17345008171086) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740173357) (lf 15418152481838) (lf 8740173357) (lf 8740173357)) (node (lf 113355) (lf 16374323223564) (lf 113355) (lf 113355))) (node (node (lf 11278859) (lf 219447) (lf 11278859) (lf 11278859)) (node (lf 8175442375036068) (lf 8741136799678480) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 28642218693) (lf 8739906291539008) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 16383181627404) (lf 27576901) (lf 27576901))) (node (node (lf 14317311564936) (lf 213369) (lf 14317311564936) (lf 14317311564936)) (node (lf 8468057615) (lf 8878302755313694) (lf 8468057615) (lf 8468057615)) (node (lf 5984585725245949964) (lf 28362987556) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29152847) (lf 12666705834022) (lf 29152847) (lf 29152847))) (node (node (lf 79507) (lf 17343524698152) (lf 79507) (lf 79507)) (node (lf 5588619561984085014) (lf 8739490753450024) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42563) (lf 8172550771186696) (lf 42563) (lf 42563)) (node (lf 31779433) (lf 8174891259944998) (lf 31779433) (lf 31779433)))) (node (node (node (lf 43324037) (lf 197903) (lf 25529711676) (lf 43324037)) (node (lf 5299825683971458054) (lf 5921851526102032) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471211551) (lf 6768205708162102) (lf 8471211551) (lf 8471211551)) (node (lf 32815693) (lf 13078728558604) (lf 32815693) (lf 32815693))) (node (node (lf 73231) (lf 213321) (lf 73231) (lf 73231)) (node (lf 12804953031818) (lf 7470927055968280) (lf 12804953031818) (lf 12804953031818)) (node (lf 60658375) (lf 7895482965728332) (lf 60658375) (lf 60658375)) (node (lf 29151847) (lf 6907426000357390) (lf 29151847) (lf 29151847))) (node (node (lf 55913107) (lf 26210229264) (lf 55913107) (lf 55913107)) (node (lf 17064493) (lf 7894514719031326) (lf 17064493) (lf 17064493)) (node (lf 28105873039) (lf 14523746509872) (lf 28105873039) (lf 28105873039)) (node (lf 55913) (lf 16379973524536) (lf 55913) (lf 55913))) (node (node (lf 81439) (lf 24982090798) (lf 81439) (lf 81439)) (node (lf 8668024526163094) (lf 14179318127660) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600134121530516) (lf 6203875186985992) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32831035) (lf 8177090283216934) (lf 32831035) (lf 32831035)))) (node (node (node (lf 52240007) (lf 215327) (lf 14319180881982) (lf 52240007)) (node (lf 7661178377) (lf 7048713514014736) (lf 7661178377) (lf 7661178377)) (node (lf 8740698681) (lf 7895480012938294) (lf 8740698681) (lf 8740698681)) (node (lf 30257029793) (lf 15965762901004) (lf 30257029793) (lf 30257029793))) (node (node (lf 10877042234502) (lf 221525) (lf 10877042234502) (lf 10877042234502)) (node (lf 8200149541) (lf 8738526533284888) (lf 8200149541) (lf 8200149541)) (node (lf 5912387943877871624) (lf 28361953288) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27562537) (lf 12113715159054) (lf 27562537) (lf 27562537))) (node (node (lf 48049811) (lf 13421544225816) (lf 48049811) (lf 48049811)) (node (lf 91699) (lf 8883525435584542) (lf 91699) (lf 91699)) (node (lf 13040393801) (lf 28371355708) (lf 13040393801) (lf 13040393801)) (node (lf 125557) (lf 32791128172) (lf 125557) (lf 125557))) (node (node (lf 42286745) (lf 17343528368182) (lf 42286745) (lf 42286745)) (node (lf 24878338713) (lf 7190829151060012) (lf 24878338713) (lf 24878338713)) (node (lf 108183) (lf 7330599735944200) (lf 108183) (lf 108183)) (node (lf 32823869) (lf 15965762910250) (lf 32823869) (lf 32823869)))) (node (node (node (lf 22720877191) (lf 197931) (lf 22720877191) (lf 22720877191)) (node (lf 31317118629) (lf 7894512839983120) (lf 31317118629) (lf 31317118629)) (node (lf 13288408703136) (lf 8880505536682042) (lf 13288408703136) (lf 13288408703136)) (node (lf 117443) (lf 15967641956364) (lf 117443) (lf 117443))) (node (node (lf 10884489737) (lf 209251) (lf 10884489737) (lf 10884489737)) (node (lf 6589011495) (lf 8740313239693336) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701662856) (lf 28368203788) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 120427) (lf 8388193296097294) (lf 120427) (lf 120427))) (node (node (lf 24872563349) (lf 13425303909406) (lf 24872563349) (lf 24872563349)) (node (lf 64317077) (lf 6767928951204904) (lf 64317077) (lf 64317077)) (node (lf 28105874121) (lf 9776422983688) (lf 28105874121) (lf 28105874121)) (node (lf 64342741) (lf 14315683870756) (lf 64342741) (lf 64342741))) (node (node (lf 30249665177) (lf 17068653080640) (lf 30249665177) (lf 30249665177)) (node (lf 8202774059) (lf 8739903607184428) (lf 8202774059) (lf 8202774059)) (node (lf 56994505) (lf 13074982534152) (lf 56994505) (lf 56994505)) (node (lf 64609470) (lf 23650662448) (lf 64609470) (lf 64609470)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e79bbe44a845e33c8cf612386d2160512b005801a1248d0616151231fe9bdd40fdbbe3ac8cea3b3911e40dd24e489472b1e39b4e1b3857a13c9632700872a7068b5e5fa9bdd1cac78e6d386ce0139bca1be9b0e6ef9bde09187f61ca88be1b0911e40d914a870884915ec57a6f74ceb09186c127fc6264489b9d15ec57a6fda1aa70689fe1fd86fa6ef49ff1b3857a33a9b9e86a9c1a86b9b8a1b3804e6f2857a6fd873286a9c1a35b840e1e39b4e106801a053845e6ce849e14686fa0279c0e6ef89fe091903d412d04a44a61af106857e85386fa5b4c34620c5123190863e86b4ceb1b3804e6f2857a6fd88be6e2840e18987fa33a9b0d40fd6d21b04ceb04f85b2212855a1b2e1ca452457b86a9c1a6f79c1215e9b9e16d8e026e2840e1e39b4e1b3804e6f286fa6ef82461cb87fe1b0912641191064d7856515ee1aa7069bde35b9b8a103878e6d386ce0139bca106857a117849e14686fa7039bbe091872e87181360539b3a6c3809e01889fe43a903e40e91220048cea1b261c76d39bbe0918d8210399d6161857e3468e1e38587f22079c161b0912240f90ea11d89fe19180926ce804a0978bc60e98a96074457b704841a006808e1619b0e7008a563858a36178857a70561ab1e39b4e1b3804e86a9c0e14696327008b5e87161df243808e35c8955876cb562d79c02875c90e0238d7225661d3206a1115e6d79a6d961cf3008b81871e1c66c357eb6c39c026759c122958a3617897ea3268b85872d24e43f61c76f78d526f2a0f23ee8f423b5922a411914e216a1c31789c115e6c21a1ac478f1e39c115b4d0ea49491211e3db0e1e39b9e02186ce0139bca1bd870e6f79bbe70685e23f184163ac8d465b4963212784f21469b8a703872e3d18eca4899036439911e27f80061b256d37069bbe1b3804e6f2841a7008a5628d96d211784f21469b8a703872e3d1979a5fc8f1e1df8bb23db56d31b3804e6f2841a33c8cf6359845270396d21309b8a86fc492484c02a161478f04f85ba1e39bdd298cbb21e04a572988c3e295493b84d83751b3c6ce7008d727049bde6c385e66e7845604f8e02164878e6d3893a6ef86fa7068d467068fc66d3806204f8e0216499d686f8e3605d921241dd1d641d61bf2438a1e255895e86dcbfe425cc9a2df493b018890e04f84121ff824615990fe40d906a425817609c8a1e2d5895d1e3ce0210487021bd870e6f29bbe70687fe3518fc63ac856643f910640d90464529226449884e3b2878e1b146cf6c385e66e7813e7048e021049bde1648d4a28d806a24e9bbe1ff85661b390fd24ec06a24186f61be9b4e7068b5e05d893a5f9d07248c91691b3d03686d404f144841a58c9c025f9801a01380866d386ea1c19bbe7069bde10582463ac8b5e09c909640d911e1b387f21ff857e6e761b304f85ba05d57e71449632700841a11787021ba870633d8d326d39bbe7069bde70482462d784163ac8fc63b4922640d911e1b387f21ff85826e75633106808e35c845d4d7c13e6c3457b5de935e18b86466e79b3a15e814e15f457b3859c16704977a15e9b8a86c86426eb9bf62069bbe58c88aa5e656331cb84666f296d214b97e5223d232435457b3858e1e5de963215e9c167048d064d780ba12684922239bf61879bae14297e73959c0d223c0ba1d3888e2299bde6f297be06f88d26eb821a6d956337059b3a2a7864a5f99bf606888ae58c61bb387815a16261b741a817586cdb8a4d786565de85fe184861686bdb3a705814e385858585fcc822fe8cc9841cbae2eaa17d83dd082816d25a42d41cf8418fd1072c1ca00a81cd233c8ce81688c681248cf23388d681e60f36f788d66f25c1f707a0f6396a0ed707e0f683c5b137019c1e28d9b1186ace7e70461a75b78dbe5f760f739f8e6683d61a3152853a3598de5867c51a17d619b2a28222072619711582921c861930d0a18f0568c61862ceb63578f016f5cf4a3cf9bd5861cba6052815231861830fb8b12334617f3308ff23158a9585ecba63186167859961a36e968d85dd22246145ff6e29bae17f9b9d85ccc0a2c88cc985bc0360058d6a256616b06c89d9859cdbe36d962137ecdfa33c8df5858cc0e333615f2c0a15b2828a99276c33a0ea49c727689c62f361573858e51854c81a1b98d16163614f3868585852c83a3eacfaa3e98d2d0d2c34a0eea1470d3804927fcd8211f49f327f8baa27c61432438b7235a895d34ecd3a3cf8dc584fce123838c6184ecc1a0c761370cf8342012613349591b584bca162a94fe72f38fe6318612b25e8a0a2bf8a99849c97a2a8612325e8b0a2a6611f3e88ff9846cb163218cc5845db7e6e884c26ec6113385858d843cca60de610b0ba882f42d925a428432715f85860d18e1a3878c610c5c3262ec831520ac82e31788290d2c2ba0d283b9841cd5e3794c270d483ad2e2cb3a2e28c262da61030ce83ad83fc2aa0e160fb7059c123989bad720c40a10d5b776dd80660169b096dddc820149b75) (ReplayFast.packedGroup 6 0x3dbde0139b7a6c3806670486f27068d5600387f21028fc609c49c787290cd257c04e6de89371759bdd1d0cece433455b102843d09cc43e090d0d648c914e21541a712b9b89003c04e6de9bde00380a31759b0d000c6261fe855e1568ce2000848101bce0238d400f24d804e6de840a1bc9c1a35586ee6d3806e10f90de475916e436921a42790d648c920e6f784266759b0e00387426e280a212b9c0e06986e60078046090825a09c8b562d79c022578d6225689c63638d2d257ccf63b08a1e25741a70139b7a1bc9c1a35586ee6d3806e67587b61d1874a37e899227181a51d0c4261d086e600b8489028db0e00386ee6d389360139b7a10286f27068d5601b843e435923241c90ce49390e602884263b291364818d7a3608d867039c16855858e285803a0538a9a1b9897a1ed8df5481c4260139b7a102858e00e814e1b99b3a1c9809e11f51376c39bde0139b7a1029b9e04f816e075920688387fa44d52076e7862644ddbf641fc8e21ad4ecb6c3800e1bb9b4e6f789360139b7a10286f27068d5601b843e436921a42790d648c914e41c920e433924e43980a23b08a1e3b2816e0759c123f1885a22e86b53b2cd1a33d804e6de806e109840a000800a04f82726e78b562d78e167009c162578d86007847e1c986e53b0cdfe0139b7a355a1e1003c6ee6d389360139b7a10286f27068d5601b843e436921a42790d648c9072434925248190ce49391f20288426127852e14087ae7039b8a1b98d82007804609082722d58b5e7008eca33d8dfe257895a287899205d8dc60038ec233b4ecb2d79c022d58d820139b7a1028d5601b843e435923241c90d2494920644d817628789522648d3924dc6f270686ee6d39bde0288eca24d852e41f513704d813e87e49371bb9b4e6f786f27068eca0139b7a1028d5601b843e436921a48b893641fcf3e7034ecb3aa804e6de840a355806e10f8607436921a48b860524dceaa3428cfa0139b7a3558dea3cd86073ee8ec9069dc022418b5e24d40a36eb804e6de80a21289b8a127874210984d240f40a36eb80a2069874210986066764e0b41f855d181c7f20139b7a02e9b3a6f78e0a43390d6493923243f914e44d9b9e181814287f51370139b7a16fa20941fd10648c90d610c41a702887426eb84260139b7a102860e44d99d2881858e6e7a1ae3428eaa3ad849a1239c1a02480ba1438d566ce9c0e1f2814210c9bde433924e43f907e47ca1fe4d787fa7059bf622d8e520df8a6606961af10987421b9802e676c48a126850e367a1ae70359d31098d06345849a00b86e54d7ce0635fa1f144dc7423b4c4263b4460f109860e3b4c02a00e849a34286e5183c426183849a00b80ba1b99b3a345860687e460f3418d9e1639c161829b9d028dbae1099b8a028861217f86161839b3a7059bf6053a1d1028dbae028924e4339bde382c04e6de85be20086f27064b5b0139b7a0199b0d200c40a3558431028db8a6eb87861af84260139b7a10290e643f86ee1bc9b4e6f79c1a16fa2128719b9e88388061fe88023ee804e6de840a01b842e436921a48b8d5667699d24d785623388ce6382847611e8eca3b480a23c28b5a1ce8c3644d925647361c7871804e6de840a6eb9bde16f806e10b90d648c90726c3a2166ce814e163621704e81de05b62130139b7a1029bae16f9b4e01b842e43592324539b8a1fca20e8829b9d883d0fe439855e1568ce20008479882c7f22069bf62308849881c04e6de8592165858a6e762034359232453884987fc40a165855987ec58e6e761f73578ded850c0c61254f77022a1413d9cf662eb8f7587cc5620038ced0d5c35a0d5804987bdb3a367a1eb02e8499879c41243990fe11e8002158506f494906d878dc123f18e35876d14a212503340c8011871ce1683e61c30d5883186fc40e1cb86c586bce6e705503b40e80110e9c3a606f511f4479bad86ace1a31857eb48c920d447db0e1729bdd42cd24e44750570ba8fdf41590b13f3cfce3108fdd489c90e25752173e68eb947fcd8a37b50473628de933ad0464538859013c04e33a512702e8491448d25244650ef7059b3a053a111414c48a123802a341858d40fc48e3659c0d40dd0524854ecf49390e533adc123a39bad1e3d04643b472b33b905247f46cf6e79bae17f86021d79bf515ed0ea01cd252440404f1b3841a15e84f244a9b9e01c9bf6013845e005848a1d79bbe1ca87fe6f7472b1b3857a44a9b9e13c80726fd841a013845e00584923679c16381848a1d79bbe6c3813e1c992261e39b4e33a91266f7904616c9106159407315e92261ca404f1e39b4e35b9c1a1b3857a13c963235989f2876804e6f29c0e3d18d3233c912a6e792267008072241841a123849202480ba6ce814240f91226fd875e6ef82463ac80123b3903640c503f1c9878e6d38d6e70686ce15e84f258c8d6627ca1da0139bca7038f4634c92261ca9bf61d7903d44ac4f2106912a1178cf233da1bd489c4f21b3841a1048416)) (q (ReplayFast.packedGroup 6 0x454901635e96e1454cf8a454520f0fb8ccd481cf8a3f451eb20b82e146dc29e38241332608bcd04bc12e005813145fcf8a3228fd1457cdae1e18f71454d0165b8512303a89b53b2ceea5b88eca40596c9434cede3bc8d2d3b2ceca43483c658450d325796c63b28cb242983e20fa96da556948e0a7911e42d925a4768afa180901231a90d1447c33632c8386446c8825b04ecb3b28eea40496e143fcc1e0c650ef49691d9439d0b60e1489b22682c60eb50d70b0a169434d6d63b996e1431c3e6323836d27fcbe22ce89fd429cc0e3b4503f3c782c61b487b61de4ed30fc8da5050c8aa0504ecb5b68ec3323a161382ccb221a83360e14da73238ccd355c9be338d1b6336d25645f49ff2da82e2271d1b649590a5257cfa23c589372258ff5232d1b649590b922fcc0e18c488b3628ff1213c18e081475f2d18eee84f8d2d1b3d1ea43146333228ccd187c2b63cb8779186cf16183cef6182cc023da46032fa8cb910dc07610d45ff2ff8c9a2de455f324893e2de44cb285a12110fcda63688bcd050cfa2028cf2e3fd400f1078da685040030039bca0139b7a0009bae13280a214e861a05085fe17a96c1050c1421879b39050c0a26e2800e6f280026eb86126c388de18240a3028861a10f90ce49390fe0009bae00384260139b7a10286026fd875e18399d23b4855e1639b3a6e7814218c4603028861a10f90d2494911a0039bca0139b7a0009bae132842623286021c9860e1a59b0e0779b3a157c0ba157854e122461b000911d182c00e6f2804e6de80026eb84ca18646031b380026eb860a6e786020039bca232804e6de8596132843e43492524468696433924e457888a0df88be02e884d22fc1d60009bae06f884f6ce81de6c346cf0009bae1829b9e180804e6de859610f90ce49390fe102813618ccce2158460b0039bca0009bae232804e6de84ca182861e6ce9b0e186c5c2077843e1868695187c0a20008426053a11283e461b44890d1182c0a20009bae109861e18690ed028c00e6f2804e6de80026eb87f20289bf62329bde16fa20210f46071cc8d863b0455f365a1e910fc00e6f2804e6de80026eb84ca2d640a31fc800e6f2804e6de80026eb84ca102881a6e785962d690ce49390fe0289c161828e0615740a30039bca0139b7a0009bae6e785961328b5a433924e43f8ce20009bae0139b7a6e78596109840a159855e05085fe1b3a1ed000c04e6de9b0e0198632000840a02887f2206895e6e7842e04f90ce49390fe35540a36f780a218c8b5a433924e439884e6e7804e6de86066e289c66ce800210f9b6623a9799181c4266f780a218c8b5a433924e439884e6e788be70580021d7910218148bf000863238192066e291023999c0d213c632000843e109804e6de840a15f858200e814e3458e161b98eca6ce9c161c99b8a191809e11c48270558c61181dc0e367849a00b860518cc0020039bca0139b7a12984da6e291027034003000895e6c3400300086d218c88ba00087f2213849e209484f18c88ba00087f221388276f7a2022d6464b3058bcd18cdbf610f800e6f284260139b7a18c864a6f788be5e596ca1cc8825213c00e6f284260139b7a1298827136903e6e2464b1b4800118cc0021fc9bf610f84260139b7a102849e1929b9e18c9b8a27f935e8834633127850a0139b7a7038d421929b9e000843e1b487f26fd84260139b7a10286321268d9e7058e0618d8e0918cdbf60039bca02e9b3a18c977222f9bdd192c0026fd843e0039bca10988266f788be1b497961cc9b8a5dc847670590021928da248344773678e164848499000dbf624d9bde704849e0288b5a4359232453800e6f288be000884e6e740030009c0e10f84261608e163364003127850a6e29bde109843e27f800e6f287320139b7a10280a22d690ce49390e600084766e78d867058e1616049376fd843e0039bca109804e6de893612984da4549b8a7039b9e3379b3a18c9bde02887fa5db49376fd843e24d9b9e6f780a21fe96c524ddbf60139b7a48b89366c3522f10f842648b535f49390ce2d6522f5b0857e16089fe00a8d061249b89454c43e0039bca109804e4549b79483e1ea6ce515312985826e28d0645440a301380a26de515315f802a1245103109875e365850a1234eab381863a0508561355c566338ce027044607003804e10986e63ad87226f58605337cd961429125336ce567054b5b0139b7a1028b59271c09e18a840a337847a3368ce210c89c64834cdf10290e643a924e49490ce4408432337920d2d6cb5a10b4ceb33a90d5200d21a454460709584260139b7a1b98eaa3ad9c1a6f78d561818801483c14218a8561481c62e361a1e5213c7fa3ef884d45bcf1e44dcc163788f6d10fdb0e6f785927048fbe0139b7a1028d4e019800e6f7843e4359232453a0f22164ecb109875e1b9a152342802a1264ec310284a6190847537dc14e1614d7b3298fd1000d0e643f800109ccd9227b400f0139b7a704800e1769bdd) (ReplayFast.packedGroup 6 0x5f251d72ad8e2a28e8a6a55e918d1d7ceda1d751d38678df9473ccae8a143271088325439cbea43944373568435414c422414447710884750e2ccb20e2447310384711b1c4161b146c310586c111ec40e11e44831038481158c4121584567104856515ac41215a493324189312dbcb3a2db4433102843129bccae29b4b6b2ce8b692d8cb3a2d8439332c83910e0ccb20e0438f32c838d29dccae29d4a6b32b8a6929cccae29c443b102843910bc40a10b401348c8011426d232426503b4949039465d222465508b4889089410d24641051cb4919241419d256419424b4958249051d2560515163458925d471d1624825173458917125dd1d625d505f475905d3c3d21a3c351434869141427d21a4275177493917540cd24e40c4f0f48d8f0d33bd1f633b517747c8ced424d1fa33b4c374748c35419d1ce30d4ba34728ba1410d1c62e8497745d8975092d09209241474198145004d042004611b360847f103847d844c2aa0e1ccb20e14cbb2fa8cab32a8cb9705c33a0ef82ae0eb5bbf307a25517fcb4617f4eab1048ea937dc42237d516f1f0916d449c41e4495bbb367a1556dec42285359c7108a111253c90e253495b24389593aecb4e3ae425f2d4825d117c41a11744971078495126c41e126457f108857d124c41e124448f107848d122c41e1224b872d18b852decb462de4b832d18b81286c91628649532438951255c90e255498f244898d163c42216345831088581162c42216245871088585496c04e6de52170009bbd1b9c4261b951933029191467c3c670551873e2a11544acf224854cdf1078cdd42dc42286e50ab17991292ddcc0a84642ef8a495760bb97ce2fd8eca4018dba5f48f8a2dd94ba1ae80e61a3a2a63238c0a3338cc60f2962e0a790b52ddcc8e0fba1724838cd25ee8bae2fe8aaa2c48b1e03c8ff25f197c25ef8e3a2478cae2598a0629aa24a26f42ef55d8c8e3038cce0f2962e0a78eca48394ba0398cc61ae868e42d97ba04b8dbe6ec82ee1e187925e58f1e3da8d5e37b8d8a6ee8e5a6ed42ef3b28c8e303920e52e868e55d80e61ae8cc633383ca58b829e42d812e67197ba36f9bb22fc8aaa8a682ee42a90ae3d592464889086461820626f818e24697c22dd8b0288c50b732c8aaa8468b0a5ef97c2281818e081908249690b646783820e38a720cd885e38ea11e5ea62a704b8dfa6ec629b0f2a29a0ba62a336b8f658a7cf163dc629b0a7962d2dfcc023268b460a58b7d8a5ce2a79e606781d8b5e819629389e97ca48190125f4628f3108c5e0dd628b32883698a1c38230c8a6d8a0c97a2c389f92dfcef62df555b0a886032fa8caa0ba955a180627f2828a59481cca63ba920589ee26e5f262773578f023428de9222cf2a22240a33e280a189cd00a5f461f33268b460a5a1f189bd01e5f357eb45190b9464cc862c58cc945ad7ea45a4cdb336919189acd6637b626733889b106cc1aa06c8049898c2ae309625f5f4900a5f24a4f3218b022934f9332c829e0e14f8f3e48f8e34b51834919181896e24a26c54bf03c94bd0b6d22a0b662573c787c63dc62530689771893cf2e22d40a322c80a1892d57a45e4b672ce8b65891c96626e510f488910e194624355e908188fcf1e1f18f6988ecf163da623724789b188cd7be24797c5887c716887871988bd0be44e873d413c012475904d88ac29e0b8622703982e9888cb3a0988b69887c08611760ff32c888683f516785d90ad082c20a423d166423557b496919d0bbceca04b9ba203980ee55e42db0bb8b960b6455f2d1855d487d222487621b2ec8bca3da61173c58ff57cfdf3e13ba115884cc9e3f551134599111883c4661cf620b488910d881c3520ee62032828c6187fcdb626c47773168a5d1dcc7722f28775854cf2e85461fb3108c4620c61f33be8b7d87bca8a07261eb84d8369879cf8a878cf2e2278ff586dcb4686d514749591455b8cb3a2478b6144cd25a44c56df3048ccd3b2ceca5b7a1d240196e1874cca6873cf8a3f561c703a9b69470d25a4708ba186bcf223ca8d2d425cb46425616b329836d46ad22246a61533e28ff5850c0ea0ba61231f3831583eca0a2a55c1b2288fa25b28ff5309c8ae3095c170ce88996f5cd9637b5b4f3c78f695b6cb9e0b756d703a82dd5b3c91e7a756cb2f296c72248c25432d16643256133178fd144ed24644e555b478922b49190a9454cf1a3c48d2d447cca63e58fd1446d23248a4ecb3b28f1645496ca25796c66d38f6a2ec8c1e3008c0e305955a5b596da5b38c6a32a8aee4468602476925a42d83c6584829e447511b32a9bca44696120cd829e0e190ee180511b6f2911a5845bcb2289b9f0eb8c5e3fd59d70a8887e67559db0f199d9439ccaa0cd8cba476925a0a788824395b4f45487d25b259db228a10143bd0ee42d59d72fa8caa0cd91ea0e159d33e78f9a34b52172d392155e6cb4687356c33e888ae400548f2d18c922df535f2d18b7d48bcca22c18a0a29452132d18b75454ceca))) (q (q (ReplayFast.packedGroup 6 0x5f38f8e2e98f8a3184f8f32982ee4d393564248eea3d98f6a3738dda2ee8f8e318615347c97ca854a26d856d01e5f261530bb8de23ba90923d95e0f3afa2215dcd0923dc4f272838d2d1b6cf261b68eb9338d5768a49e0e32292565f38bf603594ba33897be2ba892a33197c63028c765ee80ea36d891e0af89be3d0a1524624ce355da2920f2962e0a79e0e32280d652e8b7633197ba2eb8f8a33880ea2bd8ff6217838e430908a081867a5dc4ba32e8a17626e61533f7a299783d7d2783a14f40197cd338c18a5dc42bf26f8ce22d8419b0af81997acd0be46991cd783e292773cc8e4955ccb84f8a922865b6725e8a996cdca122945b130a8879a0ba5b0b2598a6d465c0822544cef2838c61035c0d62aa91966c2955a46580d66c497be2b697ba2ad97c20bb8c0a045a2823788ced6c4d1960358aaa3218cd26c2c3ee46552573038cc5465d19689e520f476a05a0e051975f280d60bb8aee2b297ba5f08f0f0458c16378a2811b5c91e2d98a3a46591b9038cff229e8c61035c0e28a48b225ee86d65f38db62c497c225995762fc8b1e5ef80d63c3925648396cf31d891e8998b65495c6d633b52430a58f013c3ccee3228f0d483d7c6445cbfa18c4f0f098837933bcf0e5f34cdb26c8cda28e46d78a48333303825f323920d067ce420e140ff0ae8049038c0d6038a17e5f1925678392525f380fe3228c865f497be3b19eb23dd9e9e24781075ee8c0a33540ff0358cd2038c0fe0359e0e038924103fc0e25f1957644580d60bb934e4d582620b59b6603f8106326a1e9066c6d609740e35f295762fa9256038911631a8caa477a13233b40e35f297ce038925631a95762fa91161e180d60bb9b6632a811647791e25eea132460922a2da82de3af8b9e06740e35f397ca31a95762fa8caa0bb80ce49591de84c8b6606697be476957a81680d6038833258b52572d5911603582ee55d934e4d582620b59b6603f8106045a1365eea28a495555b3228cd1497ce4629d52575ef89525b352533038cd5445c0d6445924f3238cd1490c2965f1523730c8a6d48ccd4272051175f2911689b5203367849908ae13e39440e347691de55ea1322d9891a06680e25ef97ba328922e294822a08e97c2280817e29b511703582ee1f69e71424c7da0bb504f4908b853c3d0065f44eaf223842d390c85e8544b5b27182dd24acc822fe8cc5035c0d65f1892a25acc9a0a58efa5848375035d5760f0962e0a783ee5f280d65f38bf631a8caa478922a2d6896a0b74b5b55d80d65f38bf60fb97ca31a8caa477a1322d682d633bcf422da4b5b55d80d65f38bf60fb97ca31a8caa478922a0f0962e0a782e225ac26225a8ca60dd83465ea90e65dc496b5f2a2725f3492f3e28ff124ac0d65f383ee89749232818a691cdc6f613f877d1a5cbc23dc4267022895508ac96225997c206ea159067e2a226e419b246891e5ee80e337889f1035c2ee12795764d4934a0f083ee58b97ca0a78bea2d6821e08a82322df97c60358c6a32e860247691de4788786816957a84c918248a82de099826a03897be33b819a5ee891e6ea9b0a6cd896a26d419b5ef8f3612793524d289922c38c1637889f65f08bc22588a063db91ce29a8ebe067819a3908b6240c892a6c4920237140e307593524d28a1e2c68b065ee97c225991ce06781a2066903241a911605c86966c040d755d8bea0bb93524d297c631a8cba47691de478a13248a89225ef8cee1cd97ba03580e22478b660b582661f69fe2773925273d473755ea05a2ce95760a78cb23cd81d60bb849e4d4934a2648b0e3058de227d97c22588a0647391c229a809606692322d98b6a0b8892a24b8eae1cd4cef0bb87da33b854e3788e3f358894d33bc4521139225248d57631a8cba478922a477a132476957a8168b3a2fa829e32c8f3607593524d28a1e2c68b065ee97c203580e225991ce47081a206692362d98b6a0b889223ab873629a8c3240483865f4885e46147373908e3e33b8f0e4248736413832e3e452370bb849e55d93524d282d609990321f6906a44581721a59cc92d6d2362df95760fb97ca2fa83c258b829e0bb93524d297c631a8cba18091e21e1918248a82de098826609a8b5a5ef924e0838106045822625497ba24789b68029d2e77c896b25a9253885813a0049071493c00201387112d6c1d6127934e4d58a1e3288b5a03f810624e4b5b2d69b0e437907605e52472df97c548dc3ee5f283c258b8b7e55d8bea0bb97c631a8cba47691de816957a84c92365ee83325ef891e2d98b6209882d63af87da817924387787210ccd57648d97ba03880d60a781d628783322d9891a266922e5f0a252473433355d829e0bb93524d282d609987da73e817a41c80120cc813a0e0523703395760a781d60bb849e4d4934a2648c16378a28227e89f25f0896224691ce2d9819a0679233015826603d903a41652233208ccd486c792556520b01e80822de51fb0b291f702c8bcd252c94a48451f35f49012) (ReplayFast.packedGroup 6 0x265c9963d361133bc8f655e4cc6a32a4c2303583f28748c2155fd01e6024c2384480d6308936e560936a605a1ba5f683c60fa80ea2bd9636401a19e604957e3c5979e227a29a23c8ff63ff8bb23e78782367a1f243486ae5dbcdda3d9576b1eea29955fc95e5eb8a6a430908a5e192f719e818a0814c23844957e03592f6308a1764048c6a56297e22bb83c60fa895e32a963e53291da816a2660a7976e5e490e65da576f8a08a6a5db52f7844957e035a176404a18a31a958a5f88aee0f1895e32a92f658f97b647697a68168a698a6cf1e88e889e3dc8ff63ff8ef28a4cd8a67453672f283b94d6c7ba4d1cff63ffa23a3dc8f9e3e693433628d5e34b52f72278f2e25787ba3dc8f6a3fd8ffe3628d5e3e78dee23c850a1dc842643493424d693664bd93462bba28731a90e58a0c88689ec18a0e3626f6748ff1844e1d28448c1689ba2736059006604626f8448c16862d01e862625f2208389844e1d284461eb1ce8e661ff864d377cdd23778d2d844d57e035a1ea85da11256298164078c6a0f183ea606963e532895e2bea25d844d012401936e560936a86e98120f18f1625796363dc97ae0a78de23728dd60cd8eca87c80e65e7887e1e4a10a8446267050a25f5ed90e65e36257006a25520ccfa220c62573288939280c18e2808a71894cde23dc624b3788ec988cc18e0e062233288c6187cc89e6748ff5601c016125557f87c957e2fa980587ccbe22f5958187ae19e407900660561bb0fa94c1867c7d2604a18b404981985dd80e4049805438c0e64864da745c90e1035e2920358c1236980d60f9a29185ace4e3928d2d47cd1f20e0615b35a894d853ca122975e4f3e890015dcc97a2a5410304082b25dc5e333c48eb95f4cc5a296492325989215f3c1b601257cb328a27d5f1d0ee32a57c33e297bf3c58ff15eec10e0c857ab2ea8bc60c757973768d2d5dccc1e1fa831d58bcd7248955772b98ca952edeaa79384ae78c53531c4a18a1c851e746a91e5488d2222da534b2d9922384c91de32a51f32e78a6d445cab22484a6b21f83368444a0330c838125cc97a2cb41472fe9221041c0ae14f40d725c80d605195762fa8bf65f288be5f340d78a480d6051911625c40d75f1814625ca29222f97ce4d297ba36d957603594ba03a81063298a023178a6a5ef891e31d82be3f4cebe3f44a6b55d8a020ce962e0a78c5e0ca814625ca29222f97ce4d297ba36d80d652e80ea0418ca64d48bae3348b023fd97c221789660e189ba85d90c1280c14625ca29222f97ce4d297ba36d957603594ba03a810632991f235597be4d48ba62eb8cd22c08f8a3fc97c23188e3a2598a0226ea24a29a56db3628e51355c91e31d8d562d95353051863225c534b0518972329873d47cc972051826285a41072aa814603594ba2be8af604197c940ec29e06382de3e3d22a7ac4f333238371390cbca0eb4ce3305a29d25cd7d225ca14d25bc966063896e7ac4b5b2d68b6925cc1463b091f125bd18226e480f26f89ba2d796d91cfcc0a33345371c2836d0dac08a0da44872e782e90bbcc56297419f1218f3236a41630208121051c1465f185363388f8e330a1f1051cf8e0f2a15a5ef95765dc97ce2fd85363388f8e32f8aaa03594ba58b829e85f97aa0cd81465f08b0a5ee80ea2478db626f917a462a05a3f783866c48e425e5414758b8f8e3388cbe14da15a06780d685f97aa0cd95760a78cb23c197be31d8b3a5dc97ce2fd8aaa52e82ee12793524d28a06063838242e90be430906648a913a41091aa3de896e25c8a7238e8e463cb8ffa5e5885e1e69b121cf873a0b880da11e824620390ea40e8162051419f3e383ca85697be31d95765dc97ce2fd85363388f8e2aa80d652e962e0a7a19e5f08b0a5ee80ea2478db626f82be45e918a3afa05a3f7911e6c497aa5e58336067619f5ef8c762ce8a06063a19e5ea8f964d5619f32c83360e090ba419a1533de93555dcc5365dc97c63b98fcd5dce15a5ef8f8e31da1525ee891e3c5977185fcf963f5577355d80d652e80ea2f88ce23308aaa5dc8dae26f82be4628ebe3f78f6a1e1a299856cce23e38aaa03594ba55d8b162c097ba5f080ea2fc896685697ce36d89ba45ea05a55e91ce0f2962d856cf8e0f28ce23e38b165ee8b025f0896655d8bf203594ba03a85362aa962e0a7818e7ac918248a89ba8a68dae1e18eea3d945375f4853685351cf0a7818e47345373e383ca14d5c0b22b915d491cef61f68f69457cfa23fd453785697d23388f8e58b915e5f08b025ef8e2a31f8f1614d9245038c3463e880e114dd7be55d97ba2fc80d652e80ea3388cc22aa82ee2d5891e5dc8dae37682be2538ebe70285363da515f55d829e85697ba2fc80d652e80ea3388f8e3308aaa259818e7ac8f16460922a26e915e0ba615b5f4a14e854c2ee3788ce23e38cc23c590914d5cff63fc885e38e838e29c934f46a90c104cc0b604c50931f68f713e3cce203584060ce91f2329a1522cc8b36282a15a)) (q (ReplayFast.packedGroup 6 0x22788f591acc6a2f5a2b64ef8a6a42ea05a84c91da2da8caa0988aee2be831650781124ae63474c8944a31a895e4f8a3464bb83ea4ae8afa919d0e64e763470fda2b64ae93be2bea345918c8a28f9c3c623d62b73078b4a2448f1e866c2b62f35d8f1f98c1e88e5d8b8ad8385504cd2e5049d896cccf960d18c61504e45a5149d8e51690164fe83e24fe94120f19315504d3fa50483ea4a954130df92e64fe895e4f58f161f4945a24380262d28046244804200d81d62dfa3e69189336047868e5048c1627b8bce0b3889e23c8ffe866939606288826cc54134cd941237b8dbe6ec88ea6fe88824e564633c587d29198de2048a462110a3561a6889e1268539919c7d23dc8c16048a45e918cc2238b88466f9645f110869a15363e703a80e65049336305a251763e45a4819451762cd2e916945276293fa40592065165d8b34b9d8a91694521f4804623d895e22786e5762cd2e91694522578d2e9169452917a46234b93d691694521f4804200d9396163a4664db86a21a692a64cda3e622788a24ed931606f84660629d9676287fe763646716485569198eea1c5a21e1468f65919d45a2118e2e7f064631f488f5917cd2e91694521f48901916d01e401a1d251664574fa891e4fc64531108715913c1ae2858a99912cc822de4b732dc89595e5cdce5e564473628e0e34b64433038f164d1643f304863190ecc8e5b7572b5cc972a3b197354e7d39e4e88d2d617c18e61764373858df5909c57e160801a90956ab06496a990cc426108883990bceba34b4e233888d2d90acd6e117642733d845d908c21a072641f1d38743365848d11cc74211c641b0cd8f91905cd66149807e11750df4378559904cd9612546cb1ff85661b28855903cd9e123640b3da8de905bc85a05b9076455640702e8489900c0ae12463ff02b84898fec0ae8fdcd9612463f3076816d8e9c7428e963e34528fba21550df8f890dd8fbc28610163eb1c083758f9c49200d8d2d8f8d07605b63df3da97318f6c6f61de63d75cd90125cb447b02684798f4c0ae8f3cd9e12463cb07581c98f1c09e19184798f0cb72094447b36184798efcd8211e63bb05399c58edc70e0dd63b347697932f597918ebc2860d963ab36791258e9c06610b63a33078f718e7cc1630781298e6c06a24c97e605c6397275a1dd8e4d172418638f0f883658e2cc120ff83198e1cbca3fc8ff6367876a126595f2b8995d8e0cab62b09961657caca2bb995d3b9cc023258ee648442532778d620208959052c252052804943bcb8e2e78caa43b83858dfcca20dd637b7339ede1779ffd8ddc5fa16063733768f6d86fceb286f636f0208d6227789558dac7ce23d63370a28b79794c42210685e978ddb6a79484aa78d61a73b28dba86960432a68e51095c72209586e516ac5aa8109cb216b9c79810c5ba8cd45ab7469f0616a9fc17b6e04216c85d67b6604373085a6723603312b843173be03273b85e2810636716ea0958d8cf2a12343970e5814a06f5cb78d89cb67f385b274a5cb716d85e272d636381f9fb216e9d098d7c2fa047635b00c803686b63571f2869a23c52232f5922181ae06a39fa06d8d4cf4a73c634f42391ed8d2c3d20eb634729aa2b72f5a2b58d0cb02331633f0ff86318cedefe74485c27fd63371779ed18ccce16160546f2be8ae251b632f0f182b98caca728c9cc2a32a63233fe8ffe3ca99d18c7cd0e3468e518c6ccf639463171268f2a36790018c4cc9a484630f0d18375459cbf636d80ea0ba916626f630b0d183718c1cc423118835851ca16012455f2ff855d0aec33a0dc41b30ae81b20ae83b60ec82c2851437b86b8ffd0d9c36631183792dbcaf22db49373e889358a2c33a8a263030d483b106dc98a06d8a99369cda624c42bb0aea1018bfc33a0db62fb2a28b2d8bdca0629c62bf0a8a2bd03fc2c203f62f3321a2dd575cbde2fb95d58bbce42333a2eb2eb8bb26f24e433118c422288e428b9c8a23fd49b34608f3e26c62e33028b223354ba332b89662e862df2c78cd18b6c6ce44f62d78428a6987ce1f20e462cf0d1836d40ec96640e5f9b3e790017b3c88e41c523f48f96ce4929f921759ca948fd23e7b79c7216c9ecd48fd23e71b85ca7b456cf16585c616f9fc1492c5a616b9ffd48fc59e1669c7948ec24e0b34be78019ce616c9f99267cbe68b349972ce899646c91be84c91c23f7923e0b9899e3d351eb0a791ea3e44b8b02292252dbc0ea18046d731d8a065b38e7e1b549972ce8b8a2db923a0b990a23f791c2492899548ec99a26a91c248e8f4d40ec0ea40e62d30aa82a255462cf2f78bf657e62cb27889ca2f34d8f3648d8e2f362c72f58be22f695d98b0d5fe2fa99a92d9c91e2d962bf0a796658aec34620c62b743b979152fc0e652f62b336584998abc95e5eb62ab20b8a696d3c7ba6d362a7322a1cd8a8c0e6081629f05380498a6c67a08162733788b35899ce161616227862a27187cd34e29d61bb1e8a225867c916318617735b8f01) (ReplayFast.packedGroup 6 0x61164330d1a431607c5ae79644333538431073c88a0734b730228b715f2c8726074b072c197c9994c2aa21c838d993c4261088829992c296843622f2ad9939883c2aa221a20d83fc2aa221a0fe119a22d991d1ae4328381990c4421a785f998fe1ae2f3663b3168371497c96649766370a7a10a0e066330a782aa56c65df63ea5de63f552354e9516247952198bc6761a494dd98ae0f60815867619818e53765d39748389989c672081581f21d981d988ca0a2c18a59987cd5a156661b02e81bd46ec91e46e89232ab8921985c87621c9831984d57a2804a832a08bcd46ed1ba2f78c762d8660b9828c610a2cc9a0a28375793cf2e22a9e4d983c8b63fd65eb11998751e3c78e41c62372b6a235290caea05aa5ea29065c7302a5c5982cfa24d78836981ce1e286660319c820140cc18640c65ff8218a3674465fb2ee8ff197dcc8e0fba3091d1c7462f365f3302897a2c289ed97bc2620dd65eb080919b4239199979d0820814f8f2598f8d978c18a422a299416d06e41665df2479905976c7ae22d65d73de8ff9290caea05a8e3229065d383d82017aade9e38f9ea9973e10633164eb85a8ff12aeccb22ae4b9b3cb8ff12aeca060638aba93a83822e6a5cb41990b9971cb0a33154d319894d1863e18e0c965c319d868a5bb65bf3ca900196ecc5a0dd65b72ad81a293c534f2ad81a20e4934e93c65b36718a4696bc34231865ab1a785e9045c11627e51bb46a91b9969c49a2618d9e2a965a333f8d0e379659f03b8ade3708d55966c0a606f65971f286a696165931f2869a240562f023962d963c91e7a8658b81891966f365870fc8901960c9e637e4257095871595fc48a12380c210f4c2b38c868205a9cdd291c15a1634a3f28f8c2a291657b8b28b35949c8969498ccd95dc0e66da48170cd8f7e20565730d18fa220d656f029811d95accf63458f01959c8e23fd65630a7a2311d9c7661d88bcd86dcc9a1c1a1b5957c67a60a655b3cb8ffd162cf9e162655721195b95f3c1ae5f3650f15b883586de1b694365538169b118aad7628aaa1b9953cc9a318654b0639355951c89623e4b873268b85950c896847653f0fa836594ec882906653762c80ea53a653322788f1041e35e1108106048419b0cf8199939c89623d5fd79399fd594bcc563fc627b0a7a27994ac89623c497327d897227c65272eb915d848c3e20a1a121948c97a913420b47b8ae6082651f2a78aa625e8b354d7cfa28638835413d04e4d7651b2cd8a95413cbfe413651785a9e4d944c2868e3650f8778b85942c41a1c464c7301a4c5941c18a0e26503155881193fc68a1a494b193edf9e25464f736d8dba52864f3391a2f593bc01600681bd93aca0606383824d38a6d2decc8e2fe8b7980fca36802602f8149faa1ffa02d7e7c2920d9480b0d083711fec7fa7f3a03e1ffa07d1fec7fa7f087f67e747fb20287fa80e64e77ea8f467f75ce72448b4a2f35c437398b5e7104fcb35b8fc9801c426107877d784dff28018b5e78464e327e89ee937cd6248964db2ba8ae22ad9525935cb3a31d9065934cada36d8d55933c7221c48eb61b964cb4c7932201264c70a29095917cb0e6d963833028b0a33263633238bfa0a5935d2d9cc762d9424f0b0824e01261bb2fda1b9054cc3e0544d572f68d553d3cbf63d3635f1f2a45d8b0cf2e8d862832b2a38180cc07a8d7522331a9221492cd4280c45971659249860c99e8b05b130aaa281491cbf66c44b433009245092cb420924977242897535acc8e8604b7335a8b718d0cc868d0634b0aba3498e1c0c28e155d72fd95d5930c14e15f5b373289b3592fcc0e88e443710284354d2cbd631a934992bc2ae92b6173323a171912cbfa912633f0f9a4398bbcc128cf43db0f6a2ed495cc8a49550d70f090d592ec6e244a61472a88a9e262a14592dc33a0ef836d92cc3fe05164af0f496c5732cc62054c15273261730fba171475ca0631f91d592ac7221c48eb63c04f4f3c2879a3d364a70d48f963278c610eac3520ea629b03aa299928c90e3268b7b0a58b79927e49e406900a4ff649f501902651960478149cf228da045926c3ea925cca69198371924cd1a3488d2a3438cfe504648f329a309922cca20dc64871a885f9920d3624dd8e3250b561358483714d8ce2a38b936191fc34622588318cdcc9a8cd4a4f24389162934c832fe8c82484647b24389123438cfe3028b2227a89ee0458de991dc7e63c5a3a191cc90e2458a5d398e0da8048e62837646b145845d919cc5e3f5619b03986016ccc42a16a85da7b6481f2078c61508cf2e866540b32989162d29b312afcabe2ac8ad65034abf5088abe5026337301a3358d1cf8a2458b4a329944b0ce8c61044c90e244811230689ed504cd2e9169412404902a8749449887c51a887544b51994063c587d2183944a8d18bb23078c164bb941e2bba4666769321919cc6a257a4664f86347512895e4f887d23c58b4a011891200d8bce88e8ebe91893228d1a46a0b3a46f)))) (q (q (q (ReplayFast.packedGroup 6 0x161523785d87193addd8e91d8ff63ff8eb6357a4451dec2ca1de4f13404984d298d0126284a030ad8f1e1f1a005252cdd637299d11d7d57a81698810e2c18e816957a0e2885e3ff8e3a28042df328a1ce0b7465f00c803e06f42df0b48cb60df81d6101952a3c5829e2988a0a0b7a12a99c8afe9988c1605f8e4e48d865e3fd885e22788e60e38f7242fa05a378922a4768afa2fa8cba5e48c725d6a6ae632465f313813206f803e6cd894267442df2be837e0758cb60b4840654a8a623c58a0a0a78ca21d783360b7885e22788e69069d8a430a05a42291da32e8c721978ff23138c5e3c4983a300894a3dc98263648aa63008f72363a37e02d92393c4cb7e61b465f1d782de217a41a81691da32e8c72430a20a42290be48a829e0cd9d8a32d837e07582d210188ea54a8a6228288ba3288e3a3928e4e3c48cfa252a6765d58c22062865d3c4ce4e392939e99e941e506996e3c48d2d4e7d39e3c4986d0b7c75e0758cb60b4952a2988f163288ff63ff8f9a3e78e4e0b78cba5e48c724f790c24229756609894a60ee67a65b58273e78f9a99e941a50457574e7894a61b53df94ea69e252939d0b7d52a3c58ff61d7829e476a05a94e8ca23178bea0b780ea40498510b7d1e248a82dd252ceee252475f0df81d632d82d2101829e2fa8b8e328875e217889e4f78caa47691e2816922a3e4983a0ca80ea0b753df0a78c2e31c838661098fa29be5e2430475f0df81d632d82d2101952a2988f162e38ca23fd8ffe3178f9a3e78e4e29b8c7231a93de4f899061d799d2252cc02252552b87495294f1cab693c415331681512d9cbda2d94a473878a45265cbf2265480f2fc880d459caf645946d72b086d54decca685f42bf2f682bd2d6cbe22d64a6f32e91ee423829e0758b8e3288cb629b97564de8d2e8448d629a5537b4f1a67a4de57571e187e22dba19a5c54a6f4f2a67a4e04a6354a8f160df8cb607584062fa829e29890be816922a4768a6e3059826640889e2398f72378975631c8afa32e57575d5a6ae63059033058f163ff8ff63e78e5237287d23dc5827305a05a4768f160638ace8caa66a32a8e3a3e68f9e31c8ffe2398f723758dca391939d29bca6281691da54a8bea29b8afa32a979231c8b7e6664a6f81691da0638ace29ba32a32a8c723919851298d52a3c5837e32d81d6101829e2e399020cda25e29aa41a0e0885e0638ffe3fd8f9e6098e521ee8d8a3678a623dc59032bea6124049901984c29e06383820e38c2e2178cba3ff91da38ea61154acbea0a7901e99b83369b5952a998a12a9ac817e0e0a65f81691da2be8ca954ae6d699b81d6407a69a9978ace54a665f81691da32ea65e9ac669b0a7a6999b5e66e4078afa9b590c2816908a4768cba31c997a99e98799b5e25e9afd01261e669b0cd98620e0666f2e3903340790126444f133008bea3b68f126f58f6a098a66d29bcaf20638a6d060c18240c46972ea8695991d02a5404b8f2e38f968845863063818a61863b32b3a6e68ec4b8f9af83e20f790122e3902a5414b8f40a8b8d29cc18e9918a712e3d0129af901e0f783e29b58fa20d18ca29a68b8e650a2022d1994e5e491da816984e6c481426284b8f3c58fa24438e3a2e3510f3e897bd19cc87619c818a1944c3344390c12e3cff6217818e2b3a66a2e58b8e4d58c3287c66eb14286b529bc96629b66e72b383899b8c3468df66df40a994d9b6d02a65066d740aa6c19b4cd9e3945c7b1749c799b3cf1a3dc66cb3728f7154acafa54a5c3770d81f276e66c752b80ea5cf66bf40aa6bd1cdc7b61cd66a3068a6a19afd01e9af83ea3288fa23f5a6c23c5915e2178b069b1901257466c70a78bea40499429ad984d9b0d01265666bf0d18ca232d837e1018fa2225893695088362ee8f2a3858c622828e519aed012551655395497919adcaca0688e468ca838d646caee64666b331c8c6a66c66af039a6ad97bcafa4385bd7300948d1cdcf1e1c58f663da8d662ec8c161df87366f542df97b82dd486c0f248666af1e482e948dc036010891206f8a990e2d57a816818e0e3838a2e792359aac29e0e366a70a483759a2c7d69a26603062a601948cb0e94866a321d838d61fc88261f619f2d2a19d9a7d53a897986d85de1761c454f72bb8afa53d669b2be95059a5ca5e2958a0a2cc650b109a5099a4c942294668f2828a9d9a2c11a84e6687068952d9a0cc563108a59998ca0a2bfa6611ddcca21dd667f2f080c9620c18e280419b09e8199280ca022e78a7560ed83a6c4988199ec18a8a6667732885fa35c8a5d897c33689766732828afe5dc632703a820529bd0c281691aa476a32629b666f1e1a229954e552476465f220865d99acff23fd8e3a217a32a0e28c2e30c8caa4798a7155dcc6e55d66673cb889e3ff51f306391f1998cca224f8a51197c65e155864d997c296157632b430a05a46a91da8ca625f062a25d996cc9a0a5a30d995e5ba2945c0f7039f1a12a9f7d646caca646534f64e934e) (ReplayFast.packedGroup 6 0x1f280d640598190ebe2a60eba7161f280d6461a71a40898119c6c7ca40a80d59c5c7da9c69812605900e9c5671b1f6a71a9c3a7159c6d01a9c5c7ca03564c7405902a60543af1f287da93187ae03590220eb628b1c2a30d0ebcc8e0359016606917e1c2a30e22d83ae0f2a289931c7da93180d59c4d01a40398119c3d816409981903ec2a22c28b125f894ca85090a28169b1203e670b31b8ca9931d022797d02a60440fb512963d015c2d601580f9796c09a36084c611f42f702a82f604749df0948532277a4c604b5c5b7969c5e71685b671a5e237889e3a16d9e29607de5e176981d797de5e1699e8991ac07e91a67072f08f619c0c7020d966ff1448f65796de5a79785b27a25e5b17885ba7965e839be9e823d29eb99becf423cf9e759bdc99204866f30fb88bd9bbcc163c787c289466d703f8bcd421caf64bd818a420908681691822e5838d9b0cf1e3079bbe87d8f69984c9662b18a75980cc4e5ef511344491ad96fda863f19a99941cf164575bd73bd9bd57b4cde27b465033c59c090f3cc1e1f7831d0eac2ae0f383a993ac3fa984643b3638ded8e6e39a83da6015f1e25e2b997c58c5c4428c5639b21da50543fc0ea85088de08143bf0ef90fd425cca60ae4e130a59095286ce1228657eb5faa5018cbc7d23058f1688e8f723bc8ede252a4e9863c3f223e610f0fc81457efcbb25125edf328a32d7b4cc1627e5ecf328a3096ddcca298e8a5d620cca66205837109841e1dc48370d48fa222b8835608c52e37b57e77ef9f6618a9dd55f2d7ca7b284c670357cb10a84de703578b77d9b3a26a9df15e1c05e6dd5783123a40e96f565b19a9b35592d01e9b041777b38175591c67a613564334586e5218d64a218965a2199641218c86221b96455dfd7e605d577726aa3994c0c33a4c1930284d564b21a97c958aca368e650df1778d4e437557360d964a21f982152dc2b60ab88b540fd03e5e1523b0d18822863503f48e903e5e391cf40580d540fd1ce5e28eea45f48a7229903d48ed1ce4299789473d1ce0fc9779473e43a55c923a4648c865dd8bf28bc8cce33494b63038aaa2c080ea5e2977e36d8966891917a816957a473962a0f6977b40880d548ed77a90e95723b0978a48e94b62ba9ed25e38c8a051873e5e0977636d80ea35582628435ed33b090065e256cf05098c28cc8ff1192cdee37a8f1e19245977b496ce1659f917b4dede7c185a27b4610b0398be2842a4199a7d00661d650f00786e5829cf4a82944d713584be7b064237d884a67bf63e73178371829cf4282963171a6a35e14f80ae8c54357012835694362632b782bf24782bd87cc9662b1818e87c5bcb0f3a26154ecc1e1faa25154dcd2e37a8faa3b786e278c43130e8a4210bcc3120bc8bcd54cc30601e852a084a56d171c5c67c78d4a7c545c73568d4e83243af3e28ca60ce83ca18c8ba62eb8bb23fc9cca276424f0d483ae17182920938372053a30553ec8928f94e43390953253ea2a654e54fb53e900654d54fb39095329a790a653e4e43404901e54e920654d43d30f18e428cb414b22883d20aba34a0ed9bca2eb8149940cf7e211a5019a7e1d2405953933bccee34b544b3239449919cc8e303944b0f28ccd43fc2ae0a187de43f42e30a8879a0b85367329a46524bcf8a329892e3fe8bba3cb944a22d50034d990019a6cc0e3c58f6199ccf163ff51273659125388cb4a2d38c4a3138e2199bcd62256666b28989a624c6663274894d984cc12335480320088551d6c0c6124400f2ec875a003660b3418ded125ce02159400f00384960308bcd7b6d3fa516900e514412700a801a0495c6f00a801a04745ab16a9eda17885b671b4d433d789e237e443b3508439978c1a20aa838d850cbf285064f331b8ae632e63af0f089d98e4c33a0ee56df0ff96dd6d5db563a69b690f7c3de8eb426f091826d8dee34e25c8b358d3cc163038b358c9d01e8c9632b40496bd8c9d0125d9629b40196b9896d6be40496b585fd0066346177053858d844e34e0804323153853e02b84990c6e39224c414b0c8831a029807a05261030cd82aa21f8391801c3ee05158fb025805207680f5170c5c263e4b9f3e8a6092e5cb962e789b97b9c3523e896c290d8835763c3c60ce8c9a0a5836d723d786407978971ec33a8674ba303b8ba171cc7aa23d535b2278f2e30093596cdc466194599b3238cc565bca962a7898a06f590700a8491640cc1e3da45c70ce83b1170c5c664085be1709d19640c5c673785d68de45c717685de1719ccd63ed8fa6409c72178a379640c5ce71e58fb7b99c8e1729f05630ce1a16058838a38fd5614d57a81691f160ecaf68a64af32bca325609cae65f19b111e5cf0a1e5a20d5d5cf2e40055d70508f2e1638e1a3fc552b0f2a101506cfa23fc44f71d384f54f7c81a67144f713d84894e7c1d653d8af6647523b5de90065e3a43e18c8f8a32281468b895d62eb8cd25e097763fc8aaa2c48db62478e3a5df8922259a259387ce1e)) (q (ReplayFast.packedGroup 6 0x1a9810e0fda3868684317028814a100a2f28b881460c596de3108c1247387b2818a1a61a9810e0fda386152431744f91960c54c331ec8eb605284028b8a28a051980a8bc937224791ce0288c323b28dfa86980f29624c3305284020288c31532de6e856894e3589e81473c14a0fc91cd4ddd00653251cf05283da3ad87b232d937658e957e2eb8c0a30489368a295865ec8336473903e22083b235a94c50ecc29e06283b20e451cf1ec9376052957e30495863ad8c0a8a283da58e91ce1958cb602897fe2b095825e887923b286a6531903e03a8e4697955832ec8bae878889e95687823e7a6d155fced205253773ad87b2028937691ba18d4ddc14a3ad879a8cfa58d4dcd0065fd53472eb8ff1473c14a0fc80a22405097401963d3e4cb1293a4c23052892a3088cd13bacbf203a896d3adcf8a0528c8a3f548ff0f290951ecc8fe1ec814a0288eea92f47b3035814a303944a1ec901658f47b3028814a92f8c0e3c58f7236b8ebe035a33e773825e3e4a3422c28eb6405958a53297e203a87b23bd980d3e4c14a8cf8c0e0979dce2aa80a23c58f72405958a53298020a78692063838a42090a208190fe039a24a5f84eb740597f52d5c92a3208d622748ded23fd0a6052489b31e91cd21bc3ea240461f88787150ece0f660e414b8748f9255f886e79793724dd80a28628f1605294ca0ec963e22883d68ba93450ecc3b286293724dd8aca2bb98028cb97e10ece18a25797b63c593724dd8c6a2d580a25e491da8168a6a5e9889e3fd8c5e5e3889a3ad861d052e18a25797b631a8b562be814a58f9792476a05a897978d052cf1622e93724dd80a2228814a8b9958a3089b2a32e83b223f97e247b817e195908e2bc489b22e958a30890e6226963d55fc86e55f980e5608b7e60655834078f9155fcf924818fce3be957d530cc6e60949b326c91a54dacf8a88443f70fd97b93e4c86e874981521bcfae889901221b4b4300d80460b39ce521bcf1621b8fae0288b421828f92530936a93180d63088c314dac0a22d0a23a30597da3c5860a8868f6621b958240f8fae3b280f293180d6308895e8ba97ae58d88824da879291b979d4daceca028936a365848e124889e02b9bc54dad03e028936a119979e4dbc89e1e0536b7d68fba7d24f933eb903e21b95820288b423d9a23a30597da4da81d63c5860a93186ae0358c2225788fe3e497ad4dad36e4da8dda03ea4c63e4a2ae0354b433eb903e21b95822d094c293180d64db936a3c580a219e97fa5f68c166ca8f723fd8dca378889e3b2848e1ab979e11987927ca57fb3eb903e21b95822d094c26e5a4c6035895e5eb936e4da8f163e48ff63e79f565fe8e4e4345f572bd903e38e89660648a7646b908e60e5bd303a89660648ac6081a24229d5b972d094c221b958240f936e4da8f163eb80a299c97be50697ae6ca97da3e4c85e93180d62bd88a258d833699ea0f63e45b2b3c58c162528f712d0cfae2d09e5d5dedbd26e5863a6ca4b433bd886e02888ba30888f621b8ef622e8c220288b423b28c331a989012d0c89e5e78b42341895e16097ae21b8ef622e8c22560903e02887921198c325ef8c42317a48a0db97ee1bf8e2a80b4c333628d9e7d48e7e7d54b4340f936e4da8f163eb8b423b28ef23b799d293197be3fd80d619b8e3a85a885e228889e25797fa58d979e5eb81a21198c328404b433eb9e5e1a988ba21b8f1602889022d08c21473cbda2da486f3eba4c694480d51fbc4d66e14667221a5e10ebcb1a29640fb3c5a6728a48ff5028d77a02883ae1e1a26230387ee1f487de473944a303a2da3b286aa58f8cb640f80d65e9886e119958a1998f167cc88b65068e3a3039dce0978aaa03e94ca60080e697951cf02887d247362db903a60295f62635de80a21f49e5f93180d55ded20602854bf1d3a40d44fc08a25447ef1ed80a11b3c2a29ab43e7883a2da6c443b744f86ce84040a3028a1d288943b30ed83b22f28c5e8b940a302883ae0f988ba8cf87ed0f9c3e60eb8eca035a33e3238ed21cf8cd27978d42869977a8bc812e89894be963d006562626356194bf52f9b695dec1466028c8e1cfa28a8698cd28cf8eca93ea26240195865fc80f25de580b6029006603628b5f790065f8626396397f5863d7a240197a5797c3e6723d17e604c70a0d9577b2aa8d56447c2620d9496b2479c050f9c96a0f983f203543e725a80a20eb88ba0f987ed25ac96a5dea1d2447577b9c480d60f895864029581447d58a9c383e203549c72b990e125ac96a874a18925ac2d20eb80a21fb88ee2398eca1e1a18e0fa83c6604979e53096362fd82a23c2a6ae72390a244ca20d1eccc7689840a31ea977a02887b256140a327183ae1ea80d63b2878625a980a2f880a258e829e44797b221a91b684290be531922a0ba80f25f7a172797511f329a28a44740a302889c5979c18e1d7a5e5271e7161ea80d50b9c9c60b96637039833698d6717405902260643af1f683ae1f297790ebc3ae) (ReplayFast.packedGroup 6 0x5f875e38e96c10abc2ae0e093da2afcfa24b642af4ab89960ab81924e642af010803607182ad1d7d40a5198c7232e91da55e8abd0abc75e4c692ae0ab92ea51489962b383824f6940a5198c7232e91da55e900238e8abf8bd942a3288fa22af50030d48fa222b90011d7c2ae26583824f694524ab92ea0d18ace3e8a19e3198cba476875e9b98e3a79393ba22193990abd2ae0e093da265890e0ab931a063a33e5148ace8cd94465e491da816875e46493ba994a5124ff519338e9e4d0abc3824f682ae0d4804200d88ae4b1438387483813decd1a3488d2a3438cfe32d94110e0e4928cf83820fc926e3de8996009804200d92ea4bc919250583da4c6a2f24ab812207080ea0639b1d4bccf7a49b83824eb94460fc8c8e519899650a8e2a243873e9689416425891e399a0d14bbc40205152bf3b194414a6c29e842526f91692be0e08f7a3488cfe32383f24eb873e96892ee49b8f027a0930a7ae526f0e083f2323873e49b92be4bc8f4a4a6930b1f28db636e93294a6c37e265890e009804200da49a79b81c20489d5e6d6818e26a92994bcc3823de926e0fc8c8e1cfa5a20df8996010803692681c275b818e068927d4bbcc8e0fc873e00980363af8f3e9be87ca04a9b6a58490064bb941e03c933d4afe5120e0526f0e0943e0f6926e401932149bcf7a0e0943e0fc8c8e265802601080368bb92be1cf930a9688db64bca59649b81c204880ea6cf81924be52f30fc8c8e1cf930a36da2ee4af802600d92f204a87a203c9c8e6f3543f50f94cb407931550fc3826768bca228a31e3ff54373919d75503cc8e1cf492f2cc8a590e0c3823de87f22458d1a3438e5224b90164ead0225194b870a58b854d5cbf61e8a6354c0c0f270152df03c9b694b5cec64fc43830e092923de890e3468d2234a8d0e33f92d6504a47a96893e60fba0068bca4567a84c83912870e32052d70e092923de93fe36d93e691ea4590e0cf7a4ff89964b5a33e4b392de2458c8a2d28f8a318832a2b4802600d9302063829e05283824f990be4308b7647291aa4fa8a068bd917e4d58e663af8f2e3d393a94b7d2de4ff53af2fea4a14b7d00650152d73dea45a4ff52d330587e289452c707183b9499d2ee03a941d48dc33695850ff02885ab6cc85a93dee4928cf90fe3de90a691993053ded0fe265923649992562aa90a64b38f7a9bc92913dec90e3b993f231d829e28183362ae8a723de8e3a5ef526742994060cd92ce3df8c7e2ae83324a44abb0a78ab948dc33643f89964b1818e49990a64b3829e2b4a23243091aa4228b7648d52c74998c0e32190a650d9291499d0a64fa52374f9896603a8a7639d820543fc99624390fe50393ae21a83369248c0e405943e50c92ee4b18ee64958f1e48d92de2aa829a38290ba097926606394ca4b492d5532c33632b8a06854a4d54b4cb764b4a1f238e97c150fd40e924a33e1c98c0e50ecf162d054372c78cc550ce33e924540f40a90fe0efa4664b953ef40592ed4ebd02a4c590fe8cf92bd43fd0fe919a4914c3cf164c394c543fd0163468d2234a8d0e33f90fe504532f2aca70943fd32e46d90c242290be48a89960b48c0e773825e2aa92064ae8f1606390fe2d0941e9bb933e93fa2a14cbd2064c850ff0a7818e43f530f461839e22f52db323834686752373c794c53e3cf962af499726593ee3e3902250e4f8f26593ee481901650f4dc30509c0a2d04b833bd8b812afc3528674997265a1d250f49972af943a265900a50d49972658c230fc8c21265e1d250f8abe50e900a50d89960f6930d265e1d250f8abe50e890e2de94323b18d2233f8f0232383f23e393ae0aa8cb23c280461b9802634380368cf92da1cf879a503899609892361f2932e37c812a37080f27084f8f3e3a1e650f4b833018b813e3cf8e50d8abe40294393e3c89e3e354c73039ce52afcabe481943d4ddd81e788537322888f52afd0a64049435044caaa0448abd475cc4e2f351cf3999e0132ae11232a4eeb0a78ee9448dd063d29d4942bcc8a3315097259891e4754b67021845d0b9cbda0b98b6540fc7063d8454f153955e03a96e9153c0e603b9591103c40e361872914ec53a8ac854d29bca6e6c441cf3e281cd3e3c3f271c4eb72278f2e1ee9b2a3fd4c330f0a4892e0c28e2e04c23323a525304c28e6f5496f24791211ecc1ba8eb414b03a8bee0a7896e3d28c31043cbf25b540a31ec8eb6028a71603540a34738eb61ec814a028810e6068c1253184028bca2965fc4c131ec810e05283da58e91ce22e8c1232196de30895862c097fe30c8b765f74c33063829e2bd8f8e8504c131ec810e3ad981a473814a02897f238a83f279e43f72eb8ed1043c14a32d903e04383173028ed1043ceb605283da425810e4dd818a47387b28a28316963829e85090ae42298390c5c7b23ada28a05291ce02883fe5b7a4b2321980a4dc891e532410f3ad87b205280a2100a2f28b881464dca28a602891e30ca58e30496de310831637e888a))) (q (q (ReplayFast.packedGroup 6 0x2ee941942bc1020d7836223a821a0c483a22a48fea3188ba6495a3ed040c8ea08686b614b85320e881022e98c3a2ef8c4e0c7840642b927e22d50af0e888ea08681022e986b614b85322ef831e1018bba30e925650641034b090ae23a821a1ad83a2101851a1ac810247450af0e888ea08692c210186b6146852e14c86b242ba13a02d91d306f814e17d50af23a821a1ad852e146871242b88ea08686b220691d14bbcc3e8c350af23a821a1ad852e14c83a24b084065ea83124bb90ae30f8ca294650af4bb83a2086a4ee23a92c2893831200f90ae8df8b3694b996d4bbc8ea08686b28ee91d14b0c8ea08686b614b86b233783a293b8312323803e06f80b64b08bae3038c0a4b188b61dfa1064f791d14b1cc8e8c352c30e8821a93b8c8e00f81be02d80be23a83122f3a24e0d18fe73f98a7e331403f00a803e010893949fcb9a495e1ee33150af23a83a231783463f4cb9a22d4f8b016842d208cd5e914457b3fa8c61158ce0618b847a15e8561207c8222074ee7141a3d13b0dd1e7c285de82a4a4f7109cd120cc8328088e7e80948333968e6680746330d488310e1d866062a685073c11292481ce293938d073c1ce4e892c692481ce4e890164299385073e492044890e3228f8a867832a0738f16495930e3b991865318b0a4be9392217829a4e28c762f6838624790ba84c8fd22d841cf92481ce3438cfe4e68ec24e4927e42b8c0a4e28de62b6863149fc1ce4e68ec24e4a4920448d0e33f8aaa2c2938a379863336d891e18c4ec39248c8a3e2a19e243835e9124633924890e83190223308ed24e141cf9248112243802600d8ec222f8c8a18ca43e4e6a3822fe81ce33492c24e293922c48db6247927e04892db03a9c053b0d3a24b18ec292452cb36d9b694b1d0064e6467719d938619e929119dc6761a4927d33accea156400f2f2800d4afc86255c50df01990dd4a2c8ae7b946d725986d50b8cbf60b8414b2fc8149271cc6e271526f3cb96cd479cd4a99a4d4f3218d4d325c04232551930fa9f9d40ec0ce5e1450f143a41d054cc4a0545003056a605387c15a3874f8f2938111041c69a0414f7b385a5b1290c68229046d72f686d5353c3ee8b7435b0d6935d325c03e8954c270a5a1b52fbc3c20d94ac722097e92afc5c22acc5fa02849973288c9a48944d304f977d12ecd4e72044a313484a27b884ba7c644a312b84a280444d37df9f3a1349ec9263c98e2659f3e13984e26e349972639b827ca84ea7d4498f263899612d84ba6f349972639ba21319fe9263c4b213084be6ec48ab51b94722ba95e51d7deae28d9e9d185c6167e186227684617185861278243ff17483fe185861270f43ff729862270a43ab7249ce21919c2d0e2df42809864676f4383264898d06ec89206ea301087d2be51641d31109351044c112924414b2b19039044cabe044838205290224f0414b074837e0448f360e08996010803605282620e293ca9688bee2b08db692483aa070928a063903a0879d6d0ead3ca2fb896610092ee8bc93d21b593cd0e2c1120c5a459052c112916838207481123cd8996243a44a4f48c8e8cf8ed20fc92ca3028cd24f2a5a22aa8db67a8814a247928a8b793cd087c3fe4b241d304483820ea821e4f581d23239c7a1d793c23e283891d7c1d20e0821e0ea83da4f543ab07483aa0fec3c670643ab0ea821e50281123cd9ed90eac1d27ef81d222b95290e2d00e4f8421f08781d1097cf0a0a891c1087c1123cd8382265890e2458b4a244804200d902609793c292783529298f963e388ae7028ffa4fa8c962eb8bca38e8ab230983ba071820e0fe821e27b425f044900a0e0825e87493e1097c8920d4804200d9c1a70283d62f292c5074c11253283824bf81d25029321074c1d24c1900e04441d30e08c224bf41131d7838204488aa4bf41130ea8abe07481120ea838242993c1074c3aa044838226581d23dea2b64b28c0e0e2825e4a2438b3c7818e2b486920e2908208180e603a93269bb93c93dec142074c3aa0e081d22af93a5074c1d20e088aa4e041d300d8d0e12680421d781d221c88ba04483aa30383822658d2201181a222a86e622d9dc6766872e1199dca4c987ea50e48ab2af83ab1d78f7a044838226593d640088aa4e593164ed82aa25793fa0ea94269a890c246aa5b5400cf7a0e093d694181112b3c16a74e475f3de81120e0875e91993d51d7e50204443fb4f993f224891e65e442af36fa245044c2ae0e093da0fe931a04483c27b343fb04483824f69ece04482ae0e093da0fb8b8e51443ab3e889162d2834688841131d782ae0e093da04494520ea9bca4c643ab0ab83fa26583824f6939a0ea8d1a0108d0e00d837e0748e5250d41130e093da0ab875e50a890e0449bca8cd94465e491da55e8acd0eac17e06883aa4c6475f50a83824f682ae97d94521d783ea400475f4ba83824f6875e400d40a927475f2658bea4cb91da55e8ab20e093da1d78acf4c6899696d93991d7c8925b2a302) (ReplayFast.packedGroup 6 0x55a970e0a8a1d28c9975e0f696226c490be48a940e850973d484c7ce1f2812d483cc563fa8aa53aec6e23ae4c933248c02484516b402970d38de4f20a7920d26dcd4a4f2916a38d486321892be26d887a221966d26dd87e59747d77eb8f3e7e944872fc918248a848626d463322b8631085c0a62a282161f553cb352806a24c47d705381c50daca8a2ca41af2f381ae0868c5292241af2f381ae0868c5230e8222084836a2d1a4e21f541af08682222f39a322f393ca0888c4a30e8a5208489ee0868cca06b99be68b89a628a991640a996106bcbce4f282223128c3a294821227b821a33286a266f9a2e2698a2a5f5996265781ae2a5a26671653cb08699e54e8cf124e898454f0c4224f7a42d4eec7522f343a7359851a37b40b702d83a54e9cd661468de94e8d01661d539b4e69022401984d4e6d84a40598791d7c75e7194f1340a8f11267e1822678bd62f896054e5d012581539321e964d4d4d3526e1538f40199313bbcc024e38eee3d8521b2bb92194e3cd6235792114e2d01e5af4a032be94e90adca028ad82b54d4d3527d953873108ccd219c87621996754e0c62a18e9f6d4d7df2e191a00148fc5ea17bd23e028459717b859602842b73e68f9e31382b61f18c1e6ef9b2a5e58d8e9b053531379ec10c7cc1e88f43130c4831e6ba53431f6a3714cacd6299853271749ac54c2daee6be8f466ad4a873f19af1230cc4a2d18c3a58ba1d62748a591d3cb4e2d293410c4ca2a0c4456313ea401116c45a028442b12f856105ecfc667240d745c907a05e40af10a9a363148c3a8fa8a866959a6267c85ca03580ae69785f22a19a5610a9a369058eca1399a7102bc0d602b8a866959a6267c85ca10a9a363148c3a11087ca13e85260dd9a726909a5e10a9a362ee8bbe2e9870e1bd9a7a3db9a5a1df8f461cb97a1035ca866959a6267c85ca10a9a36035845711080a1035d9f26708a8669580ae69885ca17c8a86695842a68d8eca13a84b61389a726909a5e3598d961ea980611740af2a19a5669899f2172842a68d80ae005845601f844e3b280d667084ea12d88d22309a726909a5e699874e90440af2a19a5669899f2172842a68d841a3148bba30e8ba64c292f21c386f61c09a5e0dc88d203584424c980ae67081f2138949e0fb972e407a3dd02bcc523128b4a2d480ad4c9da5e6968a866958bba2ef9a421df820f12c872e5bf40af02b804a047820e057530b0a192f12a1c42a68d932a110932610a9a3669d9a6267c930a6708c523138c4a30e935269e8fda3f1935e4bc86f6696883a5c787f66998a8652c9a2a08c9a6e2968a2e5d3535f10a9a364d49a5e4c299c22ee8ba612f84ee6909a723658d66902535310a9a364cbcc5230ea3b54cada6269d99f217880a14c2d2f210a9a364c280a6145821280c9a294c2c42a68d92f21c39a7a4c9807e1068c523138c4a2d28b462d48c3a0579a623f69a760128fc602b930a6909a7667c9a5e10a9a363128bba2ef8c3a69a8a5e28d86f61df9a5a1cb98b94c9c42a68d930f1c092f14c2d62e87592ff2758a594bec8ee1ad52f33148c3a0dd527f264812d490db4e1d04fe7313a5f92e6c09607980f52a4cd5e490442b10a99f269885d62a447d73128b4630e87d52a4c5f60284a8707681f26869a2a00f9a551f5ca5a25447bf1ef9a3e16d9a351efc5da1699a751dac59a74645ab16a876a72a85b6733476b17885ba7e445ab7379f9616c9ffd0e5c70e16a431f28d9ad50c4ca2e6b7419f83d92f500fc3a2086831223a8a9287b8a7e00f88b63e8941a2f28bba06783963188cbe10183621da831d1dbc45a17d476b9a286b50c7ccbe3288b35067c3a223a803e0868a9287b88b65068bba2f28bae3e8831229f80a606784060d18c620d8831e08684061f586b5067c3a223a803e0868a9287b88b65068bba0c48cbe0d18fe502fcb46953403f08683a22a4a1ee2e688ea08686b60c48a922a183a2086a1ee0c080be067803e1068452674430300d804206f403f0c48a922a180be4bc803e49f85461da876e475403f4bc80be0e8821a2a48c4293b88ea33084061ef8302151803e98652f32a483a2086a4ee23a831202992f20c383a2086831223aa4ee2a480a64bc8c4e2a194214bcc4062c281214b0cbda5b8527f1d4875647552574958aea2b8950d495d50a2be99613f4cbc23fb8a952a4c21a0e8a4ee23a83122a484060a18fd23108c563fa803e65b4fd33f487d641f4fd33f482861ac86b6110871220685f53f4cfd28ee86b21ad844217d4a9302f831223a821a0e88c8e1ac86b633184422e9a1062a48fea8618c62966a61a0d1a5da151482373e882274051d33288a5942bd926247994d208ca2673d410300b803a06f40bf23a821a1ad851a1ac83a242b80be22d85f605395d502fc8ea08686b614686b217d83a2086814e06f80b602f88ea1ac85722068fa290c831204083620d7a19e42b86b64748c4a3f984060c0a63e14b88213f9c0b602fa1063f951d33e88c62)) (ReplayFast.packedGroup 5 0x61b24d8f2a05088963e89782791861a1cf9c5a028473f05088961cf9e8623d882a3ee86f27a6461b24d8bc2050a5422259e46257a15629b861a1cf9e863ef9e95186c6ae899a5229138dfa2c4822e186846929bd3a67a48e7e7a54a6771885e27a148bf3598de91cfc95e874869a1a8837a299873e179856e78b9c6212a84ae6d89e929609e8e70681e29669d651cfe1d2257873e8c1a52622f846640798d1299d4de11994e922fd01e61d473f61e8466635461b78d84ae1319b51123d34695f437b22f837a23d889622788a21a6848e1cfa51229b8afa4078a6655b96f65c796268c990e61868c6a5d64a674818a66992899e5c396f25888ea7530974929be5121cf848e22f837a23d889622788a21a8869a5c2961e5c695665d88a6a42f91ca4818fce299975e3af92721e68f4e3999e7d1cfc48e22f837a1a8869a195a51223d88a21cf88f6225889e228885e40190125d793325c293365bb971a5598f1629a818a0cd90c20ec921e5cea32e30581ca5d48f727588ad23918dae3ef8ea51cfd012587448f1a6837a22fa51212388f622788a2401873e42996f1123c37a23d88961a6a2a65c7869a0de88f6228a2a658986a212388be217833655b83b25039741123c48e5bd48bf94490411cfcc8e5b7873e334a1622aa962255a973e29b970d153c0ea586448f524a2ee22f955e15396f10d3c772367848d071c0a607281c60d3a34a71b527349c88f6228889e40796ee5c2961e1e6818a79ca2fa75752732be8aea5d1454f195940e04b8dfa0f6a4e691b88f6217854e49c80ea5c0961a5c59b120a8879a3c2818a42f90c279a9e7644ea20a87a52736d68f4a6da454f5ba854e4b250431a8869a51a869a1a8904252a837a42994ae91b940e5258dfa93d879a79d50431a891564108e41455c2960d950431a686a2410947e5248c6a49c949a45590e549cc6a21a6a48e25794b240294ad455caee5288aca529927649c901e8cb94ad410c37a4dc4c9f36d9741299d366922477b3278fd9123c48e1248f2e1de497740496f511ac97611a975d25de1d28c9846f40197610dec6a21a685920de446b874a3250dec7aa1f388e21e192be4079006874846a4ce933e123a40e33c8d060de446b22ea1d255b94b25d896f65c482a22fd81460f68f0a5d696262ce8cb2221818a6c49e867919d6642f885a11a846e072922a4109156299a14225d52bf1ea87ce1f487865bc94ae))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317711826952),(3,8106861544951447),(4,7154040715702963204),(15,25682068111),(19,14315832778760),(21,4758338403678032390),(27,6561611423455139883),(28,201515),(40,88108),(43,55399466),(45,13145724755594),(47,33610372250),(53,11440149518883332),(56,8670502059351739),(62,8776950940794018),(63,6836922120737924),(64,21245010063),(65,1097437181697876631298180),(67,9856644067895313),(68,105667),(69,4186954599251923601),(73,13766481745545),(75,13766483845257),(76,8670227179314823),(80,95927),(81,59091616),(82,2784586084132881),(84,32131618447),(88,7050432593597062),(91,1144853203347104338948),(93,10314249611252740),(94,7433265167522312),(96,3589081871039508782596),(102,93843),(103,10103418664002056),(105,1921456566119264700936),(107,4439155487956083343),(108,3501489495608205956),(109,14321487258247),(110,7296453022138001),(113,3717769756053413513),(114,27690344591),(115,99886),(116,2328765536669722301076),(130,6362500855786379272),(131,1774171966985063916071),(133,16452051345033),(135,4547524318470662752),(138,8424899991936154),(144,20151465702444),(146,14675322630318099),(147,3501491213863829141),(148,31328406153),(149,8601641915870372),(151,3811435706829984263705),(153,15695473642133),(155,18973426985476),(156,4205497314038876296),(162,55915673),(171,5911824444034404872),(173,33754017433),(174,57753759),(175,1071787896534285455880),(182,28938422462472),(183,7223873141223953),(184,19257708261908),(185,785376304128700459016),(187,33746426564),(188,8669813247656601),(189,6520674013221508),(192,26213949583),(196,14527778298381),(197,59085505),(198,9330740770671108),(199,33484271257),(200,4187445528637821604),(201,15146515781258),(204,65389201),(210,1792762621681473227908),(211,8422146373936296),(213,1182384384219665763208324),(214,15146520508043),(217,82068),(218,8423454732787855),(222,13286660980776),(224,15833180736585),(225,8880637338467855),(226,4293630721264738351),(227,19662099983374),(228,10066995192540174),(229,32927984173),(233,16042560676517),(234,4293630721249009164),(235,15145852572305),(236,1317235756244677137),(237,21379690544654),(239,65355417),(243,17131724417160),(244,98975),(246,59081375),(247,78481),(249,2127673134846066193),(253,64864961),(254,50689695),(255,4293277223831756333),(259,7335878853892539431),(266,2001606773200131081),(267,20072003291652),(268,20080728494117),(269,20075359784997),(270,20080190573060),(271,15903245291158),(277,44386860),(278,60115500),(279,15691170269828),(282,33344802856),(283,8881877509521448),(284,10312738058292742),(285,16448427742887),(286,10351839440555529),(287,10351222039006726),(288,10351222040579590),(289,7586881547922321928),(290,24471752326),(291,8812476491190439),(292,30914203270),(293,10492441101620746),(294,30917873286),(296,4186670920545378345),(302,10281332988987908),(306,15489718099083),(308,11440149525961220),(309,5851883828957705),(317,13150294198918),(323,31322895015),(333,16865848279194),(334,3321064998818615430),(339,1847706388204150333961),(342,20079520532996),(343,28642218644),(344,30913940105),(345,10492234943190538),(346,10492234943714826),(350,8424211452886682),(351,25009673866),(352,31455795371),(353,31452124810),(354,17273598334602),(355,31455794826),(357,23666968636),(362,23666909229),(368,46221357),(369,14320000879184),(379,23667496100),(383,28641167508),(384,1750639122732821512),(385,10351841726713381),(386,17144231340728),(387,33484810936),(389,8385307077534255),(390,6803458155954238),(391,2254708166550431815842),(396,49112223),(402,2153197032738893156502),(407,21918982287),(409,19664387989023),(412,5444223103877529105),(413,26222862385),(421,33481133752),(432,21035958691346),(433,21043475934259),(434,2237519157361923594),(435,9857678891561489),(437,5851778945556),(438,33618519735),(441,16655125669522),(458,7335878509758284834),(461,17143946896533),(464,31320527015),(465,4439156315417570995),(467,8636626584839842),(470,30922330279),(471,14319999819853),(473,7614282086575795),(474,7428291974668),(475,60119722),(476,13081444705446),(477,53840027),(478,34022746317),(483,151309),(485,10915477798539807),(492,27824827537),(495,14522669627949),(501,4403688677870694442),(507,2996169743513440806),(510,13080635955259),(512,27435730236460),(514,57753739),(515,1551520861901215186039304),(517,5660923447027979295),(519,7755020111804075),(520,7331843128193036),(521,8811239545853579),(522,25550480554),(523,147225),(524,32004726832),(525,49108127),(531,4902736579635454472),(536,13219151821887),(537,4546183591935376943),(539,25952346257),(546,65655527),(547,203557),(550,11971292036370964),(553,33469329055),(554,7895338560037400),(559,17073763340453),(560,31328144037),(562,174879),(563,14319200804929),(575,66437791),(584,22967089928777),(586,59091664),(587,4042980011763404944),(588,11406618723912196),(589,64586427),(590,7753915220167812),(594,8848419869525154),(595,15696548434117),(596,14595962014340),(597,15695473642116),(598,15696547383940),(599,65372859),(602,2143357926891024847368),(603,1549749397164411139404305),(604,2143865151686605611144),(605,17339882167336),(611,8175442374234153),(613,30659676804),(615,17072550654041),(620,3092013497195602152516),(621,1145665436783329171469),(625,3418182885061137),(630,21516594318),(631,8601024915120265),(636,15970888681608),(639,2092913038010362900),(640,4546041892382745142),(646,16451657373322),(655,11688643994617868),(656,3242263575798286),(657,53310635),(659,4402421487757451276),(661,54631108),(664,8879680359006262),(665,13078204021805),(666,38401764895),(668,1016014860589587770385),(669,11759150178274318),(672,4439965969909390998),(673,4403690527253647421),(676,8883537143517845),(684,46221356),(686,1126911498020117295633),(687,90276),(689,5174534479501606426),(691,7325781855590929),(700,4903334301642531342),(705,54368913),(720,8670225161075864),(725,8601029356923560),(726,2092913033848825864),(728,11970670340647492),(729,15691170269845),(730,11970670340647444),(731,1750638641696484369),(732,32935873173),(733,59087561),(734,59091652),(735,127701),(736,33476151449),(737,64072388),(738,15696548432533),(739,14112633700895),(741,11547631627283976),(742,4758337853920645636),(743,3970570573867218586),(744,285798432680011037745097745),(761,8597104265027629),(763,41756817),(772,33476156057),(776,59081403),(777,28641948325),(778,23642528273),(780,27556394129),(781,7786519121491432474),(800,30254925989),(804,17143954774724),(805,27553502854),(807,4546676860354089512),(810,896327513966534466572),(814,24202299088921),(822,261619953289292855430646852),(823,31319215759),(824,33481134776),(826,2237308258629995012),(827,605607847986775398770361498),(846,12674428250394664),(848,16040818209448),(851,59087505),(853,1876493624525727752),(858,59088529),(862,66450676),(867,16042699105430),(873,10315903189158404),(880,16934033520280),(887,4367733621030212258),(893,31452124815),(894,33347178664),(898,19662509981206),(900,64073941),(903,53303467),(904,8389716693832866),(909,1750107985870594574),(911,16040145817797),(912,28491950096),(920,8389851439222864),(937,307503165943301340067285450257),(938,20493313791503),(939,27287548348932),(941,8774747353869986),(942,17212950832827),(944,16377276037165),(946,23129511976),(947,199463),(948,59093185),(953,32124522121),(954,1876317633397928465),(955,17144227412181),(963,17138985554577),(964,33873248814),(969,4367592540483716258),(972,59064474),(985,33484296376),(989,32936921749),(990,8812546560193707),(994,20072003291657),(995,59087555),(996,30253331089),(1002,8847113526539938),(1010,17419642189989),(1011,129780),(1012,17001682408639),(1015,221977),(1017,122067),(1024,27702433451),(1036,17350642942522),(1037,208749),(1038,26349670917),(1039,8777844836627109),(1041,17074569463976),(1042,204595),(1043,8600133716504724),(1044,12806295212199),(1045,15240887951174664),(1046,137993),(1047,207625),(1049,7516303143849202714),(1051,201485),(1053,207629),(1055,13150296821904),(1057,1876070171072537096),(1058,217873),(1059,221969),(1060,17144228196521),(1061,4405617082800713),(1062,203541),(1063,204565),(1065,65389249),(1066,23801450149),(1067,2328115855856634202688),(1068,199475),(1069,27295045803),(1073,30239437460),(1074,221983),(1076,8777776389260450),(1077,41755271),(1079,7495393221130),(1080,1750639122602799633),(1081,1750639123141246489),(1083,1750639124755791386),(1087,45175972),(1088,16037320680103),(1091,65395899),(1092,171823),(1093,11759152459979334),(1094,203637),(1095,81941),(1096,8600954436118540),(1097,31316856463),(1098,64087730),(1100,211767),(1101,8777846443307177),(1102,215863),(1103,14595962014357),(1104,204601),(1105,213819),(1108,8777913827689634),(1109,109216),(1111,64584891),(1112,208769),(1113,2182315359256980497),(1114,4473985947746462760),(1115,17143951617705),(1116,208709),(1117,7011619336587609122),(1119,66447585),(1120,215881),(1121,66450110),(1124,50668165),(1125,14595962014345),(1126,170769),(1127,50687647),(1130,217935),(1133,19662509981209),(1134,2183831177381321289),(1136,7444104811786046486),(1137,208745),(1139,15962006673422),(1140,54631114),(1141,17281662946454),(1145,11407237869474308),(1146,1587452352362197524),(1148,3085761198471752987665),(1149,8670227165942407),(1150,8670227174593159),(1151,16455287541928),(1152,32125832838),(1153,129785),(1154,15147331818117),(1155,17276423732878),(1156,13769847939209),(1157,14311925769224),(1158,3419216096809497),(1160,7984500744212),(1161,15696548432516),(1162,215833),(1163,27836909713),(1164,10281058111080964),(1165,10068167183053329),(1166,7755018634352811),(1167,46224548),(1168,4494186256330477735),(1169,19257708261896),(1170,20080191622693),(1171,59089056),(1172,33479303328),(1173,7895345002488392),(1174,14311925762056),(1175,11757088458169870),(1177,4546678719538799113),(1179,48060587),(1183,11565311005257),(1186,16930135162511),(1190,785105595571998831121),(1200,11970670339856969),(1201,59078292),(1204,17144220058281),(1205,3825926647516031552),(1206,2143357926889411850769),(1207,4184979313560670745),(1211,53311124),(1212,108180),(1213,9575653082669576),(1214,12736903856784),(1215,7754676517046921),(1216,2143357926889411858969),(1218,8600958076514924),(1219,55407269),(1225,14507875523085),(1226,16040147130565),(1227,64333477),(1232,8777846450663593),(1234,6677218756628),(1235,542573347302351953236603926),(1236,4185192348230111782),(1237,2181820919266419214),(1238,8775571987590818),(1239,4293630710243155471),(1240,14044990863981),(1241,129691),(1242,129741),(1243,8668643136982166),(1245,22860087341),(1246,129723),(1248,8385296055686671),(1249,33747742880),(1250,8883525435572766),(1251,8739768853895232),(1252,4040791002454978078),(1253,8741137874743320),(1254,33887977518),(1255,7895069034315793),(1256,33881686062),(1257,17073763345061),(1258,17350645315649),(1259,59091651),(1262,4439156315419144887),(1264,310080955790626680631388362378),(1265,22962928639502),(1266,11407237199202829),(1271,16449637537418),(1275,17343520473624),(1282,66422459),(1283,59085472),(1284,8530729333014690),(1286,64609467),(1292,99993),(1298,59093151),(1315,16796599294612),(1325,13219823956631),(1326,4186670233081126953),(1327,16449639108775),(1328,1750498178957590033),(1332,6765303648508432),(1341,7050087910122048),(1342,25953136799),(1352,2328115997146575047184),(1354,30248877718),(1356,12736898866825),(1357,2162474519576435314850),(1358,17144220045977),(1366,34016174240),(1373,24202298038801),(1374,211791),(1397,31991879306),(1418,1967092831809968650),(1419,28507736741),(1420,26486067365),(1424,16174089332370),(1425,8879672565719569),(1426,17350644515392),(1430,2787442124183145030158),(1450,2328006287038678049295),(1457,13287999749782),(1460,33604335282),(1462,32139498190),(1463,30256759449),(1482,2328764796421356683304),(1493,33616919735),(1498,8775778146021026),(1499,17143958958249),(1500,16383207118025),(1501,970258182476773200905),(1502,2198483185216870440456),(1503,11440149518095364),(1504,17205418348711),(1506,2143576213353649967630),(1508,47270111824),(1509,4494115958587740834),(1510,17143954770068),(1519,65663726),(1521,896327513761860304401),(1522,2143575159334315774473),(1523,3735817411837107844),(1524,29582531227),(1529,4185333223974271023),(1540,64320160),(1544,8213794830512817),(1549,25549696675),(1550,9575172044759566),(1556,7442766772962079761),(1559,4042479850026181135),(1560,8739896604500495),(1568,129684),(1584,33737496747),(1598,9293627406424585),(1600,17144231325849),(1601,30914203275),(1606,7261750340919872),(1623,14183645102673),(1638,59093200),(1649,32126883466),(1652,17279518606498),(1653,1749476389053805076),(1730,11757088458445326),(1732,19661164658193),(1738,8848415572717730),(1741,2787442124183280833038),(1749,15966582935560),(1753,14321487286926),(1757,53840032),(1758,33733826186),(1767,16930534669974),(1774,32132126375),(1780,1984368424414622225),(1794,64583327),(1795,2143575159334322085929),(1797,49888921),(1799,32811634804),(1805,3753197108367465481),(1814,44646445),(1819,11565311006345),(1837,25545964589),(1842,4512023838823888015),(1851,14317562913837),(1890,1750392832935080982),(1891,55935647),(1907,65389264),(1923,11979542804607061),(1924,4402421487757457456),(1932,17213353486002),(1940,46226083),(1942,20217633197577),(1952,16798739153017),(1962,1959109058080488333380),(1964,7568867561991580686),(1971,53835424),(1972,8775229331034760),(1975,53838495),(2022,33080071870),(2023,82053),(2037,4403688677870721066),(2059,6486179376559672),(2063,1921998405724320063501),(2064,4313690220284972174),(2065,13493733718072),(2070,211743),(2073,4402422032144560149),(2074,15970884165688),(2089,16798722586681),(2108,7331012052812296),(2109,147217),(2110,16383207119558),(2111,2127673134846066202),(2115,59091649),(2117,65663678),(2118,10351428197436934),(2119,62487739),(2120,50672264),(2121,16383207117454),(2122,27836912270),(2123,16383070510219),(2124,213845),(2125,13353362459780),(2127,16455553885338),(2128,9856648229432337),(2129,2198916836179791387780),(2130,2125489689979423114394),(2131,29581740171),(2133,32138435755),(2134,16864779538629),(2135,15489719176334),(2136,33479309472),(2137,8739490763428382),(2138,8531072656442530),(2139,16864778488455),(2140,59085457),(2141,31455794831),(2142,17209454072986),(2143,8881879388569654),(2148,17209452222091),(2149,32797448837),(2150,896327230841352891409),(2151,33612203674),(2154,8283473964521114),(2155,17005177570466),(2156,9436912354597380),(2158,9859944751049745),(2159,10774465837557287),(2160,17205419664531),(2161,4184979313560662545),(2162,199467),(2163,129756),(2164,253),(2165,28506688165),(2166,26671762928684),(2167,27432946341),(2168,65634999),(2169,66421431),(2171,16452047937679),(2173,16867604926632),(2174,29712021170),(2175,5912986078203382852),(2176,8811239547181722),(2177,13081841052814),(2178,217903),(2179,5588619149530911263),(2181,9432784883685892),(2182,33484271767),(2186,9857679023157780),(2187,4042486453819972160),(2189,5912387944550011462),(2190,33484288184),(2196,8777842685210793),(2198,8883534302867486),(2199,19661701529105),(2201,32123213450),(2202,16042560671909),(2203,8671741699261602),(2204,4493798608825569936),(2205,8883537141147816),(2206,10066997341336081),(2207,29582532301),(2208,15420595675727),(2209,1750392832536624665),(2211,128660),(2214,8881876167344158),(2215,3500820990655270020),(2217,129761),(2218,160001680983323423639778745396241),(2222,49903282),(2223,8738252460667415),(2224,64835751),(2225,15420046226005),(2226,8671395412546198),(2227,29577003156),(2228,8736602387934743),(2229,812721562863855217672),(2230,17140188532903),(2238,8424486197076111),(2239,29569924756),(2240,13081841319566),(2242,57767584),(2243,57767572),(2244,32805857988),(2245,2310029153333151357609),(2246,32138447566),(2248,16385888058530),(2250,8883525434524190),(2251,8775160610521762),(2252,32126884011),(2254,7330466055092269),(2255,115353),(2256,30255718093),(2257,66422431),(2259,17140329846928),(2260,12660651620364),(2261,25953917609),(2262,33213237383),(2263,15968868061832),(2264,64078549),(2265,7323855017498125),(2266,25953910937),(2267,31326309001),(2269,16105368278692),(2270,2300806873320189403272),(2271,53818516),(2274,7929771315244180),(2275,50672276),(2276,25543126158),(2277,14389802781321),(2278,1443442098927313420),(2279,8775843361131652),(2280,17144228180121),(2281,20278161721869),(2282,32122162831),(2284,3418735867608593),(2285,32941099674),(2286,32126883471),(2287,10351427123695110),(2288,16867596249737),(2289,20218434833935),(2290,27690343953),(2291,32122162822),(2293,8881880743051304),(2294,4438239733018340501),(2296,26678876468268),(2297,65910944),(2298,29576481434),(2300,4829407945452687876),(2301,31316856454),(2302,31316856457),(2303,24471752329),(2305,24471752335),(2307,32125833383),(2308,16036109831814),(2309,31317904009),(2310,19662107328025),(2312,3752846776486359593),(2313,12804953034917),(2314,16859401374340),(2317,32123213455),(2318,4205391761190768790),(2320,8776396620525730),(2321,4530145099213014178),(2323,14321486209675),(2327,14252096430734),(2328,50688159),(2330,15691842407049),(2331,25952349856),(2332,57776835),(2333,33481130649),(2334,17072682010257),(2335,50689714),(2336,17344739760237),(2337,25949456529),(2338,53821594),(2340,114883),(2341,129696),(2346,4548369845210663060),(2347,25953123993),(2349,29569659540),(2350,64087739),(2351,33484292792),(2352,25009673871),(2354,2327141174671534258206),(2355,6556962062936210),(2356,4263160532183048),(2358,15420849431117),(2359,16040145816196),(2361,25953136800),(2364,24202295128593),(2366,14595962014368),(2368,65369759),(2369,65371323),(2370,48318100),(2371,16655125669509),(2372,98969),(2373,2273317041793425569442),(2375,4295322396969738382),(2376,27835835019),(2378,25953136816),(2380,25952349872),(2381,2327899046457281884681),(2382,19661701529113),(2383,50669713),(2384,62489275),(2385,25953132704),(2386,2310277371435572538385),(2388,1750392831999753745),(2389,2069391371005626440216),(2390,62487735),(2391,7893819191747089),(2393,17212937433777),(2394,17350658479828),(2395,5921439236297348),(2396,49903274),(2397,4184979313552273937),(2398,2273154771677527223440),(2399,14871640494247),(2400,17073757835401),(2401,30249676976),(2404,25949459104),(2407,2182738192483231761),(2409,7297070828166278),(2410,11911330875537),(2411,17209452237963),(2413,22962928639519),(2414,57775764),(2415,8599510254410288),(2416,15415736566321),(2417,30256766665),(2418,5174431337616544794),(2419,8389372021939873),(2420,738988346639628114956),(2421,62487675),(2423,2328115997152212191802),(2426,4547518257851814439),(2427,3419213677212177),(2428,15489718126728),(2431,7331833062660668),(2434,16180409634984),(2435,8813023832140958),(2436,11759150042456590),(2437,8878985371221535),(2439,20075359783428),(2440,29582269073),(2441,4902735617424890888),(2442,10103418794548232),(2443,17336668029489),(2444,8878989144768023),(2446,57775776),(2448,45437585),(2449,8738937776423440),(2451,49903267),(2453,15146256009364),(2454,109243),(2455,19735533105169),(2457,62489271),(2459,16040144767620),(2460,65395902),(2461,15764327850157),(2462,4902736167184380433),(2463,8701967509033095),(2464,65904845),(2467,16383207119502),(2468,8072367464355017),(2469,7896445199943824),(2470,33484296417),(2471,17347404677166),(2473,57750661),(2474,19662099984910),(2476,8883532682281565),(2477,1750498317336067606),(2478,8883523555475984),(2479,17350625641006),(2481,2291005065728112996873),(2482,8777844702417592),(2483,17142348886200),(2485,1163698193149439382459524),(2486,8880643780952654),(2487,8881056097813076),(2488,53835412),(2490,16037454368400),(2493,5357938585176137),(2495,8777707387441829),(2496,48581280),(2497,17143959761095)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29036,get4 s29036 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29036 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18481f242983325f08d8a3a39ac619d8c8e3c58e162af87e25cf8ff63598f565eba15628593c11f8ce161088c0e3238f1692fa4423dc870e3fa874e8c38f79184c2362a287e25ea86125a98f1240a901219b97351f8c1f22a2823638586123c5868a257858e00a803a1f488f2240889e22883e23a38ea25f082ce6b1a57a825468b1a28f1240a866e19e949d184c1f210886120cc90a632386763a397c26b18d8a376a15667496ce3de461323e86121f8886d184c1f22af8e8e3a897c28258d8a14884fe5b0a0527da9dda23786123c498452e6c95e5e981f123ece8e3a897c289ca09508dca8a2af82365f197c1147d7ae3fd42372a28abe07c82363858e8e3a897c28258d8a3598de62c28e5108dca8a07c8abe2e682365f785225f0423721b83ea147823623e88968ee4b9b1278a8a07c8e162af8e8e3a897c2746a09614985225f5a2fa2cd9be623c9dda26488962e697eb16485815f8ccf28c6564b40a96495f7ce8e81488de59299525f6d00665557d7403867a4e657cb3a38ea2825503f40f8f715f1cd6641157c33a38e9a82757bb5ec97b7325a6e216357b31c387023d957af2078f795eac7d221b49db1f7990103fc0fe27657171ed8f65403d00e5c5447749b847537ccd8a3598df15e9c4428cc432314f8d9e0c857a327489592a2ca8a7ff979f396a0015e3c9aa7fc56f728d8a2e7fc96f67fd578704e81711d6c75a2eaa3415dfc3ae2dc46e72dfa1d5096c25a1b9577701480f55d4cb7e58b57473dd8f615cfc7028a340b705380b516ac3f20d941e70799b060779b2d07cc5f216a41e707981f270c4a7f29f881e85d572f3f3870e620546f8cf831604b50270e88405403d00e5519026550500f403946d5c5d506540900a53f57032648b2935fcd7e3619f650c9cca20c94fab264895506fc1d606f458b1088faa1624a8b3a38e7682a41c708b8a8a56186b622881c55bfd5865b08d9a702478f1798e16510473f14b86b623b873d05cc052076a3c61e38171149c9e6149562b35296295bdc9d2877550b27996f5416cafa5424b9b01496ea4168b9924cc06a5df8931035c06a1748a360358eb9149cd8a149a269542cae254256f708b8b3534dcd3628d9775542caee54256eb04ea3f15b8c73284656d71f289015b3cc8e5b3426735882660dd56cf7738f1603856cb6269846119972d5b0ca8a85556a7970972e19b984559bd92e651891e647468b1a286921a3972d1a2c68a53f46bb16486b9597e2826598ada65f56532b6951d153c0e6153563f51c80ee576563b0cda5c958dca4686a4d1f58d8d1e664563738b8e2a5fb51f332c906642e91a247c4f277a28f2678a561b73c96137bb85de81455a738b8e3264d55a336f9b69492c66e6cd51bb2239249112c44a02849b36e981da76b492346e89b224855938b28de5562db5a78f84aa78953cb568891e569440f10390f90f3c3ce430536f31b97c54d0d1ca85151e73bc93413e9cf2e4db400f2ef800d3aeca364f244f73e98eb9017c05e47940bb02e84f5325c02a3255587088a1ed560c7ca8c5557f225a369093e64e09341071f2810555ccaf699e425f2fd825d557c0ce5f24c9f36e8c9d0f3d1aa0f354eb618965206496a50f3ca060f354cb65e855e665478b583878a63554c71a780a11d4c75290e4c130399b592e0cc023d843cf2ab9b090a3c7de3bda21a3bd8c120a38b821f783ce8db8f6533bcfaa33b54a740a901666454a322e933a40599ad526ca9a044549752587153c9c5de717443f10f877d250ca5629689423c9549778387111d6cb0283e443f2f3843e1d6549332185f62978a5a2c5a1d551fcf6a87d8f7151bd01a54f525f2b0925d51acc862c0a27d516c226084a301510c586006845d50fcbae2ec9b9d50ecf9e85d5437362a31a411542740599b54d7d35e76b518b34291890adc2b65ef542367497bd507e16a07253fb40595411a2c6921a294a94f8d01664353d37d98e7e7da51af3058f61462cd16394505740a901663442af0ab80f24159189469c4667dd4d1f38c80a1344cd123478e513bae51e2cb49bb2bd8bf203a818e3ba8e662bd896698491a646b918242389ba3a682054f3cd8a3dc537363097bd4d1d0125ac525f068925d4cfcd6635b8f6d0f5c26204341bb0f581b94ced0129b752c34b09982874901266252cb32383ca33452c34b0992a874998a429900666152c34b0902266152c340592066624c9f32797654afd2be4b09f021789c894b0c5da1779d154afdd427c885d682742af2fc80f20ab527701e823949ccc3e311815d487d19211751cb24489162a5811116ac5aa02850431b7a1c13d3c58a3f54ecb2eaa7052f9cc764b0476b6308fd5167cbe61da9d221679fc91dac5ca1669cc516ac5aa3b28f4e16787693d3ceca7f085ca7304ecb17385d21689cb11e0cf1e886878137acf1e1e04ad72478ad64d24a6f19581fe0799c35299deb67a989a27ab473f0de8ec9186c73e22588fa1a686191cfc0a22259e962258a65) (ReplayFast.packedGroup 6 0x6d86123d58d8a38584222438d62504982294880fa4f7912906dc2361ad85f604c92061238d8a8558b063858f1610884a612b86122438d6250480fa16081b62e2821a0d941b704c82361ad92063c5848e362a15606d8fea1aa84ae1848d6208e8dee23e92ee917423b38583620d7a19e08e856e3dd93c112bd4a65c8423b29188fa85e947d06dc3665fd823a49da45e06da39e51f448f5bd97be08c8f1104cc236509813212384f2645900e5fb448f04c942608d85f6123850a1a684765fb448f04c823617d94260b3d6ce1234133509823604c86a61a883ea0d982ce5cb935202197ba23d845e2258d6690983075cf822218a42cf08d942604c86a20c14133509823604c869a12b841a146972e5cf97ee5ee82ce18aa3328998e1624d8042114a1ad12bd42608d869a0c1c0a217d8afe1da97ba2a2a33290d863d04cd42608da1d20c186ae5ee85e604c97c65cf862a0b3e2fa7b7a1ed04cc6ae17997ee5bd86269998fe61658dfa4e989e222881023ca8d8e94481320b34307509823617d846a5f984d612b864223b83660c19c6e67190471bba47d135d7e617d8dfa411943625e8d6213588ee0d997f66dd97ca54295322a657f730fa30a29144d7129a58213557e75f997ed1cdc3661c387355b3cd9e5b352434908f65403cd9e90384923cb80c260787aa3cb889e8f6448f3f9900e5fd848d645cd964e958833598f6561fc51a1448f661c398673c5981d618cf16607870e61888ee2388f123fd586388e8f66305982735991fd607e28e0d9981b23a8ff5605db9a6f985ba6c1580f1c0a37d250e6221068d6636291fe3948b1a3458941602c95e8cc58070de880a1358c42959580380e9cea1779ee95ffc5463d9a3a23dc807a3008c16048a16e9a548df3c58e161088d8a37688de39457478d397468de519717d84225ff85463dc8c028d38c1646586115ffd79637885822cd8e3e18457fb20299c518fc89618f94d15fdcc4231788ea0dc49df1a888e223a945613583666dda3c22774a8b950a4c22a2476b4de8ca61da462b18a93d15fcda466ab872e6a757ef5f6a09e396a0a15f9d6f696097a518ad7e639f9fc218a9dd95f7e05239fa04d5f6ce6639fa0a9123e66612357d75bd973e1428d9e8eaa40e124889e3cb80c63fd8c56383a041129d7d63a29f067da84a681457d7908a0495eac37a23aa67125dc9765bb56db5b68e8a5ea47e70f887e623d56db5b69bdd5f2de426d784aa78a57c35f0901e40195415f0e6ba54f57bb592a6be61c564b407a69d515c8e223a84ae0de542787493f759293f650999514fdd0225f65257495901640a9455495d3f640494011fbcaf649544d713587ee7d244d75ee84aa1359eed5eedb721299bc15e9d7a639697ab7c19f6a12a9be55e9df6e7c284aa6fa573f5cfa09639fa0915cfce8a3a5a09d5bdd6f68268e5a82556f739c8e8a82a4fef23a93751a5c6967b444af3fb84ae81384a67c056db7bf84aa7d8549f527a08a26b9bd9527c9a22699be118fc63e52756cf903849200a814267156a702b9a1e18a9a4547ecf1e313811e04b8c1647e44af12b8fed564dfb27bd85ae81f44af13084ae7bb53531c088ee0d94f13310a3e5184c6128258f1274646431909351534ddda70c85de75e549f7bda07e2e6c5de7424a8b2a28b9a177a0aa1919dd94e0cff250698c14dce11e6308ff9443d10e4dc4aff2bf9f69190c64212b84c66dc50ff0e19655368e5a61268c563688ff1190df026f884aa7d9462743f86427db86267f150ff7eca08218b9f5d403cfe69568ffe2eba57d3fbdf667b084da7d2464319086367c94f1328aa08d3a8c91e65d4b9b7c2864675e4aff72585de7b04a8b747864670c45f717d90fd18ee0967bf85de744461397f8a2e2899d0d165c5967db9f2618e9d95165c5964e0862e77745977f18646769452338596d908dc2367ff8afe1658a8a1488abe2e6861207c4b9b2e68abd165c2367ff8afe1488a8a08d8abe3c585951b9cca21b9a695165c1f2733a1d27ff85963628d6685589325bd8d9b5299936404992d24ccca291c88dd149ca3624c452308d8a8a2af9ffe14897c62bf45237ff8abe14981f26a185222bfce7e7fe45233858d8a35985228558de623c890225e8fee228889e22583e2163a3ba291802a00e8a9a0b39591149dffe39f8e8a8749ffa7fd8d8a2af8d661498de66e981f25b0a1567339dae2c381da40349b326c9ccd285c2460044597106842216548fb385a156948858d184cd6647f8d8a106895e385a15616380428cb412b00a801a04a45833b6860908de1d22a282363288582988861207c8e162afa15636297b9160c6121608abe07c8f16303a3428558d8a9a6868b1c18f7119fcd8a3669091160c1f23858abe1068ca291c861219f8f1625785821638a46325a6762378e5236297b119fc68a110867d237cca22828e4e85a99d22d3851d19fc0a21a0867e53447e3540900654146132af81f25f097ca3628d668558afe37942372a28236)) (q (ReplayFast.packedGroup 6 0xf986ee94f43e791f88961f287864578f061bba38e567956e51e83e6555466b119888619a818a7cca40676c4ae71f48ae630bc8ee4874ae730b8ea651f87ca45a8c720d1878691f86ee8df900a8af94e662d8ae68664ea751f87ca30b8bea951900a46994ae5bc96220b78ea5469cc2e1f28346951900a2398fa291f97821bc86ee8df80c23ee949a11991a67d1866a521549b61689c653651a722191a530bcc2e51fc3ea487d21e91f4c2f1f3834691f86ee8df8c2e40295ad30be47e1bc88961f38c2e4578bae384899e402955256694c257a482f2fa9b1220b86cd515c04200a801a00e83554f4c95e4f4a29950dc48a85f42e35ae960a6c4882e0b84b8f2e39ecd186d8d661e999622194c218683ea551435799383554fec5d27fd53d3404a1d24e253c32bb952e8cb95154eec68e19e96e54bbe1d62dc8715109c4261068715122d0121225277395a019340c426340841a3498f021c54cab2b98ca90afcc760af49232ab8921063cab606352432f6a2351fbc1d61fb43071a9830548dc0525ba521f1bb836547dce164f042af2fc82ad134c5ba13449b728d89b5470c4f65e58f6d122d01e63542c3901848a0b0a2051a5cde21a551133f98c6129dcbca52d8ff5193c64e4448a7546bc29e762519b1f68ef25db5197785a00e2d7a029463cef203e512b4ce9945443e33244350573bd8b81409c3362bb9d89403cca288082293f4cc6a61b4cab31b816a32a4ec71199f392b1c3362b1a5393b0c88261e4c2f4029475290c7d222798365da42034019511063c68205a818e2818202290908230b985137bc52a3dc4ddb4019501248c91e2f6896624848cb2328be531fc4667d04bcf0d3a6652bfe3324dc4acf8568e3e3d94a3b28189662ab91c24638a3928fc16a38c82024668a3d121c48642f4a8b51d900651e4a6319e8e466f44a53573900657441630588a5102cc0b285749e348da0f621349df2c78a55213cad221349b331f83362ae42e703c82e5250d68e03a948524ccec64b049172bd80ea1ac9bad1d5c7564ee48df2ba8e322b347e707b81fa6bf47bb07d9c2d1e0c78203980ee577478354480f251d476b1da9c3e07d9dfd1dac1ea0769d3d1cdc2322cc46435278641135c4d640a93f9135c4d653f451f2d38f9a14746e71b9901e99146e753f902254f469f3fa97ad192cf1646b46438249bde26aa08518fd95e597462b328a655189c9122459499123c07e12345031408365184dc4a7438b5e74845972a58fd2261a26d160c3c60d9450b4098535140c3760ce8405135d01254144933598649123e39e40f41e707989b1107cbca99f43a77eea36674442ef5bfa3b90b3c9922cd423781f803e7a241b707d81ea70c40ab02a91f505cc09a5dd41333f5812731082ed031cc465f440c308d813204980c214284f2140973e5fb8f6617d8e163c584763dc869e305a34e32897b62dca695030c12604c823606d85f60b3841e367a40e5f584921ee8f1e00580c6030848e30583a605c8f661a8a429123d2424cb8bcd107c1b617d812610782365fb96f63598d960e98e22272a3f61d080c219242cf06d85f65cb812604c82361ad848e367a40e12480c603082ce5cf82320d986f61cd42cf35984d619297523669ac66808a366af41b704982360b381b512bca5e3ba41b704c812608d86b65b3848d049c13208d81b6049987e04981b604c8236618812606d813208d97ee5bd93520c1817230598660c9c70e88e430735986a248741731b98b35049c1b604c823617d81261a686a60288afe60280a212785f65fb96f63b085323788e5a2cd9ac67469be6287832604d814e05c94d1049c5f610881b604c82360c1895e3c5986629199c68cc80421a881265cfa4765159c6e3fd97466018c4229788ee3d99b2a2dc4127257a3321a8859267180428ee8a463c58422362a15612b812660188ea3fd80fa3e68d5e23b87820954127279812512bca9a2ea897a51f81265b6873d0c1c5f606d813208d83065ea910d0c1d6f65fb81b604c82365e9950a279822e1ab89de1f9812d06dc13208d81b60c1851a14493d25f78f665cb8f163dc8bb21be877e15b872e80e8e7e80d430706d82361ad86aa5cb85e64e8830608d813206d86b65cb848e3c593a21aa85e635991fe30584d612b823208889ca0d996a62f3870e1c0a219135cca291c894112bd7521848d9906dc13208d85f610881b648184ae38584d61a780a2387a332161926e2bf83469418fa2206804202f980215b872e16087da5f74583108813248184ae08d852e37888de38fa046366456f4158a6262644d717d842206d813212b8e163c584d65cf87da3dca34e32897fe5ed44d717d842206d813248184ae3858f1608d8d8a14b8dda855941224c8d224658d9912bc1325fb97be3738dda3e78f9a50441b704c82361ad920608e81b6190822e5cf41b704c82361ad920608e81b608c822e5f244a78c297f908ee3d6405902a5d841b704c85f608d86b6481848e362a1562c18d9a) (ReplayFast.packedGroup 6 0x5ac82a231a979297b91e2589922a1a684424b482e25a482c30f5a4cd074c2aa07482f60de82de0b083b60cd887e4399d8a61b435725d971e8a197590bdc82e3f490e1074c1d20cd95c10bac95e4ac948a51e94de1bb92ba53c8e420aa8bea0cda6b64f09d890b8c02e007812214e42c32fa967661082de0bd41d3555947a56788860aa96022be9d89040c1d2763a5120b881d232681ba03082ea11b990a54f945263399b658196b651398720cd8a6a3df8fc242f922a0a58356663904e2ae8ee23bf999e85a81025d787920b041030a581ba1a68442933802e007810214e8da2048853e17f89d2849446f07482ea0b8a5120a5901255196be5838bea1f482de0d943570a598ce8df855e0cf99729338bf211086ce5d742eb0a581ba9428c9a2d1834691f8fa2225a5729b8a6a61b886de86785724138b9e0d58efe8d6a5150b8c1d27639436407a29a0b881ba40781d20a597c20a8879a3c297ba2219b1242f922a44ea1ba1ce86be1c4844211b42e3407a5120ba41d312281ba91881d214da51226782e255196be583987a20b94c25d999960b7a5910b8c1ba91881d24048535074d43606ea512267901e0ba900655096ba61d82e26c4826242f922a49186ce03381d25d84537944960654f899e5ad99b666a8c7a63381ba3409872221818a6c490ba42f90c2451a13248a908a1b3975e1a6844252586be14d990a205855217a453761c94523e8889695c86e2560857260e8dde65c438f90685360e341d3074a35d1f4d9965af9546644936e61e47cf58d858d1eaccb258ea4191e5cdce9b346f3244890e27a46ef53c8882537458340194d9122c48a160466b3bd860e3d98f1a2d545fb3c68c169b243e719a967219a983e22198890dec37a0f9453760f94ee06296710f9c1ba24043b731b8c6a4b0436f57a95fe5778dbe25a41bb87481b90a0c2828e342f753098fd087c79606283b506ec7d20f487aa087836e0bd821e06e848a84398cd06ec21e84382f689681ba1f382f60f9a2d2087878614d99b664495466758a6a09890be816922a476a14293c94c914dc1ba1f382f60f9878614d833629a87ca42f922a17e953e5d786ce2e4a0fe61c45fb29a8bea31ca65e9ae453740c99090f9d39658342f708782f60dbc29694f42f7087a10e50d821e843901e8a687ca40782f606e90060a895428aa990d0bdc7ce40782eb4019609087c87a08787ca1f381ba1e182f60ba97665af991255199b21bb960d0bdc7ca06e878653995ae631988e5c396664a6888260b42eb08786f21f387ca06e87868b482ea0fc8c8e3338cd2503946e2eb8d420bd96225549486250a1661a39be26ec8fba2389c223fd8c5e14d42f71f283f23238cd23338d422f4946e50381ba1e182f60db837a9b19b550dbc7828b595a263d42f756f887e55a94761a392121e08dfa0f995dd0bad53e58199aa5d7990a1bb96b5087c87a1bc87ca1f3821e16083f23238cce334940e51b90063508c9e62c97124b795b1087c6f21f387ca06e821e40196ba59d948a58995560fc8c8e3338cd251b80e61a38dba3509bb223882ea6fe421f3c286f21f387ca06e87860aa821e401836e1f386f23c282aa0879006224870209882f6261837a17e4987922832a1e181ba2fd8f0a47aa0fe21f9841224c7ce1bc8f0a0aa821e1f281ba1e190060d9836f0fc990e55099ae1bb97610bdc7ce1bc8f0a0aa821e1f282f65d894b23238cce334940e51b8d42327a1c65d042f71f386f23c282aa08781ba1e18dba0db82f666b436f1f28c8e3338cd2503946e350a4fa95d95224c095150bdc61a1bb9541087c7ca0bd8262401960a51e956e580821e0fc8c8e334940e36e8b3a2f78b022aa95e22e895f50bdc7ca401960a51e956e0fc8c8e3338cd2503946e1a38dba0db8bae35095e23178ff603b82f51bcc7ce06e901e1bc887b94f870292146f39ac8cb6267903212297c29978a6a8ca46ef21f9299186c61a642466b19a9662220982919ac87e4e4461b401990d0f9cdbe6fe82f72389bb10bac87a59542c31b38b9283f41bb87481b9093c97e2618b2906ecc2206e421f42983f251e95ee583831605195e2967960106ec7d20ba919e22487ca0b083c65b1a4ae0f99d8e0939f9e33f8d2204493364ed92e651481ce0878f0206e84664a982f60399b910fecbe22da42eb51f88960baa1fa1ba8c2e17e42eb22587aa0fe83e61f287861f482ea58796ee5d7970a52a829e3c288866c490be44e873a1afa47d0bac3fa0d1a6a61f482d299383e61f287863e8a47e24d8ffa515a19e5e090421bb86f22eb8bca2ee8bc23c1804a8df8e12732899e03280ce0ba93d25ad42eb0a782ea4289132160a20e5ee458350d98cd0fec1420f987ca0fe90468b343fb0f888ee5599472565954e19a95a90f9c3fa0f9424f0f1889209385810f9c1422b983e6271966a2e38619271c3e62b983461f2a47e1bba37e94f861a5229626271969d186c95e2fa901e18643e72b983e656c83e255f43e72b9a47e))) (q (q (ReplayFast.packedGroup 6 0x2c48c0e18991ca3c58f924948dc2086a3ba07c4047011943211092ce48193ed011e492323a1ce9248c8e85883ca04494323c583020e481ce7738aaa2d280e2303a342243846297c844201192924f9930650193ea03a818a38a9b41011c026011804200d846e4059266219a4ca06280e511bd0164ae446b2689bf9118cc0e50c8112009803604781222c28de21bc4443429a4910f5c8da03043b7346804216185f50e4c1ce19d800219880a10e3d8e2636891e637437b3bc933e1c8436f3e883468ae923a20e43571f691c10bdc6560bd833d0d3c34e804a01e397a0210d3c34e3a08e6a809434f49da0150cfce6239e8e9283a42f739b8e9e83842eb39d8e8e83a41a75579c0e06992590b8c2e270985e276142e317685d670e41bb06e85da1759c6906edc521789e39000c0021a881ba21b42c330fa6390acccf616342831fb905a594950d087cf1a4f34203062985d000e1d200041073528525040c65e0c0941d000c1ba04080020fca46d039e62a9aa400304080e6041919e08796be5ae948a4c79322944955606e8afa227a6663ad8a420a0a3560d3a34e0004107039821e040919e0308fba40496b64c49316520a512553889e4d68eb60a0a3565ab968a15396961fb961e36f82bd000c12e1538001039c2e2030821e16488ba039885a456916240b40e70ac82e2080895e2df810204182d206e889e0a0a11660da3560ed8c423178afa2f3835632ea6a603991ee47e80024238b364bd81ce3ad42b3041829e0b882b2080410708082e20418b7e257a51258095c25678bd60a0936e57b41070b88105080c2e2040821e66d9546050820261e903206283360b08e360b799950b8c33e0b4901204082f60308fba3ef81ba467889e257a6720a0a11660da35623c8b7e38e834e3108c5e195a6a647e836e0b882ea062a25e22090c288286521188fa62ec8a420c09de90dbc95e4a994d653b951e3908eb6220a41a232950d0cfd0120bd81ba040889e257a5120a0a11660da35656e95964b988aa6ca956604b88822cd963e6fd42f7040821e05082020f8901254f987264296060cd88820bd83b265c42f7087901254f810261c82020f89606050990a89790c24229452513889e878a66619ea3563108c563e6846a03992f62138aaa2ba999e663a69285a42e361581ce5bb8aea0b88a410bad3d65c68a423ad87ee0b8c0e68d380010a0cca204081ba227a672845a3560d38c5e0a042c3944960d0acd2ba4ac81022578eb64d694f21bb95164098e410a0e6a62df81ba8df86fe88e8f66305a66e9a5421f040919e3cd9006087938a5ae421f04082020f8900606e81424079542582990e61d818a4d597621a6a531080c1ba91b410306e810208090a60fc821e0b4940e0dea59251b8dfa0a098ae1e095a10a0d0061e88dba94d9bcd087c20204081ba0b093be56c82820a1a38a0ac90c6942a135080c1020f681ba04090a60fc82028cf940e0dea59251b821e1e48c1254594de939833d087d55651e960e567a4e608795c1080c1ba04083f208082e20b0419f0679b110b8c37a964946e1e48c110b0c1020b090a60fca33e843940e0dea59251ba4fa37e90061e0836d0b0c1020fca48a3178c5a3148c8e06ea10e23d8ed22eb8ff21a79491080c10242982c20b88a8a06e90a60fc940e0de85820cf82010b8e33e04042c306e81020fca4e5074cfba03041079449479040c10206e895e918a512074810659894e256a988a60aa25e430908a0b0957262a42c306ea46259894e2257988a60aa51289790c242295aa4ed93b20f5a32e95780e621398bd041c10225781ba91881d20f9a5122df810655096ba58299ae0aa8be20e390be48a86ce5d883d61a6844265d82e20b0410725781ba918a5122df8f160ba96ae520964e4c493165538c7a0a882f65a280ea0cf961e0de869a110919a0b8a4ce09883620a48b5a17a81063af8a46373825614794210bdd3164c4964e5208f1630592d28cba2da58781ca5a88792119819276442eb25781ba91883e69448b7e0aa82ea0bd838e42e90be430914684c922a44e908a0e483d611b869a11082e2933826204385ea63c996a1548f7e0cd8be231e8b6a3ee881111bd73a55c96ed0f5c37a94481ba9188f1630592d217e8ce22d08f6a37593328cb918e50888ea85585f10e4c7921b38b922f8a20e61a42f70ba82aa25781ba91883e69448b7e5358e4231e82f654380c23ee833e52a869a11082e20e3a4ce42e826284c83f90cfc49e1e480f2119812e6e09052903a4065de42f7535929e4a98f1630592d28cba2da52a81ca549879211981a276442eb0aa895e06ea4620f9a5122df8f1656e947256595fa0cd818a0e490ba430a13288280c23ee82ea5768be622695e6098a37e8a3833e3fca4ce38e844249295650bad2e64b88f164b4a32e55995f23919659074c102257a5122df81ba91881d240495b260c989259a98ca0a783362208a0276241d3040895e9448b7e06ea4623c590120ba8afa0749556) (ReplayFast.packedGroup 6 0x31e8a36327dae23f19abd31eda023f19a15041c13e0414c733128c3a2974c333db93f530bc51a3dc4c2b0fc80c1308d5fa40795fd175dff61759ee1304e5ea6344bf73d09fd92fcc5f21514203080964e06496a12f9df1274a85d681f41230a09b660484be381485ba73c4bcf71680012e8cc8e2e88f312f2cca29228ba38c2834215f4b932aa812284982812d9cb561174b5b6ad84c26934b570218365012cbbe2ed8b5201240cb2ea8bb203245a7169959113be09e6f984ee8144b4b74e85b27f44b433ff8ffa2eb9385121c48658649436b19a121759a3d0d6c9422528ff62058bba0d64adf2b79d4a3d09cfd2b7cf3e4484ad32b78ad12a2ca8a17885b27f54aff6ed8ae71789b011efccda3ce87bd2b7d2be3d284871219d021759ef12b4d2be8d48f4a5844a8b2a29cae2aec5b67404a8b2a285b63d29d412a2cf4a72f4a87829a04e3cfa055209c87a226882615f42e30b894d1169ca8616d85a67c44a877b585da7f3403732980363f540e703a80e50aec3c20ae4a7b0ce8c3129bc8d6030440f103848113dcd2613d4a433e78a4114dc70214d461f1a0861d28fe37648f4a3b13096e1286c076987435710883551efccae28e461f2ba8a3d147cf22147459716586ed0abcac20ab4427109861d0f3c3ce9aa40e72b780e5168c0ae168859a16d9a95168da861689ac50e1c1d643f83865aa404b032804916bc7be02b9ac616b9a3925dda4e6948fc669147e73138c4a2868a866b047bb029804107fc1fe01387e61ee44f717084f51eec9766c941ff1ee81fd09ec29209e8049299df727c484aa6ff46c774e85ce735456714c82121ad400b87290b21b086c60028ce615947e71f98a6e0134a1b6bb8c611f9ca6e1f943573628355245ca7a286416341b923502cc682321899207582d22828b02245816202980b1293d0125a14a4384f97bd280d9c6575497707b81e26c047bb07a897507fdc3607f87b927acada64749c73058b25268cae22ba94fd0bcc2f210149877d08e8a7ce497729b9c360769cd51a9c21a07c406f352806d0d3c7da17c8f650cfc6a621642f70d382f63a1833d028e5aa02845931648f4d11bc59211b4037164803514dc59214d436f164836d000c002028496b164910d252c5922bf49171648915250c5924dc493b164938111dc59211d49331648d1d162c592162491352480a1243c592510476f1db80a1236c59291a461f164861d232e64202848bf164926d22ac5924a2489b16498c1224c592930487b1648e1d219c592905485b164a425213c5928cc482f164a435205c59289948131648df51fbc59258c47d316490b51e8e19602847831649b79111c44602845e717980a115cc572028457715d80a1117c59211746ab16486a91abc5921ab457f164857d1acc5921ac463b18e93411cee5024fd471366d884664246f336588bd184e0523d1a09d174c5d218485ca1739d327548b5e713461346585e229345d378486121749e1e8238b5e82b43573858539009c0260d5459700985951bbc0268c8458b00985891b3c0269b540ff00980fd1a8c026508469b0098ced19dc026454465f00991f5194c0266ca40fb00980f918ec0265f346270099535186c02625245ff009a44517cc0265e541b300981b117bc02637745eb009a169170c0264344587009a1ad160c026674455f0098939153c02684d434b009834914fc026852453b0098d2d012c02601245374cf8b650edc63a0ed85da1789c85149e01e7fe85e273644db00085c2028448717685e271d446f89985f5118d91a6478ac264e444353d939e53f443b356807613689a23698439100e55658243b77c785d674e41bb06e8f25073ce2e073439338c8e2e62e430340c8619073ce325a7412393681222b28ad25474123936951a2be997d044c4221069e5217b404732383ca8bf404300984228a740373e598c1009c0263468d2234a8d0e33f93ae50440270099016009803601193a9009c1ce010803604492ba009940600080a2348804633f8f0250b816a9209d51044e49235a8111009e4920448d6a01080364ae940600080a20119466924802633f8f8e920942e05a83b630a845e3d085127404043010830240180020288e2e33fa49201181122438d0e0488b1291e84023798a6650541239248f8e048800202880464ab816a3ee9d190c0c04201192d64ff40430108046073900650a41cf3e3a491010c04601090064ff404333f80362878d1a34880463c0804200080a24d8a0ae1619fde16c9d51048c04624c9429038c33a0f28f3100dc0363438d2a3488cfe3469412044891235a81220388b0285792ca0c040e3011942a40893e900dc0460448d1a3488d2a3438cfe5048c8a9718de635aa33e00d80e2048c3f292540373438d2a3488cfe34694120448c8a971a33e009803635a81225028046243902250592ae4f692ea5118ada24780ea8d19bda4c688d612191b5038c02600d8122011890e4ff93f24f992ce4a48db624792d9011e4920118112)) (q (ReplayFast.packedGroup 6 0x2ee8bbe1df806a28d806e5fc98b9041cc4e31485e620e8b46002a1d64c380ae30e8fda041813e32b897605e8052327806e109842a6ab44270148c3a31485e602b800a26a806e1f99aca045c51a60940d712592f22ee8bbe4c3877e3128c3a2d1800a8758a5e3148c4e03581161d0870e1cb8fda13085e26af99ca28d98a662e89aa10987e5130cb46002a1d66818c7a62e891e62c44974bc8bba2ef930e1df8c4a30e8b46002a1d62978c4e2e985161c38fda12588661d0853613086221788fc61a144974c38516230870e2d1800a8758c52313800217980ae20e8106249891e125806e67e8c7a1ff98fd125cbba2ef877e0029aae6a79a461cb9706625879e0a193c901bc13e86c906a41ea1ca40d849601b87fe3f19aa9230c70e03382622ee8bbe1df8b46002a1d66819abe6a89ae26929ab21788d1a3f1872e0008dae15898b228b8d551d0d9fe1789aad045da9e17899f9035da4617899ed002c74200281161fb80020358fae2d1962e3128bba30e8ba62308a5a2c588d21c38c31234c00a2d1962e314a37d13ecbb62ee8cd9045c00a2d1962e23484fa14681161ac8455244cce66b185ba68044fb13e800a2d1962e24488c215249133128c3a4bf48d34bc800a00080d62d1962e1c38b760308fba188da161789af913ec0d613c84fa00092f233b870e31e9a1113ecc5230e83762d1800a58b84fe2ed8ba613e89fa2c580d63eb8bba1c386211dee62e5919505035d32e03587430028b4658b8c5260340d703583931bd92f1045cbb62e98b1a045420f628879a57440d72d1800a58b8c4e035877a0008c4a2ee8c3a2e988c22968f6e2c593f5035c0d61958cee08385ce680420f1958cee68440d70028c4e2ee8bbe30e80d608387ee44d874210984f23f69ab66a9930a1df839269347430359a95083da962d1962e313877a3148bba2e985e66b19aa623080ae20e8f6e4c287fe64440d72d1800a58b8c4e3128bba30e8ba63f680d66ab9a821d08002083474317899fd035cc4e30e8fda2d1800a58b8d722ed8bba2ef8ba603587ee44d8ce210988da13c89fa1df8b161a185e2030468768599fa6838d0e67b43931cb98d5035c0d60e4462344d93f50e4c0023138c3a3f6800a0e488c26a68bba2e98f6e6a48f4665643930008c4e30e8fda2d1800a58b8c4a2ee8ba608340d70008c4e30e8fda0028b4658b8c4a2ee8ba6035820f17988c22448c31035c8d66a1400b2648c724bc87021c383920008456340820e00286860359a8a96f856228d99f5158d9365d3879e0a195ed035c99231c92f21c0870e0e48456340820e00286863148c3a18880d613984e212c87e625d8d96158817b05e99e1035c622083800a0e4845600092f21c38c720358cae5c840d7188899231c92f21c0870e0e48456340820e00286862349abe31e869203546232648c724bc87021c383921158d02083800a1a1800226487422349abe6808a36188474364d973613984e21d09a066b699ce27983111d0ca2628d9a0a68389e666e46870009aae6a09ab26ae8fc667f8a3664d86235d38686035420f4bc870e3138c3a3f6400b340839200280ae6a592f21c09ab66b188d21c39afa2ee8bbe1bd820e1df84560008b465b39af6188972a13986f26bb462334083926a592f21c09ab66b188d21bd820e2ee8bbe1df8456000870e2e98f6e37291261589a26677862213896e5002d2f21c086f6083872634083921c3800a1d09ab5002da9a6a19a7e1ff800a8f847434bc86f608383926b187266a988d21ff800a876420f340839211580024bc86f61c09ac66a59ab66a988d21d0820e69347432ed8ba61d0a3fe27d4d030e4845a11580024bc86f61c3870231c89921068c523138bba2ef8c3a17980ae20e8fda3408d1e1df81066b19ab66a99a1269387fe1cb98865be831212f89e66774d1f3148bb630e8ba63658e223b986b627b84d308c8371041c4d26af810668044d32ee8bbe1df8d1e3488fc634a84d267e8d2667b4d2b6a89a4a349c7fe1cb9891348dae21349a15347d9fe1349ab1340d2f21c38c4e30e83923f68c521bd85e620e80ae115870231c89923488d1e3404d232ed8ba627d8bba3138ee63fc4d1f2ee8ba63db84c234684d268599fa67f9a0e31e87fe3d19911346cbba2ef877e2e98f6e6b89ab26a89a4a6b68fc6343c72e3d198d5130cbba2e98f6e6af9ace6ab9ac26809a4628d8f4613097490e4ccfe2e98bb64bc87021c386f610989f61458bba3db8c720e48d0e17885ba6af9ace6ab9ac202b8a363d190aa5d284c26914d0f4bc87021c386f633f84266b18d0233990aa02b44273598425340d2f21c09ab61bd9aa6693872e2ee8bbe1df870e2ed8ba627d8f6e4c29aee1458b5a5c343934bc870e3138c3a3f68cfe1bd870231c8bba2ef9a0267e99fe6848ce602b90aa1df99ee1cb839133fccee6809a1217399f533bccee4c99a8533bc5ca1789a95339c5b616c9a11338da866a585e267d44d301a8a361348eb9336cdaa3884caf) (ReplayFast.packedGroup 6 0x17883a90e2c6160e243531729b150d2c5ce2b942df3908c220b793450c8c58e6719f990b1caaa2958b9106ccc3e3288ee905ecb322cb89c206440ff2b889e9028c0a2113845605e884e03f81b20e89c5906cc41a1a981b105ec4561068f1622b835222a863220d83ba1be8e162ec8025028c7da0b194c605e80a2108834a22986320c886e217c434b85d83490b1c2c638585f50b1c5f62af87da1088812205884e00a801a22b863251682c61b88bf10d2c0fe53181ad03fc456106844e21380fd0b1d20222c82c60d240ff0f0833a03f92720dc420713f86f1064cca2297410f7f89fea26a9ba1042cf16075877a61399562be94022df994e2f58c6a95496860ce83be5748cba0a890e247791e25cda132460922a1f6820605f8192650810a649810e098837630f8ca22cd99362a6896225b410b1f68f163059136378a12a25e91e63af8ede17a8b628498eea84b891a312897204286cd081d9562be8c6a32e91ee42391de84c8bd607582062bc80ce6498c1644d8de23af83fa2d882622468376328897113ed01263944c330784c1132cd0a18944c31fa8795125c2a204344832179756218447f1759cd510acf361b941273158c425df8125109c7b637a440f3c78c0e3dc43f78a396d10f6c3da0fd9faa1789cad0fdc5b22ae43db2f89fa10e4cf721c28f610e3cbe60e385e21769c7d0e3cb9a7bd424f4de8591035c0b6035870216a40d72af80b600088e223b8b421f285f60328bae3ca8cd68558b121ab40b70fd824e96188ea02d8cf60358bcd0daca860da85b62fd87d5035c9365fa800102dc0d602da5850dac10681d8f3e81c41073d28f4283b40b702d8105093c3f223d410717d80cb24d8002213893902dc0b63ff8ff223a8c5e3cc40b700088da3b483da32383f23348f322d98b56561854e13c80c901bd0a630380b60cc8106035824e3bc836a170806e30380b60cc87961ad436b3c58d061a886b6855831617d424f323a1627738c0e02d833204180d63c5a3420da8ffe5ef803e3e7920e09385c10dac1060358e4a39385c10c5c51230b43131f6a2510bec53237b40b732380b62af42eb20c8e9a0ba40b730381063c5868a0418d6e03580fa3d582fa3038cc60cc8ef63b7831214e888a3628d9236385fa315a1d607c80b62a98a5e2ca431334186a20d581f10bec1060358b4e3f982fa357874e0d5817a168845600298250bec1063c58c0e3dc87062af425f1c3a28d06bc17a28f41070cca4be1f6810505ece1648f410705e81069a681ae5ef98262af41af05e81069a68fa23e781ae3038c428588f9e3e88c4e05e810692fa69a0358fea239825e28f88b63598751097c39e28f8d8e35986a106be6726098a3d05ee4be9a6852e0458c424bea161045d07e845410792fa69a0358dd637880fa41f8f169a68dd637280d618680fa1a881f2855865e05384c9035c42210685f501bc7da1ad406b035a51201a8106498a1d24ad901a402928e4aa8002257806e4a140d7035928d041d26a03583d24a340d740a806b03592aa01a92064ad406b01a90164a340d701a90224a3406b01a9282035a1e64ad40d74a890a640192a901bcac649e406b4a889062cf890a32383f242992aa8438e422f783da5b7926a49883164938cb209792962aa917a87f404b0128c4e2ee981a01b404b3148c3a0dd81062d1800a875806a3128c3a29792c20358ba6012851608b812e0be8ccd012c0860458b46002a1d601a8c4a30e8a5e4b080d6106806e08c804a0da86b21ad85e611284f213e404b106815e01286b2179415f13c86b5045cb46002a1d601a8ba630e81063128a5e4b080d60458b2a08c8ccd045c1062d1800a875806a1468c4a30e8a5e4b080d62c486b5041cb46002a1d601a8c4a30e8a5e4b080d62ed8bba2ef8ba62cd8b2606b8aa60458bbe2e98bb62ee800a2d1a1d601a8c4a30e8a5e4b080d64c38b3606b8b262a9800a2d1a1d60358c4a30e8a5e2c9841a3138b4e2ee8ba63dc93f63f285e9035c3126819a122899a0901bcc5230e8371012cc52312804901ac39201a404b057804901ac06a6a98c3a3149ac601b80ae0dd90aa693817a4c39ab61cb85e61058b46002a1d66b789061c386223548eb203587f286f912e41290f21ca810637f8812689417b2d38d863609af66bb8d660d54107693809e0028bba2e9848211f86461278b5a6bd853637c9aed035ceb21cb884e2249af66898d86191809e1038dfe5fa406f6b19aa64c39ab62d1800a8759ade3128c3a2978c52313855224487fe20e8002235838d01acc4a30e8b46002a1d62978c5231380d642a80ae20e89124bc870e3f6810604f806a3809abe6a88c9e1b2406b13c870e00090aa02b930e01a8a3601b9aae1588fb66b341072d1800a8758179035c4964bc8c4a30e8b46002a1d62978c5231380d617980ae20e870e3f6810605eda0668099fa31e87fe97741073138c52179883a02b8bba2ef930e1df8c4a30e8b46002a1d62978fda041817a6af8d2a6ac417b)))) (q (q (q (ReplayFast.packedGroup 6 0x17f851601f811e0c3999a030406b0049d1a0059f6a17f81e202781da8259e8a6f9806a14586b501ac00e82a9d1a17f9ac67c185f601980561ad853214aa09e814842e4338ece28ea11a81f872e80e93de05686321a740632ba8439015c5fe12786b5005c00e82a85fe3b99be61238016057805677681da746405736796c217d4017003a0aa3b980166f9405382581fa746401782581f6746400f0038e767ff400f7a28162003863a179401317f86b1003c00e0589fc20048512145851a13ca0526f9a09e7da8d7e026862e11e90f643e905e4718016014a08e34f89aa37180561849e1e1c3a0ad014c00e058808e35c85d60159e1e1c38d3a82b40170589fc200485166f984f27da862e003847a43a807214685127a28e062879d1a04f856a005803e5e19dd9005dfc218b800e11e90f2450a052058a07e1fe87321be86f682b9e1e18482d61e940137a28c2a188400f003801212784dd004c00e058801200585e67f04017058800e0149dda0049be67468eaa442907648d401312785fe1ae8c2a4d48b6635984ed003dffe127800e6f9801281484e612ca09e8fe9f69004c1620039be601f80527769ffe74681de12785fe00587021ba9e1e80e82461058062077806a04ea21641c909a004826e02482d204740171c1849e17f87021fb85d22e18e41003dffe07c849e0588e3a13884ea12da0528279f6a3598d9614399061c0800e117858a0059756904400f81f849e00380520588e3a00086ea0fda28e8e48481014c49e08d9be601485be7ff405305882366f9849e17f80523379f6a12fa0524d486b5014c2366f98162746805217fa09e13b84c67da90aa02e86ea7f0a07e80e882a1fe8412381813e1c08636533856a4df9e1e0348a164414237127816217f807e95ba33e03041637c1816208d849e1339be62af84df1898621133c4de13384aa18142372af9e8a08d863b17f8c2a1ac463332f80c108ddd1a0589f0617f86328278cde1cf9f6a8e9a05205882367c1463338e97d9188c5fe1ad46077ffa09e3379f6910bc42e7c142371818235123c0c20fc9e89058ddda7468abe18886326f9848e17f86b21ada6ea1279f6a8f1816243a46332af862217f85321ad862717f946e0304623399a09d185c9922dc431b2698a2a0c698f9180c4223858d8a47f835613288f917fde8a176c3ee03045d726489aa255a08d16fc4b613a9f6a449a09d123c0d6030447f10684224dd42930a4a3390d6cfa20d6429311f85be1729c85097c63e18e828104dcfce4fd925604d8f9e3e6834e8a3829212386aa2af413709785d604d86b1175c25e3f393f63c58ff2205801a2af85d61fb848e174979a4ce94a265145d73f393f609783fe3c58ff225a881a78c8e161764527030883e11a41373f393f60ff92561758abe04d97be1e08e1a8a38f9a006834e123c45e1c0988104dcfce49583fe4fd85d62af81d63c58fea38584764e8881625a88be00a8136206856e78c85da243823a1fb8d66196846612385266df9c927d08d367cd45db3f393f6495834d175cf161aa893a25a8fea385881a78c834d097cfce4fd81f217d825e1aa45ab20696425fa45a325085da17899e9164cc4631483462094563022a66d14dc85a07c44ff7008a36704442740397bd0ffc0fa4fd43e717a9bb90eec0ea278424f322824d0e9c3a62d285e216d9cb9097c51a9bf41a7069822652e412b186864903ee116461806e99c812a09780fa0f98ef24ce90123af92563e685ea9b68aca0ee92210f9cef603e43bb098a28d09ac7de8e840fb941812a40a9186404825e63b806e495a1163178f1603e933a31a826a3d9864a3d887866498c1e2bb95d20ee96860cd829e762860221f80f262887c208e43bb2bb8bb231a943e0ee83c205f979213591e247b8b6e03a91824238b963a68af109ad186097812a01b925603e933a030902a404a1163e68c5699c8e0e9418dae17f861a17c83e634c8d62649823a0ff8aee10996860649c1636695d242b80f2355826209a8bee33a8b367c54427404902a6498aee01b98ee31584260648d9903ee1163108f163bb80fa2e044275e491da8168c6e01b8a6a628831e57490e64e8425f000a11699c83fe10683e6097a1163178c4213f412b8458c5e310a67204a80020ff841a0f9842613fe3ea3d94427097a11504ae11604aa28d0f9cf9a383861a17c982504ac06e46192568458f9a99c8e0e04a83fe1c387020d38f66194982504ac06e46192560f9828604a8abd0f9c45a03e97b104ae1163178c4201ba50646183724958f9a315a67238384fe36285fe18685f2116876e08e96ce8ee93a2163a1561ad813604a81d60ae82322a68bc6109856e0f984662999ec64379c9913fe116461806e3c5a50699c83922ea8bb230597b23178c420dc8c5638385f68eea392163840600a823208994c68f3a6822a6823a18f81a511ad02a4f843ff99ca50621385f50eac3aa6fda0b226aa0b90eac3aa6fc89ae82d43ab26984690e2c38a0ff935e) (ReplayFast.packedGroup 6 0x3d8a0e6754932a8358a221ea40d7000885e3bc8ede17a934d034c0024fd8f1636692560308c1e03c80d63ef90120ef83de0a187de13589a20dea23a3b785ea08080d1035c00203580f2036912a4fd8d9a6558ae204083be5a1410300098ee0cd80026558e3a31d93f630783fe21792565e49d8a43b91da0aa957a15b91161f1831e650821e39285c103ec0020ff885e655a6da8ec968503cc0024fd80d60ff828600097be31082b692d88b5036c0020a393f5035c3460a2800236683de26884d6050856e4e883fe22b912a03599569549685035c0024e88d9a0f784d626893f63c5941a0ff88ae49580c23ef901259f818a034cc1e3c582861f7837a88e8ede17a81022cb9df902ecf164358bee0ae918a5f8827a0e481aa0d59271027c0022fa96860a7a6b501fd012000902a574400f00093f60038f5e0278e127e7807d02dc81a17d409f0008d9a4fd800e3d78e127e780b648980024fd87b615b87da08e809e0ff40b70008d9a4fd87b615b87da08e83fe358809f4e8850e1199e4a7958a36715407f9229b760318d625e8407300096ca7e2406b85585f5003c0024fd8f161e1864a2e08f6230787da1ed856e000823a4fd8eca003912a01a901231a992648695d101ac002030991e6558dbe3ee9eb9003c3d6405902a58299760a880f236f82ae7989b6a668812e08b82120b08a99000c0020fa80ba00083ea035921e0034003000807223b806a2af4073035800e487800300080b6003889695c4003027806a02d800e2af94fa0d1a1d2108807e00084860e380c216897c2457a11e0508fa23c88f2a385900e11d848a1ab97ba01c88861cc85ee0738ad2728816a5a640cb33da60901cc2822cd83b501ac09e034800e95c8002034800e027806a032835a003836201c83f6239871901ac0d200386fa1c3870601a80d294a800d034c3f2032c00271680ca2e88001032c00e9c0a4e502ec8f6027c0d6225800d024ddee3999de501cc6fa3f3800e1b786d21ba80ba030809e01f86fa1bd86be1fc800222e834699694fa0dda38e0d983ea214899e328914e452962e446807202480ca7409d0673d8d462d78ed640799ad032c5e2032a0664b040cb178816a8198e41024de1a1789c4501cc09201c40bb00088f216a81f1024c3ea00086564e2a6324079996518945e551960e55d8caa02480da0b591de060832e092409f0308fba3ef80ba00386de1b486ea1be809e01f800281d9d5283085b27f790aa7e2873212240bb00386de1b486ea1be809e1bd88ea0d9409f00088f216a81d2167407f257800d01ac36623a83f5003c00200387ca02e800e00088ee4d481b9003c00201f800e0fa81ba01a9c59024e4f205a8209003c0c2874800e000809223d83c625280fa72d9032211938a4078ec1024c07e23a83660b0a1d200088a22f381ba11f8892213857e2f280ca25a885a1c3802a0248bc21468aa602782c65f09e8253a9d6901fe512874800e000886e24083c601f800202ec1f22168abd024c44e114899658b8296157407f07c857e00a889221387d201f80923ba409f06c84ad024caaa2af845211381f21f481123288a5e157891a098870e0a5934a25682de27489d644d916e1528f1a126407f01291d2048404b012806301893fa744406317886c5012c0c200de0161729d39003c00201880360008062003804a25a8001018cbce00081f2874800e01288ea03e404b66d871238b8005003e1d201284da0008f36003900659283020f496ba2208fee169400f13680025fa8036345800e22f894a2388255012cf3600080921f2844e1148062226884e15f8892055807e027804a01a851a030800e2098ade26581b217882c6041a069027c002018889a15f815601f88922138f360ba964a081838901fcd7a329a3b5018c0921f2807e5b583e223c8002227a1d2018407f02487ca3cd800214680c201f8a8a1be809e39fa02e8748301027e07216d9fa501fc092145a12200080c214684f21f28f4a0da86fa87480021009c5a1e688ea1dc807d024c0025cb87ee21680921ab91920c183ea6dd845e24c8d6e04180024d483d9018c0c2100807e1e6806216d859a7fb409314d800101fd8d22119889003c7d222697ea164800d01cd8d2582879a66d406b0cf8001018df8e1739fa9015ca1296b40531dda37d010caae28189662ce8c7624787bd004cfa250e400f02fa569001c0c23238012873800e030800617f80d6541400f00380c200185fe0358dd9004d016030800e323800617f90228739545003c06e030400703080067ff800e77681de746400f00383ca7a2400f004800e82a85fe87b401300180527ff4007123806a77680126f98566001a09d004c00e82a806a776801274685fe07da0961ad82ee005c45617d400701a9dda003a0aa0018216071851617d400701a9dda02980167da8056003a0aa0049d1a8259e8a00fa07e01c9f0617d806648ca3ba43387f23b390b2188852a814873228e8062001a08e1b0808280e86de0104073)) (q (ReplayFast.packedGroup 6 0xff856e05783c201c810a135415700093f63d5800e0ff94be08e83d640a901605587b605783c230486b6261415f00088b5055c002405902a4fd8f5600383fe3fa888a52f823a495814222b93a204096ba304803e7e09d9e72781a228d99a27dea4ba3928d6214e413f0008dd617d8abe18086b504bc0024fd801649597be3108c5e01f861a3d582668c4811f0008d9a02d813e40a90163a894a102de0ca396a0cd01fc07e39f8e5a837407f8388e66836403b00093f60058f16495803a5ef8f9e3e685f2424403b00093f64668039012df8239f9f7d00ec04a17d80020ff93f60058f1636692563858abe0be83b653184d600e80d21fa84c254e8a6e88ea06e83c9cfa14e9e723b68a36076803e8569df100ec002366803a0d984a63268b8a1d7403b00083fe3858abe4fd80160ed94c6495840622b88b26718a4600e867e14e851e0d887da933404b00093f60058f160c5804a115401700093f63c58d9a49580c23058c0201f8fa205093a2506856e02d918a2c9863e5f8894e005811e04b8f661be834620e83e6055845673b815e1cba05e81b8a36208415f72785e27e0415700093f63c5807e50680b646297e23e88c02047801636693a2050856e3058b2618f894e04b8f661be834620e878e040412f00093f60ff87da52f823a1199c9e7e08a367de411f000807e4fd8f1650680b646297e20058c1618f8b260ff88ae2ea8ba604b87da3d6800e0bc94be047823904bc00201f93f63c5941a02d918a5f88016305863e2c983fe22b8142307812e101815608ea40e04741570ed88c904bc0024fd8c1602d863e2c9815629b9e71005c0024fd8f165068c163d491fe0d58136005411f06984a1032c03e2a640b700093f601f92563c5941a3928e4e17080b613d853a3008c1604d811e116a30e44f8d7502dc0024fd8f165068e4e39284f6495853a17083fe3d78d6602d871501fc0024fd8c162ec8baa0ff925601f812e0a0863e91387b222d87b605681363d988ca1e8819a032825e163982617d415b3bc8ede17a97be315859504bc16200093f63058c02057807e36680c23ef812e0568a6e8178f5e39fa0c5056c0024fd8c16300815e01f8d9a0308fbe04b9e9e3078bd20569129058c0024fd8c16300815e01f8d9a030a0ca04b8fba8398f5a81b88d604f412f00093f63008c1642b94a2247812d057d62e856894e44f8e3e254871e33e9716943415b00083fe2178e7e38a995663b95d2649979247691e2816918290689be5a180ea0f084d5055c0024fd8c023058d9a7ab813e39f9ea904fc00259b901242b407f00093f68d3807e044412f40a9975048d02a582411f00083fe04d876e116881a1c787160d8800d01fc0024fd8c162c993a24958e4a39385c28d38c023078bb20ff8fea2aa87b222d87b61b697162b385ea0d3982608e81361c581ae1db910208c822e1298c6601f8a6e562407f00080c201f995659b8fba3efa0d501fc00201f901263b90e65a1411300093f60ff8fe65ef81122ea89c63e78c42483822229f81f1044c0024fd97be3178c421348115036c0024fd83fe4958b2e2cd80da04497bd036c0024fd8f164958e4a39380da17089d9044c00225e8c42317812a194920e1f7850902ec0024fd83fe49580d202e8b2e2cd80da5ef861a194907e0ba40db00093f63c583fe4958e4a39385c23d88f6a375800e14e84060e78b4e2a040bb00080d22aa93f63c58d9a4958b7e44a8c760368112047807265598ee57481f22af8e164e899c65fa90e6116968640f91fe94880b9047d7be045e28e2af87020c9411300093f608c81123c497bd044c00208c836609880da36693f62df912a31d80d208e8aaa0ff925601c995663b95d24e890e65a188b202e87b215b8b0e0a687920b99925036c0024fd8b7e44a81d6034823a2aa8f1636683fe05088ae4e8941a041856e90384665618232036836665596860988ad67959c56756819658a9349041c002050856e4fd8f1650693a22df8d9a0418112232823a9038abe19b846658b9c927d08a367cd4113000814215b93f63c5941a4e8925604d95a61988ef23b785ea2c9831208ea40e31f410700093f63c5941a4e8925604087da232919a88e8f7256986623b78de280585ea1184103000814215b93f63c5941a4e8823a903866e119898503cc0020308fbe404967e03595ca3ee8fc24fd9256036a0e63bd8ef23b7912a17a993a96d81a24689dfa84c821a44783f9036c0020308fbe404967e0358fba4fd925656182320009ebe75c8ef23b781a217a9939035c0021358406062867a7ab9e665619d7101cc0024fd90120308fbe3ee83fe3fa8e3a3c592566398b7e211912a035984601c84d619e80da3928e4e1708f6a80a87da04540db000901261184d619e93f60308fbe3c58d9a2cb993a80590961ad991e1f682fa1a5407322c80ba2328e4a393a40e1708071035c0024fd83fe2df912a2ce80c240498e603495ca3ef8fba3f08fb23c5885e366925659f83360a780d6) (ReplayFast.packedGroup 6 0x63b40d7000878a656400b2d1800a87540d327c8061032c11a01840c72dd806102eca0a02dd77201840af6f79bf61fd9215028c0024e3409f21da279018c062405a1d2018800e01b902265e407f01b800d01ccbb63129a326b480ca6a34063003800201b9922401a1d26494057000820d012dbda28d9b0500ec0025c99616052956100dc06200d8005005d8768cf959d003c002509800200380163bc8135005c002012800e4818f16495801603081363b78072149803a211805501ccca20d18fa2506888a0d5869a14f86fa16b405700084f900ec0024818b7e44a804a00381363d48f560ff885e4958016655803a01c97be1a8865237399262bb807e29e83de015407f00097be1ae811501cc002481803a63b99562df912a00381363b78016328804a0ff885e4958d8a17a835614e93a265085562b280ae290833a01580fa0f784d500ec00248199561ce8039012c0020038136005800e0008ca23c5826a415804a32583768a3850231687765ef83ae875846d012cf1641583920e586fe1c28c1621e92ee297400f00092060ff8016028800e01280028df833a9b8971622d404b000800e02892063c583fe005a28e5ef80723da8c1601240738df833a9b8807d012c7221159825003c0a2481804a0038f6601c8c1630085626dd8015015c002027404b00082620289206495801603487860bf80c6015804a324912a8b180b602e995657499263a597924d291e226a82d9012c002481925602880d2031804a03540c7192812a37897be1c0813d015c0c6012c00248180d20058ca202883fe4958eca36480da0158d669a5804a29540573b28d922ed8ca23c5870216086a26088056197923d036cd621c098222af40c703482fe09880a203180d72df800202292060d780160288f160ffa1d6158895a3d88cf22e98abe00f84269a0920e1cd40c7481801632494a28b180c5034c26202892063c58f6a1828f666408bd23058dae15880ba031d0160058ca20318a7a9a540c7000812229b8016101922e40a99765ae99a22b0829e88a896648a9eb206893a102ec0020ff885e005912a02d995657499262bb92225e491e2460922a20380ea1358a7a00e809f02798ed02dc00200580c23f08fba2da91b246f957a3f780b6101922e1189222647967e64e925e4e840b700083fe0058a7a22c84d6110856e488991e12595c9028c00248183fe00580a202d8b0602e870e1c281262dc85f65ef85fa85540bb32883668dfa28e3148c5a03197be1a7823207c40b700080a23bc8ede0058ca24818f160ff925602da6e28dfa28e1408c52316833a03197be30787de1a785ea0878f7217d817a24b8a7622d8de212440b70008f161c38b722af8c160c486b5028c0020058ca2481925629580520649b761c3870a2838abe170823217ea69500ec0020058b8e40a8a4d005c016329a1ce005402700086a9005c0020098aaa0058d9a4fd925600e8072028815a2b8a22d028c0024fd801600e80723bc8d9a0098a6e2df9f9e489981279e8a2679b407300093f63c5800e3da403b0008d9a0098ae2000803a36680262ba84d60f080164fd8f160ff92562ad8ada40599a265d80b63c38f623da812a37587b65ef85ea22d8e4a132403b0008d9a00993f60058f160ff80c203f8ab62b88e8a0c4993a65580b63ee8f623da850e7e287b65b2402700093f600580260f58a6e01c87de0f780da00e86b67f94073000802629b83d60058d9a4fd83fe030807222b88b211a856e4e888422df812252882a231d80a23af80b627f82622fb8b2e00e823a8b686b63b140a300080164fd8f163d88f6a00380de0f080d901cc0720008026366902a40581225ae829e11a8e0a43091aa02880b6668a5b64e840b700093f63bc8ede005925605685ea04480d9028c0024fd80163c583fe3da807f1ed815d01cc00236680164fd802640a90165ae8f1649593a2506807e43091aa96d99a23928e4e17080723d88f6a03680dd01fc002050856e4e8802640a90165ae86666c499a2135807300093f63c5941a3938e4a005925613d85c217a8f623da813611680de003804b08c8abd009c00201c802663b995603493f60ff885e4958b7e4ce809e22c856e04284d601281125ef807e04b865238f811d012c0024fd80720ff885e034802663b99562df933a02788b215b810a13593a25748016028823a90380ba11987927d380de012409f00095d265596860cd91ad009c00201c995603495d200593f63c583fe217925622b93a2506809e6508e4a39385c20098f623da80ba0374073035800202d80164fd87da01c80ba04b40b700090124fd80163c5925688e8f7235780d618380725ef86a21948dce38f966e02e80b5035c0020308fbe03493f63c5941a0ff88ae00593a2404967e0358d9a03c8105037c0024fd8f5600381360ff803a04b94be08e8d9a0308156034816205088ae4e8810215b8406119803e08980f20759d9e7279b8a574813a037816d058c0024fd87b6000800e4fd8016))) (q (q (ReplayFast.packedGroup 6 0x3d800a0848c8e00a82365f88c5e0a18f760dd42871c782f22e2423717d81e23de402b3f997e200a41ab0d18b9d024cc9a0a2817a0dc402b2d18b8a4bc40030038c8e000802a185a30e000802a1858c8e0dd834200285f6011827d000cc8e002829a00085f6202a30a0d9858e0228cf63ea402b002a36217d8c8e00a880a8c29f9e1638cf609e402b002a36217d81ee323802a0d185723e8a6a609e827233c8a4a2c08e52444402b3f38cc217d80e232382362c081ca066827e00a801a09e8cf235897e20e09c1e3f9a19202487ae3cba55a1c5876247540935fb815e06a80923ee838509fc4226718286163815e33d86ed08dc2720a0801a0ac41ef0028abd078d0020d1881e2e7402f00b827e15741a703d800d023c39a0e881ed002c00e8cf8312078962e35c808e3ea823600289960c5831a8e580f60a5804638486fa30984560c7a65a8a3a3ca06982ca3cb843d069c1a68b0841d0c7c41a157431b0c58d720238996078962e3ea82363314317078962e0c483160ce82f10c5c1e258b817a4554313078962e35c808e3ea800e0858929078c08e35c800e32181e20c683120c5431b0038c860b3800e35c808e115827a0c6866a09b431b35c808e00381e2321831a35c808e09e831e3bd8efa06d84560ab819a0c8832603b80ea55a900655b43270739bb10c8cdbe36d976640581290c7cd72023827a8d8800d0c6c002331431709e82cd0c4c7061c0948d0bfc1e233142270898375091e3ca0a6422f146819907eca460bf41ef54a800d078c1d22fe8279056ddfe77d8e5677e414308b8246087410b05080d9035c10a035815a39c81e107ac53206641e307881ee738819a14c9d463a09d4d056c10a0358e7270f81fa770819a14c9e063a09e09042caaa07d81ea1da8e5e70e40d70358e5e04281e26c5410b3979b41035db1a0789b45005c76a03a80d621095f63918015035c15a3918109015c056035430f95c80d90c1cfbe2154303493800d0bfe3ba2a542fb0a6800d0b9cc8e0a682e5046cc3e96e40db003806e046800e036a2a664440db40580d9046d022036c11a00390068a980d90bccc9a0a583750b9c1d20b942ef000800d080c2022a842e70858cc90b8c4562af42df0008a5909ac06293782690b6c1d251242d70f2800d0b4c2022a642cf074821233142c73df89b1075c1d69bd42bb07597010adc1d60b341c307581c10abc1d649f419b075819905ec1d605e42ab07586ad000cb1e00042a32c480010a6c3ee00040c30308001010cbda010428f5e280d10a1c1422804117874811504cd36604c41cf1a481cd0a0c992253427b264895909cc992254426f2648df9018c9fa018426b27b8061099c9d2018425f2758061095c93e018424f2518061092c9c20184247374806108fc9ca018423b273806108dcbfe0184233260806108bc97e0184227323800d04ccca604c8b768df8b723f342170188b2200042132c5806107fc1fe08f8001079c74a1d141b78cf800d05cc172009416b0768169065c83e00941732bf834a0d4416b74b9b0e74d89f205a40f72c28061030c3c20ce8f3200340973068061021c34620e405f0ea80d1012c1d606540270128212021903a079800608580c208183b601789a645c906205c802606d82e2025822e03d402733780260659c9612781d602680f505cc006017917241889a617781f608982e233780267b0849e05c4227352822e0c640c3030808608985f508bc49e009421774385de7be4087030821602182120818227079819608c8ba1085c1e614686ae08480c20cc851a37e93a62c88c0a09c4087079808614686ae359821608c8b65085c1e6021851a1ab8212012800608983a62698216018408708481e60818086065422774385ba7ed408708c9c59012d8160799b0600185de6dc82120129bda0308c82089851a35986ae11789de00680864b0824e6d28b5e6fb833289d42270018e7e6f842130798196084808a1768365084c226085821225442271769155088caf66f782222bd9dd1088c1ea0769d11087c9f6018421b1a08af67fd421785c80c1079c0c207981f20fb8ba1084cd4e03041e700081e607c882e00186825e7420f9718061082dba65e39ff9081c9f21908061045c11e211811506ec242286416b26a8061000c16a8a9800105ac20606e8169081d206000c07e05a902201f8001080c97a01841df224832215da175074cc0a018416b074816a405a2a655141d354f902a05a41cb35380e251a81c9000c0021f841cf00093b9071c00229441bb000842902cc00202c41b3000939906ac00221841a7000a60d066c0021ad419700086b105ec002101416f00098a105ac0025404163000993d056c00257141570009949052c002650413f000994d04dc002656412f000993504ac0025cc41270009735048c002573411f00095d1046c00263a411700095b5044c002613410b000958d041c0026124103000968103fc00259e40fb000968503cc00255240df000989d036c002) (ReplayFast.packedGroup 6 0x3e4003034801a0058042003a1d202e8082323a33e40181c6333829e0a6800204f8b3a31d80860ca833600e808d021c01a2818ab629c91f238ea5d5000c01a3238cc6333829a06380022de4017020800e025a1d28cf810204d8162048801603680860a58155005c01a32382c6005803b2ee8039020c096003a33e0208bfa07480420408162048815626e8085010c09687480ca006800e87480ba0748bfa8cf9006071813e0a78922396804102ed006052408302e80820038096323824633340bb003a1d2323a33e2ee8c4e0718cce331829a2aa80d202e814a4018161034c0968748102032d00603e40bb0068a060a7a549021c01a03682e609886d5020c00e8748086025801a3238cce0a68cc602e802207981b219e80ca0498176020a19200081ae3e6a28e08f8a921d987561c5822e76f9db670b8e2a38989b5032cc8e333829a33180ba07c85f6012819a106800a035822e111814206481ae1538229021c00e3238032034808608d86f617d409700383ca0308c8e33480ba0b6406302580ca018800208740c72378019028c0c60c040270a88301006c026028a1d20064027003902287480a201b8025028d016028410f0cd88820ec40a3003806e02840b302280b1036c29a0d940d71458199020cfea1a7a192020401700580d9034c01605740c700582b502ec0160ae40b3005827102bc0160a040ab0058269029c01693740a300580a1023c01602a4083005891501ec016732406b005815100dc0163dd40270059995006c12e005c01607b801a00380c62954017003801a321946a5f880160bf8035005c026005801a034946a07b8036002808a01a81ee009815a00d800a0058d9e01e865615081cd01ec15a51a936a038810e08d40370068a55009c01a009808201e8629009c01a295946a5f88c8600682fd005c01a0568016065802605c8035009c52e0aa401700380a632882ce0069dce09b85323318baa0568af64b2a33e3348cb6195808e4da80ae00fa15e009824a08e822204c801683c40af0568af64da801a02b88ce03a81c5029cca2023936a006815a00382ce8cf92ca029821a211883e04580b208e40a700681c9023c1c2023801a328a27e04c408f05681aa2bd801a02e80d68f2808e02941c306a8173070815a2bd801a2958256094804a05686820068abe05c81fe07d882e7378e5e73841c305685f607c851a0aa41ab065801a00d804a05641970068a5600285f6328a27e14880c6003419308c821d043c7f204340271fc8025036c1aa03641771fc827d057c1e2036413b1fc81f9021c086036412b1fc81dd045c7f204541271fc882503be11e03640ab2e780d9029dece03640671fc8f79014c7f2291403b45780d900ccfa2036402b0d180d9008c7f2057401f0668abd006c1ee000815a00382128cf803a00780220068a0e0644023056800e0848b02038a33e00e82ae4da81ee11297e22af853206b401f00c8022075401b056800e0848b02038a33e00e801a0ab936a3288066195852a0078cc2303a30a03681e6092823a75888d6757401f00e800e084815a8cf82ae019852a14c85164da8ca2014801e01e920a9b8802a92a405300e815a00382128cf81ee00081923128051019c03a056800e084a33e0ab81ee0b8405316180a9006c0a6075801a070403b00380e22c0815a8f2936a014803a003821207b80020568a1e01b806603b9016408976503bc1264018129019c0ee1a3819a6c99b6e6ea9b020198a1a04e8175014c49e00e800e8cf80e22c0821232881ee0008aaa0568052064877685385f62af8c4a15486561f387f20798196453888e0829b2275e9d7e76180ea3ef899a396823a56795f6231864d082cf8a10c9b41065c19600188564058849065ce7e39683067778522775410f8cf80da01b81b2092823a40899a6298960d014e3ca056403b07b803a000805100ec03a07b8456066815900ec00e0658cc208481ee0008192283803a043845609b410f359870210686761c38f6900ec1ee00081f2098800e8cf80e22c0821205682ea6ee8702152898e00e869208288d6043419707b80026dd4027009a1d2036819621180fa04583ba052424b405900607181020ee816108ec14a03e89ba04741ef056804a2af81f233f81ee15f889a328a19107bccfe32883460dd86f60db415b0bb815904cd7e2462835604c8a55072c1ee295415b3288a5a0be82c104cc00a17d40d309380d1031cca2031829a0b082dd031c00203880c605fa68e04c81e5031c0c62bd80e28cf8cb6000815a24a875a04c827a8f280820229dd26ce92c608e415b35881ca056423b00580d902ac0aa07542374b180d9085cbfa301817903dcd620bd402b103a4cd000c00e000823a512821603d826600aa2a606bd7ee8f281ae07991ce78241e70e1900601b94e906be3ca3968e7e3ef8386781402b0008266003821203d8c8e00a823a085824a097800a34497e246282361608fa23f891d636781ae06685460a181e60964287000800e)) (q (ReplayFast.packedGroup 5 0x680022ba830200f8032015a0867bfa07a21c803a0819bde3379f6212a809a11c843500ec0020068aea0c0803e0df803a2334057011801a0008aea0c0803e215914e223804a28688c682c404b0068aea7c59c860068aea28d9f1d00ed5320c2823605e403300680020118aea0c0887600c803a015805a017819a012803e1279f0e82ca07a0908435017c01a00080462ba86927fda00a7b8829206e405b00088760c0805a00f822e035805d016c01a0008aea1a49cd600680022ba86920054057000801a06288762ba83021a48336897a39a430908a98980ce005801a0008aea066803e017852e233403b000801a00c86922ba887601c818a0c08cb27749dba77c9a22778819a012849e01e9d8210d90ce4368ece42780560cda25e00ea39a42e835e0d88a32288805a41980522019da9015c0020068aea1a49dba012805501ec01a00086922ba9dba08b80d60a3401f00680460028aea2af85f6007803e053849e7c3a07a749a0be06f816612e898a436813a2004033006818a246861e002830200c807a2ac803e17d813a2f0812901ec01a000818a2ba803289790c2422a626246861e002869221d80720c09dba7789d82066849e3e290ce4368ece427803a0d78362016805217d405b15e8a9d00ec002006837e21d818a2ba9de2008872689790c2422a62688290be46083368e681661a4811a75582d22a78a9a00e8e3a258827619c9e5a4904033006818a246861e0028032015c01a00080461a48aea76e819a7609dd2015885607a85064539df646e9d9d00cc01a0008aea0c088761a4807200c805a973800d016cc3e32680b603b80ae00f80f500cc03200a800e3238079015c00200680462ba86927749dba7609b3a215819a016914e1278ead011d016000404397f801900ec0e6006400301f8001005c01a80fa015000c00e8a9803a00080160038c8e0838db6010810a8cf9006071816e01181120a6888603a9085010e1d20104047006803a00580020039006071a632015924e05182a204f891e459404306d803a00580020038c8e40181c60838042044403b00e8016000800e042a33e323820e0418122010c10e009403b00680020038c8e0838ada8cf812200580de00980ea0678105009c29a00940170038c8e0058bfa5128102401a1ce03e401700080160388101005cc8e0839006005804203a803a03f88fe04f40438cf80f223f811d00ec01a36d8ada93482be0988ebe011917e03e4017030829a0a8955a) (ReplayFast.packedGroup 4 0x2ba8302237800a179801e0088015007c03e0068aea08b80d601e816a0134017006805682c40130059cd5001c5f60c0802a0d8835e001837e007801231582d22a680b22ea8049007cabe066830200a836200180360d780c610880320df8fda00e801e00b8a8e0108216012ccc602440430008046022837e02c80a6018817a408806e61e402f0229342080802e02c401f00080460c08abe03180060df803e007806a5d5a61500ec08a31880be85e8bb62d480b22a687ba02a402b000830203180060df92f28a3811a0898c4600a806621a801e2a740072af80c600e8005008c002217886a0c340070068aea008804200140230068aea17180c600c80227c59df20619d2e05981da15684fe06690ce07a85061278ece831a3be7de402303180220118856453888e2868049008c0020068aea1a4886a0cd802277e8a369744023000801a0cd89062ba85c60318cb20089ae67c7840a01d8a1a43381820a98e0a432805a28c8a2207685f630d84fe0148f823e181ea0b4917636ca0d9016c01a2ba9d39008c01a000886a0168aea0df8a3606680221eb88d673e405b0068aea015e0be28d9d2500ec0020068aea0c0803e05f869200e886a0cda0b29748a3682f403b))))) (q (ReplayFast.packedGroup 3 0x21d2003803e00082d600080e203080a20014003003a33e00180020098012002801601b802200781a20064003001802a00d80ea00092f60044003420a05a0008011001c00e0b981d2001800a512803200e801200f800243091aa00b806e008403f01b81b100ec00e00de33e002806e0074013002806e0044003027800100cc0460e1401b0f3801900bd3c6006402b2b68019008c046669401f011960d005c876000401301196bd001c1a6003a2a600392ca0118006003800a01b96bd001c0060be8301002d0220004007000801a1a48aea00188de00280120068006) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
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
  have Z811:=zu 15 1 [14,7,31] (by decide)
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
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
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
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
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
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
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
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  intro h16 h56 h64 h70 h78 h87 h90 h94 h118 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29036 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z823,(zp true [31,61] [16] 1 0 (by decide)),Z823,Z823⟩,⟨Z1474,(zp true [21,38,61] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z175,(zb 20 1 (by decide)),Z175,Z175⟩,⟨Z1020,(zp true [7,31,59] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨(R (R Z1677 u94 94) u128 128),(zp true [28,38,61] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u118 118),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 51 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1150,(zp true [11,41,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1890,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z1890,Z1890⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,51,53] [] 0 0 (by decide)) u118 118),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z604,(zp true [14,31] [16] 1 0 (by decide)),Z604,Z604⟩,⟨(R u90 Z1347 90),(zp true [19,26,35] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2077,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨Z2993,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 2 (by decide)),(R (zp false [24,39,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.1.2⟩,⟨(R u90 Z920 90),(zp true [41,47] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1523,(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),Z1523,Z1523⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 27 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1038,(zp true [7,47,61] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1769,(zp true [31,38,61] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z406,(zb 59 2 (by decide)),Z406,Z406⟩,⟨Z1166,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨Z1967,(zp false [18,20] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2793 56),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1388,(zp true [19,35,61] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,6,53] [] 0 0 (by decide)) u118 118),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u64 Z3065 64),(R (zp false [18,23,53] [] 0 0 (by decide)) u118 118),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 7 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z962,(zp true [7,14,47] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1586,(zp true [26,28,35] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z302,(zb 35 2 (by decide)),Z302,Z302⟩,⟨(R Z1090 u87 87),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨bk107.1.1.2.2.1.1,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,17,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,26] [32] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u56 Z1217 56),(zp true [14,31,59] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2028,(zp false [23,27] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1411,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1411,Z1411⟩,⟨Z2205,(zp false [3,18,27] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [18,39,53] [] 0 0 (by decide)) u118 118),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 3 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u118 118),bk65.2.1.1.1.2.1⟩,⟨Z998,(zp true [7,21,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1627,(zp true [26,38,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2479,(R (R (zp false [5,20,53] [] 0 0 (by decide)) u70 70) u118 118),Z2479,Z2479⟩⟩,⟨⟨Z348,(zb 42 0 (by decide)),Z348,Z348⟩,⟨Z1107,(zp true [11,28,61] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1864,(zp false [3,20] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨Z2648,(zp false [6,23,54] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1275 u26 26),(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u56 Z2055 56),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2949,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z805 78),(zp true [28,31] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1448,(zp true [21,31,38] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3174 64),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 64),(zp false [23,39,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1490,(zp true [21,47,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z185,(zb 22 5 (by decide)),Z185,Z185⟩,⟨Z1026,(zp true [7,35,59] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z385,(zb 53 4 (by decide)),Z385,Z385⟩,⟨Z1154,(zp true [14,19,21] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [5,53] [40] 1 0 (by decide)) u70 70) u118 118),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z610,(zp true [14,47] [16] 1 0 (by decide)),Z610,Z610⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [19,26,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2084,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 5 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk1.1.2.1.2.1.2⟩,⟨(R u90 Z924 90),(zp true [47,59] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 29 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1042,(zp true [11,14,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1779,(zp true [31,47,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1173,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1173,Z1173⟩,⟨(R Z1991 u70 70),(zp false [18,57] [40] 1 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [21,31] [32] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1392,(zp true [19,38,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3092,(zp false [18,27,51] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z88,(zb 8 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R Z985 u87 87),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1601,(zp true [26,28,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z310,(zb 37 1 (by decide)),Z310,Z310⟩,⟨Z1095,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1095,Z1095⟩,⟨Z1837,(zp true [37,47,61] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,18,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [7,31] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u56 Z1221 56),(zp true [14,35,61] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2038,(zp false [23,51] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R u56 Z2856 56),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z750,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),Z750,Z750⟩,⟨Z1421,(zp true [21,26,28] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.1.1.1,(zp false [3,18,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z147,(zb 17 1 (by decide)),(R (zp false [33,51,53] [] 0 0 (by decide)) u118 118),Z147⟩,⟨Z1002,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z1002,Z1002⟩,⟨Z1636,(zp true [26,47,61] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(zb 44 5 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1111,(zp true [11,31,61] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1875,(zp false [3,39] [40] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2664,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z565,(zp true [11,35] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u90 Z1281 90),(zp true [19,21,37] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u56 Z2059 56),(zp false [30,39] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2971 u26 26),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z809,(zp true [28,41] [32] 0 1 (by decide)),Z809,Z809⟩,⟨(R u90 Z1452 90),(zp true [21,31,61] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2242,(zp false [3,27,54] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),(zp false [23,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [37,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1507,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨Z2294,(zp false [3,51,57] [] 0 0 (by decide)),Z2294,Z2294⟩⟩,⟨⟨Z189,(zb 24 1 (by decide)),Z189,Z189⟩,⟨Z1030,(zp true [7,37,61] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1745,(zp true [31,35,59] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z389,(m.conC 9 (by decide)),Z389,Z389⟩,⟨Z1158,(zp true [14,19,59] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1950,(zp false [6,39] [40] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2731 u118 118),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z616,(zp true [14,61] [32] 0 1 (by decide)),Z616,Z616⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [19,31,37] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2093,(zp false [3,6,17] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨(R u127 bk107.2.2.2.1.1 127),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 5 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z936,(zp true [59,61] [32] 0 0 (by decide)),Z936,Z936⟩,⟨Z1573,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z251,(m.conC 5 (by decide)),Z251,Z251⟩,⟨Z1065,(zp true [11,19,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1784,(zp true [35,37,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z459,(zp true [7,11] [32] 0 0 (by decide)),Z459,Z459⟩,⟨(R u56 Z1205 56),(zp true [14,26,47] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z1995 u70 70) u118 118),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨(R u56 Z2844 56),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [21,37] [32] 0 1 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1398,(zp true [19,47,61] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2176,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R Z3099 u128 128),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 11 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.1⟩,⟨Z990,(zp true [7,19,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u127 Z1608 127),(zp true [26,31,61] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [5,18,53] [] 0 0 (by decide)) u70 70) u118 118),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z320,(zb 38 1 (by decide)),Z320,Z320⟩,⟨Z1099,(zp true [11,26,35] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1849,(zp true [38,47,61] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,18,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,47] [32] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1241,(zp true [14,38,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R Z2047 u111 111),(zp false [24,33] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z758,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),Z758,Z758⟩,⟨Z1433,(zp true [21,26,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u43 Z2225 43),(zp false [3,23,27] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 bk109.2.2.2.2.1 127),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨Z156,(zb 17 5 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),Z156⟩,⟨Z1006,(zp true [7,26,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1656,(zp true [28,31,41] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z357,(zb 47 2 (by decide)),Z357,Z357⟩,⟨Z1115,(zp true [11,35,61] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1880,(zp false [3,57] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2674,(zp false [6,30,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,47] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1287 90),(zp true [19,21,61] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u56 Z2063 56),(zp false [33,57] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u90 Z2982 90),(zp false [17,23,39] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z815 78),(zp true [28,61] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1457,(zp true [21,35,61] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u127 Z3248 127),(zp false [23,27,33] [] 0 0 (by decide)),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 0 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨(R Z905 u26 26),(zp true [38,41] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1515 u94 94),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z193,(zb 26 0 (by decide)),Z193,Z193⟩,⟨Z1034,(zp true [7,41,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1754,(zp true [31,37,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2522,(R (R (zp false [5,33,53] [] 0 0 (by decide)) u70 70) u118 118),Z2522,Z2522⟩⟩,⟨⟨Z399,(m.conC 2 (by decide)),Z399,Z399⟩,⟨Z1162,(zp true [14,21,37] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1961,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1961,Z1961⟩,⟨(R u56 Z2750 56),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [19,47] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1365,(zp true [19,31,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2100 u120 120),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 2 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u118 118),bk1.1.2.2.2.1.1⟩,⟨Z957,(zp true [7,11,47] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1578,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 33 5 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1077,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1077,Z1077⟩,⟨bk43.1.1.2.2.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7,19] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1209,(zp true [14,28,47] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2020,(zp false [20,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [21,61] [16] 1 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1407,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1407,Z1407⟩,⟨Z2201,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,⟨(R Z3103 u128 128),(R (zp false [18,30,53] [] 0 0 (by decide)) u118 118),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 5 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z994,(zp true [7,19,61] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u127 Z1617 127),(zp true [26,35,61] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z331,(zb 41 0 (by decide)),Z331,Z331⟩,⟨Z1103,(zp true [11,26,61] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1858,(zp true [41,59,61] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2634 56),(zp false [6,23,30] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,61] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [14,41,61] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2051,(zp false [27,33] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z774 u111 111),(zp true [26,47] [16] 1 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u90 Z1442 90),(zp true [21,28,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3162 64),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z161,(zb 18 3 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z161⟩,⟨Z1016,(zp true [7,28,61] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [28,35,47] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z365,(zb 48 0 (by decide)),Z365,Z365⟩,⟨(R (R (R Z1145 u70 70) u94 94) u118 118),(zp true [11,38,47] [] 0 0 (by decide)),(R (R (R Z1145 u70 70) u94 94) u118 118),(R (R (R Z1145 u70 70) u94 94) u118 118)⟩,⟨Z1886,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1886,Z1886⟩,⟨Z2678,(zp false [6,33,39] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z597,(zp true [14,19] [32] 0 1 (by decide)),Z597,Z597⟩,⟨(R u90 Z1337 90),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2067,(zp false [51,57] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨(R u90 Z2987 90),(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z819 78),(zp true [31,41] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1466,(zp true [21,37,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u64 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 64),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z828,(zp true [31,61] [32] 0 1 (by decide)),Z828,Z828⟩,⟨Z1475,(zp true [21,41,47] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.2.1.2.1.1,(zp false [3,33,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z179,(zb 20 2 (by decide)),Z179,Z179⟩,⟨Z1021,(zp true [7,31,61] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,41,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 51 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1151,(zp true [11,47,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z605,(zp true [14,31] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R u90 Z1348 90),(zp true [19,26,37] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2079,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z2079,Z2079⟩,⟨Z2999,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z921,(zp true [41,59] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1528,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1528,Z1528⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z218,(zb 28 1 (by decide)),Z218,Z218⟩,⟨Z1039,(zp true [7,59,61] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1770,(zp true [31,41,47] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 8 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1167,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1167,Z1167⟩,⟨Z1969,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1969,Z1969⟩,⟨(R u56 Z2797 56),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [21,28] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1389,(zp true [19,37,47] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,6,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3067,(zp false [18,23,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 7 2 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z971,(zp true [7,14,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1589,(zp true [26,28,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z305,(zb 35 3 (by decide)),Z305,Z305⟩,⟨(R Z1091 u87 87),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk107.1.1.2.2.2.2,(zp true [37,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,28] [32] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1218,(zp true [14,31,61] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2029,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨(R u56 Z2853 56),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1413,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1413,Z1413⟩,⟨Z2206,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [18,53,54] [] 0 0 (by decide)) u118 118),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 4 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z999,(zp true [7,21,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u64 Z1629 64),(zp true [26,41,59] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),(zb 42 2 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1108,(zp true [11,31,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1866,(zp false [3,23] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2652,(zp false [6,24,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1276 u26 26),(zp true [19,21,28] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2056,(R (R (zp false [29,53] [40] 1 0 (by decide)) u94 94) u118 118),Z2056,Z2056⟩,⟨Z2958,(zp false [17,18,30] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z806 78),(zp true [28,35] [16] 1 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1449,(zp true [21,31,41] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3176,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 64),(R (zp false [23,39,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,59] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1492,(zp true [21,47,61] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zb 23 0 (by decide)),Z186,Z186⟩,⟨Z1027,(zp true [7,35,61] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z386,(zb 53 5 (by decide)),Z386,Z386⟩,⟨Z1155,(zp true [14,19,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z612,(zp true [14,47] [32] 0 1 (by decide)),Z612,Z612⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [19,28,35] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2086,(R (R (zp false [3,5,53] [] 0 0 (by decide)) u70 70) u118 118),Z2086,Z2086⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [17,33,39] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 11 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R u90 Z926 90),(zp true [47,61] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 29 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1044,(zp true [11,14,61] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1780,(zp true [31,47,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,9,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 7 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1201,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨(R (R Z1992 u70 70) u118 118),(zp false [20,23] [40] 1 0 (by decide)),(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨(R u56 Z2841 56),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u118 118),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,31] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1393,(zp true [19,38,61] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2155,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,⟨Z3093,(R (zp false [18,27,53] [] 0 0 (by decide)) u118 118),Z3093,Z3093⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 9 0 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),bk1.2.1.2.1.2.2⟩,⟨Z986,(zp true [7,19,26] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u127 Z1602 127),(zp true [26,31,37] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z314,(zb 37 3 (by decide)),Z314,Z314⟩,⟨Z1096,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1096,Z1096⟩,⟨Z1840,(zp true [37,59,61] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,35] [32] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1222,(zp true [14,37,47] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R Z2043 u111 111),(R (zp false [23,53] [40] 1 0 (by decide)) u118 118),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z752,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z752,Z752⟩,⟨Z1422,(zp true [21,26,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z150,(zb 17 2 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),Z150⟩,⟨Z1003,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1003,Z1003⟩,⟨(R u64 Z1638 64),(zp true [26,59,61] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z353,(m.conC 4 (by decide)),Z353,Z353⟩,⟨Z1112,(zp true [11,35,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1876,(zp false [3,39] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2668,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z579,(zp true [11,37] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R u90 Z1283 90),(zp true [19,21,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2060,(zp false [33,39] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2972 u26 26),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z811,(zp true [28,47] [32] 0 1 (by decide)),Z811,Z811⟩,⟨(R u90 Z1453 90),(zp true [21,35,37] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R (R Z3208 u94 94) u118 118) u128 128),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),(R (R (R Z3208 u94 94) u118 118) u128 128),(R (R (R Z3208 u94 94) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [37,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1510,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z1510,Z1510⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z190,(zb 24 2 (by decide)),Z190,Z190⟩,⟨Z1031,(zp true [7,38,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1746,(zp true [31,35,61] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z396,(zb 57 0 (by decide)),Z396,Z396⟩,⟨Z1159,(zp true [14,19,61] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1955,(R (zp false [6,53] [40] 1 0 (by decide)) u118 118),Z1955,Z1955⟩,⟨(R u56 Z2737 56),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z617,(zp true [19,28] [32] 0 1 (by decide)),Z617,Z617⟩,⟨Z1360,(zp true [19,31,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2096 u120 120),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 4 1 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.2.2⟩,⟨Z941,(zp true [59,61] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1574,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1574,Z1574⟩,⟨Z2329,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),Z2329,Z2329⟩⟩,⟨⟨Z260,(m.conC 11 (by decide)),Z260,Z260⟩,⟨Z1067,(zp true [11,19,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨bk43.1.1.2.1.2.2,(zp true [35,38,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z463,(zp true [7,11] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1206,(zp true [14,26,59] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1996,(zp false [20,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(zp true [21,41] [32] 0 1 (by decide)),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1399,(zp true [19,59,61] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2177,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,⟨(R Z3100 u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 11 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z991,(zp true [7,19,38] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1610,(zp true [26,35,37] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z326,(zb 38 2 (by decide)),Z326,Z326⟩,⟨Z1100,(zp true [11,26,37] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1850,(zp true [38,59,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [7,47] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1244,(zp true [14,38,59] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R Z2048 u111 111),(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u56 Z2863 56),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z767,(zp true [26,28] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R Z1437 u26 26),(zp true [21,26,61] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z158,(zb 18 0 (by decide)),(R (zp false [39,53,57] [] 0 0 (by decide)) u118 118),Z158⟩,⟨Z1007,(zp true [7,26,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1657,(zp true [28,31,47] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z359,(zb 47 3 (by decide)),Z359,Z359⟩,⟨Z1122,(zp true [11,37,47] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1882,(R (R (zp false [5,15] [40] 1 0 (by decide)) u16 16) u70 70),Z1882,Z1882⟩,⟨(R Z2675 u120 120),(zp false [6,30,51] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z589,(zp true [11,47] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1306,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨Z2064,(R (zp false [39,53] [40] 0 0 (by decide)) u118 118),Z2064,Z2064⟩,⟨Z2984,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u78 Z816 78),(zp true [31,35] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1458,(zp true [21,37,38] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u127 Z3250 127),(zp false [23,27,39] [] 0 0 (by decide)),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 0 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z906,(zp true [38,47] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R Z1516 u94 94),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z194,(zb 26 1 (by decide)),Z194,Z194⟩,⟨Z1035,(zp true [7,41,59] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1755,(zp true [31,37,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z400 u70 70),(zb 58 3 (by decide)),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1163,(zp true [14,21,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1962,(zp false [17,20] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2759,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1367,(zp true [19,31,61] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨(R Z2101 u120 120),(zp false [3,6,33] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3052,(zp false [18,23,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 4 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u118 118),bk1.1.2.1.1.2.1⟩,⟨Z958,(zp true [7,11,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1580,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 34 4 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1078,(zp true [11,21,31] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨Z1807,(zp true [35,47,61] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R Z2574 u118 118),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [7,19] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u56 Z1210 56),(zp true [14,28,61] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2021,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),Z2021,Z2021⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [21,61] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1408,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1408,Z1408⟩,⟨Z2202,(zp false [3,17,33] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3104 u128 128),(zp false [18,30,57] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 14 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z995,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z995,Z995⟩,⟨(R Z1619 u87 87),(zp true [26,37,59] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z333,(zb 41 1 (by decide)),Z333,Z333⟩,⟨Z1104,(zp true [11,28,31] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1859,(zp true [47,59,61] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u56 Z2645 56),(zp false [6,23,33] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,61] [32] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [14,47,59] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R (zp false [27,53] [40] 1 0 (by decide)) u118 118),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z775 u111 111),(zp true [26,47] [32] 0 1 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u90 Z1443 90),(zp true [21,28,61] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3169 64),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z164,(zb 18 4 (by decide)),(R (zp false [53,54,57] [] 0 0 (by decide)) u118 118),Z164⟩,⟨Z1017,(zp true [7,31,35] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R (R Z1674 u94 94) u128 128),(zp true [28,35,59] [] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z366,(zb 48 3 (by decide)),Z366,Z366⟩,⟨(R (R (R Z1146 u70 70) u94 94) u118 118),(zp true [11,38,61] [] 0 0 (by decide)),(R (R (R Z1146 u70 70) u94 94) u118 118),(R (R (R Z1146 u70 70) u94 94) u118 118)⟩,⟨Z1887,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1887,Z1887⟩,⟨(R Z2679 u120 120),(zp false [6,39,51] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z599,(zp true [14,21] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u90 Z1341 90),(R (zp true [19,22,61] [] 0 0 (by decide)) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2068 56),(R (zp false [53,54] [40] 1 0 (by decide)) u118 118),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u90 Z2988 90),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z820,(zp true [31,47] [16] 1 0 (by decide)),Z820,Z820⟩,⟨Z1467,(zp true [21,37,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.2.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),(zp false [23,33,39] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1477,(zp true [21,41,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z183,(zb 20 4 (by decide)),Z183,Z183⟩,⟨Z1022,(zp true [7,35,37] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [28,47,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 51 5 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1152,(zp true [11,47,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.2.1,(R (zp false [6,53,54] [] 0 0 (by decide)) u118 118),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z608,(zp true [14,35] [32] 0 1 (by decide)),Z608,Z608⟩,⟨(R u90 Z1349 90),(zp true [19,26,47] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2080,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 3 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z922,(zp true [41,61] [32] 0 1 (by decide)),Z922,Z922⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 29 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1040,(zp true [11,14,31] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1774,(zp true [31,41,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z429,(zb 59 5 (by decide)),Z429,Z429⟩,⟨Z1168,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1168,Z1168⟩,⟨Z1970,(zp false [18,33] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨(R u127 Z2827 127),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [21,31] [16] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1390,(zp true [19,37,59] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z3070 64),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 3 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R Z983 u87 87),(zp true [7,14,61] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1597 u63 63),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨bk109.2.2.1.1.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩⟩,⟨⟨Z308,(zb 35 5 (by decide)),Z308,Z308⟩,⟨Z1093,(zp true [11,21,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk107.1.1.2.2.2.1,(zp true [37,41,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,18,20] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,28] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u56 Z1219 56),(zp true [14,35,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2032,(zp false [23,33] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94) u118 118),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(R (zp false [18,53,57] [] 0 0 (by decide)) u118 118),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩⟩,⟨⟨⟨Z139,(zb 14 5 (by decide)),(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),Z139⟩,⟨Z1000,(zp true [7,21,61] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1630,(zp true [26,41,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R Z2483 u111 111),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R Z350 u87 87),(zb 42 3 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1109,(zp true [11,31,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1869,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1869,Z1869⟩,⟨Z2662,(zp false [6,27,30] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1278 u26 26),(zp true [19,21,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2057 56),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2968 u26 26),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z807 78),(zp true [28,35] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u90 Z1450 90),(zp true [21,31,47] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,27,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3205 u118 118) u128 128),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(zp false [23,39,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,61] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1503,(zp true [21,59,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 23 1 (by decide)),Z187,Z187⟩,⟨Z1028,(zp true [7,37,38] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1731,(zp true [31,35,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94) u118 118),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z387,(m.conC 3 (by decide)),Z387,Z387⟩,⟨Z1156,(zp true [14,19,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1939,(zp false [6,20] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z614,(zp true [14,59] [32] 0 1 (by decide)),Z614,Z614⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [19,28,47] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2088,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 1 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u90 Z927 90),(zp true [47,61] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 29 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1063,(zp true [11,19,21] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1781,(zp true [31,59,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 6 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1202,(zp true [14,26,28] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨(R (R Z1993 u70 70) u118 118),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [21,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1394,(zp true [19,41,61] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2174,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z2174,Z2174⟩,⟨Z3094,(zp false [18,27,57] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 2 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R Z988 u87 87),(zp true [7,19,28] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1604,(zp true [26,31,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z315,(zb 37 5 (by decide)),Z315,Z315⟩,⟨Z1097,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1097,Z1097⟩,⟨Z1841,(zp true [38,41,61] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,18,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z512,(zp true [7,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1238,(zp true [14,37,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R Z2044 u111 111),(zp false [23,57] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z755,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z755,Z755⟩,⟨Z1423,(zp true [21,26,37] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [20,23,57] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨Z152,(zb 17 3 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),Z152⟩,⟨Z1004,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1004,Z1004⟩,⟨(R u64 Z1640 64),(zp true [28,31,35] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z354,(zb 47 0 (by decide)),Z354,Z354⟩,⟨Z1113,(zp true [11,35,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1877,(zp false [3,39] [46] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2669,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2669,Z2669⟩⟩,⟨⟨(R Z586 u16 16),(zp true [11,38] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1284 90),(zp true [19,21,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u56 Z2061 56),(zp false [33,51] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2975,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z2975,Z2975⟩⟩,⟨⟨Z813,(zp true [28,59] [32] 0 1 (by decide)),Z813,Z813⟩,⟨(R u90 Z1454 90),(zp true [21,35,47] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3209 u94 94) u118 118),(zp false [20,51,57] [] 0 0 (by decide)),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.1⟩,⟨Z883,(zp true [37,59] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R Z1513 u94 94),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z191,(zb 24 3 (by decide)),Z191,Z191⟩,⟨Z1032,(zp true [7,38,59] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1748,(zp true [31,37,41] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [5,30,53] [] 0 0 (by decide)) u70 70) u118 118),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z397,(zb 57 2 (by decide)),Z397,Z397⟩,⟨Z1160,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1160,Z1160⟩,⟨Z1956,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1956,Z1956⟩,⟨(R u56 Z2748 56),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z618,(zp true [19,35] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1361,(zp true [19,31,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R Z2098 u120 120),(zp false [3,6,27] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [18,23,27] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 5 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z953,(zp true [7,11,19] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1575,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.1,(R (R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z263,(zb 33 2 (by decide)),Z263,Z263⟩,⟨Z1068,(zp true [11,19,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk43.1.1.2.2.1.1,(zp true [35,41,47] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z474,(zp true [7,14] [32] 0 0 (by decide)),Z474,Z474⟩,⟨Z1207,(zp true [14,26,61] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2017,(zp false [20,33] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2846 56),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1403,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1403,Z1403⟩,⟨Z2178,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨(R Z3101 u128 128),(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 11 2 (by decide)),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),bk65.2.1.1.2.2.2⟩,⟨Z992,(zp true [7,19,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u127 Z1611 127),(zp true [26,35,47] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z328,(zb 38 3 (by decide)),Z328,Z328⟩,⟨Z1101,(zp true [11,26,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1853,(zp true [41,47,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2626,(zp false [6,20,39] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,59] [32] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1249 u87 87) u120 120),(zp true [14,38,61] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2049,(zp false [24,57] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2893,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z772 u111 111),(zp true [26,31] [32] 0 1 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u90 Z1440 90),(zp true [21,28,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,23,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z159,(zb 18 1 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),Z159⟩,⟨Z1008,(zp true [7,26,61] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1659,(zp true [28,31,59] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z360,(m.conC 10 (by decide)),Z360,Z360⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [11,37,59] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1884,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨(R Z2676 u120 120),(R (zp false [6,30,53] [] 0 0 (by decide)) u118 118),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,59] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1335 90),(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u56 Z2065 56),(R (zp false [39,53] [40] 1 0 (by decide)) u118 118),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u90 Z2985 90),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 Z817 78),(zp true [31,37] [32] 0 1 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1459,(zp true [21,37,41] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u127 Z3252 127),(zp false [23,27,51] [] 0 0 (by decide)),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 0 1 (by decide)),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.1.1.2.2.2.1⟩,⟨(R Z907 u26 26),(zp true [38,59] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1517 u94 94),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,6,53] [] 0 0 (by decide)) u70 70) u118 118),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 26 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1036,(zp true [7,41,61] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1756,(zp true [31,38,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,39,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z401 u70 70),(zb 59 0 (by decide)),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1164,(zp true [14,21,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1964,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨Z2787,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [19,61] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1383,(zp true [19,35,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3057 64),(zp false [18,23,39] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 5 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z959,(zp true [7,11,61] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1583,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z1583,Z1583⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 35 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1088,(zp true [11,21,35] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨bk107.1.1.2.1.2.2,(zp true [35,59,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2575,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [7,22] [32] 0 0 (by decide)) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u56 Z1211 56),(zp true [14,31,41] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2025,(zp false [20,57] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2850 56),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u118 118),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1409,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1409,Z1409⟩,⟨Z2203,(zp false [3,17,39] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3105,(zp false [18,33,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 14 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z996,(zp true [7,21,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1625,(zp true [26,37,61] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z335,(zb 41 3 (by decide)),Z335,Z335⟩,⟨Z1105,(zp true [11,28,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1862,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1862,Z1862⟩,⟨(R u56 Z2646 56),(zp false [6,23,39] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,61] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1253 u120 120),(zp true [14,47,61] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2053,(zp false [27,57] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2942,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z776 u111 111),(zp true [26,59] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1446,(zp true [21,31,35] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3171 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z165,(zb 18 5 (by decide)),Z165,Z165⟩,⟨Z1018,(zp true [7,31,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [28,35,61] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z369,(zb 48 4 (by decide)),Z369,Z369⟩,⟨(R (R (R Z1147 u70 70) u94 94) u118 118),(zp true [11,41,47] [] 0 0 (by decide)),(R (R (R Z1147 u70 70) u94 94) u118 118),(R (R (R Z1147 u70 70) u94 94) u118 118)⟩,⟨Z1888,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨(R Z2680 u120 120),(R (zp false [6,39,53] [] 0 0 (by decide)) u118 118),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z602,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z602,Z602⟩,⟨(R u90 Z1342 90),(zp true [19,26,28] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u56 Z2069 56),(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u90 Z2991 90),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z821,(zp true [31,47] [32] 0 1 (by decide)),Z821,Z821⟩,⟨Z1468,(zp true [21,38,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1484,(zp true [21,41,61] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z184,(zb 22 3 (by decide)),Z184,Z184⟩,⟨Z1024,(zp true [7,35,47] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,47,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z384,(zb 53 2 (by decide)),Z384,Z384⟩,⟨Z1153,(zp true [11,59,61] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z609,(zp true [14,38] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R u90 Z1353 90),(zp true [19,26,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2082,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨(R Z3021 u63 63),(zp false [17,30,39] [] 0 0 (by decide)),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨Z35,(zb 0 4 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z35⟩,⟨(R u90 Z923 90),(zp true [47,59] [16] 1 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1541 u26 26),(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,9,53] [] 0 0 (by decide)) u70 70) u118 118),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 29 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1041,(zp true [11,14,47] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1778,(zp true [31,41,61] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,53,54] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1172,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1172,Z1172⟩,⟨(R Z1990 u118 118),(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u127 Z2830 127),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [21,31] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1391,(zp true [19,37,61] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3076,(zp false [18,27,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 5 (by decide)),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.1.2.1.1.2.1⟩,⟨(R Z984 u87 87),(zp true [7,19,21] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1599,(zp true [26,28,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [5,17,53] [] 0 0 (by decide)) u70 70) u118 118),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z309,(zb 37 0 (by decide)),Z309,Z309⟩,⟨(R Z1094 u87 87),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1833,(zp true [37,47,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.2.1,(zp false [6,18,24] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,31] [32] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u56 Z1220 56),(zp true [14,35,59] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2034,(zp false [23,39] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1420,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1420,Z1420⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,18,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z141,(zb 17 0 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),Z141⟩,⟨Z1001,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z1001,Z1001⟩,⟨(R u64 Z1632 64),(zp true [26,47,59] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),(zb 44 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1110,(zp true [11,31,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1874,(zp false [3,33] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨Z2663,(zp false [6,27,33] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z559,(zp true [11,31] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R Z1279 u26 26),(zp true [19,21,35] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2058,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R Z2970 u26 26),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z808,(zp true [28,37] [32] 0 1 (by decide)),Z808,Z808⟩,⟨(R u90 Z1451 90),(zp true [21,31,59] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,27,51] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R (R Z3206 u94 94) u118 118) u128 128),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R (R (R Z3206 u94 94) u118 118) u128 128),(R (R (R Z3206 u94 94) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1506,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1506,Z1506⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z188,(zb 24 0 (by decide)),Z188,Z188⟩,⟨Z1029,(zp true [7,37,47] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1742,(zp true [31,35,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z388,(zb 55 3 (by decide)),Z388,Z388⟩,⟨Z1157,(zp true [14,19,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1943,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z615,(zp true [14,61] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [19,28,61] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2090,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2090,Z2090⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 4 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z932,(zp true [59,61] [16] 0 0 (by decide)),Z932,Z932⟩,⟨Z1572,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 30 0 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1064,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z1064,Z1064⟩,⟨Z1782,(zp true [35,37,38] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z455,(zb 63 5 (by decide)),Z455,Z455⟩,⟨Z1204,(zp true [14,26,31] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨(R (R Z1994 u70 70) u118 118),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨(R u56 Z2843 56),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [21,37] [16] 1 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1397,(zp true [19,47,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2175,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2175,Z2175⟩,⟨Z3098,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 3 (by decide)),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),bk1.2.1.1.2.1.2⟩,⟨Z989,(zp true [7,19,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u127 Z1605 127),(zp true [26,31,59] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk109.2.1.2.1.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z318,(zb 38 0 (by decide)),Z318,Z318⟩,⟨Z1098,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1098,Z1098⟩,⟨Z1847,(zp true [38,47,59] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,18,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,47] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1239,(zp true [14,37,61] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R Z2046 u111 111),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2859 56),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z756,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),Z756,Z756⟩,⟨Z1430,(zp true [21,26,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨Z155,(zb 17 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z155⟩,⟨Z1005,(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),Z1005,Z1005⟩,⟨(R u64 Z1643 64),(zp true [28,31,37] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u118 118),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z356,(zb 47 1 (by decide)),Z356,Z356⟩,⟨Z1114,(zp true [11,35,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1879,(R (zp false [3,53] [40] 1 0 (by decide)) u118 118),Z1879,Z1879⟩,⟨Z2670,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,41] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1286 90),(zp true [19,21,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2062,(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),Z2062,Z2062⟩,⟨(R u90 Z2976 90),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z814 78),(zp true [28,61] [16] 1 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u90 Z1455 90),(zp true [21,35,59] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R (R Z3210 u94 94) u118 118) u128 128),(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),(R (R (R Z3210 u94 94) u118 118) u128 128),(R (R (R Z3210 u94 94) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (R (zl 63 0 [62,61,59,47,31] (by decide)) u63 63) 64),(R (zp false [24,27,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.2⟩,⟨(R Z904 u26 26),(zp true [37,61] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1514 u94 94),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z192,(zb 24 5 (by decide)),Z192,Z192⟩,⟨Z1033,(zp true [7,38,61] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1749,(zp true [31,37,47] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z398,(zb 57 3 (by decide)),Z398,Z398⟩,⟨Z1161,(zp true [14,21,31] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1959,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1959,Z1959⟩,⟨(R u56 Z2749 56),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [19,38] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1362,(zp true [19,31,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2099 u120 120),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 5 1 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.2.2⟩,⟨Z954,(zp true [7,11,37] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1577,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 33 4 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1076,(zp true [11,19,61] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨bk43.1.1.2.2.2.2,(zp true [35,41,61] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [7,14] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u56 Z1208 56),(zp true [14,28,31] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2018,(zp false [20,39] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2847 56),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [21,47] [32] 0 1 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1404,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1404,Z1404⟩,⟨Z2179,(zp false [3,17,23] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3102,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 3 (by decide)),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u94 94) u118 118),bk65.2.1.2.1.1⟩,⟨Z993,(zp true [7,19,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u127 Z1614 127),(zp true [26,35,59] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z330,(zb 38 5 (by decide)),Z330,Z330⟩,⟨Z1102,(zp true [11,26,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1856,(zp true [41,47,61] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2628,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,59] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [14,41,47] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2050,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨bk49.2.2.2.1.2.1,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R Z773 u111 111),(zp true [26,38] [32] 0 1 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u90 Z1441 90),(zp true [21,28,47] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.2.1.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3158,(zp false [20,27,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z160,(zb 18 2 (by decide)),(R (zp false [51,53,57] [] 0 0 (by decide)) u118 118),Z160⟩,⟨Z1009,(zp true [7,28,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1668,(zp true [28,31,61] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨(R u49 Z2505 49),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,(zb 47 5 (by decide)),Z363,Z363⟩,⟨(R (R Z1143 u94 94) u118 118),(zp true [11,37,61] [] 0 0 (by decide)),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1885,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨(R Z2677 u120 120),(zp false [6,30,54] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,61] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1336 90),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u56 Z2066 56),(R (zp false [51,53] [40] 1 0 (by decide)) u118 118),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2986,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z818 78),(zp true [31,38] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1464,(zp true [21,37,47] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u127 Z3255 127),(R (zp false [23,27,53] [] 0 0 (by decide)) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 1 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.1.1⟩,⟨(R Z908 u26 26),(zp true [38,61] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1521,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1521,Z1521⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1037,(zp true [7,47,59] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1768,(zp true [31,38,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z402 u70 70),(zb 59 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1165,(zp true [14,21,61] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1966,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z1966,Z1966⟩,⟨(R u56 Z2790 56),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [19,61] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1385,(zp true [19,35,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [3,6,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u64 Z3063 64),(zp false [18,23,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 0 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.1.2.1.1.2.2⟩,⟨Z960,(zp true [7,14,19] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1584,(zp true [26,28,31] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 35 1 (by decide)),Z300,Z300⟩,⟨(R Z1089 u87 87),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨bk107.1.1.2.2.1.2,(zp true [37,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,17,33] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u56 Z1216 56),(zp true [14,31,47] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2026,(zp false [23,24] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z724,(R (zp true [22,28] [32] 0 0 (by decide)) u87 87),Z724,Z724⟩,⟨Z1410,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1410,Z1410⟩,⟨Z2204,(zp false [3,18,23] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk45.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 14 2 (by decide)),(R (zp false [30,39,53] [] 0 0 (by decide)) u118 118),bk65.2.1.1.2.2.1⟩,⟨Z997,(zp true [7,21,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1626,(zp true [26,38,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2476,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2476,Z2476⟩⟩,⟨⟨(R Z347 u87 87),(zb 41 5 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1106,(zp true [11,28,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1863,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R (zp false [6,23,53] [] 0 0 (by decide)) u118 118),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1254,(zp true [14,59,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2054,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨Z2946,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z804 78),(zp true [26,61] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1447,(zp true [21,31,37] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3173 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z173,(zb 20 0 (by decide)),Z173,Z173⟩,⟨Z1019,(zp true [7,31,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1676 u128 128),(zp true [28,37,61] [] 0 0 (by decide)),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z372,(zb 48 5 (by decide)),Z372,Z372⟩,⟨Z1149,(zp true [11,41,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1889,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨Z2681,(zp false [6,39,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z603,(zp true [14,28] [32] 0 1 (by decide)),Z603,Z603⟩,⟨(R u90 Z1343 90),(zp true [19,26,31] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2076,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨(R u90 Z2992 90),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z822,(zp true [31,59] [32] 0 1 (by decide)),Z822,Z822⟩,⟨Z1471,(zp true [21,38,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,30,53] [] 0 0 (by decide)) u118 118),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
