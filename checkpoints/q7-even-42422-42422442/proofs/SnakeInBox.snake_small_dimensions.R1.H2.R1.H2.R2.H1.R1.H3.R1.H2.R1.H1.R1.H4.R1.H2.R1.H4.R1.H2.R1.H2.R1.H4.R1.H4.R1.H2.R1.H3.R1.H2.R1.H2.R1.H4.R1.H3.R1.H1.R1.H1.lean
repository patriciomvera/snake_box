import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s24806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 136354475212896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 7231970430594467725324) (lf 15906676909) (lf 15906676909))) (node (node (lf 756688309476966532) (lf 116559171977244) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 91277957943850287122169894) (lf 954849988058529820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 1044957718224109576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 7010609514903689986084) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 116561319460928) (lf 3691241495) (lf 3691241495)) (node (lf 1098981675118133396) (lf 8264916051025648255006) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728715) (lf 950356289807319082) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 10773348923201055662114) (lf 11274813480) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244511) (lf 7822239236948668891180) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 7674638242969750470664) (lf 16443613413) (lf 16443613413)) (lf 3547567))) (node (node (node (lf 1597575) (lf 1597468) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 9150341748868272947224) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 7822320309438543102010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773485231) (lf 7010555459613533536270) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746027) (lf 95661806960668) (lf 131404458746027) (lf 131404458746027)) (node (lf 1777863) (lf 1044957718492545036) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 7010609516003201613862) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 1008922877850550356) (lf 10805780617) (lf 10805780617)) (node (lf 2039991) (lf 9371783745845017919518) (lf 2039991) (lf 2039991)) (node (lf 794719) (lf 1004406082808283184) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 6715398561535624495238) (lf 123156845821996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672799) (lf 7822320301741961707564) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 13826023502) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 819738699360550936) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 139646433067072) (lf 1695823) (lf 1695823)) (node (lf 1071986469257216176) (lf 1062939682751217700) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9961448981879698046982) (lf 95668450885678) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11215908654132681343016) (lf 954865381221548060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120901717) (lf 122606285127700) (lf 8120901717) (lf 8120901717)) (node (lf 137455329837244) (lf 7674692304856976687146) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10478164980977407000588) (lf 116558433779736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 67624059232299) (lf 7379517376979811090472) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 6936606350433440595976) (lf 942181) (lf 942181)) (lf 3326247)) (node (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (node (lf 1144019320927797406) (lf 6863008546213539004462) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638257865) (lf 801728703997820940) (lf 15638257865) (lf 15638257865)) (lf 3539291))) (node (node (node (lf 4765048839) (lf 107212584779800) (lf 4765048839) (lf 4765048839)) (node (lf 34637904994343) (lf 8265042148516679974936) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 116009886015530) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 1062952876890751036) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 1144014371850010678) (lf 1220629) (lf 1220629)) (node (lf 16308986035) (lf 1117005965339246620) (lf 16308986035) (lf 16308986035)) (node (lf 14564270233) (lf 950352990869733412) (lf 14564270233) (lf 14564270233)) (node (lf 8523620417) (lf 8707718990081450033212) (lf 8523620417) (lf 8523620417))) (node (node (lf 123156108132504) (lf 17046683676) (lf 123156108132504) (lf 123156108132504)) (node (lf 9224227823600260169882) (lf 1144006672785080360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 6272640657369000624136) (lf 1990851) (lf 1990851)) (lf 3277107)) (node (node (lf 15637749897) (lf 116561655005256) (lf 15637749897) (lf 15637749897)) (node (lf 97926681115943859833552900) (lf 9150593962542034059310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 6936723446222775697420) (lf 16846266603) (lf 16846266603)) (lf 3260777)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 33538393350187) (lf 837753097467166744) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 1144014369366573110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438094895) (lf 8781496932788888633356) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 900812294652502148) (lf 136350381572124) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318524510351) (lf 92363272028188) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834406084) (lf 122606285062156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 8707709969688055742500) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 136352529055808) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503578662) (lf 6862972508620426952734) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1663131) (lf 1004406082405629994) (lf 1663131) (lf 1663131)) (lf 3293461)) (node (node (lf 11611218085) (lf 116559507521576) (lf 11611218085) (lf 11611218085)) (node (lf 69823350956087) (lf 7379535393577343860780) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547813) (lf 7674692286165279014920) (lf 16443547813) (lf 16443547813)) (lf 3342663))) (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 6862963498122637312024) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 9150512904345811009594) (lf 5302231115) (lf 5302231115)) (node (lf 16040960233) (lf 8707709957593427836942) (lf 16040960233) (lf 16040960233))) (node (node (lf 42334217805837) (lf 1144003926154002462) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 1116988373152940060) (lf 131403384938639) (lf 131403384938639)) (node (lf 2023635) (lf 1004384090293698574) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 8707709970787567370278) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 1144037461594194016) (lf 1269787) (lf 1269787)) (node (lf 1384601) (lf 1116979577060065310) (lf 1384601) (lf 1384601)) (node (lf 1843423) (lf 1071979318672736304) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 1008900880974053420) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577781927) (lf 8781695088973470040072) (lf 16577781927) (lf 16577781927)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 9371765728147973521432) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 1144030862041055296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 801734202898137130) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911367) (lf 1116988376039227438) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381414440) (lf 109955995140124) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6510288921) (lf 116009886548010) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 8560145027595900534826) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038557708) (lf 11274616860) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124557991190806554) (lf 837761893963087912) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106994141370981130044981282) (lf 6272532570977943535624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260715)) (node (node (lf 97318121824393) (lf 116560715481146) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575921) (lf 837765192497971246) (lf 4362575921) (lf 4362575921)) (node (lf 16712016073) (lf 1098966279404814348) (lf 16712016073) (lf 16712016073)) (lf 3440993))) (node (node (node (lf 13355786375) (lf 1116999920173121560) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 1116976278525280280) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101206735) (lf 1004392885984198664) (lf 15101206735) (lf 15101206735)) (node (lf 2040053) (lf 8781397866791225835556) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 900822190994817082) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466517) (lf 1144037459110920220) (lf 1466517) (lf 1466517)) (node (lf 761883) (lf 1004406082002976804) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 8707746011679214305340) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 102265185058846) (lf 303139) (lf 303139)) (node (lf 33539064438813) (lf 1116985074618302504) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (lf 3506487)) (node (node (lf 90067113590792198824411146) (lf 13825065036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670170696942895236) (lf 7379535399074901999670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 7010528436916257636364) (lf 16040943819) (lf 16040943819)) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 9371954895824997842998) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943823) (lf 8560226075896518934540) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885804043) (lf 878296495940796446) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221927) (lf 1144006672784883740) (lf 131403519221927) (lf 131403519221927)) (node (lf 974937) (lf 950356287794053132) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 8707908128071660404772) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 1008916280780783688) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819292339) (lf 6863008537417445982238) (lf 12819292339) (lf 12819292339)) (node (lf 6510321741) (lf 950373881993625642) (lf 6510321741) (lf 6510321741)) (lf 3490073)) (node (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 8264979109117012951084) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449944167) (lf 7231979435594699227144) (lf 7449944167) (lf 7449944167)) (lf 3457353))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 7822194189957278826520) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 9372062984415078187066) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927409) (lf 1098966279941685268) (lf 16040927409) (lf 16040927409))) (node (node (lf 9463480452) (lf 900814494413422636) (lf 9463480452) (lf 9463480452)) (node (lf 8781505959783715651726) (lf 900819985864507420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1826967) (lf 950352989393338382) (lf 1826967) (lf 1826967)) (node (lf 17114816747) (lf 8560172046994641551398) (lf 17114816747) (lf 17114816747))) (node (node (lf 3959660571) (lf 92369177608216) (lf 3959660571) (lf 3959660571)) (node (lf 136351657033880) (lf 1116979577060163614) (lf 136351657033880) (lf 136351657033880)) (node (lf 1843297) (lf 1062972120223285308) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 57727112241189) (lf 102266795671606) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015642808479) (lf 8265069181109560524844) (lf 105015642808479) (lf 105015642808479)) (node (lf 66527500509225) (lf 7010402336126691033100) (lf 66527500509225) (lf 66527500509225)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 7600896311467144855576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 9372062992111659581512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 1062942981286101034) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927837190347636870) (lf 878304194132918326) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318457409704) (lf 123151745286172) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101272277) (lf 122608164274236) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 7231970450385677025328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777367054) (lf 12482723868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 8264979106917989695528) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876163) (lf 7674512142180183867400) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 128104447402121) (lf 13422362688) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 95662612414510) (lf 1614019) (lf 1614019)) (node (lf 9150634525732254580904) (lf 7010501415318493364236) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539297))) (node (node (node (lf 1122313) (lf 100066497314844) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 8265096191712208519192) (lf 61026049810471) (lf 61026049810471)) (node (lf 696403) (lf 1004399483054063624) (lf 696403) (lf 696403)) (node (lf 2007253) (lf 8560054952304818077732) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 1008913531397734458) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16443138197) (lf 8264898036627138740254) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608356753915930) (lf 1062972118612672548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3318163) (lf 8781587031169715273788) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 113260301500446) (lf 1351843) (lf 1351843)) (node (lf 1423172670715166748) (lf 9372062974519473537064) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 7315693605) (lf 6936741458422261956616) (lf 7315693605) (lf 7315693605)) (lf 3178813)) (node (node (lf 90068884532267569981440010) (lf 17046683724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893181639) (lf 9371783759039157452854) (lf 13893181639) (lf 13893181639)) (node (lf 9224444023324234301610) (lf 8781415867995595816972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3211649) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 7379454317788934766616) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013001) (lf 954865381221597242) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911023) (lf 6936714440123032567822) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 900827138461597726) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904807) (lf 1116987273641295900) (lf 105015105904807) (lf 105015105904807)) (node (lf 974871) (lf 1004406080392364044) (lf 974871) (lf 974871)) (node (lf 16712114409) (lf 6936741474914936373286) (lf 16712114409) (lf 16712114409))) (node (node (lf 88520954929289) (lf 123158389325900) (lf 88520954929289) (lf 88520954929289)) (node (lf 16577388711) (lf 9371765731446508404766) (lf 16577388711) (lf 16577388711)) (node (lf 6241755165) (lf 1071972721200316458) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 88859811120682653817520134) (lf 109962706092076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 94563100786732) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751)) (lf 3440973))) (node (node (node (lf 2483134469) (lf 548928) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 783709903146827800) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 1008916274136809536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906513073) (lf 8560145015501272629268) (lf 15906513073) (lf 15906513073))) (node (node (lf 11543879812) (lf 1008900885470511148) (lf 11543879812) (lf 11543879812)) (node (lf 26941189365801) (lf 1144014369366392860) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002143725928598) (lf 1004406080526581774) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443613373) (lf 7674638261661448142890) (lf 16443613373) (lf 16443613373))) (node (node (lf 12550627467) (lf 10201071640) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9372062969021915398174) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 1062972120357503038) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 26940786647049) (lf 113261912113206) (lf 26940786647049) (lf 26940786647049)) (node (lf 860289795624386718) (lf 9371900847131911159852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108807751456828358694338600) (lf 7231790286609372577804) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539287))) (node (node (node (lf 1006706695) (lf 774708756306296856) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 900803493190172696) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1144050653250650188) (lf 1712209) (lf 1712209)) (node (lf 1675403390463279188) (lf 855787294031331388) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 11289920813158002606098) (lf 116553870311452) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272265) (lf 129757338665068) (lf 15101272265) (lf 15101272265)) (node (lf 1148553160883421374) (lf 8781496952580097933360) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104910) (lf 13825064988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029098) (lf 927833887450071080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 6936714436824497684488) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 15637749925) (lf 15033172032) (lf 15637749925) (lf 15637749925)) (node (lf 46734412161093) (lf 1144009971319963694) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960523) (lf 8781388846397831544844) (lf 7449960523) (lf 7449960523)) (lf 3309923))) (node (node (node (lf 9740205152083657170950) (lf 13086752796) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637770711055) (lf 9371954879332323426328) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 936823494854443016) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 7674638258362913259556) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910023) (lf 1144021520219095098) (lf 1677910023) (lf 1677910023)) (node (lf 1351829) (lf 6862963501421172195358) (lf 1351829) (lf 1351829)) (node (lf 2056413) (lf 1004399485067329574) (lf 2056413) (lf 2056413)) (lf 3178761)) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 8264925065921484406828) (lf 1548461) (lf 1548461)) (node (lf 15906709733) (lf 8707628889501600137224) (lf 15906709733) (lf 15906709733)) (lf 3408193)) (node (node (lf 129205167055019) (lf 139651802185806) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 954863182198341686) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 8560081960708442816524) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 139653010145376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729796874249) (lf 9371846809433940754486) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941677) (lf 7674692288364302270476) (lf 1941677) (lf 1941677))) (node (node (lf 900803497552822404) (lf 116561319460892) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169870) (lf 1116979577059786780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 1004380791624548364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130743) (lf 7231970443788607258660) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671562903) (lf 123156241842240) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 9150359766565317345310) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 1004399485335765034) (lf 2056403) (lf 2056403)) (lf 3293455)) (node (node (lf 88255274378863047984037892) (lf 109962437656616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 8264961094718503436332) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 7674647250169005228040) (lf 15906676933) (lf 15906676933)) (lf 3227973))) (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 59927477755949) (lf 9371702677753190219800) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 927843783054819386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773452463) (lf 7231970431693979353102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 1116979577059827742) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 900815587817930780) (lf 131403384971407) (lf 131403384971407)) (node (lf 2023641) (lf 1062972117002059788) (lf 2023641) (lf 2023641)) (node (lf 8523833451) (lf 7231970444888118886438) (lf 8523833451) (lf 8523833451))) (node (node (lf 119307817394313) (lf 1144030866671910996) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282306713) (lf 86866519392286) (lf 12282306713) (lf 12282306713)) (node (lf 778319) (lf 1004407182319927344) (lf 778319) (lf 778319)) (lf 3408159)) (node (node (lf 8486322024707362447522) (lf 136350985551916) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216607263) (lf 8265042159511796252716) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863)) (lf 3440975))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 819738700165857304) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 1008919572671742016) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857723101360) (lf 792724804620124198) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9961593097067773902854) (lf 107214061174830) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132681343016) (lf 1008908577555300380) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5973385241) (lf 950352989795991572) (lf 5973385241) (lf 5973385241)) (node (lf 137454792966332) (lf 8560136020396645777450) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10478164998020038606868) (lf 136349643374616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576115755) (lf 819747496258879528) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 7674476113383164837896) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 11342766245) (lf 12482773050) (lf 11342766245) (lf 11342766245)) (node (lf 35738356260913) (lf 819750793988456494) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257833) (lf 846764700271607820) (lf 15638257833) (lf 15638257833)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 1008895936929988632) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 9150485864056349065240) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076936) (lf 1004379691844468744) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007283) (lf 1071960076145508412) (lf 2007283) (lf 2007283))) (node (node (lf 46731190542357) (lf 1144021519950659638) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 1008922871206674460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711884953) (lf 1004396186398179364) (lf 16711884953) (lf 16711884953)) (node (lf 8120967233) (lf 8781505966376422457404) (lf 8120967233) (lf 8120967233))) (node (node (lf 15033704606) (lf 92369580261406) (lf 15033704606) (lf 15033704606)) (node (lf 1548349) (lf 8265042157312772997160) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 6936723444023752441864) (lf 1597603) (lf 1597603)) (lf 3359031)) (node (node (lf 8560081976655523119240) (lf 123158724870216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276696404162) (lf 9371954891426951331886) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726091) (lf 7674593209172499939340) (lf 15906726091) (lf 15906726091)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 954846689523630104) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 9150512902146787754038) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503584176538450182190) (lf 9002857861673805905932) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1138699) (lf 136352529055772) (lf 1138699) (lf 1138699)) (node (lf 131403519221931) (lf 92364077334556) (lf 131403519221931) (lf 131403519221931)) (node (lf 9003002018649834406036) (lf 1004392886252634124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 8781496945983028166692) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 139651063988288) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 783713200876404766) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056347) (lf 950363986388828202) (lf 2056347) (lf 2056347)) (lf 3375385)) (node (node (lf 11611185285) (lf 123156577386536) (lf 11611185285) (lf 11611185285)) (node (lf 35738356146207) (lf 837764093791649836) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 8560136001704948105224) (lf 15369543845) (lf 15369543845)) (lf 3375433))) (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 774702703086764056) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 9150539925943575281722) (lf 15772278987) (lf 15772278987)) (node (lf 16040960209) (lf 8781496933888400261134) (lf 16040960209) (lf 16040960209))) (node (node (lf 9887652997285959254020) (lf 1144021518340046878) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 1144009971319816220) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728663) (lf 122606285078542) (lf 1728663) (lf 1728663)) (node (lf 2056427) (lf 8781496947082539794470) (lf 2056427) (lf 2056427))) (node (node (lf 2080612379) (lf 1144037463741677664) (lf 2080612379) (lf 2080612379)) (node (lf 2039977) (lf 1144001175226941470) (lf 2039977) (lf 2039977)) (node (lf 1827023) (lf 1004407183125233724) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 1384489) (lf 123156980039726) (lf 1384489) (lf 1384489)) (node (lf 105015911243935) (lf 1116987273641558060) (lf 105015911243935) (lf 105015911243935)) (node (lf 15503777959) (lf 6051171644292049518604) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 16643981347) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 837753097870065688) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 1117015860944044096) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 846770199171924010) (lf 7852679219) (lf 7852679219))) (node (node (lf 113811198828687) (lf 1116999921649516590) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 5100797980) (lf 11879702701) (lf 11879702701)) (node (lf 8120901705) (lf 122606956314666) (lf 8120901705) (lf 8120901705)) (node (lf 8523833455) (lf 8707718980185845383210) (lf 8523833455) (lf 8523833455))) (node (node (lf 1302559) (lf 11543085084) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 7379535391378320605224) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892581) (lf 6936615357632695353352) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 128104984289447) (lf 123157785346106) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 8264979110216524578862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16712016041) (lf 6272631652368769122316) (lf 16712016041) (lf 16712016041)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 1144003925751349272) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 1143997876692156440) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 1004393985495842824) (lf 15101206729) (lf 15101206729)) (node (lf 16712114389) (lf 6494019616045590200356) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295408787) (lf 102265520750650) (lf 14295408787) (lf 14295408787)) (node (lf 2007219) (lf 1144050653250650140) (lf 2007219) (lf 2007219)) (node (lf 1007699) (lf 1004407181514620964) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 8781532987974186729532) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 10603724830) (lf 319523) (lf 319523)) (node (lf 35738221912093) (lf 8265096200508301541416) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 8707610875103090622472) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 90068884532267570048622626) (lf 14227767372) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1026937276495052932) (lf 837769591349788726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 7674611223571009454092) (lf 16040943787) (lf 16040943787)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 9150296712871999160344) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 900822184887844922) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 8781587004781436207116) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 783715955963707422) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 819749693805658140) (lf 105015240155279) (lf 105015240155279)) (node (lf 729111) (lf 1004399483322499084) (lf 729111) (lf 729111)) (node (lf 8121131113) (lf 8781695104366632828964) (lf 8121131113) (lf 8121131113))) (node (node (lf 1261056275853262868) (lf 113262784528460) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12282388647) (lf 819741997895434270) (lf 12282388647) (lf 12282388647)) (node (lf 6510321693) (lf 1044951123436044330) (lf 6510321693) (lf 6510321693)) (lf 3522841)) (node (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148511) (lf 9150422824656682041388) (lf 34638576148511) (lf 34638576148511)) (node (lf 7986815079) (lf 7674701293364533772296) (lf 7986815079) (lf 7986815079)) (lf 3539273))) (node (node (node (lf 2483101701) (lf 13087752250) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 8264916047727113371672) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 109956263641152) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040730801) (lf 6936768486617095995412) (lf 16040730801) (lf 16040730801))) (node (node (lf 94567463469188) (lf 900827139401121836) (lf 94567463469188) (lf 94567463469188)) (node (lf 8781505959783715618958) (lf 100060658843676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2023623) (lf 792711605313208334) (lf 2023623) (lf 2023623)) (node (lf 17114816699) (lf 8707908129171172032550) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959676955) (lf 94568200896536) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 9150512888952648220702) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 1071979319478042684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260709)) (node (node (lf 26940786663433) (lf 12214337590) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551833775) (lf 9150512896649229615148) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282196222757368004680) (lf 720657313635139596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 8264979098121896673304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 1144027563506122828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 1098971778305130538) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354310794) (lf 100066497396790) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1466419) (lf 136347495432220) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 122608298491966) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678942) (lf 7674692308155511570480) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 105014166282383) (lf 524316) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911211163) (lf 9371783751342576058408) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876131) (lf 765699906710355976) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 11879653541) (lf 622656) (lf 11879653541) (lf 11879653541)) (node (lf 1630403) (lf 954858784151830574) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 7674584201973245181964) (lf 1925227) (lf 1925227)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 107214597963804) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743823) (lf 9150539907251877609496) (lf 34637770743823) (lf 34637770743823)) (node (lf 1745107) (lf 950362884595482632) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8707628904894762926116) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 1548453) (lf 9371702681051725103134) (lf 1548453) (lf 1548453)) (node (lf 1827037) (lf 1071979317867429924) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 8707908141265799938108) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 12685107373) (lf 6715398563727063498796) (lf 12685107373) (lf 12685107373)) (node (lf 7852564549) (lf 7010528434717234380808) (lf 7852564549) (lf 7852564549)) (lf 3244349)) (node (node (lf 102816082665643) (lf 116562057658446) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503794375) (lf 900819985864589366) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 6567833600744187363340) (lf 1941613) (lf 1941613)) (lf 3211631)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 756688305382555672) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 1008908577555349562) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718415) (lf 6936723447322287325198) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 107212987531294) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1144008871808172060) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038938879508502) (lf 950363984375562252) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114393) (lf 8560054953404329705510) (lf 16712114393) (lf 16712114393))) (node (node (lf 10805780631) (lf 136350381572172) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 837756396404949022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1071979318270083114) (lf 15101305045) (lf 15101305045)) (lf 3473693)) (node (node (lf 88859811120685952352403462) (lf 11543347244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705567) (lf 954857684640202796) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 1597504) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 8264925054926368129048) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827885064449117683724) (lf 113254932774976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638077617) (lf 765702107344224292) (lf 15638077617) (lf 15638077617))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 102258876825628) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 1004407180038225934) (lf 1777753) (lf 1777753)) (node (lf 15906611389) (lf 8560081977201117233194) (lf 15906611389) (lf 15906611389))) (node (node (lf 837756402512576650) (lf 109961363914776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487963) (lf 783718698434543656) (lf 33539064487963) (lf 33539064487963)) (node (lf 1013431976714698912) (lf 1071979319612260414) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211559)) (node (node (lf 57727649128485) (lf 116560447045686) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019321196298414) (lf 9150593961442522431532) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13282196222757367775272) (lf 738678309214519308) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 878296495538143256) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 83567984508952) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523156041) (lf 9372062995410194464846) (lf 44535523156041) (lf 44535523156041)) (node (lf 1675405039932047444) (lf 882808891795603516) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1543675923) (lf 1543675923)) (node (lf 11289920815357025861650) (lf 123151745384476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950553) (lf 130856850292846) (lf 16711950553) (lf 16711950553)) (node (lf 9408965512754617893054) (lf 9002857881465015205936) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 14227767324) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 954855485616947240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 7231862342004387381256) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 128104447385737) (lf 16643981376) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734412128261) (lf 1008901980485681198) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449960491) (lf 9002749775282748817420) (lf 7449960491) (lf 7449960491)) (lf 3342691))) (node (node (node (lf 9740205152083657170948) (lf 109964249595932) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585063) (lf 9372062965723380514840) (lf 61027123585063) (lf 61027123585063)) (node (lf 1744981) (lf 950373879711924232) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 109964249595968) (lf 3691192343) (lf 3691192343)) (node (lf 2007205) (lf 774706001621647390) (lf 2007205) (lf 2007205)) (node (lf 1810587) (lf 1004406082137194534) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 24741763391493) (lf 94569274638376) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564735) (lf 9150368781461153497132) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 8781415865796572561416) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 6862972516324592599178) (lf 123159530176596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453701) (lf 1008906378532094006) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639370194458083372) (lf 8707655913298387664908) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 1008906378532192310) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 8560136003903971360780) (lf 1957999) (lf 1957999))) (node (node (lf 900812293645844612) (lf 123156241842204) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524510375) (lf 783718697226534940) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632852) (lf 1004384090159480844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 7674692301558441803812) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282175639) (lf 123158389325888) (lf 12282175639) (lf 12282175639)) (node (lf 34638307680295) (lf 9371720695450234617886) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728667) (lf 950357389318963242) (lf 1728667) (lf 1728667)) (lf 3178773)) (node (node (lf 10773348921001831055364) (lf 11274911784) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356211759) (lf 9150404810258172526636) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 7010609499510527197192) (lf 15906676901) (lf 15906676901)) (lf 3260741))) (node (node (node (lf 1335435) (lf 11275624488) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 6420241640352802766872) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 1116994970222952506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773255855) (lf 7674692289463813898254) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 42333143932939) (lf 1116982328389730334) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105872015) (lf 95662612267036) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777815) (lf 1071979316256817164) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 7674692302657953431590) (lf 8523833403) (lf 8523833403))) (node (node (lf 14563942553) (lf 1117015863829921888) (lf 14563942553) (lf 14563942553)) (node (lf 16711606441) (lf 954849988058808350) (lf 16711606441) (lf 16711606441)) (node (lf 1040479) (lf 1044957720908464176) (lf 1040479) (lf 1040479)) (lf 3440927)) (node (node (lf 8486285992611741450374) (lf 139649520484396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911309487) (lf 9150485875051465343020) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 8264961083723387158552) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 1008922871206674496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857454665904) (lf 846768000148668454) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 9961593105863866925062) (lf 1008901984982138926) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369121227842879528) (lf 1116994970222805020) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510288969) (lf 122606553661476) (lf 6510288969) (lf 6510288969)) (node (lf 1126034063100707004) (lf 8707709972986590625834) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10478164998020038606860) (lf 139648178307096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558541550665754) (lf 7600878305864728363048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 6051171642093026263048) (lf 942183) (lf 942183)) (lf 3195179)) (node (node (lf 128104447402149) (lf 109963645616186) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592317) (lf 8264961095818015064110) (lf 4362592317) (lf 4362592317)) (node (lf 15638241481) (lf 882793497290637324) (lf 15638241481) (lf 15638241481)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 9371846792941266337816) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791060552) (lf 1004380791356112904) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16712114405) (lf 1098981673909780540) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182728842672787832836) (lf 102265520652346) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548467) (lf 1117009263874179100) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1004399484933111844) (lf 761931) (lf 761931)) (node (lf 211114286383168) (lf 9002866895261339729980) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 123156108132504) (lf 94568603549726) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738222026797) (lf 9371846801737359360040) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 7010510420318724866056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 954873085387358340) (lf 9372062977818008420398) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726059) (lf 6494019602851450667020) (lf 15906726059) (lf 15906726059)) (lf 3342697)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 59926672416811) (lf 6346391613663047041048) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035271) (lf 9371873831031705026614) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503516619794991923246) (lf 7674701295563557027852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1006739467) (lf 139651063988252) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1008898681950502940) (lf 105015240155303) (lf 105015240155303)) (node (lf 9003002017000365523092) (lf 950352989259120652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 9002857874867945439268) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 109964249628744) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 8264925058224903012382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956932425629850) (lf 1004407181917274154) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408153)) (node (node (lf 8412490009117514285188) (lf 136350717116456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 7600896322462261133356) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041038983332) (lf 8707709954294892953608) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408201))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 7379472332187444281368) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053955576127045770) (lf 9150593969139103825978) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960177) (lf 765699907515662356) (lf 16040960177) (lf 16040960177))) (node (node (lf 81000834017453136196747268) (lf 1008898686447255592) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715651750) (lf 837769590141796380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827015) (lf 1004392886386851854) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 8560145025396877279270) (lf 2056379) (lf 2056379))) (node (node (lf 1946378259) (lf 1144050657881211000) (lf 1946378259) (lf 1946378259)) (node (lf 2039961) (lf 9150485867354883948574) (lf 2039961) (lf 2039961)) (node (lf 2089183) (lf 1044957721713770556) (lf 2089183) (lf 2089183)) (lf 3178789)) (node (node (lf 26940786663461) (lf 136351119769646) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866543) (lf 1144008871808434220) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266164902) (lf 6272532573176966791180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 16644333688) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 7379535382582227583000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 1144024264971223112) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 882798996190953514) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 1144009973803499566) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702697) (lf 113254932676636) (lf 11879702697) (lf 11879702697)) (node (lf 5973286937) (lf 122607358967856) (lf 5973286937) (lf 5973286937)) (node (lf 8523800687) (lf 8707908131370195288106) (lf 8523800687) (lf 8523800687))) (node (node (lf 10551960982613777399830) (lf 11677319196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399648939) (lf 837761894768394280) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 11342766217) (lf 136351925076026) (lf 11342766217) (lf 11342766217)) (node (lf 565315) (lf 9150422825756193669166) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 6493992581253686394892) (lf 15638012073) (lf 15638012073)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 1144021517937393688) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 8265069170114444247064) (lf 34637770743847) (lf 34637770743847)) (node (lf 123159329751240) (lf 950352988990685192) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443547861) (lf 6936741473815424745508) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295441557) (lf 954870335869190202) (lf 14295441557) (lf 14295441557)) (node (lf 12013838485) (lf 6862945487022662680606) (lf 12013838485) (lf 12013838485)) (node (lf 1007691) (lf 1044957720103157796) (lf 1007691) (lf 1007691)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 109961766567966) (lf 352291) (lf 352291)) (node (lf 11658630518499585654812) (lf 9150593959243499175976) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7047258149) (lf 8781397851398063046664) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 90068884478223274941366282) (lf 15033172044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302198343) (lf 8264979114614571089974) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 8560054939110678544396) (lf 16846250155) (lf 16846250155)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 9371657641756916432920) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595131529) (lf 102259682181178) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 8707908114877520871436) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 878304192522305566) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 954857684640038940) (lf 131404458762415) (lf 131404458762415)) (node (lf 679959) (lf 846753701330124812) (lf 679959) (lf 679959)) (node (lf 13872496543863466164312) (lf 8781713118765142343716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261056275853262856) (lf 116559171977292) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819292327) (lf 8264961087021922041886) (lf 12819292327) (lf 12819292327)) (node (lf 6241820749) (lf 1062965521945559082) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 88859811120685952419553314) (lf 102266124582956) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705591) (lf 9371783753541599313964) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274567) (lf 8560145008904202862600) (lf 7047274567) (lf 7047274567)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 524323) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 9150359763266782461976) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 927851479636181056) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906709713) (lf 7010609506107596963860) (lf 15906709713) (lf 15906709713))) (node (node (lf 11543879818) (lf 954857689941966892) (lf 11543879818) (lf 11543879818)) (node (lf 8781505959233624260750) (lf 927841584031383580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630359) (lf 1004399483456716814) (lf 1630359) (lf 1630359)) (node (lf 16846266557) (lf 8781695105466144456742) (lf 16846266557) (lf 16846266557))) (node (node (lf 10671579283) (lf 95667712540696) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399027) (lf 9150593953745941037086) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709622460577) (lf 1004417078864248894) (lf 123709622460577) (lf 123709622460577)) (lf 3309861)) (node (node (lf 57727649128487) (lf 109963377180726) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833759) (lf 8265096202707324796972) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282196222757368004648) (lf 6493920523659648335884) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 9150422813661565763608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 1117015860944044108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675405039932162148) (lf 846773497706807344) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 927837191354310790) (lf 107214598045750) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 32439284424723) (lf 139646432968732) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711885013) (lf 122608701145156) (lf 16711885013) (lf 16711885013)) (node (lf 1148555360443547838) (lf 8560136023695180660784) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191075032088930599054) (lf 13422362652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 900812289283194920) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925351) (lf 846764700003172360) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 97318121808009) (lf 13825065024) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 1008901980485582894) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939)) (lf 3195235))) (node (node (node (lf 9740061028098481635332) (lf 107214866432028) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585067) (lf 9371900836136794882072) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728707) (lf 1004406080123928584) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 8781415881189735350308) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910035) (lf 1116999922454822970) (lf 1677910035) (lf 1677910035)) (node (lf 1548437) (lf 6420241643651337650206) (lf 1548437) (lf 1548437)) (node (lf 1810643) (lf 950352991003951142) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 8781695117560772362300) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 1548475) (lf 6862972516317008347180) (lf 1548475) (lf 1548475)) (node (lf 7852564517) (lf 7674611221371986198536) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 129204361732267) (lf 123159127523406) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512007) (lf 100060658925622) (lf 13490512007) (lf 13490512007)) (node (lf 1639370194860933164) (lf 6936768482219049484300) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 1335324) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 7600815246673852039192) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1116994970222854202) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718383) (lf 6936741461720796839950) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 954870333990141982) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 819750793317302300) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777875) (lf 1004407179904008204) (lf 1777875) (lf 1777875)) (node (lf 16712016089) (lf 8707628905994274553894) (lf 16712016089) (lf 16712016089))) (node (node (lf 10268893321) (lf 139651063988300) (lf 10268893321) (lf 10268893321)) (node (lf 1499305) (lf 8264979101420431556638) (lf 1499305) (lf 1499305)) (node (lf 1843421) (lf 1098994318964588586) (lf 1843421) (lf 1843421)) (lf 3490077)) (node (node (lf 127005875364007) (lf 113261241024556) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638307647519) (lf 1008900880973955116) (lf 34638307647519) (lf 34638307647519)) (node (lf 6912794663) (lf 8781532959386884407304) (lf 6912794663) (lf 6912794663)) (lf 3539277))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 9150368770466037219352) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 123151745384512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723298000) (lf 792723705108496420) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 43432789794823) (lf 1116987276527599660) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416622121) (lf 900822184887795740) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288981) (lf 1044957718626762766) (lf 6510288981) (lf 6510288981)) (node (lf 137455329968348) (lf 8707655929791062081578) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 33537050976269) (lf 10201169944) (lf 33537050976269) (lf 33537050976269)) (node (lf 67624059232307) (lf 8264925063722461151272) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 720652915320127496) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 57727112224777) (lf 123157516910646) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019321196298398) (lf 9371954890327439704108) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13282196222757233557544) (lf 765699906978791436) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 878304192119652376) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 954846689523925016) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 9150593983432754987092) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114419) (lf 936852087324147772) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 1116992774085738550) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 136347495530524) (lf 12550856883) (lf 12550856883)) (node (lf 15101272217) (lf 134155385176180) (lf 15101272217) (lf 15101272217)) (node (lf 8523817057) (lf 7231979464182001549372) (lf 8523817057) (lf 8523817057))) (node (node (lf 123705863954585) (lf 15033171996) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224227824150619963546) (lf 1008898681950699560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315)) (lf 3195187)) (node (node (lf 11879653513) (lf 17046683712) (lf 11879653513) (lf 11879653513)) (node (lf 97926681079912863791333380) (lf 1116988373153185838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181262891) (lf 6272640659568023879692) (lf 7181262891) (lf 7181262891)) (lf 3178857))) (node (node (node (lf 110512261111941) (lf 10939367452) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 774706000279355420) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 936823495659749384) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 8707655926492527198244) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080563219) (lf 10939367488) (lf 2080563219) (lf 2080563219)) (node (lf 2007189) (lf 7379472335485979164702) (lf 2007189) (lf 2007189)) (node (lf 2056415) (lf 1004407181648838694) (lf 2056415) (lf 2056415)) (lf 3244301)) (node (node (lf 55528357437477) (lf 95668786282536) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356244535) (lf 9371729710346070769708) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 6936768480020026228744) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 8633913991695816810658) (lf 136353669906516) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874309) (lf 1144014369366474806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941739) (lf 9002803818478277361676) (lf 1941739) (lf 1941739)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 783709901133414424) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 1116992771199696950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438324303) (lf 8707709956493916209164) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900812294652502150) (lf 123158389325852) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015240155307) (lf 837761893560287260) (lf 105015240155307) (lf 105015240155307)) (node (lf 134704470204565) (lf 116009215295500) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 8560136017098110894116) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 136350381572160) (lf 10671546515) (lf 10671546515)) (node (lf 11437260579116744491030) (lf 6715398556030482104350) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056395) (lf 950362886877184042) (lf 2056395) (lf 2056395)) (lf 3277077)) (node (node (lf 10773348923200854310916) (lf 113260972589096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356211743) (lf 9371765739143089799212) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 7231970428395444469768) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 1597579) (lf 11544059948) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 6715389545532692463640) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 1144016568389828666) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9372022478413690945710) (lf 8560136005003482988558) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 42333143932933) (lf 1116979577060089886) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458746023) (lf 1008901980485435420) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728711) (lf 1099000914021089292) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 8560136018197622521894) (lf 2089211) (lf 2089211))) (node (node (lf 7969714099905612644488) (lf 1117015865977405536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711606425) (lf 1008893184392560670) (lf 16711606425) (lf 16711606425)) (node (lf 778271) (lf 1062972119417978928) (lf 778271) (lf 778271)) (lf 3473695)) (node (node (lf 8486322021408760414342) (lf 11677466670) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309471) (lf 9371846803936382615596) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 8707908112678497615880) (lf 16040911015) (lf 16040911015)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 9150404799263056248856) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 1117009263874179136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 129757943038128) (lf 792727003643379754) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 96217938911371) (lf 1008913530592428078) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 1144016568389681180) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8120967257) (lf 122606687879206) (lf 8120967257) (lf 8120967257)) (node (lf 134156258083004) (lf 8781496949281563050026) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 85837127663780156267462668) (lf 10603446300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 8264961092519480180776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 6124958618387998687240) (lf 942187) (lf 942187)) (lf 3244331)) (node (node (lf 11879653543) (lf 12482871354) (lf 11879653543) (lf 11879653543)) (node (lf 4362592305) (lf 9150404811357684154414) (lf 4362592305) (lf 4362592305)) (node (lf 15638241449) (lf 1062937482385784844) (lf 15638241449) (lf 15638241449)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 1116982327987077144) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 1008889885857775640) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448521) (lf 122606285029384) (lf 14027448521) (lf 14027448521)) (node (lf 16712114389) (lf 6936723459416915230756) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981044251920580612) (lf 107214866481210) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466533) (lf 1117015860944044060) (lf 1466533) (lf 1466533)) (node (lf 1007709) (lf 950362886474530852) (lf 1007709) (lf 1007709)) (node (lf 3187075) (lf 7674728343549600366652) (lf 3187075) (lf 3187075))) (node (node (lf 15033704600) (lf 95668115193886) (lf 15033704600) (lf 15033704600)) (node (lf 35738222026781) (lf 1008898681950797864) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 32438747504683) (lf 139651399532616) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026930679425286276) (lf 837769590544482358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846282987) (lf 6936741460621285212172) (lf 16846282987) (lf 16846282987)) (lf 3178861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 711652308303462424) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 9150593966940080570422) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 8707718963693170966540) (lf 17114718443) (lf 17114718443))) (node (node (lf 2885787659) (lf 774708756708950046) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 1116985074618007580) (lf 97318524477583) (lf 97318524477583)) (node (lf 729159) (lf 1004396184787566604) (lf 729159) (lf 729159)) (node (lf 9372063017957968363702) (lf 8707718976887310499876) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13745439023113) (lf 927851487487967304) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 9371729702649489375262) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 950367284923760682) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 7822257251347178405932) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 8781496930589865377800) (lf 1892455) (lf 1892455)) (lf 3424585))) (node (node (node (lf 1089541) (lf 13087653934) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 7600833261072361553944) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 9371954898024021098554) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927441) (lf 846764700808478740) (lf 16040927441) (lf 16040927441))) (node (node (lf 94567463469188) (lf 1008913530189774888) (lf 94567463469188) (lf 94567463469188)) (node (lf 8781442908838841073806) (lf 100059853537308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2023647) (lf 1004393985898496014) (lf 2023647) (lf 2023647)) (node (lf 17114816755) (lf 8707718977986822127654) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946378251) (lf 10200776728) (lf 1946378251) (lf 1946378251)) (node (lf 16711491737) (lf 1008893184392658974) (lf 16711491737) (lf 16711491737)) (node (lf 1826975) (lf 1062965523153518652) (lf 1826975) (lf 1826975)) (lf 3195173)) (node (node (lf 22542605918217) (lf 139649654702126) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866527) (lf 7822347323339725979692) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 6936615359831718608908) (lf 1908841) (lf 1908841)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 837753098675372056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 9371954905720602493000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 1044928582776586282) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394254614662) (lf 1144021519413788718) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686313) (lf 116553870213148) (lf 11879686313) (lf 11879686313)) (node (lf 8120901657) (lf 122607493185586) (lf 8120901657) (lf 8120901657)) (node (lf 8523735103) (lf 7010609521500759752752) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777399822) (lf 12214255644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916399583387) (lf 7600896320263237877800) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 8559928836122088685576) (lf 1990885) (lf 1990885)) (lf 3522861)) (node (node (lf 15637749927) (lf 139650460008506) (lf 15637749927) (lf 15637749927)) (node (lf 581699) (lf 9371783754641110941742) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 6936714439023520940044) (lf 136904835670185) (lf 136904835670185)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 107212987154460) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9150512885654113337368) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1004396184519131144) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7674611236765148987428) (lf 2007269) (lf 2007269))) (node (node (lf 14295408773) (lf 1008908582051905594) (lf 14295408773) (lf 14295408773)) (node (lf 16443138213) (lf 756691603112132638) (lf 16443138213) (lf 16443138213)) (node (lf 1007643) (lf 1062965521542905892) (lf 1007643) (lf 1007643)) (node (lf 3293443) (lf 8707800054874742849596) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 10603823134) (lf 417827) (lf 417827)) (node (lf 1423172670715281452) (lf 9371954888128416448552) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7315693637) (lf 6494019600652427411464) (lf 7315693637) (lf 7315693637)) (lf 3522875)) (node (node (lf 90068884532266470469812234) (lf 16643981388) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 98531217785703672605851654) (lf 9150422830154240180278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 8707628891700623392780) (lf 15772246187) (lf 15772246187)) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 3178881) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 756688304577249304) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668971721) (lf 927843783054721082) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911055) (lf 8781713105571002810380) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 107212987432990) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 1008900880973791260) (lf 131403519221903) (lf 131403519221903)) (node (lf 581655) (lf 950362884863918092) (lf 581655) (lf 581655)) (node (lf 16712130793) (lf 6494019617145101828134) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261056275853246472) (lf 116561319460940) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12282290327) (lf 9150404802561591132190) (lf 12282290327) (lf 12282290327)) (node (lf 6241820701) (lf 1062972119015325738) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 88859811084653856798556166) (lf 11543248940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 900814488306450476) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047274535) (lf 8707718961494147710984) (lf 7047274535) (lf 7047274535)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 1335360) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 9371720692151699734552) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 954873077803057216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906709681) (lf 8560136008302017871892) (lf 15906709681) (lf 15906709681))) (node (node (lf 94567463469188) (lf 954870334929666092) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 1008906378532012060) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 1004400582968360974) (lf 2023575) (lf 2023575)) (node (lf 16443613405) (lf 6936768498711723900970) (lf 16443613405) (lf 16443613405))) (node (node (lf 12550660251) (lf 102264782405656) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399019) (lf 9371954882630858309662) (lf 34638710399019) (lf 34638710399019)) (node (lf 1013431976714764496) (lf 1044957721847988286) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326245)) (node (node (lf 57727112241161) (lf 12214435894) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551768223) (lf 9150539918246993887276) (lf 140200551768223) (lf 140200551768223)) (node (lf 13282128667113555558440) (lf 6936642381429482881036) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473751))) (node (node (node (lf 1105927) (lf 734173610880778264) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 9371783742546483036184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 1144037459110920268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316500) (lf 846774597218435122) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842271574514024582) (lf 954870335600754742) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289920815357227327522) (lf 927851479636181020) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14564368537) (lf 127558315409512) (lf 14564368537) (lf 14564368537)) (node (lf 1148555359906676926) (lf 8707709976285125509168) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140627843104918) (lf 622620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7010609527555859234970) (lf 92364077531176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 936836692550746120) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 11342749833) (lf 14227767360) (lf 11342749833) (lf 11342749833)) (node (lf 1613893) (lf 1116988373153087534) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 8707601870102859120652) (lf 7315742763) (lf 7315742763)) (lf 3228003))) (node (node (node (lf 9740205152082650513412) (lf 10939269148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810447) (lf 9150593950447406153752) (lf 61026049810447) (lf 61026049810447)) (node (lf 1990867) (lf 1004407179635572744) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 6936768495413189017636) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080579607) (lf 1144016570873266234) (lf 2080579607) (lf 2080579607)) (node (lf 2007229) (lf 6715389548831227346974) (lf 2007229) (lf 2007229)) (node (lf 1810635) (lf 1004396186532397094) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 8781713131959281877052) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 136350046027806) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 7822203208151649861676) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 8560054936911655288840) (lf 6778560549) (lf 6778560549)) (lf 3375425)) (node (node (lf 129205167038635) (lf 136353267253326) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 927841584031465526) (lf 15503843527) (lf 15503843527)) (node (lf 13429720636300764741676) (lf 7231916387398939181068) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 548892) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 8264898033328603856920) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 1144016568389730362) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040714415) (lf 6936768483318561112078) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 1008895937332641822) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904783) (lf 837765192095219740) (lf 105015105904783) (lf 105015105904783)) (node (lf 1827033) (lf 1004410478438940684) (lf 1827033) (lf 1827033)) (node (lf 1121531563521933528) (lf 6936768496512700645414) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954912905) (lf 1117005968225271886) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499289) (lf 9150422816960100646942) (lf 1499289) (lf 1499289)) (node (lf 1810645) (lf 950362887279837232) (lf 1810645) (lf 1810645)) (lf 3522845)) (node (node (lf 127005875298439) (lf 116559775957036) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216672815) (lf 7600959372857044434988) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 1597516) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 6863008534118911098904) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 136347495530560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723297968) (lf 846766900637040676) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 43433863667727) (lf 1116999921515298860) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605737) (lf 102259682131996) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385289) (lf 1099000914155307022) (lf 5973385289) (lf 5973385289)) (node (lf 137455329968316) (lf 7010609518202224869418) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10478020865789331144716) (lf 113259898847256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064422427) (lf 9371729708147047514152) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 6493884492663606050824) (lf 876645) (lf 876645)) (lf 3260711)) (node (node (lf 57727649128457) (lf 136351656640566) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019321196232862) (lf 9372062976718496792620) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16712016103) (lf 792721504743063564) (lf 16712016103) (lf 16712016103)) (lf 3440987))) (node (node (node (lf 2617434119) (lf 89620398735384) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060971) (lf 7822320290746845429784) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412361) (lf 9372063005305799114848) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114419) (lf 1044938478381236284) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422773267) (lf 1116999922186387510) (lf 3422773267) (lf 3422773267)) (node (lf 16308953267) (lf 1008919572671741980) (lf 16308953267) (lf 16308953267)) (node (lf 16711885001) (lf 1004393987374891044) (lf 16711885001) (lf 16711885001)) (node (lf 8523817025) (lf 8560145037491505184828) (lf 8523817025) (lf 8523817025))) (node (node (lf 10805821592) (lf 16643981340) (lf 10805821592) (lf 10805821592)) (node (lf 9224218816401005428890) (lf 1116985074618204200) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925283) (lf 8781388844198808289288) (lf 1925283) (lf 1925283)) (lf 3227955)) (node (node (lf 15637815465) (lf 13422395464) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 6494001588452941152268) (lf 16040960235) (lf 16040960235)) (lf 3211625))) (node (node (node (lf 110512261243017) (lf 13086851100) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585039) (lf 86865713807388) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 1004417075240370184) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114800375) (lf 9002803831672416895012) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080563207) (lf 13086851136) (lf 2080563207) (lf 2080563207)) (node (lf 16443220133) (lf 7822194193255813709854) (lf 16443220133) (lf 16443220133)) (node (lf 1826971) (lf 1044957720237375526) (lf 1826971) (lf 1826971)) (lf 3293453)) (node (node (lf 10773096719422698307588) (lf 100066832859176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356244527) (lf 7379517379178834346028) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241445) (lf 7231916385199915925512) (lf 15638241445) (lf 15638241445)) (lf 3522881)) (node (node (lf 8633859947400709554314) (lf 139652204838996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 7010609501709550452748) (lf 1941733) (lf 1941733)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p24806 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35d41a8834d1aae364a375c0091aba081410382011ae91b9e397880f0eae0b0a306c169040e07a22fdc2031ae90dc614f8201047a364c102823b1a86362409e83c306e10bbe31b8d9e848f3c246d0403b80de069a004c70903860b9c6b4870903b2367c2cb85fb00763c8c6ba816d0356360c5ba87450e8e1bac376873b0ebe06540cb8f2b060a00246a68d9305de151c2ed82db1b460ccc19c82ab1b12091c41442ef9b063d945ba87470dda1d7c2fd803b1e460bbc373882885df35a438481ab0bf635d40b6803b1e4607646cf859716ea1d14375873b032a0c146c98f2b1a9a065c02b87f305de0aac6d1860d08821d6c0674b759ad21c240ec8d9f0b2e17ec01d8f231aea3d740d58b7502da07ac0f48547000e002c0cb823f05b50db60b687390e86065c00381ec85df0bbc04585fb00763c8c6ba816d1eba0db439d86eb0e8a07a45bac3391ea90db60458b7506da17ec01d8f231ad235d40b68f5d0e1206ac0ca8f2b06060c146a68d93018e0aac6d185db03da1d143a386eb0dda1fcc3af860b0d920ef4373c3330dcd2dd66b48b750e113d960c4870886db1c240c4836c9ec71ab41af42478e12076401d82470c8d3d862ed8da286db35a4384836d16eb165c0ec8d9e86db022c2fd8d7502da3d7401d8f2316ea0ccc0f487450dd61cec6b4870903563cac6a6809305f235447aa8d430bf635d40b6803b06da36025bac5fb00763c8c414c5fb1aea00ec6c082f305ce36245ba8d828c8309a416145fb8c8217ac2fd46418e12076401d85fb0bca19022fdc2f31b1217ec1738d83066a364c17c8d5101ba1c240c4833303b2367c0e18d690b2e05ac7ae81ab02e207f41008f5f053e022c04b873b1a9a350c375805d105200dc374c6e9001d17ee2fd82ee9aaf36243f3c3c306dd1d6e0a98d568bf717ec373c709038635a40b582fb05f236946a8864b01ba0b6a2fdc7090356070c6b481d91b3e165c3ae86eb0e763d7c3ad86e70fce1f747ae803b1b0205c47b0826304ca35346d1809b0bd607fc11c82371b42350c2b485b707f217ec21a86ff1b313d8638481ab0eb61b9c3aa8f5d00760b146c04f5f82d609640ca8197060a01746c9829f1a993d7610282f31b1200ec6c082091aea08846a180970d77013405b40958d761ad404a4f5b88f611fc7a78d989eb3134c2454f5585e63622384c2f31b120bec6d28709005e01346a180551b3201447aa8d509eaf20343ad4f5588fe15cc09e8f551ea603741774f558c960bba37bc6f70e251c2617982fb0e121afa7a9c65901d23d0637888008e130be46a882f31b120bec6d281710b0a063411c82e71aea3d046c1816d0672192c06e82db0e121d7c40187469ea30a9c6c946bf8d7e13e43634f4f87a20faa7a6c7851e971fdc3ff4f498bea0b0c7a287e89e8f01ac0d24f45901e1d5a7a1c1a10346006c2aa82029e8335d401d8d811e4609747a0806b1a990db61e4836c9e8335d401d8d8102e20964791825f034a169c6d146f58dea1fba79fc80d0e713cf639c86e70fce17d2798c19700ba3532797c6ed0e793cb67988d748bc7175c0f545e18bc2178c2864709840a00ec3848d808f071ce440687548ee30f2416147098ace07ac6a185d7049236822b3c08f041607a201dc03b0acd07064078744831707040b882850e1206342a5854d03151c260088013034a15540ff427984da35d412c827b04f23cba1b6c13d011e08541b681e907c21dc237fc3d100aa162c1f346f18de21c221f0c80d0e8508fe39d880f0eb9062e0d280ad803607fa01dc03b1b32162c1218da1047e36241208d43046235d40c585d7040a0be46a880ad05df0b9c6c142ed8f861bfa056c037027a0f44047816d067203740f787430dce1c14074847b07d500ee1208d43046235d404782431b42175c0b6823f1b1208142b784350076360c19c8f2d03dd00ee01d83cd05da0bbc6a88da5027a11fc05683e10dfa200c3c1456783a605c479d8d990ace004c017804d00a2350c6a882e705f60bcc6c18da51b1205bc06e864b08fe04f407487050dce1d6c16d833306720cd46ba8d93050e07ea2b3c1d31e7636640b8818d05f20b9c17d82f30a9a159c6a88d831b4a362406e847f02de192c32c87fd0dce1d6c16d833306720cd46ba8d93050e07f279dc17100aa162c0c64f398fd63cde40187309e6b15c401e81869e6717bc05082009e630d346c44f2f9a9a368c04d85eb03fd3cb62fb8743101a1f9a795c16d00ba09bc0cb4f29902a1c82793c5830d79035624d872510121ed2069c0d300360352792c05b0b2e065a29ac5290a6a1b4c283844e96eb082419c8b748f231fec3c84f239ad2360412d8d74882714ac788440b8826102c25c4c9b9936327425c44278b2e0662210c42709421082790c3d1090e161c1f545b98ad61a4c2dc4f1f8bd2179c2864f1d8f8e16f640887aa8b7716f429e85ba9e371eb440487189e33144c0a085331e2f1c5c40887c69e2b10a421c4f138d5a07cc1bb835c9e230fc422a4f0f8d661b5a786c5eb04053c2e29384cf01ee054408a83598e422054385434f869e027c100435786b2142c1ab4f098bae17d2783c2a903513c167828ac306ca2a5a782c36706d62e42781c52702563bfa780c13702ad01fe03f84229dff0e1c77ec1010299025604a80990a193bee0b68275066e07aa77cc1690305) (q (ReplayFast.packedGroup 6 0x182a005c05f02ee00246ae82e51b12002c113820f0452350c6ba8da1012e1794133400b801235741758da50aea0ba46a8803d05ca362402f817702d2061c396880d0e721d0c12f800b002a0b8c18183110626364c6b4801d1aea08cc04b826703f609e42f582891b4635342cd802380ba066a00ec26d066e07ac0f48543000e066a00ac023002a02c2005c25f001235740b482eb1b4a15d41748d51007a061c39888030fd61cb4406874305ca362402f8d4301b200746b4800b036207e200ec05f02ee0c4c171801d03420a4414682851b46364c3738d748017350c06c82e91aa20b9412f80091aba05a41758da50aea00f40c3873110061fac396880d0e72017c00580e90332165c0fcc1f91b3d06660bb80091aba05a41b882030046026c1718d4d060601740cc4371801235740b4825905123cc2074cd430e8600246ae81691aea023c07481ed0bae176c6d0862d1b4503a66ba800904b209c46d182d10c5a0952005cd4301b20ba46a882e51b1204f412f80091aba05a41758da50aea00f40c387330fee1c1c39888030fd61cb440687430e72017c2e9800b01d235d40f6825904e2368c2ef825505a103a62e980091aba15d42f285f51b41002e2ae854d0012357401e817702d2001c005808f01d235d423d847f0bd636646d183eb0b3600540cc830305c503661748d5105ca362409e825f001235740b482eb1b4a15d401e81870e661fdc383805f02ee06ac0ef81c7063a367c6b482e3002a00ac06c80e908fe366423d8597001235740b48575007a061c397880f0fbe0f941fc85b884cf08cc100425f80be0ba46a882eb1b4a097c0048d5d02d215d401e81870e62200c3f581f90d26367a12fc649001235740b48575007a061c39987f70ffe19520fcc0091aba15d4318863716e9017e0bb80091aba05a463d8c7f1b02017c0d581ad037635a46cf83130b4a069c00d801d00de01b40fc82e305d20bac2a7855b0c9e35446d286eb097200f42ba81870d3a1cd42e887c307f2102c3c38d99048f0f3423f83de83f336040048d5d00be06b46b481ab062605dc0dd8d9f0b4a069c0358d4d0042068c12c816906660b8417482e505d635446c48da5007a15d4123821b1aea061c0fc872d0e62159440688030af21d0c3b986ed1b41091e0b48207012207a4045c74710061cc40c3405f9b02017c045833304ce09641b88d75048e1bf40048d5d0b4e16946d18d9f0ada097a1b8cd8100be022c13382590012357414c834d0b02364a133c333062605dc0048d5d048e06840d481cf0b4e367c6d1856d04be35d41a683511b12364c10d82690aad097e0048d5d02d2081c12f85db03d61d1c40187310301091e19980091aba01ac6a682e51b12091c396872f101a203c3a1875704ce35d412e80910c19099e0048d5d04360d446c9826707860b02045c05f062636040bb80091aba05a41b8808b08fa17ec37587090c9a36942ba82e503023624397880f0eae1dc2384c08b02ee0c4c2fd82031aea1bac1b882e305ca00746c481a9048e163c2d3872d1b4620342ed87f10aae182c6c986c9077517ee0bb85550ab606a400e82e288fb360402f808b06260dc40bb85fb0e12007403582e31a9a0b942ad8d890dd6091c396880d0e8611f46ba82990aae364a2fdcd8100be022c189837102ee00246ae81690aaa16943758d9f0bf60b942b68d75030236242ab872d1b26203415287431a9a11f6048847c8e13360402f831306e217ec6ba86fd868200246ae8207062605dc123872d101a1d0c23e80911a9a3c1c1528da31b261b9e2ed8efa8bf7360402f831306e200246ae82991b260b942c0cd890436155e12383c30dcd022e189837102ee00246ae801b0046022c17182e905ca155c6a88d89035200f410d82470e5a1cc440688030e861bf423e8d750536025c6a68d43027a1f9a23ec0091aba086c0b481ed0c1a176c19b8f511b450dc60bb825906e2006c01181a90aae0b8a1b8c25902ee0dc40d4801d00d60b8c6a6855b04ba17ea1b8c2590aaa169c1018da304be35d202fcd8102ee35a402f825904c63c8c13282611a9a368c6c9809b0bd60d44101405f9b02017c406872d048e0d061728d88848f00246ae821b048e0bac6d2433f8b0200246ae802f008200f46cc8d5107a2121c1f5424782d215d40c0405f9ad236041698177001235740b487390e860ba417282eb1aa236246d2803d043605fc39888030fd61c241b88d750eb60d0419b833f048e00246ae8169007a05fc39987f70ffe15d463e8c791aae07b42a185470bba06540cb86550cb2017c33b847d061613c43b288110f79355e0048d5d0aea05a4003808f032e350c2a285970cb2367c23f85791b32013c7ad4247801235742ba8d810436091a1b8c0091aba05a46c08d89043600f40bf873110061fac2ba83710bd617945ba4371801235740b48d811b12086c01e817f0e62200c3b986fd1aae350c09e87e71a9a026c100820306e2095a6abc0091aba05a46c0821b007a05fc39987f70ffe1cc440187eb0aea025c1008203047a2dd41518d4d00ba065c2a2865908fe02c40278d9896eb36846d188298baa17d23f3c08d01551c260048d5d02d2360410d8d51007a05fc39888030ee635a4199875b0e1235d23adc7430e7207ac0f48543000e065a384c33306a21f9c6c946ed866600246ae81690bc6) (ReplayFast.packedGroup 6 0x1f5c16d8003001a061c2a482130b2202e200ec05f1aea002c6c180151b4a192c0048d5d000a364c12c8169060a0b5c3b087f70e7e1d2400e8d4d052e368c2ed859b00950076048805d003a07c202fc00b1b0600546d2864b001235740028d9304b205a41448285051635346b48da3060a01742cd82d7047e066a00ac0091aba017c00a85710ada02e61778da0804715040b4802280bf00146c982590016360c0048d5d02d2150c0bd8d69060a05f46d1828b052e017c6ba8d4d1b420d0c02e819b0e76203c3a281e9017105f60058d83000a364c2ea8da102fa0cd405c417d84b200246ae816902f635a42a1800b1b0600146c983050bb635d41448d4d00ba066c39d880f0eba151c16b417b850a0a447b08d74802b00146c982590016360c0048d5d02d200540bd83051ad20a14148828f1aea368c6a683430b2202446cf81f10e8e18dc4018da10e62084c125417b82f6368c1488d690b2e18c46cf417b8a8a00146c982590016360c0048d5d02d2166c6b48285051e35d46a68343012207c43a3880300471d7c16b40158046368402f80151b45017e0028d9304b2002c6c180091aba05a41458291052e35d46b48d4d02f60c1402e87471e5e066a00ac0231b4200146c982590016360c0048d5d02d20054407874502f635d414482851a9a35a402e830500be066a0bdc1690686084c2f14015800a364c12c87f30029008e19f86371b3e008c05cc6b91b11017e39e86cf10061fd43054023800a364c0058d83001235740b48023041e35d414482851a9a35a402e83050362109c0fc81848047002c6c180091aba00146c9833504b205a40c3872d101a1ce43a181eb035235d46b48289060a008c6a6404b8336001c0f8400584b200246ae816905c6012c6ba8005040a081c109820f042205f46c08da11b12350c1468293052a35a46a68da30122176c2cd80b903e21d1c40187d705ee002c6c180091aba05a46d2805f0c96152205cc0091aba012c6ba8005042636841038d8105c60a346b482951b46166c2ed82931a9a024402e82111a86083c6c4817d02f6081412c800b1b0605a435c8da50c96017c2a487db0eea1d04379819b05aa003a02fcc7b18fe0f346cc804f00bd012e17180091aba0a1c14c8d81035a35a2002c2e3001235740b4800510061d1c05c8d81035a35a415382a506a100160058d83001235740b487310fae11f4025828d052a35a46d185db0b3600146d2824b0a6a3682002c1690c9600140c3424b801235740b4824a809711f43af873105c600246ae81691b0206b46b482a7054a368c6a6834d0e9a1dd43f7804b16e9092e17e8f351aa1012e0058d83001235740b48c7b18fe155c6d2864b030e000c01e803905b635446a183391b12092c0254557801235740b48535867e061a23ec75f0016360c0048d5d02d215042ba8da508fa354406e82db06720bdc6c4447d801235742ba82fd1b490b8e0048d5d02d20b8c6b4828d05320a9c1528d811aea368c6a68207069a1d1c401873107d50b8e0048d5d08fa35d429a8da104260b8a2a7c1690e621cf40c18001032514d62a785351b11153e23e8d750012357410782e28a6b14d4171c47d1aea00246ae83eb04be1cb46a6880d05560b8c6d1453588fa35d40058d83001235740b482071b020a4c14a8d4d1b46176c2cd8f2b0e721cec406880f0e5a1f5435c8da50aea192c0c28005800a152223ec00b1b0600246ae8175050e0a846c08da30b363d7c39c880d0e5a0fac10e821b043e350c6c48da106960f7a1f5c0091aba05a40bf8181005e010401e85751b3235447908da487bf179404b823d04010dc67a2872e86df027c286436d850e17940fe40b9852a3d840048d5d02d2096414981ed0122353205ac0b5002602e20d4c259050a07a46ba40ad8b4e17ac05681a885c7176c17143519b4635341a6c5db04ee02440f64311851e16940e58f4684bf01741378169069a065c29e85430302097c188434d82d21ce439d880d101e1cb43a281810a7e0c421a0c4a1094614d2188c09104de07b2171c2710b360db213cc51b0915022e04d808a84cf147c36041e98012357410781690dce07a46d18091052e353204ac5d50bf100762a1819a8017007416e800a8097012c02fc095016d007600580091aba00746d0805f0452084c796405f80123574133803d00bd099e0048d5d05d636942ba800b066605a40c3873110061dcc1338d75069a0d446c48d93078a0dba133c73110061fac00e8da1001235741758da50aea3c2212fc3e10e5907be00880cc811f1f0c3c3408b851207fa02fc2e91aa10076005833300be007411a8d75048a350c04780091aba00e4102808a803b002c02f81770012357463f801d069a0d442f28d891b2607bc0ff80970136350c6a682270c5a368c787827f0d9e2df20f7c00b069a36241a8805f050a0a2c0f78d6883f33cfc39641ef9b46364c0048d5d18fe18dc1668d9f1e1e06c41e280d98d9e2d8200ec0091aba35d400e820f0681007606c802f002235d4005833300be05dc0048d5d02d218dc3168d9f1b4607bc2ed872d101a1d0c0f5825904e2007206cc2e501b107be0048d5d033315b4074c169030d036602f800b1aea0ccc05c8d43011e00246ae80391b12083c045c1690c5a368c06c85db011607ba06cc0091aba15b4177401d9ad2071c0d040158d9e))) (q (ReplayFast.packedGroup 6 0xe8477e48138a5a017a3f7c527073a3bf2324c3f10c911c3e28f8b9b08e22e64289812b0a4e03dc07188130e1a1c3c40888090e2e1eac3e48141090610c40c343518fde259428e8d5706a135766d48d5f036235b23cfc8150f3d355e35683750cd21b021a8c1371a9a0d441988d518d5a0dd429f47eb8ca61a521a8cd4d074e0cc208bc17506a1044608b849302210e7e1cf87ea9a9b14743b2c52902ba1d926a1c52d16e91fbe1ba87ee98ff03ec0c88afb061e1d8c3bb44ef89de139c0a14c7d8dd61dea63cc2bd13211c462398710972f124c248830e95f70af41c283ca95ef1b7c5de4af58dc6223e3708bbe8fff1a042df869e8fdf1ffc2968b9715f62c043f7816100be2bec3568c7915ee2bec4bd8891111e14b435683ad15ea0af40c886e3160619fc3698c7b8a7a185435f81a30c5a390a63ccb7d0dc62c0a3f7c891111e14b435686e3160619fc27186d30a7a1fba5cbc9a1132e1b8c35683af13462df6296867f0da92dd630e86d69027044c08a80e101c601cc5cd8b97100711cc28f86711eb11ffe4d287f7132d1c4633387108fef1b844d047f589861d0a3f9cea908663782076c4730a3e03b23f8c6690d3d1fbe35f86290d3d064e33481928fd70644187441388ce104a3a9c7fb0ea51f9e1ac814c8fb7038c0a147d78a5e042c09b815a8fab147c36247cd8a2e038c3d9c0f705dd1eb634585408f4b13e427d835a8f0f11cc338848a867f14bc19f477388e20f642404771808602ca3b1c8150ec51d9626e85388c4318843ae476187da1d7e40a87b309351d7634286890ac91d6e294846b09b214da3a4c7810efd1d163fd87a484cf19c4133474381c6044a39fc52903e11cf623986710e211ce62ff866f0d791cc629783af1e0103b6076848a8e5717f435586bc832711cc0c947118a3e122a13cc47304f11c263c0872a8e0f142c36046fd90121d9a376c7c90dd7202438746e78d02193e33e85648c9b147435686c08c93186c22744278a4204cc29987c5102a03dc1cb842688fb11f439046238d621abc2b2460d88ee1abc32845fb8a5a1acc1d786da8bf311cc24545e382020cd2125c77d0496053a244c4730911174e3e787cc8b7303dc26181128b0304c41b381428abf08fc38641a9825603dc0d4814c8abb0d6408943f581ee0cd2084c52d076e187436c408982120fd425c4087810e0044044455b8d4e155e28e86c08a9f18a435f45478f021f422a2c6210c46159229ec67f0a5a197433286a70a790b1e0718471058d150e33f85418a5a1a9c36a453f85ba0d6a29ec6d30a6b183c30a856488fb20543e244278e420532177c4c308e20bba205c7cd07d71f3c3be43518bca07fa1a1c81510250cfe1d3810b1e01017e1d4805e85ab14a416a433987e2109219ac527070204cc0a6430590221e3217ec8090f590bbe242811305c71eac408870c85af1eac408872285ab136c0f842c7890a1eb4404871902850b0e2cf86d285831974332856484971f3c394423f90221c5a0f8c51d0a7107a639088150eed06a60a1819b8e42205438a419582063c020c9c51f09aa122a0c3c4c90a65060e020818282f701dc39c880d0df102e62d585a90971017e359803b8d161b52011c56b0d2616d2006c1730b5600ea004c55f0aaa019c0d24003801a36040048d5d0006087c6d082071aea086c6c48175043a350c1ba83de803b025c05840158f9e1c42005c097015d00161e382c2800700346c080051b260f1c00a800d1b0200146c982590016360c0048d5d02d2000c6a6801d1ad20aa414d8da31aea176c0f58745101e1d5c163401d860a06b416087591006008c2a74003801a36040028d9304b2002c6c180091aba05a40018d69060a06b402e82c10f06064a001c015001a36040028d9304b2002c6c180091aba000c6d1829d1aea02443068745101e1d5c00e400382d21b3c16387590eaa200c40687310ebe1fc402f818700060b6c2a385450c15017e29e853f0c1500760068d8104b20b1a00ac0051b26002c6c183431aea005414e8da30536003400e8d81001235746a1821d00be06ac0dd8d9f0b4a02e46d085d50ae209640bd817d858e1d5c40787e90be905ee0028d93001a0f1c6c040bb8afa102c2e840b99b26002c6c183431aea05d419a8d89066631fc2f2823b069e080400d81a7062e056c4b28381132d017e0068d81000a364c0058d83068635d400a801d1a8600246ae8039043a0cd46c4816900be060c2b8856d1b42367c11d81cf12f5017e0068d81003a350c0048d5d043a0964397880f0eae0b12025c73110061fac2fa401d801a00146c9800b1b060d0c6ba817506660f7c00a829d0c8500560028d930016360c1a18d7502ea0ccc0068d8104b200246ae81691ad20c140d680151a9a0a8c6d1859b032a1ce4406872d003a350c1ef8da1043e0faa00ec0091aba06b410e83ea802b00346c080091aba35a40d6800b1b0600146c98305068635d4199825902d202ec02e82b3032617ac39c880d0e5a0fac0ba80091aba087437580971a8500360028d9304b2002c6c180091aba05a400a8da50c9600341a183351aea36241448285051635346b48da300ba0c142cd819b0e76203c3ae82d901ba0bd46a8400d8016360c00a8da50c9600246ae857504b205a402f8d75003a35a4148828f02f6368c6a6809103e21d1c40187310ebe) (q (ReplayFast.packedGroup 6 0x14d2363c6a7007516362fe875c8a8f16842e844d78bfe19bc36341098cfe042225dc7ab10221c34088430587da3c5420383050f2d109e0ae833e832b14a40ae81948813149c07b814c86b3145c071858084971aac354856480bf25ec02f899709ae12ec1ac84e309aa137c26d871708121a9c251849f0da6186c30e8b7d06f6144c389813106ce151c01d824b134201cc4ce8b77175e2bfc22f84268a8f0d6426b84bb09c613544cb84db12f6017c26f87170a26102435384a3093e1b4c38983670c3618742a3858d116a2dcc458458d92f612ec26a84df09c61a9c251849f0da6187430d851306ce151c3c783d70c1e185409887430f261274447869d05ca0bcc32885350bfe16323c7c3670a26120c5d08b8116ee2ebc0398afb07da117c203877b0eff20243c7448388e2038c2c08f1b0905151e2908a2d144e28945178afb08be1dfc2a38532911f1d0c1b3861b0c3a1a9c35f85ff0c5218ac31685350ca20ba445988b717422ddc4478bae916f0d9c071899d1c6e06fc71948b3945a2894517888f857a117c76947938ca60b0445a82c710b11c5e5d18b91176a2dcc519440988121b845dc44d786b21c5c33f84d70b921fc23a1c85b116e2dcc4594717932e135c38b89648e531594160867d0d3d1c5e37089a48e2317fc44744d789ae1ca44cb897b06b20c8449989991336264c26680730a3203ec4ce8115133e1c34388881101c21c5c2c0472980be26521f5c72907d60f2a26bc32d06b110263708b9486b3265c02f897b06b2127c25184090d4e1b54369837b0c3a135c27084d312ca144c3718a3517262edc5bd836701c60af42c0870f8e860f2a26bc97b00be265c1ac84090d4e128c24f86d30c36187436a837b09762efc26b870f09a21c4c098836715ee092c4d08073133a1e4c5db49a197422e7c57e851701c6148c0d44793933a2bfc5bb8baf017e3c2a125ca25145e283415e852304951c4e30d8a2917122e3c5c6807301c60fb45c5811108b60f6438984070f021e4a387c61d15ea3c145dd8131134235b401d8b0089af1a9c251849f0da6186c30284bb09ba135c5d18bbb176a2ec42d8852307da2ea422d842907b2111438784048813102426c85e28e3f1e0438f4af597261b8c5c8440988122bd463d8c7909a22ee436f8a35174a2dcc5db4bb9946e2e9c5dc8b7380e6267628b80e30222157c2c0440989ba178a1acc997133a25ec4cb840900be2dcc5df8b9d17462e445808a33099a01cc07b811506b20cd25cec51d09212dce2048d5f15ef1a9c5ce49a194662de45c1837f0cee31fa204c997081226765df89658e422682447c5fd0ac91e2e5df89968ecf187c24547218a3a1d6a2f1c5e3111e2eea2f1c6e315ed10264cc8d5f0a5a265c02f897b1aea147429b8d4d08d225944d1812b0a4e11642d884cb1b0219cc3458b730812264c77f8721102a1ddc1e58367132910264ca899d13260fb42f181010e421c9440a88090f161d9c20481b3061d2dce353838716e53606353852d0daa1b4c30e831f077135d64cb8bbf134135b6293861d0c362de45d882bd049702fc1254d698d4e0edc6a14d5f932e268c659c6df134931ee5c986df172931e657b8bba977f1b8c4d14b9d80760cc25cdc2f70d792dfe2d786948f9b0bd436040ed89ae03b201dc52f076a00ea387c79f0f15122e29780cb1e210d46238848280bf0d440a5848b0a3a1c3c02f84db0921017e387835109161474294814b0d5a12442688b7f06ea1b0432987cd00be0cc23e6ca370f9a2ee25bfc48b06a2052c28e870f0922122c268851d0e1e0d444cb86ad06ea1b0432986df146a1f345db4a318a2e0bbe07182ee8e1f122c3878a2b8a3a355a3a1c23f0ef11c3e4d1848b09ba14743ad870f099613040768ba08e1f122c26e851d0a5214dc387848b08d2268c245851d0eb60d444cb85290256149c0a5897b134a26744cc805f16ea0fb44c982d118f226440698eff0cee040405f8cb301a91c3e4cb86df1345092e12583ca8a9f0d8c0a144918a52057c29c448b86a204ac35684910e1e28ac2a78a3301ee28c439088150e161c543a184bb09862ed42398667175214642454a318256149c781814d17060e3c4098bbc8e871d0c0898bb50fcf03840c9454f945612442a784bd09922e6c518454f89220c844bd835109221c3c515814b02c21ab433486e10fce2e74296867f16fa1b4c2a783ad09aa2ddc5c088b7116a2dfa5cecbb91737147c6ab47e786a21c3c51586e1025612444bd86690296058429386ad173614b433f8b7d0da60dec1d6854f09be1f9c77f81010e422054385874310b2216c5128b7f86ea0af40c88c7a8fcf149c5bf8a2700e603dc3f381148a9f1ab433f852d0da61a7c1ba854e973704ac2938a37170e03dc071855d1dfd28ae19684908e1f2e74248835112f6355c28f8b9b097a0cb43878a2a892325ec1a8812b132e12445dd85270dbe2ef42968b7500be2de45c1838b03223bfc33b810117671c9437e830e8ddf003c3e186ee8923357c2898351132e04ac29386ad12f635a45df852d00be2e1477f838702021c84392881510121f143b38b7516f60644187867309221b4c2998bab0c3611745d94b758d5a2dd26b4c6e1132d03b633880ec9abf1b8c4cb4b75875a350a5b9c52d06f60e2c5ba8b728917147c360848b06c603840a14b998a4e) (ReplayFast.packedGroup 6 0xd3c2864f8f8bd607f23c0c01700321d720a3c5190152051a0a4c5a70f0104fe09f84e902913e3620e81e1083d3e2e28f85ff0cda1af27c4c66d0b0612227c3c6d70db21a243114f85809e3e0e04980b09f031a9c7bfc5410dae183c3ae430d82d605bc186443d887a1f1a0a0c1410e453df61f686f2896b115422984b50a12056a7bdc6ad0a1920a635386c310521b027bcc4a30bf120a63538d8310513dde3ae86d89eeb024c06846218daa188436b4f7388ce186c3224f6d8b6e28363de873682b30f641f6850f1ed904d609b8158820f04d408381568fc716dc03b86fb0fc51d661648571141a1d627b8c04301613dbe30186c283e707cc1ab4f3581f63cd22aec0e3098604ac2ae4a5f8982132c52f47618a461d827b6cf151b461e643bfc77f0d26101224dc79109350bbe28b80fb05dd3dae09584089ed3180c35f4f6787da03527b2c0bf1c3d2bd628a83d915e91576080855d12653d8630182569eb73d6c7b28f611d6e089c6f24f65840e087410d8de69ec3083c1088df49eb73d6c73b8dcd042a39aa7adcf5b1b9608847364f5f840e087c10d8ec49ebb083c1098ed69eb7082c1048dce8f67143c3d94417898e105a7acc603049d3d5607b855d081129c60298f4e8b47040407d8a12882f13042678a70881b105c20684b88b43168c2d084b898bb12f426184bf14c129ce53984c918b93c962bd824a887b1e5c21e457b8af63c92059c60301653d4633a867713813d1e07d81129e8b0f641a84f438cea19dc6084f3581ee2c5a799c4690a7508f611e8116838307043ab464f89be1e3c3ff864e9e6311f477d4f2d89be172420e4f2b8eea1c52792c5790d7d3c8e06584569e4318e429b4f1f89ee14da78ccd830c853c462a086d70d0a360c29a8f0f8cde1afa786c09703fd3c2e3b1870a9e0f019c38b4f019b063bfe29a86d29dfb0f542864efb8a1e14ca721c61b089d38de1ec8ee69aa304dc6a84e338bbe15925ccc12b17313696095814c95eb120457a843e9b47145478a8af5090136862c383e29b3f17fc1f343f187e2113a276c4ed0879364e09581429b0717fc2c64d8188521dd26bac67d0ca1049e25184b7024d0f9602783e49adb161c1f44d5f87da1112064c15b018f031c064802c8f0301ac3c04d438d5a0dd43624c7f88fa14ca63dc6a718f319fc369458b8b163d3a3e5c7450f952ec65d8848497730d445d8c5bd0f8e14ca5d7c393026624ca0a0c23f02812ea61da81569703013c1f3453988ce2e0226cc4d90a712e8e21e8ba18f361c6a5cfc06301052e3e1d78b8d8d661b52343c7450e4d0b7e34382df0ca11f7e2158611089d1f063e087de971704dc0ad4b898eba1b4a226cf1f089a10b25c0c3f108a12df63ff8b7b84961b025bbc0fb02292bfe1f6844695fb024c05b4af789b614da57ac79b0f5d28be268873e945b055409b83ba94533be41b882c8944b10a42234a0d9e6e3be219ec33d0ee9268635386d68f0f03843c3480d8a32038c40647ed8fda1f3a3ddc6ef0f75267634586d4933715f41f349998a36134429b49938c36259635386d290531c4c36944458852111240ac513116d204624485f901de0f9a407c05307cd20361ec83510f621bdc3fa480981f61fd2403c517116e1f243fdc6eb0fe9173e2e784208ff315f41f147e987e210723f2c437088a1e7c3ca41a98a4e06a2163c517058d1f662908f18873f19ec1cf464988ce19220c1c5770305022629780888fa705d47a147cf8ad220a21b6c17506d902b60ba80ac8f8706dc792456782da159a0a7c527029d1e060b98f0685b305bc16c42db82de0b6a0cbc16b032d07b60b681ec83d705b40f543dd879a0f720c0c1690301111e2918446890b11c4242448188e212020a8c52702a11b4629286d08893148c22444458a4611120c2c169030905fe0b4817e8e9f1e043a7476f8f021dba38ec7cf0e391ba640786e88e5f203c39747c1901e1fa23cdc7fb0f351bce40486f28f6f202440347b590221ed23cbc8110f2d1dd640a87b68ed720543b54751902a1d421f7c77507dd1efe3ba87f88f7b1dd43f247a78f861e9a381c7c30e051bee3e186fa8a9320342a44701901a1c022a4c7d30a911eee3ec854889e31f0427847b98f7e13c23dbc7bb09e11ed63de84f089371edc24d47898f72126a379c7b509350fbe3c483ee801f1bcc007493382020536293814c916f1324299c5210a6522d62938efe858714b4161476788ce1d9a459c6a71a8507c629681f0869b05b41a6408b82ea022a458c1731e8d223e2968f0e8faf05d478643e387a20f8a1f4c3d107d1194623b8650869f05d41a7418d82e206320d3c173034d07ee0ba81fa8a7714a429d45398a5214e229bc5290a6d06960b981a4834705cc0d141a182e60682246c473091910b61ea842c87cb0f441f243e787a20f9a228c52b08a1080e0ba820283fb05d40fe420182ea08020ffc17503fd114e2958452889f14ac22744558a56115222bc52b08ad1b6e29686da8da714b436946d78a5a1b5a0aac52f02a9055e297815682b314bc0ac46d58a5a1b5236cc52d0db11eae1d387d68c1b1a1430643df82ea0f7a188c173062108c60ba8f32831708c40c5479382160ec40adc52f02b51bb61f984b8830f03ec2648521022a1bb40c3478f89be1d0e2e4869e8e2f010c04042c38d120b0a389c66d0cc2)))) (q (q (ReplayFast.packedGroup 6 0x159e803834b0e8e00e42b38ccd196a2a546388a93035634940d78cf9054a319618a8b498b4a068a549d0070a5a14bc4bd817f063a1cb41e08f3f07c20a7c5a48d028acf401c294852f0ace32ac549900112f52a4e0dd81b9035a32f46328a93195d159e1bd856703722db480d902118cd2db6296852f152a3fdc7f882a50781159e01c90070a5a14bc4bd817f063a1cb41e083bd1e7e0f8412c829f05560a941998567199633dc68d8a951fd631ba3a3c52d0a5e33146568ce51fee0f041de8259053e0aac152833319c633cc66f85670e8e3cbc54a8c691fe23faa54ac5290a5e32121a5cb6d152a333c6568ce5044a082c678834b19c5333e115821d0422349c65a834b1a052db66418c931916086c10f82071932328c647834b8bca0a7c1a581fc95372a546498c990436322a54aca9519ca08846744309994e0c2254ac21d044e3482549c31503a129f63708b6c881304cc2044159899605622ebc047031907460e885d68933126411582271a611fde03b86fb0e691266674822d19e10f0e53e838715250efe803852d06420c7402f8a9b0dbe2a62181c52d0a5e0bcc17a82e505ee33146608ccf19ba00e42ba80e901ba192c3968f5705b20b6c181833306fa407a184c3c319120c243fb8ccd077e0dd46698fe9161e405c1428498877f0efc1a58498877f14b429783bf050e1266665821109311fde1e1821d09310f0e803852d0a521fdc4d243098612336c7fa84fd09e64052184ccd11912401c1848227044208546628ccd1996074c66b430999a2322480384f3093e3fd418481d31e76335417c82fb198217e466e813d08fe2a52184ccd1200e33141e18ccb19ae06ac184872d1e7e34a40e38cc699af0b441438fe08787331401c84ff09fa14b429781e5069a1d1c79b830901d215b42ba857119ae337466c863707863334175837b20360d7c1de50238b4e069a810c1ab198a06b40dd8cc70bae335a80fc3bd19a540765688ad30dba2b5280dd01b062a334a80dccc7035a3312692cce518e206f46924ff98b4a069a53fc52f14fe2c9450780e319813fa6296852f1ff2406c7f98b2b9fd22caa80dcff90a5a14bc5898bfd20330e6c5f35017895e12c45ecc2e50635175e2d28067034d07b62eb81ec97af2f545ec86dd17ad405631686c2a0270e8c6694fe1878a334a1d1c52d0a5e2c3c1d18fe1179d40462d381a2994301ac0d043a387462c3e6508b0e874714b42978bcf16360e8c60f4ff19fe206b40d98c689fe331ac0dc8cde979f14b42978bd91fe214fc5e78b0b07122c1a5e7c38f07422f0a587c52d0a5e2c3c5e7838f16112c3e296852f07020e0c587453f89fe13f429f500f80ce0692806c0670341402e2d281a4a01313f427982fb0d8101d602c8074a00f0de4802c4fd09e63dba801c5290a5e40061948160867b329c669433b86760cf27ffc4c5186d3ff62ba864b0ca93fe62978ff91ff70e3c1c4838316213fe6296852f1ff22fc41c08b189ff314b4297837d070e2c827fbc5290a5e3f927faccd1079233321e1ccd1199a0f0c6694af3834a00842b24aef951a1b845484aed8a5a14bc576852d0a5e2bcc577839b16c12bce296852f07020e0c5794ff387420e5458d4ff18a5a14bc5e48b0b07362f627f7c9811fdb262c370898e81af0a6c06b4feb80b63f9a7f4c393183d3f861cb839916553f662d381a4994f14a42978162994314b4297838d07160dfc5904c9f8a5614bc0498fd8990b04840b24c63863a0f02243c5910b6d06060bf81810aea329c2b68ca10aee327c019803d18c6121c6424d2980ba09f47f34b538a5a14bc7f083c096932d2469482a7055633e412f8cb4969309642ed834d03da32d400382a51fce33e2576cb4915da0e3c5a94487890e10527f3c59b032d3f867f083be9fcb0c7c0b04fe381361f5a7f0c4ff09fa3f8277dc4bd1df53f8616e835e9fbf2d745ac845d16ad3f760cb85b71fb71ef43a04fd980c6033a4c2c45d13093f5e2d388b09fab0bec362449985e63312184c03902fd035e295852f013601ac06b4307861212641834fd381360a6c0ff4fd180663be27e7c06f00d61142045c5e5046a022a7e6c5910ada3db401c8ef88f0701743c14917854607fa3c1c59704c60b143c18196922b245c48a802c9f97010c7c14fc989aa147c33384889f8f185c1fb844e882b10542be804907d12bd625f8af488fb123c24b853308fa05327e2c6770b621a527e1cdf51cee08ac76b4fc183fa080c04b82569f7f01242be841507cd3ef611b86ba9f77236c432888705de24827dcc51f1e9d3ede00b8025015d3ed62c185870d7d056623081589d7739fc1138dfc83df07bc0584e7b9cf63b0c74382071da939ee73d8209043639c273dce7b041e3aea7d9c5eb1e193ec67d88e871c0a087476a4fb19f6237e410d8dd49f63089c1108e7a9f5f3ebc74282111c053ebe10a820f1ba537ae7608deb044e39ba7cccfaf1f32379c1098dce9f3308647cc4faf9c0e3a241088ec49f5b3eb410a82271ce53eb66f7820f1bad3eae0d881b51ced3ea60138019016d3e9e09d850c9f4b007c010875c9f4716140c64fa185f61afa5d8c4bd17613e7e14e81a29e6312f47984f9d92a202a44e34f9b9b7a083c6dd4f99845639b27cbc2251d953c9e28f866d1e4e12227cac70d1f2708fc09f4f919e2e05121a7c2310bd6) (q (ReplayFast.packedGroup 6 0x116c2308ade9653082c7cb4b279c6a3b7423f8ee4961f0e045874883884a107c2be8f4e9103018c021808490e71a9c30e86d290e311c428a87b480f72204441802c80f321cc438802c800301e4000807a95730e0c1be8ab8963314547a24b0f86fa0e0c58c4af382e62bca3c1c1b50f0526567ce8994960b0e247f94af98a1e2ec2576c2071eb929ce20b8a729527133c5bb43ef8a26364a1e7c3cf07dd29fe0e48f0694bf169c7cf492d812e3ef248bc4cf14bd19260858ba886db0e9c6a841838a5a19220b4c169030508d611a836c815b0a740564913897a143c5dc490f8a3a2bda486c6ad06ea099a226c2e10c190276286809d08991f9621487e4921319a435f47e989a2146c24445db8bb635740db81bd1cd11f0e0ea818c8e0b142c36145db9b523ad40d78e928acf3ebc6f5454d82f23e641148fac86a70d4c286407f89c20f441e985cd00fd14fe22c849f0a7e1174230890e8a7f244c22f890c887b144422e8429087a3bea27fc4ff0dc61b8449644ff92121b7448544b187aa0f4c72144af8c060de435f449f87a20f4c79644998a1e3e4477d43e19e6205321dfc3d11f910e8e054813e8737119c3f4433d875a2e32163c4c3058d0cde2cf85e70ac90c6e26e81f08613026c2f58916816f004400d80b6856b013c12fc5831e9d0396804900701ca265c0b58ca70e09079630c86130ac905ae80383a302d60a1c0f280e5132e329c6658cd1042a0ad20f2c3a3035605ac1498287051a400c0e9825e82d707941d18259061206ac0e381d303be077467e8ceb1a6e31dc0b580330ada159a184c0e50a56275418d81e50746401c072899706120a2465d828b152634ea18dc1e5200e03944cb8d2b074634e424c8229067a153467543099a5613fc27e8d0d06ba0cf410a8c9c856b332c10b820f05690796072852d13ba07941d1830906f613fc27e833706363fa41ad852f0a52039459384f3093e0ba417585f907360cb436e8b28873714a4297839a86370dec07284af0a5212c429784f3093e0c6c18f82e905d617e41cdc16114fd0cde1bd80e50a520e6c19b853f18360c843e14337874226ca184c291050a1b3c68d42b5998a32241a58cd883cb0e8c27f84fd06f607941ae830901ca401c25784b1132e3fa457683bf06360c841738337056a0f842ed8ce9193e12b61088c9887c3083c10b821519e2322c31b8c9f07c10cde27f84fd06f607941ae852d0a5212b419b8a95983e306c3e1c6dd183912b667d8ce90f8606c43148d2c877f03941d184ff09fa0dec0f2835d0522270c19b8d330d9e14b44ee430983560c221d1c4ff09fa0efc256837b06ba0e8a256c3bf200e13fc27e84ad095e12c424f8a9515f20d746868d2b042a083c64d8ceb03a60cf257cc3bf16a52a560729007132d2a4e22186391a69126664e8af91a550efe5499007194e0efc7d98a9501ca334c66d8cab04fe2f3a1dfcca7200e03944cb8a9309fe13f4582835b05c212642f281ff004e18b431b83bf0bca05d425684af031616142d685648933401c072899705ce1262582d00701ca265c1d181fd193a34ac2f28af9845a34e224cc4991932322c1148ca2952b14ac29780d29527401c168852d0a5e318a11ec097047928360bb817506bd1f0e3e18d09042634c23e1c20f0452345a3a3c5f10ac91c166668cd104363312362c16b0f85176e63a8ce9035e33ea2b3c7c303f206122a6c4ff09fa0bcc173835b050e0d7a1f0c3e119be33b40db8c6887c30f8463581b119010f860d781bd19fd0f7e0338080878728342da40e581ca401c05a425f99a232ac6638ccb198a083c12f433d867a34e41ef8d0d041e33ac1a5c04d1f450cf610b82291a1a33ac04b8201009a15340c643099fd20c74576430394f61b8453b42ab8afe0606026818c81cb0c24294852f01ca06041558cbb195a320c6558ff71fd20c0c0b090070a5e0ca402f83c28607089c1ba8cb885570394803852d0a5e0aac18f8303067a0d2c1f08b0507022e521f0c38f07062be21a5c0e503020aac18e831f06060cf45768b0f0a5214bc15f834b202e05841dfcc89198a089c668434b81ae0a3c6818c930422339219ec4ff09fa14fc16e901701ae0d82181c5290a5e059466942ab8302039480384ad095e12c424f8303152a0aac64d8ceb18ee400c19e897b0456084410e8d391a1a022c691433d837a06e40d78d371a460c4467e42ab85560dd47f4430385560b940c080e509fe13f46448cc519a60c0c7f4822b043a0d8466c808b19990aae0c080e5200e13fc27e852f05560d6c1748ca7191233146688cc119a6089c09e83c285570394155418181ca13fc27e82f305ce0d6c0c082ab9fd20cf20c0c30901ca0bcc27e84ff05ce0d6c0c084af0a5212c4297831f06360d2c0b0828f20250606294852f197632ac7f28fe881cb0c2429685290a5e060417982e705f20bec1558c83195632e465b8ca9197e058401b813d01ba192c086831f01ca0ef438283331eae0b6a155c18105f60b9c17984ff09fa14b429782ab06960f041de829f06bd0d2e17985290a5e0c7c0b08c89199a334411083be855713f4279829316a6022c3624181861206046538caa83030c240c0852b0a5e07ae14980d28303401c296852f0696159c6448c831926322c7fb8b6d07820ef40c08259053e0aac199872d191e32941f085db03d5) (ReplayFast.packedGroup 6 0x1b8c4ff89fd0cfe25944c9853d0c0a27cc3c789eb08ba27842628cb90f9614ca1a0c0bd15b227ea05ec0bd13fe13ac4b9851d0e420d044f089eb13e6116c27340bd817a0b5474940bd89d602f44b944eb8a5213c44fe851d0dbe27fc35384eb139204dc04ec3af171a1b5c25b84a9013a2e2a275c4f113fa1b7c4ff8d4d1282256c28e8367026213ac4cf89a986f2320a4c4c3ab1e2513c62788a2b139113c66a6894112b60d9c16a866915ee12bc278406f80de06923b7c3b50a851d2e487851d0d4e19fc638853d0d791c263ae896489e326244cf4283817e0a0a06dc6ad06ee1b0a05ec51d0296057c26e853708b211a427389f2806f0e0421485190256149c3ba84f10f6a1c54384876f0f4205142c08b0f066a0d1c65c8037014a036c05e834d0dde1d2a273c9eb0852256c28c812b0a4e3b944e4838109ce0de44cf8cc50e2a1c7c794814f175e0cd405f89bb092a26a45b684f10d4a27fa273c95b1dca27241b389eb0a3a139c75a899e89cf081405484e7016a3252772c9eb12b6147435683751ede267c05a836b015232542734eb5895e320c3348eb495ef147457b89eb08d227cc214852308b23b944cf8ee78c063432772c95b13d6081405480b5192a139c0988d571391139e054851917821c5438d87750f361a84273498993ae04341b1837512b6057c4e4813109d627f44c4870d13d608fc5e044eb8e422784266851d0dbe27fc6b486c7068226a44dd89f306fe0aec0f380fb0cee148c1f683cb0eee1dac3af84eb068d262639089e1099a0c844dd832b01f6262408a4edd89b619fc34f4eb593fe3a4e36f89fc92670fac4994e698216055e0b3815699af0d9c66b4e438cfe1b6271ac29b0b4a22c23a3c47508ee140428187468cb715cc32d4989931201cc4f04deb8afa0fa21eec42f07fe0f7232dc47f048e3d3432d4da988fe091c7a68656862f129418b8d5e9b27192c7a94d5f801a069c03684b8945b3ce407443c1945a0f026aec01b002602126a8ce55035a391269dc01b00260202381cf991f5a08b410b8dca81cf037407342d98c960b62062c091069a0314381874a9a73142c0ad4d378afa174269ac0631ee912ee25d8b18996f146413c87e901c20f5c65b813e89db02fc1c5814f08fa13b2699c0dd08fe192c0738f410cb1161e2c38b808a1f143c56cc5110a262b62647c09b04052de664782bd057e2de2696c3af026e2e3444784b70612056a695c09b03f534860ee812101012f9e6908be6856707f415982009a4f186c63d4d25806e04f40554d2380ba098c0cb4d219a42348c10d821d1c0d348e6908dfb044e3f0a690c2290456087c6fa4be79a422f9c6e6822d1f852f9e1118be69a4339f46eb82211d11346e33d830e8bdb17b40fe4d178596079431f4d0d86f22422681c51f0d4e1af253aca7514d533fe409868b040617b43694cfd8d661b4a67dc315054a070c0d045ef8bde07fa67cc0e31ea933de07181a8961f04cc1c0814e8c4b1a2c31283b30db113a60a8814f092613a2343cb0f0d0d33ce2658fc499bb12f466e4b19897e2c62406c4c310190c1622d830499e30e1c1c58bc699db1acc63c4ceb8c3a31e25f3c2251b9d15262a48654888f1f2c223418780e6061a2e0c5c50b810e5e1cb8be68b8317042b24ce588ea3bf2671c45f13a9337e07689d699bb143c24047539f6a092a141c14f05061d4c39344e989d214ca66dc6a71f161c4c66cc60d0a69335e1b48996890b038c2424cd586f2265a669c6a71f163dfa37fc3691781134e2fc848d09a61bfa668cb5d0dba2d823dfc3d912310e961c383a48e831efc3a04b0f871e2c3a667c67104f107ce16e81f2999b07c42518540999706cc7f54cc782ee05d41ab47d58ce21f52662c36b1781101e1f6845b080d330603581a6997f1b4c2268534976704041ce87ef03222eca65ec063005915262a487fc978314640548144944f02a451343a587162f020f9c3a503e532ee03580cc83e70dcc0f94c8187b2320465c4a518682186c23484f709f2113c25986d2949b294422d8a4c9973116c6af4cb788522e865d08438995f187436d4a2588ba28921d0c3a1203132066408cae996b0f64657c4c10a2a1202376c68d0dd932b62c183e299571a9c43983b90da932a633786630ac9329e2348998994b187c2294ca38bde10b264fcee7086a380a64ec4a90da509e62688278888b181422246db8d160ecc36d43418c3611a479983410a6d326e34586d290e310a4438417b8d8a016c0bd4c998df601da649c1891ec1323e59e82bb12f52ea63538ba910e5322e33786630a89322633685f8990b0e2c1c38bc4881b10342e84c838d4e3dba640c7450f5d31de05c81a68d1f15642b0868f16a5162e02a858a98e318ac36943498de61ee20b7cfb507c505b60b6816f069131be04980cc98d706840d1806d017113962f28200887f05c40ba824c887710ec272843e933710444cd4a7594ea0f645324c698b1209040c04c678b0e013c7a74c638d161b625e7c5e503f92e2630d8b8897731a9c36142b381360aca5c4c1831ee6141c21585c517112ec61f985ac89cf1b0c2f984e69753360c3614b95833a16b2538c58314e12dde03380849643079c1a34b0f870e0e045f846879ff62c3c59044ed8d0e111a273c4e709d92db61d987ac96a70f4c23a84b895af2d4c22e8ad696a7))) (q (ReplayFast.packedGroup 6 0x3f24490407b87a20064015802700423f2403d4079803200ac01380210ede01e2335c3d10cd61fa25dfc6ad177d31de26a868316a52efe297813719c92ede353813a976b1a0c297810b16a52eae28184fd09712e962ea85710bea3ce47e84b9d8bca3f4a382c4fb0e091e9635687a497372f8c1bf8c2e97273c9436147a58f4a1b0a244c51f0e5612241e88564972302a44f84b8d851e22c25c2c4f708ad126e1f6849b080d1da61df87689707172c31f4b7d8c060eea3b4c4d50ed12dc66ac81b31ccd2c0e329864c93ff198c4ff4549890a0d442b98548908b0e3c45c40cf876a318a00fc01f004a033c42243ef82a6034a0a6c12b07de066c0a6439f81f60e7a3f7c513025631fc3f7477f8efe1e8a54bc7fb06b128d630785f0932319c4681494b9a5a0dd41ae48bf9d3e387c1378eb6860b0f6418247f1921e31ec31784db0cfe1fc245cc12b098633e23b4cfc90cce147c7da8b7c802b1da400a87f490b7068c808868912c904ee013802b0276339242cc6530ab50eee1dd805f12950eee18e83ba8bc7145c67b43bb86520cac4cb83bb19662e1451a80fb0bc5157e2af8f468bc7178c3908ba50f0a2edc5d5880d15310eee2f1851d0776150435384a30dae14dc315865a8f1720242af83588cb72e6c36145e38776265c2f185430d4e1b54345865b177622ec45c8b8311663dfc66989910b8e2ed41c283290c2228cc54b82f501f6038c51886931c71196e2f183bb0a861e2a2f1c9970656178a306c12b1ea90eee195865b132e22fc194831d13461b7c4a5825916e2216430683bb170e209e326865305dd183628e86a71056209c30684d690b3216442d8a3716061474353860d85ca0bdc30686bd0bfe3c025b8c9970f0a02f2581c85910b6135a57ec15f145d22fe18e832b132e178c1948bbf146622ec45c8b83117e2a5c5da88090aba1c34580823f075e0d645c848bf8d4e19c41338d0305ca360c66d896488170f2c2058efa9053147c41448bd88ba2052400c5110a65196e195865a8fbb136c5ce473d8c3a31ea32dc9910cb60dec194831d132e178c1db83ad0e7a22f45dd88bf146a2c0c5c983f51e520b3430e88730f8a360c54c881508b2190a39ec6e314662e0c5808b9110e6133c09984a3152e3d542ae80e10e7a2ed232dc3291346265c36f89a51ad2196a3c2c721199e19c417a80ef0fd2367c35f46f184ce1b1617a8cce8cb7147443981d589461242057c2911fb100d605780350432083410b8d930be608140ea8d751cb62e3472a41d585e6075232bc4b9063231da123c5910b6e1f7479f82710d8902be05782f3048d0aae18a9010848f364c01a8219161e36ea0eac0b51b7504760218afc81cf013457e40af806a083410b8d930be635d472a81d30be6364c6ba8b71006a085c1068e550ade08141558c691cbe399417c8e2f007e0b9c72b864b015e0fe43498da8815f1a4c325803f08fe15bc0578657080220046aa86f101ce043404340af807e196a01acd930be6081471d803507f202bc72681d516e2392c1118e4703a6047417c8e2c83ab364c1798e3a823b00fc12340af9b2638ec1028f3b03a6075201acd931c7639440e98d931c7617cc10280351c9e0aac08e40359b2638ec17c80af1aa6364c71d82051e76393420080351ca217cc716811d048f3cec726856f18d2394c23f82470f0a3d2c32c864b05ce3922728cd9303aa38ea057cd931c7602bc0eace4704460bcc72540af9b2638ec10280470be60754057811d85e62dc2032c065023a020271ec1b10b2e01747ee40af9aba02ba6c9c21304562c3c6de4b7196e2370c6de82171b8d35d671d8e41042e38fa64ac0b51b85314e2cb85b48f87011c3e145b38ad61a4c2d949e393c6274437089e6989b10c44ef4bc9979238ec1138e4a979308541088e3e978724f4054892e971b074c79d4b7196e2394410a8e6096e308b410c8e4a964327bc054895e96232c3c5888b7105e62c825b8cb711b7a081c6dd4b71843a082c71d4b21964208841058e4a9643370c1048dbc96232c3c7238dbf042238f410a82f31ca92c3e10280b481bb11fc01f80dd1b252c2e626845f18a52c260708cce960f0a3c65d4a7d94fa2dc257bc6490a1600ea2aec3870ab92bb628b80e307020d9c0d44ad987020fac5d740b3812602ca0cac3ab032927fe35482de89d70dac15d83ca86a3038c1a84399873213aa4fec67f1719121628b848493f7006c05849f38a4a145c238813106b21a9479549eb8a3a14da2f4c70f028910b62f4842c8ff71fec38c442589be10921aec1370d660ebc1ae49e19d863a9c1378e268b6b065c7ed85b481b7180c06d49d7875e150a4e4c4611df512ee0718073097526ee3ae887286df08c42f2836f0401267e195805e8c9b0dd43264989870e0e045f74973803e0094068495b82ee05d41b043a5874a256c588837f160d256e1be838516110e961c083a4834f069c08e80b892830864735484582e605d4157439397922c2c1c98bc29087186c63c471f88e20d6438f87888f97204c2f68f8f0da5197e32f8f5f15da3ada32fce771d12083473646118bfe3c3a1f8c61107e107ae32f82e11ae904960a981ea8237049408d84b889af1a9c28e855b0d86135c3318f0089e302f44eb44eb82620da459044e79b0618b44b24341826e262205ec341017a27ec42288430dc2) (q (ReplayFast.packedGroup 6 0x127479042b19a3a0eec41882f71a0d07460908cc8830b340442481851a3a1ae42138d14830b34041dd821d043e323468a8185035606ec0d681b91a2633d463681730b4a0744807847910820c541584185907e15d442481850e663d2c23982b51a1e0b9417a8d051986192c23f86589093341c10d83ba908311dc23a85791c6520fe23980410072343c15a8c8c87cb0fe420083e51a1d20f602c8076823f047c6644479808611d423c80931979047e2398479023e03c2419c83119de085c67048318452083c68a482f8412381a10cc82f0432379410b8df4843308b410c8eb6905f37ec75e82151dad16c62d8821d044a082c73945b18b62375c1038dee8b63083410f8dca86ab06442d88eb0819b008401380cc824b04941aa815308d2058a3b9c4bf0ee50d560a9835502c520ae1ff8c4c86ab054c03f41ed82d207b4774435386aa0d4a057c1c9015d208e7048e8b04563bda3e5c82311961f2c46386e31185208e461802b1a4e233c3e586e1118d1f2e3e58821805611a448747cb8056294446788cb0dbe230a249c093089601ac24947c18ad216443e787c10b6d0c5e25b8316818b09dc0624393874a0e4a03ac03100e903762b980dc890b1ac451a435189860d421eec68b0f950aae2b783dc8123083404842a7854e0aaa215c4c309090fc621583f08e07073c632434b84920d2a335c0a1194517be05085ee896312c401546418d6632fa2fdc53115ad153e28e8f6e87430e3c1d040f38a2603ca12bcbe704ae0eea29fc0430015127e1e38640815f019c05742a985523f5a0f6c5711df1024612e809103d9109e10f83ba875315cc6d443a38ae23f420a7c2a31fc502f639884b70bf501e605f838b029d00ae41d80790d5a2104015851d07521c84094882103e60eec1b5883f107a22f42f983750d8501fe28e853b13d613740af402b817a00ac371853e805701e401580bd10262dd4371888711b6231c642812b0cee22d45d987231e5222bc2de877709d622ec1bb860319061afc28f89190ca624847dd8cb500fe24421a0c4a312c901e6015814b017a01e4473834111e214a436f870311f10d0603c88e70dc602f2015c0790056239c2138079005619ac47880bd093e0d0443a885d0a5e0f5423a851d11ae1a9c01d88ed0a1a234428b80e302522024177870d0ca608fc2a7855a86831b7c47c402b8cd6109c411849f017a24141b6888710ca206c49080e3003200ac0788919099e236c7dd867701f63d1c329870b0e1a1bac3b1823f0ef60dd441588c7068222ec1b583a290570e14187830b09d606441698cda904720ac24f468f896e2e3a213c49f0a5e02f43488103104620bc41884dd084e1a3a418c82f0cd602f429f8904905f127c4118103004e00841d78b8b1ad20342411c49f0cd601e447884dd02ba07c403c88f9017a1b7c473466b8cd6127a40dc51f177d19ae05e869100f2009c01086e311ce13fc09b8d69075e2e3c25b80d102b5127e05e849f11421b8c44b449f80f2225405e884116061c8444c84cb11ae226c390889908b621bc356851d113a0f641ba8da31ede02a444843a98a520f5423a851d1ef502f603c80bd10650b561dd81f38a3a036a05ec0bd1456214205ec0bd03e6214403c88f111420b544958905093e0ea446d8cb3110e1574411449f83e601e4478885105aa27f449542d583e624140f980bd11422144443849f05aa236a24fc1f3017a2284428832719ca219216ac91902562e64391823f198a3b9c45d40bd83e6212441d885109b62ed416a815d0cd620c405e881b104220fc07d849f101a20f2415c51d177d0b5616a885090470cb443243e1898a32e43cf83e083e707cc428451189be108a0f9c83f108201e4419883b10aa208c22e851108520f447e484f11df61f143e38f29047e20840958f03198a13b4418882b03e620ba42ac0791066275c42a89238dc220ea19ec67f06791f6e28987da8fdf11743f749158ce212ba15cc19105723a5a40acec11d72086c737453f8dbe24aa03cc83b00f2205429f882091570f64241453f90f614a4199851d0d4e14fc09d86c711ae22ac40d48d787a219c43f4487b90f6214245ec42908b614645e080a9174521ee36f8854902b20ec03c88510dc621223dfc67109111c0e28e8bb68a7f14b428e86a71a9a04ea249c2a901a10f863e28800877f0eec2a6870281e731fc6d24079907601e4196881a80f73b9c1dd407987c222f4297807b01e6124c07d8079077e236c5da8c7709be248448885170f7e120a1dfc3e1117a01ec07d807901e61b841df8359047e1f1c29f8efa877f14bc491867f16a6135436388d680f721ec03d887b07c222f46598131003200ac0138021077e14fc773881507761f1c48a8cf7847e331203cc8870dc201e4446487b90820f8445e8a97110e1b84446867f18f614fc3028efb0f8a1e7c334878f10fe32e443d48bd8cd6136c5da8821115720c407d8a9709e1127e235849e87c333dc19988ab07c214a428e813b0d4e248c576888c87c30f846598aed110d0f861fa8f290f8a0f8403d853f10290f86099838101ee14fc1f0480188ba2002455c84119ee0f4445586a71f9214b444e833310de04ec1ac851d047e228444d87c7117933de08686e119ca1f744504ce5821a1f743708887108a32ca66dc30111760624457492387a23f244914cb387a2) (ReplayFast.packedGroup 6 0xe5c58942b18a3e3222155c4df0cfe1d0a064c10b07620322134c7e9101e09e2130cf1b1631097e2b681bd1df10946108821519cd093e18a81a084931974328417b806205ea0e0cbd517962f145ef8a3b0f162a9a048c20d04ba02440e082c483c329cc20b84bd098629da0e8c6af0d6215147bb41858ca60b1a04ac0951ac503361e9802b019a186c22b417f80ba165c13185b4812b0254753411f87d63daa07cc26f04ee3aaa074c24d01bb3d6c1dd40d1849e197c1dd40ab9afa06dc76a4095837a399a047c571145a17da03bc29f1a55018e0a98162807b0484043402384d60b12002c2610009001e2818c9c8003000467082f30002338417c80230002001c6704023998600f4683800119c21414281847304920d2c15a8d0f05ce0bec0eb81d91a0a0d7c68e8c6d1a26008c06e847f0802335c610403d9a0e00046708473191a0be417382fb1986341468e813d007901060c483ba807b03742c58d0e804711cc253849d0b16108a003c50309ea3f52000c0010082330a000ccc900c600f40038d130ada0004090802303ba021c1fc807719ea06c42cb8f6d02fd01de000812103ba021c00381850a0a129c255849d07be012420e82cb08d640340b2831502b5008e000812100c632c40118d1d007a001c689818502f2340404781bb008605fc3968f3f00ee33d40e683de80ef165c69140638046347401e80071a2600040c28179012a332409080631a0206ec0bf87370f7a023c0218479173e05cc1fc807719e9018e0008121030a018c0038d13040a12740ee8d3b010e1c5c1fc8c8d01560a5c1478d1919ea06c47e640ab8736034204ac00100463474031803d08e601246b683f90562001c689856d000234040dd817f0e6e02543de8cf5090e0734379408f849a1ae412840458092097a011c185040a00f40038d130ada03a439b87bd008a343c047802319e902560038d130b2e06c400080490e6e1ef43968f3f030a05e42398d011a4632c404a83e907f201da04ac5530b0611e41284023800e344c2cb81b10045023e0008049039a019c0e8808080ef15b40d88448808b11cc0224007800211cc20a8d0f0082330c00382f71a3a011623f84f080830004022811e800f00040f080071a22106c0e88086800f06140bc8f59030a08140008473082a343c02085771a0e03a439b86f50e6a0bb40bc80071f9618dc12a40079a1e08146588007191a091468a842f012a18c468c4007811a3492000c4a7093a31b403b80ab1a2200042bc857d1a2a343c20f842f07fe277a000c07718da00040d78cf50b4a05cc0038d010c6e18c43a3400181563444636808f19620164253850108a2001c680807703be0004019817f130e262c39a845f1931023e6368077000e34041888cf5035e00cc0bf872d1e7e15d439a808f01563444281850108ee11d423984a70c6e18c468a844f0be20aac4b985c10ff2343a055c0071a0218ec03bcd1318da00cc0de817f0e6e1ef439a86fb0ada001c68080771a2202ac3198d18815731b4019856d037a05fc39b87bd0b221cca03bc40300ee016402d8cb119ea071c5c6858f0b6d001e6368033030a08140dc817f0e5a1cdc3978f3f0f7a1d5c0038d110156346423182c519ea09641348d0b0e06344c2b68403090d02ae63680071a2200cc0dc817f0e5e1d5c39b87bd0e6a1e9c37d8185040a318423780ab1a26100c07c85bb0dc60b22055cc6d000e344401981b902fe1cd437d84730b3e02ac4208173002e33d402d807707f20ffc6f58d0e815731b40038d11006606e40bf8735011e0adc0c2817908e6129c24e8d1504a20aac687857d009e220c1f4400798da0adc00380ab1a2618bc63682b7000e02ac68984651a31001e6368033037205fc39a86fb056e06140bc883d1962001c12883e50c56124a003cc6d037200cc0bf87350df620f465880071a2618bc249cd1318da165468c4007837200cc0bf87350df620f465887370f7a15b400344498b2e16da000cc6d006605e42d98d01037205fc39a87370df61ef422485931a2615b4055883d000232c40f183e50926121c68c43e5830a08140bc8c8d04a218ac7e68d18815706140bc83e50cb20942000cc6d0b6634040dc80011305001e2db85970b2233d42498d18800316cc6808c6d037200cc0bf87350df620f46588593094e12742118f85006634040dc817f0e6a1bec1768185040a05e42398c8d04a229c403b800109e2330c00380e301551bce1548d188b2b00cc0dc817f0e5e1d5c3968f3f030a0814231849f19ea342c15287028b27340422484650c5e3462232c033037205fc39787570e5a3cfc0c2820508c633d40e785a5058a096413588b11961118e1328cca889313d424e853681f306e4019856d080620f42db85bb08c601dc00084650b2216542c984cf085203e437987a3089116ce2d98c6c8cb311cc1fc84010cb11cce23985b700460fe42008d1d1b42343a2d9c0330b66344c0de817f0e6e1bd42d98d13084e34540c2820509ea127429b86330f9e34622d9c4f5093a18ec29b417f830a08140bf457584b20a5c1478d191fd633d21f2c47307c90ac66908cc8830b15d468382b10ca60614281847309ea1af431686390c6e34646888d130b221a4c1728d051ffa3d2c3f085b307f20ff432cccad1a1d0ac668e82b10d72341c2bac3bb044e02d4646442789ea))))) (q (q (q (ReplayFast.packedGroup 6 0xdec2f18b1f165a22ac59842d782260e745b681c108f60d8c1b3855b163e194c1da82d708910ed657684f917990eb6363839d873a07044a1439d82260ed41d681c11e6a07fc1ce85e309d90eb61da81130382209c58b83ad178e1e8c27c83630e4616f42ad865308550eb60e08113104e237c46e83ac876b07041da89bf01f62a5c4e643b5813a044a1cec1c106c60d9c5f7885905dd044e0e08943076a044c0e0847b03c20e740e08f3507f607fc45c84ed952e2c7a1fdc1c116ea03341ba83fb162e33c445c43fb8382157417788a50ca6139c35f43b583820ed41fd8942876b1a2c1da86d50a16059c32443fb8382044c35c87e91ad20adc23d81e10a2e1fec1bd83fb17de04c41b38483180e102c21885e887f7038c23d81e101f60bbc7a38a970ca61bac5e684af0e65044e0e085170e62044c53b8a13025615043458b6d147a264c5348a6f07f610a427645418382044c3988a1314ee11ec0f08a470b460e1c0798a6907f7219c434845d08c229bc5c48a6282271cc40e0847b03c2044c1cec68b10260fec2a0837b11722c7c4c9835916660e7459843fb985a2bb459a41138e6207043e8811303fe22e43fc8b1682271cc40e086b316ea0334089837b1172229458b82ef06ea194c30886bf0b1a1902089c1c10fa2148479a80e308f6078423886d5094612cc339811305c6201c385833107ae11643af8f8d07f62cb42ae8c008fa31f8460747a38716178a398c1c108f6078428b873114ee21a443386c71ad2291c51e87a3075e29541b38a69101e25946c1864308b214cc3e387d1047e1d243588afb1441203e0e08a5506ce04c4433886914ee11ec0f0861b0c1e18545378ca907ca1f8e25783ba8f471a9c0e0886710d229dc23d81e11e22268435a87e306f2186c52a83bb14de04c41f28a688e631e8c1bd83af076e0ed40e087e90ff22fbc5e3813106ce0d64163823f0ca61de425787308ff3070407d87f9152e201c4c9861b11e623d422c8f188f471b1c3d187fb83821fa423d81e10d4e268430d802b0ff223745f78c0b1e2204c41b38c0706f20f941dd47f9838203ec54b88071852117461247e9985a1e2c60747a38d6604dc3d1895b0c3600ac35ac6b30d691f8e433886906c63c423f0c55d16690b8e28b87f505c60d423dec37f06fa2f1a11dc23b179d1e9e7178e5b08fe39923d1c3af111d1dce27b85f08edf1b6436b84b71a711cf65c783af096e2e2a1b0c3af026e0d8237dc0431aba02c20e0c32d0381150e05882548a031c1450641c18fe2070419084a6819b0f5406644a78ee619fc65541c18ede07041b58ee7133d11be30d802a83831dcc39e85431a4e31ec3348ee706f61814155832b00be070428b846f0a020afc20583cb0eee1de43a8823f0df61abc2e88a3903ce0a040c884a68df72934527446f94a6299c5bc8131015217a20e0cc5d038211bc3d182bf07961de411f85bd06b21bec5f547a3968a2d041f08b4288df038c7a380fb0dd62a5c3bd846f0e870afc1e541c198ba11ec0e08743168e2fb45b98bfe8e87038c07d8743152e2d423b9cced0c3600ac359867f06ea19a46ab861109f6283432047439e8e31f457d47359f820342399c77b0e6313ac1dd470981ee04ac07185170ff6050a03cc07908461c8a37fc6290d791bee28b8a3f17d20f641a846f392ca1d740fb84848d73059c2d9409d8a3a027235ac3751e2107566b481d483372f040cd8f028d6314642e886af0776028c1bc8c9283ab14740ea8caa875b0eb44478c8b0c991abe098836702891a3e1b583ba89b3057c26c466b87e6189a32fc01113f5141e283850906b519662e883ba8bef13dc28386c08ba304c437f45bb8bda31e22dbc457005513e607b838b1b490b8637384f709f23f1c16082e10ac916d6696835c8b671a3c398409d8d6604dc297809c8a9f0eec1bc854e8b6316c42d98e87045a37522d9c229045638122d8ce151d22089c77943538cd60d4a126cf5b049a25ea2d0c0e30725165e16086be8ad715ac53e45958b2a1b8c3708be48b2b2f8c36f8be08b2733445af456b8dc61b7c5b7446b88d606b40d7856a844308842c9821b043a382a2c9cebb1db508867468e7f0442376a104ccd90e11081e40a8209041e081a104c2091d09162e2ff8fc90dce014c3c78d9e8aeb016c2cb87e28ad735f41078d6e82ff15ac349817e8a8b23bc474846111d514f60e285a51981082640a82091cf1081e76082071da514161e983d5089e00aa106c20d0775140650c8a1d07c2286a253ca271485124e022841c891b2dac5788a8d1172287a243c5150ee511d630186710d7d11be5a78b51169a0f845a5446b88d63a641038e9e88d7086c1078e9688cb187c01581e4889330ac562842b14a9108e2918870883f118407942238b86092a10cc5071f8e092a106c219041a088c105882e8447083476282211bdd08361118225041a379a20bc2631d310bb635c86b50ca21c4215cc85b057107ee2d882ec813f07ec695809f02a9105628f848c85db0bb420a822b128110566e682131bc90fa62d085d087cb2f041cecf1710010e5e2df82c087270f64230891286830d0439f435f81ee132407942e185c219421a5c53d05550bb62d88e7d1d7a08446fd42c9857e26320ffc989162e0df458f413983fe17bc0fe81390a190ad61d28393056a0e441ce8b1a856b) (q (ReplayFast.packedGroup 6 0x7940af8dc283cb1ab409b83ab177e28346ff81e50d9e38221c7c5231b010b8609f823f0ef213aa16dc4fb0e0d0afe0958131163d09860f486e1001e28020f4c113001e2812097c0a904c1003e196800f022607a416d812f0fba1b8452982bf14cd04be089800f03d20b6c3ee8321025d0b6e1708a5702620d9c3ee83d705b50b863ee839a83d3003c08982e108de13b4190847b071e1f74773832b00be0dac3708a45091a3c0c0f4874289db1f74276446f8226003c17088450642044c00782e10fba1b8406f8b1485c31f741708a1514f211bc1908a4888df12f4095886b070e3c0c080872301e63b9c195823f0b72331402f42e185c20c8423742e186421f7445482e0825f1b8409744ed8dc2284225dc7110d7d11be2ae88e114560b8221ec0e309d9003e196800e884711941ea8f2300550fee05489ec87b708ac6e1430d859e0eea030c9a5057626ba007c11300c2003c5158321127a243c2348945126e24fc237813106ce1a942118ee706561de41dd87431261003e0308a2b0642044c186800f07b5037e3c580de875b0fec3c583ad13890fee2618517136a22ac4d8400f8e423b9c195868f001e0fea1edc9b70f16271a186c3210e420f6c613878b18110986130813e85c73bb474281b11d49037e29284c308e20bbc07d88090cf60e24171870b0e1a1bac3af83cd0ae61d8c1a185bd1a360c3406f830a87f726d425d897e87b727041d689e6825b038c28b812d172204fc38c86eb05fa20242808350825b2e1c5d383ad17590186089806107b61b840968a6707b6294c15fc38306ce04c428b8ee7065628cc15f8a1e87b704b452b8a7902620d9c1ebc66914d60f5c341878f14ca11847738499015228da1ebca6b06ce04c428b8a4906fa0f3e773832b146e288c15fc0a9057d04b609686e1073704b4190807b0986145c1b583cf02621e2c2418c0907ae0f641f28c03073630321e7c0e317e2168c613412d825a0c8409742bf857e17a21cdc5c909be0e6a097cee706563c1402f812f17da2d1c1c18359057e1c3a097c8090f160e2437585d916a104b6617813106ce1e2c1638c110ca61a0c3c7832507f50186089843d00c21b84431886508f619a4773837503d60cac5198a670c221afc50f836b0bfa1c4415f86e70ffe1e3c2528a6102de0c6c1ec82d11da1018608985e30879003e26180e30a4a145c23882ef01f6202433d8389075a0b8c385870d0dee1e241e6857307b61d8c1a1823f0616346c186814309de192c030859d025e04b4368800f0f76181c1e745e3826e1ab43348ee706da0dd419586bf0c22283402f85fd0dc20dac07185e3015204fc38c86eb05fa202458c88db0c9e2ffa2f1c36b180a2d9c40483890dd617663bd87428b4703ec40482e3100e1c342188f928b1b1a6435f443d826e1ab423d86691dce0db41ba832b0c221afc506805f0bfa0dac170886d14d61b9c054878f02de29d405a8e0085c33b9c334832b00be0dac1ba86bf0bfa17cc3088d570a2e038c261858d0b4614cc22c85b9015210f409f87190dd6202447182e1181916e622c866906ea1afc2fe86111aae247437382e10f1e2c2a2d1c0e306d61f1c3e4823f0dd604fc40480a9181116364958c5718221b9c1d6878f189d0e361c68383179515065de82bf16dd037e2ce80de8a0330241ec8c0285b70b6c53c44ed91720f14095851702861c6437585b8890b33dc391446f87120e0c4d841eb8d5a07aa16dcb3715da30ba0bdc40102f501be25c80b900dd037e32584c30a4a145c23885490caa1a8c3fe86d11eae176416d80df0f7111364e08f0312f1102e1d88e6887f730bc53c8c4f16e62dba1f5c10101a90eb607d880c863704dc1d58156824f0ddc7b4411382260c7c09341c185760a0a093c1c1137e049c1d68113063605740e0847112ee149c781810114a21c84655872513ee279433984bf1ef90eb609383750382213442884d686e73c0c1c383ea824f07041b983ad07f612f43538379024e0ed41dc840b11ba237c788440b8d4e1b5c1bc80cd1e22186c45288c912361fbc48f43b5873a0de435380cd1906180c30884f70a0214d43794127875a0de40e0812711ba237c5d486030c2213dc4dd81f50909049e1b981c1075a0fec5ba84bd0226145c0b184af0c0632ac30e82cb0ca618fc32184590a662be43e287c701c23ca42de81271e06337420d8b3107b22cb21d6c1c1137e0704089837307760dac1d68977025607fc78187231e5208fc3bb8cc50e860ca45b443ad87760dac0e08373075a12f41da88dd11be2c5c0958375073a301c308853501520f9467e8499181612cc3ae84590fbd0ed61dd8b7503820dcc1da812b1e060e1c3918f29047e1ddc66284eb17b90ed61b581c106ea2cc4054816319290eb60e08373181e2cd40958f030e4608fc6628c54873b198c2264373822607046b483b507f60dcc1bc8603073a0ca442d83ad06ce27321d6c1c1075a26b44e681310a2e26fc4f7898d0322102c2f484331d510dce1d78373198e112635a846f13410fee0e08a00876b35a40e0851707760dac4a583ad05ae0ed40988b210bd10ed60e089cc875b1ef45f7838517990e7619489ad057a263216bc9ad0576268a164c2c91345044e0e082d710ce21a41ce868b02261a9c28e89ff0e723bfa16bc4c3073a044c0e0851710260eb439087ad05ae) (ReplayFast.packedGroup 6 0xc5a0d4c3d303510c0e359836084bf00cc12f42498cfa0922174c51706a10b7e0358cfa8593013c4cd42bf88ce0fc2158c6e3001d00b6348802c84f31854307861b00561592130cc7b0c1e1854693802b0581091e3538f10847706dc123411f8ae634ca088c38d173503be2b68e3c81d71b7c007c111023e1c84486800f005a26fc4f789e5139a14640768ccf1286038426680c98abe1602007c00f09e2047c28d875b059208ec1d882610056146c2688671199e204407780eb0aa63c9c28580c884c3032c30f8469096908ee486811f145e057c01682bf04c227344bb811f09a2146c29b846900561d6c1648b6d020a11cc294802d13de213450289f70a321a9411d87150ba2050c1dd80e10c0609e4158866106460fa468b42c9801e13c408f80ed15fa0b24363802d14090b2608f8b0904c2047c6538721005a27bc4fb89ad13ca14643048cb90f4208fc09f858101520b544e6426186c611d4347423b9e520e3c24a833483ff04dc35983af12b6206c66940538852014a08fc11f01da04420f4cb750769053635983af12b6112208fc02d023e0c0c0a686e1005a07a4174800f09e22cd461683f50e4608fc33884af0591053617481e9023e003c01684f118be2ce461880f707020d9c1af814d01c2200c628846118b107a608f802d0606003c01684f1023e243433884af07760dac0f485130dc230c40ff859505760dfc098836b005a17a40548c5883ff316409884c90a2617441f2823f18b61f1c3b388b708c231420f4c02d140106a62a885610845047e007802d09e2047c11d8b6d019a06a443382d88353003c01684f10476047c5b680cd102607fc34581e90a261a9c36a837b05b222940d480e104c10b6634589650d4e3e2c38982df0a6908ee363811f823e096416c816104760ba600782e1921a13c216cc11f04b2059c35c823b801e00b427886a704ce26441bc823b07762c4442682d789ce18e42584261802e264433888031b3e10520ffc02d06c60d9c4798828823f003c01684f104c20b5c0ff89ad0d4e003c278811f06c6099a08fc8730d0a1a2425186a7001e00b42788b75057e3e2c08f8a471266284a08fc00f005a13c408f82e083ff07fc16c8b7501990b661bd82d885af00b46b489ac84c307a4007802d09e20f1c1e482d704c20ccc65584a30d121a144a186a71f16147c28982e10f0e06a2170c8a50f7d098616b800f005a13c41708b7511e623d413042e1921a2f3216bc00f005a13c46b488c911960b5c1bc882885b322cc4648cd283d300b40f48b3514ee003c27882e105b22db45f084f91e521ddc1c583cb005a003c27882d916da2f843458925124e0aec5dd851f0d4e180c4b287130d790b660168c0f03d22cd47818f290eee0e1c00784f1124a249c16c825909d62eec17483b919a50ba6016800f09e22494493837710510b860168925124e0d8c41442d9805a07a44928927001e13c45f08b7504c332ac6c1899083d31b1c01681e9185a0d9c6078d6917c20e144928927001e13c413083cb0ef208fc41483790593196462a4261805a35a45f0800f09e20aec48a83ba83d300b44928927001e13c41d78cd283a30f4c1ea85b682db0744310402d805a05b40f2c32d0fb905b60168111064203b40b081931dce0cac48684a700be0ef4343836b05ea3962088c00f09e1014e22d8afe805b003c016851d09e2199c3ad82690aa6014a07ac29d0c4d014e0c98fc900a6199c46b890f09b6266c34f86810de20bd43a940a19c121b3c6ff402d801e00b437084f1108e03d40c9402d801e00b427880ed014201e4088412f9f920f440c986670a3e1cac2c58b82814301e40508c2e805b003c278881b13ae214c016408990360222089c0a905c104460c980e10a260c84088813106ce160438c86eb02260df409783cf14d504be2648f468227064c47080f48223064c47b80f585ea1da2050cc570a32064c0708581047e1de438c86eb0e2a1d8c1b38a79064230447a3837d172e0f2c08881b306562dba044c6ad026e0dd4506802d8a5e147c09b84730d5a14340c98fc900a6199c26a83751a8603ac6cf85e11f121b9c044802d01420ba47b140df88c2061a03cc6a70a3e199c3e68192806f1144015400f81be00dc130800f00fe11a407a82bf03d225dc4d689cd13de27dc352807881eb098406f800f01ea01fc28e81f3059103d6007894301be098428e84d901be10f408980df001e10f4071826103e61a3c09783ba81bf098406f8d4d001e098439089430986003c28b89e5139a22ac4f740df84c23534130800f03e60eec590894304c207cc34780e3027e1c6417e8b03085500de13080df00fe11a439081e9001e079415f89e51096213c4e689f713de25dc352803681bf09846a681e9001e250c28b84c301be0b6409886a507060d642418715079a1dac0b680f485b3079400789cc806f0d9c28b8471071e00dc38a85d08227044c00788a71146284c58f878b01eb27cc1c186a502620d9c1ac87150ed60d1c2ee82c7068a192c38c82fd0686145c26184830ae6149432a85490ffa19e47ab86d105b2166407a871e8227003c0898c3114f62bb459c412f965a04bc59841e584c2003c0f284dd0a3a07cc4f582c98d1e0eec05a8b210d5a0dd436186391bea0ca416441e584c207cc1dd868f0a3a07a400783750c9a02d459086110cc6))) (q (ReplayFast.packedGroup 6 0xdac36f805f121a13c44f880e30fea02a47ca402d8176003c030802d0dc61b7c1dd80eb06da1b1c088859481d702ec1dd800f0dc60184096813f179603ac5e28131023e2f6c66287150e321d8c3758184827f02ec1dd800f0dc6018409f81f1023e0dfc5f641f180c213ac3bb87790ef61d8c11f86eb030a2fb42e88c04830b1a9c02f800f099e19dc07d88091e8e0c2c27880e105a6147c7c586711006105439583d107ce005c104413f81760eec00786df0dc60184088c111185e13ac3bc823f0ba2315a096c0bb00be01840168375121a13c407185b50b2a02ec1dd836b001e1b7c371806118220e1408989f081d701840758be2819b01840c240bb8562017c05d843d019902ee05d89ff06f204fc030800f113e1b7c59b86110d4e04b20eace6304e2392a0c2c0eb166d04fe15880bb06da1b1c02f8061001e1b7c2578c2f0ca619c41b38131058e13c2096c279193502ee00786e300be02ec075813106ce01840968c110c062644257818509e104b602f80bb0f16033648a84f08177017c00780610dc61b7c05d86a706f2099c278843d095e194c1778bed03aa2c5205dc00f0dbe1b8c02f8061185e304409380db0ca6147c17784f080bf0ac400786df025a07c402f836700c22dd44e5405f80be0ca409f405f827e0c7c0f8812d06d60d9c1b180bb00c2017c06683b5045d04b6096831f027d04b609f82b7065201844de8101001e19dc1c38f030e4a1bf418787b70e4608fc1b9813f01da04ac096814500c2003c278898b07f613040da83bb0fd612ba15bc061017625d2117c8ef0772091a0cbcb75166d02ee00786df056202ec6b481f081770ac405d414d832e1d04305411f86fa0e145e540bb83e2053409f8329027e0c7c030800f040a0b44117836b027e00b415b81030a5e1a9c42d80b5192237d46ef8dbf05ea0bdc17282f3024236d46fe8df31b9a34fc349811f035e37e46fb88af115a0b0c2be80bb1a6e10446c18cd90c850ade03083fa850708144a5422f857626aa0a6c2b1027e0c7c0a6419b99021dfc65c414d829a04fc03081f1137a0eec0308603065203b41bc84af10b626ac030819b06ce272a0cdc06103360e14329812d001e0f2c3bc823f0b7a272c4c584f113da1abc0c884c1090210d475441f383220c1a0a6c137029a07c60308a0283ab304446c834483370af44c5413f801e1b7c1588061027e075453c8a3314220dac09581f116da29140cd8a6683e3018409f8a110d4e04ac0ea8a3303e228ec345881319360aec1c5899314a6181453681e7050504fe00786df00c207cc158813f045e018453c8d6900c229140308a5314760df42758779047e1744533413f80c20ac409f422f83aa0eea0f9c2b10d8e29e20f8c1d500c228cc5228a3b14220dac15d837283ab003c36f800f03aa07c40f986e30d4e0184431886514a608bc64d86150c1e32a4257422f86ce01840168a451e062b6439182b7047e0cc43588a6683e7018400786e314f107c615881d500c2052c0f48a7883ab018400786e314f228440ea8061001e1b8c52983670d8e291433b8d691476180c3538863005a0de43ea84af0c22299c0f086530cc609e40f8863f0b5e1a54402880b047e1d243588afb143d07c6167833083ab003c3718061142204fe35c8a7880c3003c36f8060825b145c278409d88d201fa030c061025a027409f814b00fe11643c284f10a3a1c845288cab0ce626a41dd868f025607544dc819b13d1075628b800f098211c409581d5178202a421487150e363ca43cd8f0308720f644da41d58a4e26dc4ef8f0302023d9a096c78509e2003c260847100c204fc0a589cf0e422bb403f89e7128a11a44fc83ed063e149c0a5800f1ea211341f589c0813b04fc0a5807f0d161a9c28e8c710cb50186030831f00c213741ba86ad027e04ac0a5851d0a5207cc4f586c3077602d4234862b0c720cd401589651342135c254835302e23d6a030c375027e052c0af878509e21ab428e873f0a761b0c25181f3025a31c404e806103e104fe075813e832b32a438886bc827f065418e813f09ba35344b481310f0a13c428b89eb08b214743908a51135225b44b8896f07760f642148cc501522e8209fc13f06860754117434382620d9c3c2834309e108be09f83670f0a13c428b800f09821c84117878b075a26da117ca510e421a9c28e8935127624fc4d4893d07760f6422d8bc30576079c78a8da30f3a194c3a786bd0be608ba09fc78509e21a9c49b896901c600ec4d882ef1012194c386855b047e0d8c1bc8995027d0d0e528802b0d4e14743638c9b00fe1854307862b0d7a194c163885719510c761ac81950f0a13c44e789450f16270439089e716e60c744c74195868e2dd41a38343032a25e21a1c347068604b65ba81f307761a3c096837506da2e440af8c94868f0d440f9834686a30d4426e8d4d06b227ac356851d03e62944066868f01a60dd426b86c302e605d44498639117d0d666a6897886a307cc04e81f18d1e1ab428e837506da1b0c0af807f0c72395204ec1f3077614741a8809d02be01fc66681f1068212742948a510c660d4c5884351868607cc096c3750d1e0eec3c2872102de02d45c8812d14ea38021a3c3bb00c20aec4b3882d068b0ebc22443438f0a13c219ac9f1090a1132191c67104d100fe01f83a8823f00fc08f43178956) (q (ReplayFast.packedGroup 6 0x1afc0058307032e0622183c0d104ae03d411bc0971ee2078a0c4c35304a6191c28e86c30d4e11a4356800b0bce0c6431385a70312083411b8307154106260c485ec86a71afc334835286b32bbc54443538d7e0d4400583470c1e186c30a8123805632a208cc123023212e21a3d01d068e1b8c3708aea868f2b9c36f8ae884a70d44129834700150d460b8817501a10d1e30f802b0c26167c65486be86872a3c54486e315190cd61f08ae0863f2b245698acb159e3204566431d82ea17ac2cb4253857a172c0dd86a70d861474129431981a217ac39a431782e21b9c16082e70ca10c3e0688257053a025c185cf7100450af64a9894d057a252211bc04d046e02c4049825c860f2aa436f8aaa85e72a3c36f8a908377257c4b086df12a506b60dd81ad036a3a1a0ddce6703763a9a0cbc171032d0bbe2ca8bd6846f08dc7d942ed87ba02b20a7c0d3171e053a12ec25d1c3a096c70d425d84ba105a170cb5716b62d545af8c8116b103d62f585a701e90b6602383de85a7009c05842c995ba2b2c3718ada858b13fc49589050dbe249a0a6c59b029909ae1d98c6283f3026c0fc425392be254c371895c841b094c106400b9f42002a0dfc1bf03663a9a10fc4010f8107b6250869e823f169434e811e8097169418b831906421032005c00b0356012c0f6826b1d3e3eac76a86430836087c043426b83da019c12b80430096002c0d58081043f048472a41ed809635f40258ed901a239dc00581af1d3e06f476a82c51d9e1b3c0d58257012e02c40088ff918c62582025c04b161e095a0dcc08703720b4a025c0d104ae025c7b8804a830b019c0218184837304846a8404b8016012c74581b91b1d012e025864282fb05f46ac81bf1d0d05f60dd81b91b15012e025800b0046095c068863f059207b47448e831c3217542b7826b058a3a041e3817c83db095c31f800b004606ac068809703720b146c286cf078e02c42d280111ff206945b68ad48097002c01181ab01a238d431f402396e206e40d68d628017095c011800b1afa0076021801d01a1002e01180d104ae025c0058f711b1d002e01180d104ae025c0058205016200bc021804f1ab236340f685d50ae2012a005c3bb0016010c6ac821f1b190b4e0908e3e858b0a6438142b788f231ca131c3d30b6d07e614d8cba804718fc12b80230c8507be2178ed080470adc05a805b0592034410280051cee3b6401981ed0e5a3cfc6948fe71c3e09ec76781ef1ca9001610281f9000a008c7158e8b04c60b14019837103d9008e231873b1e7e1cbc3aa83a3004638620fccef71d12118c01981f903d9001610280051d063a2c2b785d51e7a118a002c20501a200cc0f6872d0e5e3cfc3ab8463000a3b8c0f78e6285870b0c73342b7856e02d2161ce9f043e3aa215bc205056e0b0c1698e9f1cce3aa47558e1b07460dc401142d3840a0b2406882d304b20a6416c8e771d123a0c7458e810baa15bc1e38f4885b3096401981ed0e5e1d5c1628ed7174a3b62169c0d10b4a0694008801c858708140688e351d3e399c7548eab07461cbc3ab849f1d4239140f7c29f012e054c0f742b7840a073c7338ea9174a3aaa032c04300c904e65e786ad02710ac614585eb03e108be201823a83e308cc78641978b1211920a4c5a70bd6112c0a781491026189a0c7c12102cd06160328085081e106432b413f8b0a090c3e1412d8b062e02094c94d12b218244b0411f8d2e357a089c3b70c3a1dba01fc64b007d04460888ab9158e0e24556411195762b541ca8aae81ef044407b8a9f06fa2a72088cabb15420e4455740f786fe0e1455640eb8a3a2ee2070c96b134e02fc4ea40cd92b202fc4a640c99b66371423f8dc88177370c10e8e3e80c339841ed8e3e80bf003c05489d280773a2c70482111d8d00b64c0807313a1003e05d868f0562017c01680f7025602ec030803b001e1a9c34583bb0daa0dec1d98da50e463ca411f8777198a13ac5ed400f805a04ac05d805f001e018436f83bb019230bc1fa81110e45032602f802d01ee03aa01dc06100be00b401d843d09e20324066867101c2236408f40e1805a00ec78183870e4a1bac37e8184819b147c353806100be0434016814b02c2003c26783a50772183472c86d501c20bdc7bc40c980be00b421e82e08077017c01680f7001e018436f80eb019204fc5f1402d85620334353803b195e0184016889f019a00ec02f8b1502262c743c584f10ce2047e35388731f16128c34486850911044e030802d019a1b240cb803a819b0ac401680cc80770ac4089802d0176017c00780611602228444f8b0d06d61b7c59b881305b22c742788b2f06fe00ea089c02d0176017c00780610dc60eec5868b1506d604fc1c2890d09e22cbc01dc0e3022500b605d805f021a0184007802d0dc61b7c1dd836b023e042c1d8840b09f604a4285803b125224ac4ff818f09e20b1c329872b0d8204b40ca418f93fe19c41338f8b0e561594096c68d033a2f6208fc02d1ad2032605d83bb001e1b7c371805f099e01847a189291256304407d80eb185e04c43c5837d09e2147c338811f059a27c428c85d101921c5438c80e10ec61bac2fc84d306160c3c54984a305a6063c038830103c6170c2e382ed0496196a08fc0bb07760dac00786df0dc601842a083cb0ef2044611f8cc513e103ae00780bb0776) (ReplayFast.packedGroup 6 0x24b474c80911f06386a058c0051ac6016c005800f00ca06ac0ec82c28147131420f400580b600147d08256812f0f644e84005800a3e84027c05b00ca08dc068400580ca076402d801d00b6019405a80c301a2025c2e685cb0146002c0078351035620ec4e889d913b61b7411186c30162277428f804f13a613c40ac83d913aa3b4430d80048187019402d80b5040a034404b800b001e35f46c68d590ae206ac514802f0161016e02d8ea900ca0b3c1dd833703a60bca02ec2410d75016e0868065059a0b3c19b833900b63bcc02e830901860baa02ec1d31c0e0b3c1dd82cd03563a241d1803903ba36341758575060e100c3198eee80b701941678339066e01740e9805a824b09ec6c2405b86120eec0d5882303ba016a02ec33700ca04340e982cf07760b340d585b107460774115805d0c6607bc2018575006600c46e7405d870601741d18823060e17540a68c530d92049219cc33700ca074c12a433780ca077e16780b4824b1a44177410d83be0192061c125069901d6046816702c604340a580c300e904960928e608187030c38086f885d7269c007894c84f704946aa405b8456016c13d837306fd08ae6ac822b1a81097612e88be803b007412b42c985d61e92161ce9f1d520b0c1648e66861725941c241b38d7e198c13c406580ca0c2c0d9427b8baa1b3c13d814c859300cc3ac400584ae013c00241b38592002a055c0ab036a06cc6c5430b9f42019412b80d1012e0cdc1858e9e866f019412b80d1012e3dc40cbc023032e39da136c11b02cd056e1d28de080cb1afc17d86bf04da05d4032815b04c20d0c164c00f1301056e19b806584da01941c383390592003c1c8815b13a50b261c381750d7e0984164839102b7056c31e43878c62026219cc33907220e1a19cc06506720e4631d809886730d1c007863d05c2056e0c48fbf07221fcc0ad81af1d1210cc6e7415b9b1a10cc6a041038206056a19bc6bf0cd20e12170cc41187a1b7461f426f93b6277436e89d884db01940b4cfa104a901960328233016901960328c690d7d01961df81690c6618c430282d100ca12c4307861b0c2a09b42cb8025002e02c2136c4b119061afc28f865318ce09b402180b1004a32a2136c09508420d0c00782e080cb242403240e189be109419c866a813302540c7839a80cb0efc0b48631068e0e141778705001e025402180650df63f2c058826f13c2006c04c81b11a4214e470d815501c105a613683bf05a20f0c31d8c7b040a1afc3338c6702d2010c1b380b1066e026435585f0878709b41c3c58d0c7909b61df82d104da18f41c386bf0786119c015866f078d0f0e1028c830d7e147c63386fb02d10e1e1778387070909b6168863b0a0a09b41e185c5078f320c353896509ee17c43ae8781004a02c21e1c9650af6151a136c26d05dd0efe16580b4876f169c52f83b703490ef6148828d1c850ede00d88130fad0ec60218b7687230e446c443ad875a0ec21c8ce85035e3a9213eceeb1d4609f4711434d9dee3aa413d8ee081df03bc75241f783ee3bd4713827f1dbd08ee1a68d8e843f01ac7ba4169812a087c0b48ee91dd62e946c34169812a05a42bb87370dea0e441db8ef3080208ea1dbc35f1e123b1a1d8c4031b0d0eb61fe83ff1b150a9e2d385eb051618cc0d59011034a0a9c189801b0fae204c2838fcf0c4d0ea671381b11c310e966e781b11c090e8e2b4856d1d110d861b08ef2873738fc72281b11cbd09be7368e6704de3862139c27f04e63b1a111c57b04450e5676182751dbd0e466c68d8f0f9e362a10fce891d163a1c6ac821f1d050e3659d8b3f0dc22cf219bc6bf0cca074407c8337119a231437088c0871313f42818a7f201a403c0338085020a10643764387812a0d9c07c4337866e165a1c2c56b0b250af615e8de0861f38246f082711bcd09b607c81d584da04940ea418983123bbc1878e0683ef07dc0de8d8f1a9609fc6c241f79d16386413f8e80836f1f4c0d081a303ee33f42a58fa4812b06dc04a43839c5236bc1158e1886ff3a04770837d845637fa183c2bd060e08ac77b827d1c510dde3698cfd0bd90dce092806086e333b42dd43619d0e084c76141b786c206c40db8d5884773bdc7798e891d8a3634754856d04750dae2b681bd0786097a1a6cd71069a352a1b0ce871b1606bc75341d583aa3912136c36b06c23aac1368ec686d73afc77182711d41001e003852d18c61b642518c6a86cf22042338d34819f32840678b0686c309ec13a8e9886bf17542fa87cf0ae23a1a1a9c4570a2211b219bc6e70b5a0fcc18fc3f708d90c3e2188ee8860f3a2c13e8e1885e737841158e66857b382413e8dae84ab09541df41ef9d0a08ac7014189993e10cc2178e00818b0c442d2900f1c52363402c8443018903e607c8eab1d3209dc70d40f9831203e41388e2a83133b1c13e8e1c81df3bc413e8e2480170d4c28e86c30d4e1ab435f818900161c840f7864708d20bec76a80d104ae39dc18c830701ea0a8c2c382590df63a7c70f8ed11afa100407741ef801606241a9851d0d861aa476b83510c5e15ec19b8ed307a207bc43f425382c239520cbc1af1af9048e09186be831324241a9851d0d861aa435382530d7e002c323872108d2062432983510c0a0af423281970cda0c3c179831e83130d4c129864708d2147436186a90d4e)))) (q (q (ReplayFast.packedGroup 6 0x18c1778043057609ba031c0d7055a001404186030776018c588404d809a02ca06dc347001e02a417040d7800a0074068c17101870b5c05cc26f001e0d1a058ce9904ca3b1a042cc3908b6310a032c00504ba0abc032408384ba0abc1774069810611b40348456803b007404240af83da16b2049c00104a2325a00ec005003a0b3404982cf077602c405781d500b902c600e82cf000a024c16680f900ba0eec00e80af865e059c01c405d85de017416b40998b5a0b02049c1df0039023e6c18964810b01c400240758c060012038c04f01d101ae7438e0504223b0a01ece811d7e08446ff40399792370a00ec01d007a00e4035824c80df0e147f685c916ba2d5c2308b5480db01b41dd406b800a17f430185ff1f520eec7db806b18f60e34021806d85762602035c3850eba0c2a032c9651b06017646288c10dc62322021ce9f1d6e09c476c4039800a007402086350a0a008c01e85fd0c0600e41dd825d1eb6010c7db80b7010a17242e082ef0d0a259201ec01d007a093402bc005009f180c05a404b8b7e0e5c5bd4041835a3a7c7d58ed48047065c0118e9e807b001400e82af0073180c1dd8f5b01261dc40cb846b1ccd00ce30182d0805f0b045bd401d800a007400540218752386a00ec0050c6e0262005c981104a262c37082d7131d002600286390c6e0254171800b088600241cd812102ca021c089848b13f21b844fa400b9d563bd40d88e8a8013001431b809513aa104c01e839a800f05f473b8d7d037a3b52002c0050016070c004802f0c3a001400383190066191c00e81490e7a0ed4176400b800a00242d381730016186c30781228017001400480070b4e002c0078039041a0a740d28021063a09ba01cc0050012169c00e829d00b900ce00281cf000a00240038173006618741db80d10afe06ca019c0090c5e00142d38173003a0a7407a900b1f9e008427b8b92803b001c7d080d08013001c002863f0012083412b81c50afe0074017c0070016003c484826e80130014003863f039e00240178005000e18fc2bd801d9c6a07442d281730c463e0464d82991691002600280070c7e073c003863f0af6001400e802f000a001c005800f0c7e38d40e885a502e602d40fa856513b2277435f865d001100be003863f000a03440e2804d0afe00bc16985a502e6188c64d865f1ff100be003863f000a03440e280e502e616942bf87470c8600bc025853c805f001c31f800501a215fc2d2800b001e05cc0e889d913ba0104004c6dd13b5001e00381c70009001e003800500660a1400482b1054e169c05783b701ea0aa43198e07034a36342208e291f9e015c036802f0a1201d40aa4009800e3bdc002803303163a246978d31050a0b441028233021a3bcc31e8591016236340328067201e00242d585a9005e042c082806f00261064101808702320cfa017c1631cc1001e0028033050a001c15385a7076e0e140d280210639001e0358033000a0a1401780710072001c0fc88b101ae026c2aa85ab0b52080c1d3833f026e059c08d83130a060d6a003c071007200cc0028285009e33fc00d8006809f01c401c803304660434002818b050a0bac061831503ed00e60198233021a001414287d3194206840d1801100da00142a5800d0c7a401406d84f509ee3ee405c845706a611b42708330805f00cc0358005050a019401781f9116215541b68c8e805f01ac0198233021a0814002818b050a00bc8078038805f01ac0198233021a019431e8205000a062c14285550b5616a40cf804f020a004c017804904061eac0b18e3f1cc6370c72d85d5086a023a082c085010210640828bab0d86401427a86ec809f01ac0198233021a0814002818b007335046ac8d8f1b1600e40278736807300e40358205033101960028033050a0034650900d0342068c0db8c751b1e31cc6a5806d0b5231ac032827f1b0a09b41e0410d800a00cc14281730b4a0c4431d900b03a200442bd8b931f7206244ab80cf801e274a062cd891b1e352c2218129001e2752035c00500660a141684033806605a2020cb9304961dcc2cb4033800a071c02080b51d8a09047448205000a0b2c03586310b4e02bc3198ef3034a3634777805704be00cc0de84030fed01ae16582411d1208146978d31000a3bdc0358ef30c7a16440588d8d14fe0ec4807900d020a106405c40b1837a0dac348838506160246345885a80d718ec0628eee808300140e38041000a0a442d3805d8cbe069202dc00f1291010600281c7008218f4002805b051e01ac04982d106ce328463780cf00ba042c04882eb018602c477a81bd1d15030e686838481630c541ca81bd1cda09d47404091800a0a3c10f852b116205cc15b8d711b1e02e4032827502490196177869b0d7d016e020863d000a02d412082cb00b629fc1d8900f201a010c1c481050832401436184f50171016e002805b0cbe001e002824f000d016e32f820500b606840d2858f05d6019477a8e8b06d606f4348838480cb08140328e271c3206f45d2406584e609dc18a8ebe80b708ec6c7874d009f1bd41af4041961e0eec00281cb0596007632f900a800b016c0328005003a075c12b401d800a019400e81d7009d007602d8065000a076c00e4005800a3aa402d8e9f00ca02c40f180911bc20894020409180b6019405881e3009a00147548e9f0356) (q (ReplayFast.packedGroup 6 0x2d400980050c0600741688013000a00740048011201606942d380068023180c008801b00c6045c0744013800a180c05a8009038e172c00286030012004c32281c3064a02b407440138b96001430183bb001205cc2ff801d0c5601a42d581c301d202cc54d81170bde00840098fb906a500760048173000a01dc00e8009009a07240258173000a011453f83b109c20c9c31c8769001a124a022c01d000a013409f800903920a440e88285009605cc31c82cb0bfe17f43b483bb008a01940498049010e137c20e85ab0e5101360268005003a091405a404d801200741488285051a012c0b980050c720b3416583bb00ee0ef47f7807d0ed20134278407d80d6159c01b803d007606f420186cf1c32279c221841313f101362ff818d1e760c84334805105ce0134593835700be044200ec005001205cc00e807781721874036c1d1011d00760028603016a0014004832b003a01b40e885fd0c060eec0b985ff0dce01d40598a9b0092021c334878e80eb0cb416c406d80ce0a7481183270e2e0b64074401d803a0cac02580078c8a07440048173000a180c0478fef000e3cec1908669001a17dc1a9401d8656012c0048173000a177c2d3862b0c3a00747f780070b0a02c2034c64503a217fc2fe812f00d21ca425084df195a0d4a025c00902e6001431481d100de001431481d1001216940b9871113fe00240b980050c5207442bc85fd009613cc2d2871108ee01b408f406f811e02e2036c1cf001101a616085f6808f011c61e4049864e0122032cce9095a342202bc09112c9012603384e3034d00de01b8d40808f0214230845d1869010e0e18f5a8017070c004c057000a0024316804301d201d40054043800a1614021804700d2075c021c00b000a002431584b10c361874314862d0bbe010c02481e301d22094032814f061218043ae40658016002430e897d0c36261c4c580050c5618a431680651f1e16d40368f6512c50196102898500c9012600280090c5a18ac00584b10c3618742ef81710b0a1d747c0806f029e0fbc02482ea80df002c00480050c5a187430182eb00de097203ac07500df177c30e81fd02ea18ac2588615073a1c42034c603031901967698e251dda1e0c7524027804e2212024ce451caa096c72540418092107201bcd7104223562005c0050c06002c00280090c5a0c240208009006e001431585df0c5201a407083bb00160c24032862d00860cac0b8876906b20cb40078a1716ae2d545ae85a116b501a60028009006e0eec005830900ca18b417780e701b637d46f0825b1bcd01963168629008618ac2ef80e91cf6081c0f1838501c204b41d68b5516ca1b845b14037800a180c004800b054600143168037008301042c280648083047407440378012187c0158619000a00dc00280090c5a18a402181e31fdd002e00286030082001400580090c5a02e40318013022e09741754065808e0192020c00b000a0024315801d0c3200de0b885850496119405c82e7049100be0b380aa804f003c481401d87a60f5401b400b80160cac05c400b80120014314862d0082180c00e800b0c3e00ac013400b8776010411e8a9b01663ec401083590d6e003c1108b570152002a013c0050bfe177c0ba83850dce18ac31482a10c3e1864160802f0d3e13ec25284e306b2055c0b0800f1fbe397200ec005001218a431680410c060eec315820704ba0e3430f8fed1fbd0026002801d001205d404786031342009c1ea8263053e045a02ac08b03a217940ba875d1f0e33f411a4023850e2682010c5e50271002601081ab003a00140048239004624b405c80630026011c02a811704b20cbc0b38dc31aaa397c722817b1cb5008601080230012007400282390b0a063402380431fdd008600286390a0a002401180830171002e6fa8de102fe36ba004c023000a007430183bb0012002c01080050c06078c29f832f0c8a17fc2f2817500d21ab40c7806f0136045c14f80770352041c06380cb00fa11b203bc0bb04a501be0e886e700de0b0434f878f0d8212845c2846c80df16b4207831e80d305d41598201046201dc009802700d21b9c20780990f1d008600480230016001400e81e30c0614fc1dd80db031e370a005c023001201047f74009800a180c2ff8023003a17940ba8639011601bc3b48009059a07c42f7811708a6004c7a781dd0b9e031417582bd01de20ac13e4009800a008c30182d100160074002808b00120082037c08b0c060eec2f2806f059a07c402e80db057901be30183bb070a025429f80db02b5008e0028023003a18d4282806f0b9602e2037c2390af217940ba818d0026139405c85bf03d61592011c0b90046007403780050c6e17242e581b88167339c68f821d192d008e00e80b90166008c037c5c9000a18d42e581750ed23fb45ab806f195a2d6c71b8b54816718dc00240ab8f4e13c2031c5850c060cac0c640438156018c74f401d803a010c002860307760cb40b38b1081631c441258316803b00740e9801d000a090c02185850c6e063400c80838b0a05c42fe86690dce0b9c34f84a10b5a1c44125824880cb075c0c64063815606fc6b1404d9b6e380423f8e0a8087001400e80d700c6019402681710c0625941dd8d83008600ac3e580cb02c62c42032c06301ae0744032404380860c3c10580b080c7001430183bb01ae) (ReplayFast.packedGroup 6 0x3c4048bf481331a9c04240338066292a008c0bd00220d72036c45b00d9025e0e68184812b073c08f40938016091a048c00b09ad012e22d804a8117002c30840858016099a041c00b060101f62b181a880ef1aa41244071803e156a02bc00b02d500ce1b48004801700cc00f800b12b900ce00f800b001e2762005c3750016003c37180770066015c5628aad0cd20cb419582ab00e228245438abf0a1e037c55e405780ae0cb403e405780ae01f60058073801e0176371895e80af0dd4005800f00ee00cc03986a706f20eec1b18669065631ec1558d2700e233ac287860500ae01740f3807d0576003c1e587770efa1d442e982810a6606442fd8a8a80fb2acc55883e1156901765038aa5153a2a8c06f8a84806701dc35383790776002c371800f06ea2db4363868b1936017454189930c0a2b14554803302660e040e08ae080ef002c3708075801e2582039c37b116603da02bc4bd0992282a019ca990043079c554400b92a60dd400d81310016015c019800b8042007c0b181310a260de44cb837506c6002c29686a700be02d40a28c870e2a3ca44b58baf00e6147c4c8836f162236f416b862d03ce230436d88d280e713c43848938801704c4010851306f2265c1ba801f06c6017c0a287151e5225ac005806f864202e202ec3750cfe0c84655400b975e002c2048a4080430dd400d8021026200cc02bc0ed0a260d8c1bc899700be051411f87c7008a337c41b883b13a612f424c83e508b227544c9861b057e1a146c185c10c790116289805713a614cc01ac46113a100ce00f832d017100861ba801b06f2265c1ba801f006601140b3805f016a27746b48021006a36f45888dc703ce0172022c03306f2265c1ba801f0656059c4ee8109008a0b4458840338dba276c49c86c9099204c42898379132e007c1b1806f006608fc3e388b713a60f9423082eb13aa1d9c4f1407185ea064a019c1310a2600ca037c6a50262144c1cc876d0e3a00ce0a187e700650196443800f1209018e5fd800f156d015e25e8ffe809305dc0ba830311c901167c78370806700cc278404380861894015403382621f6a010cf8f013e12dc1bb401f8042007c0078cd48043015c3538721009213c4102801f06ea015c3908045004202a428c8a51001e0d8c031814b025600cc26e89eb016a116403281450e2a1c6c794879b00de025c78a406f982e2ebc5fb4063801e24e46a68018808b008400f800f00ae0d8c1ba86a70e42012427889c300c62742010c05714a200ac00f800f06c6008461d874b0d4e0dd43908c3f182a012461984cb026213c41f6847100de194c337866304f2326c5fa82c7008a296c6a68b2280df015c528802b00421a9c28e86bd0e5617fc172820880db0f6425f83ed0335012e1ec8515009500ce294851d0d4e04ec528849100da12742518025005225942168fa6803f0de405a8033029601fc1dd837500ae2944032801f07720ad406980cd134236c47c786330c562ca4710401f8066015c528814b00fe0dd4294851d0d4e04ec32d861d0c72007c047406586f2015c353868b16da0f740328c9a806700cc39f849d06ea015c35383790a5214741a0834f094614ec05a806586f20eec02b86a70a3a31c431980650d7901b6353851d0922128c4b28cab0c2a183c4ff81948067015c28e86a700da00cc63d86690dfd01b64a3895300ae05741bc83bb06ea0d8c36386a714a21c846b480f7009224bc4af84f1129e2564009894d122e19dc23880fb0a460fb415d83cb0e921e22024c4d10ce20122032c2ff03f5015e02b81e500ae01943908d4d001e0d8c51583790d8a265c067893909e2006c031801280d301cc1cf8f0b0229002625f800880cb258402b8065065a24ba032c0570e42255c00984cd121e11a44ac852506421b14195894f09e2252433d80fb08e20f64039849a80af06ec00789dd13a6015c2788ca713aa266422c836306f219c41dd80a9196d015e3908013001e274c28c847107b201946a68019013a04ac4ea837506f2006c02b83ba80cb003c4e98721002624e41b1837506f2006c1dd80638262013202bc6a50152013e22d838f0f2a3c52026c3d901c60ba478d814680970fb43f240499e4e09a2022c527020219dc06a8bae80870ecc0b6403385ee3b72017c6870015008647e800f10f90076592800f1501006e4e1800f12a100664b5800f128d004e4e8800f12a9002e0058b2b17f9002e1d0800a80230c2409a400b960a2c4a004c5150609001e6a78d4703623512002c007000a002c004828f0c060b4400581c70011002e004800b000e0aa4008805701720024005800700220c846504011800a013c00480070536002c15480e90022067413580050026006403182c4802700240b9800513fe1c42008c005000e002414d80e90b0a05cc152800b198215640b682f905f602e400286031e761054196802e801700240038005001601c43018b9c800f0024003801d000a00440e4803280230024003801d02e600140098011201e15642d3806e802700240038067003a0014008900d064e01d438b8d3b01d2180c08b401180120734003c011000a17f42ff8007003a002400980570171004e2d3901113fe2bca008c0050c0602d4003800902e600140618007001205cc00280b900da001c05c80050c060eec00e800905da010a003c0050c06))) (q (q (ReplayFast.packedGroup 6 0x1afc16d80770c6e18b406580af12a60a141b28f63011e2b02026c0d5161e03544a9836501463e745ba804c81470cb40b38dba813b0b344c0408d8016001203ac0a300ea08b41148dd080eb0df4740406182c60182036c16700c1000e043802d0005016600489dc80a71874027c00900ea2772011c61d0046095200fc01f01d501360048960806324e4007892e80130024018800f0dc22572018c8370d92002405c800b065a19a4195807b011600143b486bf0bee26042fe89d3019e1e3c01a8087005a03e40b78d9908da18d431c862b0d3e366c6bf8d9d0942086c0da86cf08ae356c6b382df1b21002608e89d3106a20dc0048691003e14c4055890f0e4203c43b486e508b211a44e8865309e203e440b881913aa12fc2438da308e21c043d487af0f3e1e440298cb9080e016404686cd0c1200c437480c101fa1d82004c51d02361c84004893913b61d944a9801900fe027422c89d501da274c21489d107da04ac28c84cb0cea20d429280ab09e203e4238806d0d960d243da8775009e03f407f878d0f2a02a405280a70dde10143f68436801304744ed89530cea1c8400980090a9e0b5400d81310d42274c28c8837011604a4278847101c62c643d4838f13aa11a406940098e42004c4e98953106e147400f8b0f00be01342f985fd025a0da44e1890d0c9a13c465680f90ca6031407180091b722bd44ea82f108b23ccc04e861707ee0452096c5ff12a6017c5878721003e04a465680f91c0104a63908322809b254c4e987210026147400f86bf0d861ab400d83690262013433884f0815720e4007881e807b00f46f4820f1ba100ee01d80ab042a083c6ec41059bb208a470440a39d1e383c1138ee080d701ac05182150209049e70b8ef7044e3a52092cdad1b56083c6d74105841e375205dc0bb06c1028e0518dec817f10a422e838b017e04140a884e9092e111a025c5f3009502de05b87168013133400440af8d0202ba091c00b0d7d047e26d801f13d619a403d80f10d7e2c3c31c80b2823b003c08d881d0cd203c208dc6df0233003c4af40f189b6007c05a86bf0ffe1aa4065408381e2020a08bc1b11ac900b60168938800320cc0008d2f0426339a08ac44f08aa054c28341139d5e3a3c0d78d968223115422984a11e3d043e5698015189500461d78010821b2fec00a8aae8213276400a8952820f159c1438e0c820b3ca43e287270e8a20042478a2481f313c44e883d913a500d601a89d881ef181402540f59836003c56140e181c20d72008c205002102de10280b681df08142eb40e9840a0602073c1e907750396102836e81c3081469640df840a2f3a06ec2051f1d036e1028f3a81af08140c640d585960eea004c45b07b2145423880091e2a1e543cc876105fa043c58c40c9837a3b22047c7a7019208547268e2d08fe394a015c02b011d034e0158218819f00ac37340cd80560d2a049c02b0125032e0158710818f00ac41440c5805632a2048c02b0121030e0158d82817b00ac16040bb81763a441078ecc817708a410b8e70815739d41138df080c302ac03040b5803e155a059c17502e210fc06e40a3844e39c2032c37b133a0ad2015c02b07aa15842b18551017602d40c182790d4e268464d837b00ca02cc007801511aa23fc47d88970202028a059c0b311161b8c43c40bb8056294405ac83b10f602ce059882100c902ce491802b1a4e242c007888c816330f40078ada815b30740078ac4808f3acc0d78da6806700cc02340ab815608a41138dc6815736ec1168e4080732f247cd8038813f04ac0a08f6a8137194c01240899c62399409e8dc880fb11f422240498ca61f8a012c9c91e3a121a00ac025001e01f400a804906890056007801513b901f6012800f1385005629886c9002a02e2034c12707750096298807d00d2009400b817102ea002c3018542802b0cb400a4069802a03b4034407d8016335c002406980d2131c34885310016001466b80150a261484007808b095e198c044807d0d8e35a4641827909ee268466f89d31366269c194818306f611c44c089d5085220043e28763067607ca044c531002a002c0028cd700d21a4425786630116003c1f180890d8e35a413c896519be004c4e989b3134e0ca41ec898110b6151c1aa40898d2201f629880b880d314c4022c00b000a335c0078ee713b500ce67189d0802b14c4007800b002a059c0198af71dce1a9c64184af010a13dc32981e109e201a421587b10b7a1bdc3e3809b008a20040c189d480d3003c49c40338a623b9c05c4015801600542da800f132e002c298800506d2006a00ac531017214c400580330156005403e83ab0636331c252809e802b1324190800b026e003c19586ad0112283400a8c4917a624045fc8b5b013e03ec03484df186d005609b800b06421ab4506832b001e038c05680b1002a3102058c00b026e1ab4506800f0a620e4c41d809f09be278a00ac0fb001e2d5c00a8bd0815b23545fa809f0726137c5f94015802a0e7a055c00b0066003c4cb885f10c219a4044809f0d7e297452d84df0be602a452c83d908c210ec3cb87c71391027e005866903d61ffc25d4033801e265c0058531006600141b48a94806700cc0078997001614c4002836911ce239433486bf01161da42fe8c190dce3054071878f0726304a019c00f132e002c29880328137) (ReplayFast.packedGroup 6 0x2c4018867700422b44622808d06d2022c5be87e30ca6198c24382790b7a20146798b5d061a2dfc31f40218cee009c01880b10996003c571808b011a0d945be87e30ca6198c24382790b7a201434a8cf30b5e0044186863e8037004c004800f003a006c1d7802103fe268414180690c0a186c16a865315be2b8c64080b080430024371801c803f007c566401d801e00744af87f113ae00cc07a401d801e004c00e8021015a0ebc4d08add0c0a186c19a4021801e004c4eb832d064201e4693832b14122ab42878023030e004200ecd69006a004c353800f15520074199803101262b745728461004a194c09187e3001600ac0618c7100420aec0178eb880031874459802b06f6000422c80f280732f5400a8aa0806f2df41308122806b14c4019c08d06ca01ea014cacb002a02c200bc6a702ee005c0148171003a0cb433480850105002e00580328063002c063402f8542037a00fc00f002a310a00ec907001e2222003c00714a21c8400f8013005e003c004801d0c5601fa017c00b0be6255c40e8959018e00ac07b84f0800f001c02c401d80b220dc015801e8003187400086428023016c4c0400d801a0a0c5878163073a0044005817102ea00e2008c00b01162c3c13c802b1f420182006c00b001a137428e89eb17722c3c3158639016600aa006c00b001a00440a5815f0a3a01fc1a0862b17710046005800d001e1acc40980b501c2194c0af8a0f162628bc07d8a31003900360058031006e003c4ec84c9106e059c00880190256031c00684f1005e274c4ed80e30fb2033401a403782ce00dc4a9400582ce001401bc5b3001e257401b805c800b001400d40378032003c4ae86b3067a0bac4218959017e255a002c00b000a0d9403d800f00ba2572016c02d15c61b8c567403385ae1afa016cae5001e311a004c059001204244a987f113b63534006400980122774084867100e1003601884f101c6145c41b809301220dec084800312d6039c017809e800700c44e1895313b204244b5800309e21c241b480e300921eca001c9d90dba02644ee4001800600b431c86370b0a00040b880430c5a27fc0658321001a27ac05c402f80be254a016c00300163e82011c45f08c2308a006c4a309422e52001c3bf0005001e00780328007000c0078037000d000e0178007001603544a9805f00060954092862d0c7200ec2b3811100a1000e0168287051603544a9805f00162774050828b13ba0a1c06a895300be002c00180750d9e049c1148dd88007001c00680d500061164143802f084e14a403f851d02161e4c5c5850b01c900361428287051603544a9805f00160b34006803f06d200f431b8639004500f600182870516002c01e8c1f05ba1e9201fcdcf1bfe37847018e090c7218ec36785b103622d8201ec00b01aa00f403a86cf020a049a01ec00b01aa18e470986cf020d00be06a802f00be254c06a8007005e017c01bc02d006704744b0402f8512035400582550c72159c31b806b052e00ec149828f000e0b3401e86cf005e003c1e28dc31b9e37846f3856d036208bc5488037023e2db40908330805f2774016cb6d0005001e003862d001a01bc00140239c26374c6f18e11020e06c406c400d84d6000a003c00b01aa01b412a8061050e0a2400340038116002c0008fa1000203541df800b00460954143807500060a24003802f05921afa003c7050205000606a8b0f000218e431686370006002c06a800701da001400680d10ace02e4015887313422dd400b84a309660a4c7a78455083a00cc1b28544801b18b402a80b8800f18e400184dd13d5000e00082cd0661000606a82cd00ae00fc026800100a60cb40468007000618dc2e480870129000e06a8229041e05e400580030c5a0a4405d81b11d39000e06a8227041e002c1668077051e003402080470c721154212802d000635ec6a4805188862752020c00b01aa0b34043805100ce137c31c8041010101de05280b702f201ac0d88ddc800f05e400582cd02ea0a2c144828500ee18dc31c85e5019e022401680870006001c2ed844313aa329433485f68113137c051407780162422029c09d0003013401f8001065a05e4029800b01aa059c587803880a7003c166828b050e390c5774001809a00fc0bc80570016035402986390c7601dc000854d017602340d8820f0452011c04b8e9c80ef014c196863b0c72013401f8179001603541668287011a011c05b83c500e9014e196803f02f2015c06a807704520224029808f0c7a02541438285078a044a04ac229041e05e44198d79012a06bc74e408f81aa083c31b808f078a029414680c91ae502960528e9b035e35da052c1bd03623582047c287050a0f140478ead035e3652047c1bd022d022606a8229041e002c166808709be1724044862d016e023c0ba82850bca033c051c69f176202f2047c227041e05e403583c5036237a41468ddc811318f41458295078a3b2a023c22901120a1402381bd036235aa044c229041e05e405d81bd1af101de026808c80a30a1453f854c809b002c026403f801600fc026c90f0c72242201fc69100160354166808d009a003c02f807701b603a407780d700a20cb40b38dc51a7a36cc17382fb005a370404483f9007d01de06a805f161e028a026c00b01aa0b34026817101b603a406b8051065a059c334876905ce)) (q (ReplayFast.packedGroup 3 0xc006800901cd000e4a980011386000c0224001865a004400589d9098e254c41b80090032003c4d981010002024c1dc800d01cd003e26389530256144c3458b6d1326274c00989d48017003c4ae832d00e50026004800f12ba207400580cd00e5004e0a5868b100211743e2879f10261a9c4b2806500f9004608c89da8017001c3638d690d4e006c1998013003a043c00b8039021a31e401b826101ba079c195800b05720042009c0990042005434880130046007c016402380421b8c014401f8dc6005443b80230c0a1854307861b018a007c02581228047005443b802b0136048a010c01309961b1c00d802700c6) (ReplayFast.packedGroup 0 0xe013c000800512a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24806 : (runProg 6 (evenMask 217) (s24806,get4 s24806 0) p24806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h64 h72 h78 h90 h92 h96 h102 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,(R (R Z4895 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1853,Z5677,Z1853,Z1853⟩,⟨(R u120 Z2773 120),Z7002,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4166 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1170,(R Z5067 u78 78),Z1170,Z1170⟩,⟨Z2176,Z6012,Z2176,Z2176⟩,⟨(R u107 Z3033 107),Z7453,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4568 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1358 90),Z5217,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2322 109),Z6402,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4789 u8 8) u72 72) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1575,Z5448,Z1575,Z1575⟩,⟨(R u113 Z2553 113),Z6823,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,Z4949,Z1109,Z1109⟩,⟨Z1886,Z5719,Z1886,Z1886⟩,⟨Z2828,Z7110,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,(R (R Z5105 u78 78) u96 96),Z1189,Z1189⟩,⟨(R u107 Z2228 107),Z6084,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩,⟨⟨(R u92 Z608 92),Z4676,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5267,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6460,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3460⟩,⟨⟨Z983,(R (R Z4808 u8 8) u72 72),Z983,Z983⟩,⟨Z1591,Z5475,Z1591,Z1591⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4024 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,(R Z4992 u96 96),Z1133,Z1133⟩,⟨Z1996,(R (R Z5767 u96 96) u102 102),Z1996,Z1996⟩,⟨(R u120 Z2889 120),(R Z7303 u16 16),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4382 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1222 u8 8),(R Z5142 u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u43 Z2245 43),(R Z6172 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7599,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4745 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1475,Z5354,Z1475,Z1475⟩,⟨(R u49 Z2492 49),Z6722,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3506⟩,⟨⟨Z1016,(R (R Z4848 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1623 u96 96),Z5521,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u120 Z2660 120),(R Z6921 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1153,Z5024,Z1153,Z1153⟩,⟨Z2060,Z5903,Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R Z7366 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨(R u90 Z1287 90),(R Z5175 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2277 107),Z6298,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3274 64),Z7772,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (R Z4767 u8 8) u72 72) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1518,(R Z5381 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3559⟩,⟨⟨(R u92 Z1035 92),(R (R Z4870 u8 8) u72 72),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1756,Z5578,Z1756,Z1756⟩,⟨(R u113 Z2712 113),Z6950,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1097,(R Z4910 u78 78),Z1097,Z1097⟩,⟨Z1862,(R Z5686 u102 102),Z1862,Z1862⟩,⟨Z2807,Z7006,Z2807,Z2807⟩⟩,⟨⟨(R Z193 u72 72),(R Z4178 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1177,(R (R Z5078 u78 78) u96 96),Z1177,Z1177⟩,⟨Z2202,(R Z6040 u16 16),Z2202,Z2202⟩,⟨(R u107 Z3042 107),Z7457,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4580 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1382 u28 28),Z5224,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3418⟩,⟨⟨(R u90 Z920 90),(R (R Z4793 u8 8) u72 72),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1579,Z5455,Z1579,Z1579⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3991 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z4955,Z1113,Z1113⟩,⟨(R u45 Z1892 45),Z5735,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2867 120),Z7141,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z267,Z4250,Z267,Z267⟩,⟨Z1193,(R Z5112 u78 78),Z1193,Z1193⟩,⟨(R u107 Z2233 107),Z6104,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7535,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5274 u96 96),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6484,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3465⟩,⟨⟨Z988,(R (R Z4820 u8 8) u72 72),Z988,Z988⟩,⟨Z1611,(R Z5483 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2616 113),Z6875,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4032 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5001,Z1140,Z1140⟩,⟨Z2022,(R Z5778 u96 96),Z2022,Z2022⟩,⟨Z2893,(R Z7321 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z343,Z4410,Z343,Z343⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5148 u78 78) u96 96),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u43 Z2249 43),(R Z6242 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3211,Z7607,Z3211,Z3211⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R Z4752 u8 8) u72 72) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1492,(R Z5363 u96 96),Z1492,Z1492⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3522⟩,⟨⟨Z1021,(R (R Z4853 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u64 Z1640 64),(R Z5532 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2671 120),(R Z6930 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,(R Z5033 u102 102),Z1157,Z1157⟩,⟨(R u120 Z2083 120),Z5972,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7408,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z484 u26 26),Z4518,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5186 u78 78),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2301 45),Z6316,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,Z7778,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4773 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1527,(R Z5394 u102 102),Z1527,Z1527⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩,⟨⟨Z1063,(R (R (R Z4876 u8 8) u72 72) u102 102),Z1063,Z1063⟩,⟨Z1781,Z5654,Z1781,Z1781⟩,⟨(R u113 Z2719 113),Z6963,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨Z1875,Z5701,Z1875,Z1875⟩,⟨(R u120 Z2816 120),Z7022,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4196,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R Z5087 u78 78),Z1181,Z1181⟩,⟨(R u43 Z2213 43),Z6054,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,Z7479,Z3052,Z3052⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4604,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),Z5247,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3437⟩,⟨⟨Z941,(R (R Z4799 u8 8) u72 72),Z941,Z941⟩,⟨Z1583,Z5459,Z1583,Z1583⟩,⟨(R u49 Z2576 49),Z6856,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4004 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z4960,Z1122,Z1122⟩,⟨Z1956,Z5751,Z1956,Z1956⟩,⟨(R u120 Z2873 120),(R Z7186 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4334,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1198,(R Z5129 u78 78),Z1198,Z1198⟩,⟨(R u107 Z2237 107),Z6118,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3145 109),Z7547,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4735 u8 8) u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5289 u102 102),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,Z3491⟩,⟨⟨Z993,(R (R Z4838 u8 8) u72 72),Z993,Z993⟩,⟨Z1615,Z5489,Z1615,Z1615⟩,⟨Z2648,Z6893,Z2648,Z2648⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4040 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5005,Z1144,Z1144⟩,⟨Z2044,Z5815,Z2044,Z2044⟩,⟨Z2942,(R Z7328 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z349 u72 72),Z4472,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z5152 u78 78) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u107 Z2269 107),(R Z6260 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3237,Z7653,Z3237,Z3237⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4757 u8 8) u72 72) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,Z5368,Z1503,Z1503⟩,⟨(R u113 Z2509 113),Z6758,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨Z1025,(R (R (R Z4859 u8 8) u72 72) u96 96),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5543 u96 96) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2678,Z6938,Z2678,Z2678⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R Z4142 u78 78),Z141,Z141⟩,⟨Z1161,Z5042,Z1161,Z1161⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5984,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7418,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4536,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1343 90),Z5203,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2312 45),Z6336,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3326,Z7784,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4777 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5416,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2529 49),Z6809,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3598⟩,⟨⟨Z1068,(R (R (R Z4882 u8 8) u72 72) u102 102),Z1068,Z1068⟩,⟨(R u107 Z1815 107),Z5662,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2731,Z6968,Z2731,Z2731⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z4943,Z1105,Z1105⟩,⟨Z1881,(R Z5711 u96 96),Z1881,Z1881⟩,⟨(R u120 Z2820 120),Z7073,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4220,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1185,(R Z5099 u78 78),Z1185,Z1185⟩,⟨(R u43 Z2224 43),Z6068,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u92 Z3093 92),Z7492,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z596,(R Z4632 u102 102),Z596,Z596⟩,⟨(R u92 Z1395 92),Z5257,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2338 45),Z6438,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨Z960,(R (R Z4804 u8 8) u72 72),Z960,Z960⟩,⟨Z1587,(R (R Z5465 u96 96) u102 102),Z1587,Z1587⟩,⟨(R u49 Z2587 49),Z6863,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4011 u8 8) u72 72) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z4971 u102 102),Z1128,Z1128⟩,⟨Z1965,(R Z5756 u96 96),Z1965,Z1965⟩,⟨(R u120 Z2882 120),Z7267,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4350,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1202,(R Z5137 u78 78),Z1202,Z1202⟩,⟨(R u107 Z2241 107),Z6136,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),Z7572,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4741 u8 8) u72 72) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,Z5311,Z1471,Z1471⟩,⟨(R Z2484 u128 128),Z6616,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3498⟩,⟨⟨Z1001,(R (R Z4842 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1619 u96 96),Z5498,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2652,Z6910,Z2652,Z2652⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4062,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z5012 u96 96),Z1148,Z1148⟩,⟨Z2049,(R Z5836 u102 102),Z2049,Z2049⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7362 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨(R Z1278 u26 26),(R (R Z5166 u78 78) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2273 107),(R Z6280 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3262 u128 128),Z7657,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4761 u8 8) u72 72) u78 78),Z774,Z774⟩,⟨Z1514,(R Z5375 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2513 113),Z6784,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨(R u92 Z1030 92),(R (R (R Z4863 u8 8) u72 72) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1742,(R Z5550 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2693 49),Z6943,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3773⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4152 u78 78) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,Z5050,Z1165,Z1165⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6005,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3016 43),Z7428,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z521 43),Z4552,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5211,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2316 109),Z6356,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩,⟨⟨Z883,(R (R Z4783 u8 8) u72 72),Z883,Z883⟩,⟨(R u126 (R u90 Z1563 90) 126),Z5426,(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u113 Z2549 113),Z6814,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩,⟨⟨Z1083,(R (R Z4888 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1837,(R Z5666 u96 96),Z1837,Z1837⟩,⟨(R Z2759 u62 62),Z6977,(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1094,(R (R Z4897 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1856,Z5679,Z1856,Z1856⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7003,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4168 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1172,(R Z5070 u78 78),Z1172,Z1172⟩,⟨Z2177,Z6032,Z2177,Z2177⟩,⟨(R u107 Z3035 107),Z7454,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4570 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,Z5219,Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3388⟩,⟨⟨Z906,(R (R Z4790 u8 8) u72 72),Z906,Z906⟩,⟨Z1576,Z5449,Z1576,Z1576⟩,⟨(R u113 Z2554 113),Z6833,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3984 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,Z4951,Z1110,Z1110⟩,⟨Z1887,(R Z5725 u102 102),Z1887,Z1887⟩,⟨Z2831,Z7138,Z2831,Z2831⟩⟩,⟨⟨Z247,Z4241,Z247,Z247⟩,⟨Z1190,(R Z5106 u78 78),Z1190,Z1190⟩,⟨(R u107 Z2229 107),Z6088,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3119 45),Z7532,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z609,Z4692,Z609,Z609⟩,⟨(R u92 Z1447 92),(R (R Z5269 u96 96) u102 102),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6464,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3462⟩,⟨⟨Z984,(R (R Z4810 u8 8) u72 72),Z984,Z984⟩,⟨Z1592,Z5476,Z1592,Z1592⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4026 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,(R Z4994 u102 102),Z1134,Z1134⟩,⟨Z2006,(R Z5769 u96 96),Z2006,Z2006⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7308 u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4384 u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1223 u56 56),(R Z5143 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2246 43),Z6182,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7600,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4748 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,(R Z5355 u102 102),Z1477,Z1477⟩,⟨(R u49 Z2495 49),Z6725,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3517⟩,⟨⟨(R u92 Z1017 92),(R (R (R Z4849 u8 8) u72 72) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1627,(R Z5522 u96 96),Z1627,Z1627⟩,⟨(R u120 Z2661 120),(R Z6923 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4102,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5026,Z1154,Z1154⟩,⟨(R (R Z2074 u8 8) u56 56),Z5956,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7367 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨Z1306,(R Z5178 u78 78),Z1306,Z1306⟩,⟨(R u107 Z2278 107),Z6300,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3283 64),Z7773,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R Z4768 u8 8) u72 72),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1519,Z5385,Z1519,Z1519⟩,⟨(R u113 Z2520 113),Z6797,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩,⟨⟨Z1038,(R (R Z4871 u8 8) u72 72),Z1038,Z1038⟩,⟨(R Z1778 u102 102),Z5580,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2713 113),Z6953,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,(R Z4915 u78 78),Z1098,Z1098⟩,⟨Z1866,Z5690,Z1866,Z1866⟩,⟨(R Z2809 u56 56),Z7007,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z194,(R Z4180 u78 78),Z194,Z194⟩,⟨Z1178,(R (R Z5080 u78 78) u102 102),Z1178,Z1178⟩,⟨Z2204,Z6044,Z2204,Z2204⟩,⟨(R u107 Z3044 107),Z7458,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4588 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u28 28),(R Z5225 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2327 109),Z6418,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3432⟩,⟨⟨(R u90 Z926 90),(R (R Z4794 u8 8) u72 72),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1580,(R Z5456 u102 102),Z1580,Z1580⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3992 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z4956 u96 96),Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z5740,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2869 120),Z7142,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4252,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1194,(R Z5114 u78 78),Z1194,Z1194⟩,⟨(R u107 Z2234 107),(R Z6108 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7536,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4708,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5276 u96 96),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6572,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3467⟩,⟨⟨Z989,(R (R Z4821 u8 8) u72 72),Z989,Z989⟩,⟨Z1612,(R Z5485 u102 102),Z1612,Z1612⟩,⟨(R u113 Z2617 113),Z6886,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4037 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z5002 u96 96),Z1141,Z1141⟩,⟨Z2032,(R Z5780 u96 96),Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R Z7323 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z346,Z4412,Z346,Z346⟩,⟨(R u120 Z1231 120),(R (R (R Z5149 u78 78) u96 96) u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2250 43),(R Z6244 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3213 64),Z7608,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z724,(R (R (R Z4753 u8 8) u72 72) u78 78),Z724,Z724⟩,⟨Z1494,Z5364,Z1494,Z1494⟩,⟨(R u113 Z2506 113),Z6739,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3524⟩,⟨⟨Z1022,(R (R Z4854 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R Z1646 u16 16) u28 28),Z5537,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),Z6933,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R Z5035 u102 102),Z1158,Z1158⟩,⟨(R u120 Z2092 120),Z5976,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2988 90),Z7411,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4522 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5191 u78 78),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u45 Z2307 45),Z6320,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3320,Z7779,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4774 u8 8) u72 72) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1533,Z5403,Z1533,Z1533⟩,⟨(R u49 Z2524 49),Z6802,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨Z1064,(R (R (R Z4877 u8 8) u72 72) u102 102),Z1064,Z1064⟩,⟨(R Z1782 u102 102),(R Z5655 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2720 113),Z6965,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z4934,Z1102,Z1102⟩,⟨Z1877,(R Z5708 u96 96),Z1877,Z1877⟩,⟨(R u120 Z2817 120),Z7024,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4198,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1182,(R Z5090 u78 78),Z1182,Z1182⟩,⟨(R u43 Z2214 43),Z6056,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3063 64),Z7480,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4624 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R Z5248 u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2333 45),Z6430,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3439⟩,⟨⟨Z957,(R (R Z4801 u8 8) u72 72),Z957,Z957⟩,⟨Z1584,Z5461,Z1584,Z1584⟩,⟨(R u49 Z2577 49),Z6857,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4008 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z4961,Z1124,Z1124⟩,⟨Z1959,(R (R Z5753 u96 96) u102 102),Z1959,Z1959⟩,⟨(R u120 Z2876 120),Z7229,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4336,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1199,(R (R Z5130 u78 78) u102 102),Z1199,Z1199⟩,⟨(R u107 Z2238 107),Z6121,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3147 109),Z7557,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4736 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z5295,Z1466,Z1466⟩,⟨(R Z2457 u16 16),Z6592,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3493⟩,⟨⟨Z995,(R (R (R Z4839 u8 8) u72 72) u96 96),Z995,Z995⟩,⟨Z1616,Z5491,Z1616,Z1616⟩,⟨(R Z2649 u56 56),(R Z6901 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4046 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,Z5007,Z1145,Z1145⟩,⟨Z2046,(R Z5822 u102 102),Z2046,Z2046⟩,⟨Z2946,(R Z7330 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z350 u72 72),(R Z4474 u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1254,(R (R Z5154 u78 78) u96 96),Z1254,Z1254⟩,⟨(R u107 Z2270 107),(R Z6264 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3258 u128 128),Z7654,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,(R (R (R (R Z4758 u8 8) u72 72) u78 78) u96 96),Z758,Z758⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨(R u113 Z2510 113),(R Z6766 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨(R u92 Z1026 92),(R (R (R (R Z4860 u8 8) u72 72) u96 96) u102 102),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5545 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2681,Z6940,Z2681,Z2681⟩,Z3765⟩⟩,⟨⟨⟨Z161,(R Z4144 u78 78),Z161,Z161⟩,⟨Z1162,Z5044,Z1162,Z1162⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5994,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7419,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5207,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2313 109),Z6340,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,Z7787,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4778 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 Z1550 90),Z5419,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2530 49),Z6810,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3601⟩,⟨⟨Z1070,(R (R Z4883 u8 8) u72 72),Z1070,Z1070⟩,⟨(R u107 Z1818 107),(R Z5663 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2734,Z6971,Z2734,Z2734⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3976 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,(R Z4944 u102 102),Z1106,Z1106⟩,⟨Z1882,(R Z5712 u96 96),Z1882,Z1882⟩,⟨(R u120 Z2821 120),Z7086,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4224 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R Z5101 u78 78),Z1186,Z1186⟩,⟨(R u43 Z2225 43),Z6070,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u92 Z3094 92),Z7496,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4638 u102 102),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1412,(R Z5258 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6440,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3455⟩,⟨⟨Z962,(R (R (R Z4805 u8 8) u72 72) u102 102),Z962,Z962⟩,⟨Z1588,(R Z5467 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2588 49),Z6864,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4012 u8 8) u72 72) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,Z4974,Z1130,Z1130⟩,⟨Z1966,(R (R Z5761 u96 96) u102 102),Z1966,Z1966⟩,⟨(R u120 Z2885 120),(R Z7294 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨Z1203,(R (R Z5138 u78 78) u96 96),Z1203,Z1203⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z7573,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4742 u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1472,(R Z5330 u96 96),Z1472,Z1472⟩,⟨(R Z2485 u128 128),Z6620,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3500⟩,⟨⟨Z1002,(R (R Z4843 u8 8) u72 72),Z1002,Z1002⟩,⟨(R Z1620 u96 96),Z5500,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R Z2653 u56 56),(R Z6917 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4064,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,(R (R Z5013 u96 96) u102 102),Z1149,Z1149⟩,⟨Z2050,Z5851,Z2050,Z2050⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7363 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1279 u26 26),(R (R Z5167 u78 78) u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2274 107),(R Z6284 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3263,Z7658,Z3263,Z3263⟩⟩,⟨⟨Z776,(R (R (R Z4762 u8 8) u72 72) u78 78),Z776,Z776⟩,⟨Z1515,(R Z5376 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2515 113),Z6786,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩,⟨⟨Z1031,(R (R (R Z4865 u8 8) u72 72) u96 96),Z1031,Z1031⟩,⟨Z1749,(R Z5561 u102 102),Z1749,Z1749⟩,⟨(R u49 Z2694 49),Z6944,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3774⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4156 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1166,Z5055,Z1166,Z1166⟩,⟨Z2155,Z6006,Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z7429,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4556 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5212 u96 96),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨Z895,(R (R Z4784 u8 8) u72 72),Z895,Z895⟩,⟨Z1572,Z5428,Z1572,Z1572⟩,⟨(R u113 Z2550 113),Z6815,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩,⟨⟨Z1089,(R (R Z4889 u8 8) u72 72),Z1089,Z1089⟩,⟨Z1838,(R Z5667 u96 96),Z1838,Z1838⟩,⟨(R (R Z2760 u56 56) u62 62),Z6978,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R (R Z4902 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1858,(R Z5682 u102 102),Z1858,Z1858⟩,⟨Z2787,Z7004,Z2787,Z2787⟩⟩,⟨⟨(R Z190 u72 72),(R Z4170 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1175,(R Z5074 u78 78),Z1175,Z1175⟩,⟨Z2178,Z6036,Z2178,Z2178⟩,⟨(R u107 Z3037 107),Z7455,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4572 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1371,Z5221,Z1371,Z1371⟩,⟨(R u109 Z2324 109),Z6406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4791 u8 8) u72 72) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1577,Z5451,Z1577,Z1577⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3986 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,Z4952,Z1111,Z1111⟩,⟨Z1888,(R Z5729 u102 102),Z1888,Z1888⟩,⟨Z2833,Z7139,Z2833,Z2833⟩⟩,⟨⟨Z256,Z4242,Z256,Z256⟩,⟨Z1191,(R (R Z5107 u78 78) u102 102),Z1191,Z1191⟩,⟨(R u107 Z2230 107),Z6092,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),Z7533,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u92 Z610 92),Z4698,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1448 92),(R Z5271 u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6476,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3463⟩,⟨⟨Z985,(R (R Z4812 u8 8) u72 72),Z985,Z985⟩,⟨Z1609,Z5478,Z1609,Z1609⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4028 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,Z4997,Z1137,Z1137⟩,⟨Z2017,(R Z5774 u96 96),Z2017,Z2017⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7311 u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),Z4402,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5145 u78 78),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u43 Z2247 43),(R Z6236 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3209 126),Z7601,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4750 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1489,Z5356,Z1489,Z1489⟩,⟨(R u49 Z2496 49),Z6733,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3519⟩,⟨⟨Z1019,(R (R Z4850 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u64 Z1629 64),Z5527,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2666 120),(R Z6925 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5028,Z1155,Z1155⟩,⟨(R (R Z2075 u8 8) u56 56),Z5960,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u126 Z2983 126),(R Z7368 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4514 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5180 u78 78),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u45 Z2299 45),Z6304,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7774,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R Z4769 u8 8) u72 72),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1521,Z5389,Z1521,Z1521⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3574⟩,⟨⟨Z1042,(R (R Z4873 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1779 u102 102),Z5585,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1099,Z4922,Z1099,Z1099⟩,⟨Z1869,Z5692,Z1869,Z1869⟩,⟨(R Z2810 u56 56),Z7010,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4188 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,(R Z5083 u78 78),Z1179,Z1179⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z7459,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,(R Z4592 u102 102),Z565,Z565⟩,⟨(R Z1384 u28 28),Z5230,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3433⟩,⟨⟨Z932,(R (R Z4796 u8 8) u72 72),Z932,Z932⟩,⟨Z1581,Z5457,Z1581,Z1581⟩,⟨Z2574,Z6852,Z2574,Z2574⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3994 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z4957,Z1115,Z1115⟩,⟨(R Z1939 u102 102),Z5744,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2870 120),(R Z7175 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z272,Z4294,Z272,Z272⟩,⟨Z1196,(R Z5127 u78 78),Z1196,Z1196⟩,⟨(R u107 Z2235 107),Z6112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7541,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u45 Z625 45),Z4728,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5282,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6584,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3488⟩,⟨⟨Z990,(R (R Z4823 u8 8) u72 72),Z990,Z990⟩,⟨Z1613,(R Z5487 u102 102),Z1613,Z1613⟩,⟨Z2626,Z6888,Z2626,Z2626⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,Z5003,Z1142,Z1142⟩,⟨Z2038,(R Z5795 u102 102),Z2038,Z2038⟩,⟨(R u113 Z2928 113),(R Z7325 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4418,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u120 Z1234 120),(R (R Z5150 u78 78) u96 96),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u43 Z2251 43),(R Z6248 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3216 64),Z7623,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4754 u8 8) u72 72) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1497,(R Z5365 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3525⟩,⟨⟨(R u92 Z1023 92),(R (R Z4856 u8 8) u72 72),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5539,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2673 120),Z6934,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,Z5037,Z1159,Z1159⟩,⟨(R (R Z2097 u72 72) u102 102),Z5978,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u126 Z2989 126),Z7414,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u90 Z501 90),Z4532,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1341 90),Z5197,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2309 45),Z6332,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3322,Z7782,Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4775 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1540 u26 26),Z5409,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2526 49),Z6803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩,⟨⟨Z1065,(R (R (R Z4878 u8 8) u72 72) u102 102),Z1065,Z1065⟩,⟨(R u43 Z1789 43),Z5658,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),Z6966,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z4936,Z1103,Z1103⟩,⟨Z1879,(R (R Z5709 u96 96) u102 102),Z1879,Z1879⟩,⟨(R u120 Z2818 120),Z7027,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4212,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1183,(R Z5096 u78 78),Z1183,Z1183⟩,⟨(R u43 Z2218 43),Z6065,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3076 u28 28),Z7483,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4626 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),Z5253,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2334 45),Z6434,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨Z958,(R (R Z4802 u8 8) u72 72),Z958,Z958⟩,⟨Z1585,Z5463,Z1585,Z1585⟩,⟨(R u49 Z2578 49),Z6858,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4009 u8 8) u72 72) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,Z4963,Z1125,Z1125⟩,⟨Z1962,(R Z5754 u96 96),Z1962,Z1962⟩,⟨(R u120 Z2878 120),Z7257,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4346,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1200,(R Z5131 u78 78),Z1200,Z1200⟩,⟨(R u107 Z2239 107),Z6124,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3193 126),Z7558,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4737 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1467,Z5304,Z1467,Z1467⟩,⟨Z2479,Z6608,Z2479,Z2479⟩,Z3495⟩,⟨⟨Z996,(R (R Z4840 u8 8) u72 72),Z996,Z996⟩,⟨Z1617,Z5494,Z1617,Z1617⟩,⟨(R Z2650 u56 56),Z6905,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4048 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5009,Z1146,Z1146⟩,⟨Z2047,(R Z5829 u102 102),Z2047,Z2047⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7334 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4476 u96 96),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1266,(R (R Z5156 u78 78) u96 96),Z1266,Z1266⟩,⟨(R u107 Z2271 107),(R Z6268 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3260 u128 128),Z7655,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z772,(R (R (R Z4759 u8 8) u72 72) u78 78),Z772,Z772⟩,⟨Z1507,(R Z5373 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2511 113),(R Z6770 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨Z1027,(R (R (R Z4861 u8 8) u72 72) u96 96),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5546 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2682 49),Z6941,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4148 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1163,Z5046,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5996,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),Z7420,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z516 43),Z4544,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5208,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7788,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4779 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u90 Z1552 90) 126),Z5420,(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u49 Z2531 49),Z6812,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩,⟨⟨Z1072,(R (R Z4884 u8 8) u72 72),Z1072,Z1072⟩,⟨(R u107 Z1819 107),(R (R Z5664 u96 96) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6973,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z4945,Z1107,Z1107⟩,⟨Z1884,(R Z5714 u96 96),Z1884,Z1884⟩,⟨(R u120 Z2822 120),Z7098,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R Z5103 u78 78),Z1187,Z1187⟩,⟨(R u107 Z2226 107),Z6072,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u92 Z3098 92),Z7497,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4648 u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5263,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6442,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3456⟩,⟨⟨Z980,(R (R Z4806 u8 8) u72 72),Z980,Z980⟩,⟨Z1589,(R Z5468 u96 96),Z1589,Z1589⟩,⟨(R u49 Z2591 49),Z6866,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4016 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z4976,Z1131,Z1131⟩,⟨Z1967,(R (R Z5763 u96 96) u102 102),Z1967,Z1967⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7295 u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z318,Z4358,Z318,Z318⟩,⟨Z1206,(R Z5139 u78 78),Z1206,Z1206⟩,⟨(R u43 Z2243 43),Z6152,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7574,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z688,(R (R (R Z4743 u8 8) u72 72) u102 102),Z688,Z688⟩,⟨Z1473,Z5335,Z1473,Z1473⟩,⟨(R u49 Z2490 49),(R Z6715 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨Z1005,(R (R Z4844 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1621 u96 96),Z5502,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2654 u56 56),(R Z6919 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,(R Z5015 u96 96),Z1151,Z1151⟩,⟨Z2051,Z5854,Z2051,Z2051⟩,⟨(R u126 Z2973 126),(R Z7364 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4502,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1281 90),(R (R Z5169 u78 78) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2275 107),(R Z6288 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3270 64),Z7769,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z810,(R (R (R Z4763 u8 8) u72 72) u78 78),Z810,Z810⟩,⟨Z1516,(R Z5377 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2516 113),Z6787,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3555⟩,⟨⟨(R u92 Z1032 92),(R (R (R Z4867 u8 8) u72 72) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1754,(R Z5563 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2700 49),Z6946,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3793⟩⟩,⟨⟨⟨Z183,(R (R Z4158 u78 78) u102 102),Z183,Z183⟩,⟨Z1167,(R Z5058 u78 78),Z1167,Z1167⟩,⟨Z2174,Z6007,Z2174,Z2174⟩,⟨(R u107 Z3028 107),Z7430,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4558 u96 96) u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5213,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2320 109),Z6372,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3375⟩,⟨⟨Z896,(R (R Z4785 u8 8) u72 72),Z896,Z896⟩,⟨Z1573,Z5430,Z1573,Z1573⟩,⟨(R u113 Z2551 113),Z6820,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩,⟨⟨Z1090,(R (R Z4891 u8 8) u72 72),Z1090,Z1090⟩,⟨Z1849,(R Z5671 u96 96),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6980,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R Z4907 u78 78),Z1096,Z1096⟩,⟨Z1859,(R Z5684 u102 102),Z1859,Z1859⟩,⟨Z2801,Z7005,Z2801,Z2801⟩⟩,⟨⟨(R Z192 u72 72),(R Z4172 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1176,(R Z5077 u78 78),Z1176,Z1176⟩,⟨Z2201,(R Z6038 u16 16),Z2201,Z2201⟩,⟨(R u107 Z3041 107),Z7456,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4578 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1381 u28 28),Z5223,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩,⟨⟨(R Z908 u26 26),(R (R Z4792 u8 8) u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,Z5453,Z1578,Z1578⟩,⟨(R u113 Z2556 113),Z6849,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3990 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,Z4954,Z1112,Z1112⟩,⟨Z1889,(R Z5731 u102 102),Z1889,Z1889⟩,⟨Z2839,Z7140,Z2839,Z2839⟩⟩,⟨⟨Z265,Z4243,Z265,Z265⟩,⟨Z1192,(R Z5110 u78 78),Z1192,Z1192⟩,⟨(R u107 Z2232 107),Z6096,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7534,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z613,Z4700,Z613,Z613⟩,⟨(R u92 Z1449 92),(R Z5272 u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6480,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3464⟩,⟨⟨Z986,(R (R (R Z4816 u8 8) u72 72) u96 96),Z986,Z986⟩,⟨Z1610,Z5480,Z1610,Z1610⟩,⟨(R u113 Z2614 113),Z6874,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4030 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z4999,Z1139,Z1139⟩,⟨Z2018,(R Z5776 u96 96),Z2018,Z2018⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z7320 u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z340,Z4404,Z340,Z340⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5147 u78 78),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u43 Z2248 43),(R Z6240 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7602,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z696,(R (R (R Z4751 u8 8) u72 72) u78 78),Z696,Z696⟩,⟨Z1490,Z5358,Z1490,Z1490⟩,⟨(R u49 Z2499 49),Z6734,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3521⟩,⟨⟨(R u92 Z1020 92),(R (R (R Z4851 u8 8) u72 72) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u64 Z1634 64),Z5529,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2667 120),(R Z6928 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,(R Z5031 u102 102),Z1156,Z1156⟩,⟨(R u120 Z2081 120),(R Z5968 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u126 Z2984 126),Z7402,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4516 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5184 u78 78),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2300 45),Z6314,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3318,Z7776,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z4770 u8 8) u72 72),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1522,(R Z5392 u102 102),Z1522,Z1522⟩,⟨Z2522,Z6799,Z2522,Z2522⟩,Z3575⟩,⟨⟨Z1044,(R (R Z4875 u8 8) u72 72),Z1044,Z1044⟩,⟨(R Z1780 u102 102),(R Z5653 u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2718 113),Z6962,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R Z4927 u96 96),Z1100,Z1100⟩,⟨Z1870,Z5699,Z1870,Z1870⟩,⟨(R u120 Z2815 120),Z7012,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4194,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1180,(R Z5085 u78 78),Z1180,Z1180⟩,⟨(R u43 Z2212 43),Z6052,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3047,Z7464,Z3047,Z3047⟩⟩,⟨⟨Z567,Z4596,Z567,Z567⟩,⟨(R Z1385 u28 28),Z5234,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2330 45),Z6422,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩,⟨⟨Z936,(R (R Z4798 u8 8) u72 72),Z936,Z936⟩,⟨Z1582,Z5458,Z1582,Z1582⟩,⟨Z2575,Z6853,Z2575,Z2575⟩,Z3654⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u8 8) u72 72),Z35,Z35⟩,⟨Z1119,Z4959,Z1119,Z1119⟩,⟨Z1955,Z5746,Z1955,Z1955⟩,⟨(R u120 Z2872 120),(R Z7179 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4296,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1197,(R (R Z5128 u78 78) u96 96),Z1197,Z1197⟩,⟨(R u107 Z2236 107),Z6116,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3143 109),Z7542,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1459 92),(R Z5287 u102 102),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6586,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3489⟩,⟨⟨Z992,(R (R Z4825 u8 8) u72 72),Z992,Z992⟩,⟨Z1614,Z5488,Z1614,Z1614⟩,⟨Z2628,Z6892,Z2628,Z2628⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4039 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,(R Z5004 u102 102),Z1143,Z1143⟩,⟨Z2043,Z5810,Z2043,Z2043⟩,⟨(R u113 Z2934 113),(R Z7327 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4420,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u120 Z1240 120),(R (R Z5151 u78 78) u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2252 43),(R Z6252 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3220 64),Z7652,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4756 u8 8) u72 72) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z5366,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6743,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3534⟩,⟨⟨(R u92 Z1024 92),(R (R Z4858 u8 8) u72 72),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5541,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2674,Z6937,Z2674,Z2674⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5039,Z1160,Z1160⟩,⟨Z2102,Z5980,Z2102,Z2102⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7417,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u90 Z505 90),Z4534,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1342 90),(R Z5198 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2311 45),Z6334,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3325,Z7783,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4776 u8 8) u72 72) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5411,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2528 49),Z6806,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩,⟨⟨Z1067,(R (R (R Z4880 u8 8) u72 72) u102 102),Z1067,Z1067⟩,⟨Z1807,Z5660,Z1807,Z1807⟩,⟨(R u113 Z2726 113),Z6967,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3887,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R Z4942 u96 96),Z1104,Z1104⟩,⟨Z1880,(R Z5710 u96 96),Z1880,Z1880⟩,⟨(R u120 Z2819 120),Z7031,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4216 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,(R Z5097 u78 78),Z1184,Z1184⟩,⟨(R u43 Z2223 43),Z6066,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u92 Z3087 92),Z7489,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4628 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1394 92),Z5255,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2336 45),Z6436,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3452⟩,⟨⟨Z959,(R (R (R Z4803 u8 8) u72 72) u96 96),Z959,Z959⟩,⟨Z1586,(R Z5464 u96 96),Z1586,Z1586⟩,⟨(R u49 Z2579 49),Z6859,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4010 u8 8) u72 72) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z4965,Z1127,Z1127⟩,⟨Z1964,(R Z5755 u96 96),Z1964,Z1964⟩,⟨(R u120 Z2879 120),Z7260,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4348,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1201,(R Z5133 u78 78),Z1201,Z1201⟩,⟨(R u107 Z2240 107),Z6128,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3201 126),Z7569,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4740 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1468,Z5306,Z1468,Z1468⟩,⟨(R Z2482 u128 128),Z6612,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3496⟩,⟨⟨Z999,(R (R (R Z4841 u8 8) u72 72) u102 102),Z999,Z999⟩,⟨Z1618,Z5496,Z1618,Z1618⟩,⟨(R Z2651 u56 56),Z6908,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3721⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,⟨Z1147,Z5011,Z1147,Z1147⟩,⟨Z2048,(R Z5831 u102 102),Z2048,Z2048⟩,⟨(R Z2970 u26 26),(R Z7344 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z352,Z4492,Z352,Z352⟩,⟨(R Z1276 u26 26),(R Z5158 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2272 107),(R Z6276 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3261 u128 128),Z7656,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z773,(R (R (R (R Z4760 u8 8) u72 72) u78 78) u102 102),Z773,Z773⟩,⟨Z1513,(R (R Z5374 u96 96) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2512 113),(R Z6773 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩,⟨⟨(R u92 Z1029 92),(R (R (R Z4862 u8 8) u72 72) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1731,(R Z5548 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2688 49),Z6942,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3769⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4150 u78 78) u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1164,Z5048,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6000,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),Z7425,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4550,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5210,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7791,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4781 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 Z1554 126),Z5425,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2532 49),Z6813,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3614⟩,⟨⟨Z1077,(R (R Z4886 u8 8) u72 72),Z1077,Z1077⟩,⟨(R u107 Z1827 107),(R Z5665 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2757 u56 56),Z6975,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z4947,Z1108,Z1108⟩,⟨Z1885,(R Z5716 u96 96),Z1885,Z1885⟩,⟨(R u120 Z2823 120),Z7109,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,(R Z5104 u78 78),Z1188,Z1188⟩,⟨(R u107 Z2227 107),Z6076,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3099 u128 128),Z7503,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z602,Z4662,Z602,Z602⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5265,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6458,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3458⟩,⟨⟨Z982,(R (R Z4807 u8 8) u72 72),Z982,Z982⟩,⟨Z1590,Z5474,Z1590,Z1590⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4020 u8 8) u72 72) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,Z4991,Z1132,Z1132⟩,⟨Z1969,(R (R Z5765 u96 96) u102 102),Z1969,Z1969⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7298 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z320,Z4360,Z320,Z320⟩,⟨Z1212,(R (R Z5140 u78 78) u102 102),Z1212,Z1212⟩,⟨(R u43 Z2244 43),Z6164,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u126 Z3206 126) u128 128),Z7597,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4744 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1474,Z5339,Z1474,Z1474⟩,⟨(R u49 Z2491 49),Z6719,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3503⟩,⟨⟨Z1008,(R (R Z4846 u8 8) u72 72),Z1008,Z1008⟩,⟨(R Z1622 u96 96),Z5507,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u120 Z2659 120),(R Z6920 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4082 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1152,Z5023,Z1152,Z1152⟩,⟨Z2054,Z5867,Z2054,Z2054⟩,⟨(R u90 Z2976 90),(R Z7365 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4504,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1284 90),(R Z5173 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2276 107),Z6296,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3271 64),Z7771,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z4765 u8 8) u72 72) u78 78),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1517,(R Z5379 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2517 113),Z6790,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3557⟩,⟨⟨(R u92 Z1033 92),(R (R (R Z4868 u8 8) u72 72) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1755,Z5572,Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z6947,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩,⟨⟨⟨Z187,(R (R Z4160 u78 78) u102 102),Z187,Z187⟩,⟨Z1168,(R (R Z5063 u78 78) u96 96),Z1168,Z1168⟩,⟨Z2175,Z6008,Z2175,Z2175⟩,⟨(R u107 Z3031 107),Z7432,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4560 u96 96) u102 102),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1351 90),Z5216,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3378⟩,⟨⟨(R Z904 u26 26),(R (R Z4787 u8 8) u72 72),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1574,Z5445,Z1574,Z1574⟩,⟨(R u113 Z2552 113),Z6822,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩,⟨⟨Z1091,(R (R Z4893 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1850,Z5675,Z1850,Z1850⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7001,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24806 ok24806)
