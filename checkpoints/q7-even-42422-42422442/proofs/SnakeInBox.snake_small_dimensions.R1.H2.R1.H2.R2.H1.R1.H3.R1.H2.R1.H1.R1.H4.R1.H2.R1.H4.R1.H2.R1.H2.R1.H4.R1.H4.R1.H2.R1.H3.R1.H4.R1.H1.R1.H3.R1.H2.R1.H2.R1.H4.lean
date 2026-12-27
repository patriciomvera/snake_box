import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 9445795918614033694780) (lf 57349)) (node (lf 2751766537) (lf 6715398548333900709904) (lf 2751766537) (lf 2751766537)) (node (lf 141300197728441) (lf 864785694777147436) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 8781587002582412951560) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 878307490654584856) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449600047) (lf 6715371531134182948888) (lf 7449600047) (lf 7449600047)) (node (lf 100344827939109294114947084) (lf 8855337975369133785142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773255855) (lf 6936741461720796839950) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1140957193) (lf 864786796906020910) (lf 1140957193) (lf 1140957193)) (node (lf 7852204053) (lf 1143997876692320280) (lf 7852204053) (lf 7852204053)) (node (lf 1080978823225868432) (lf 1144026463994871884) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1153056760913395896) (lf 7231889378995314442276) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1802428) (lf 116561319559252) (lf 1802428) (lf 1802428)) (node (lf 137451705696426) (lf 1080950779504492574) (lf 137451705696426) (lf 137451705696426)) (node (lf 1810525) (lf 1098994319501459506) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 8707664936990316838954) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3252619) (lf 9445795929609149972560) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9371765723749927010320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840344261) (lf 927836087681400876) (lf 125907840344261) (lf 125907840344261)) (node (lf 8255283307) (lf 801730896981164044) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 878296495940796446) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 774702705234247704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 900825485033406528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 9445804900524521013262) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7527046288075924013086) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1144046255204171888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672121417788) (lf 8707691955289546227748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509813777) (lf 6198790635077291409424) (lf 6509813777) (lf 6509813777)) (node (lf 35738356146207) (lf 9371720700947792756776) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826975) (lf 1098994320172548156) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 8781478939281100046386) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 7600977371862391160848) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 7822239238048180518958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722466349) (lf 828760191729549324) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365067) (lf 1080971123556745246) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583670313) (lf 8855256894083166552088) (lf 7583670313) (lf 7583670313)) (node (lf 62127843434573) (lf 8855392024062220468288) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 9445498659048394145812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 954868685058244672) (lf 3691241495) (lf 3691241495)) (node (lf 3825655849) (lf 7379517371482252951582) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 950352989795991572) (lf 1827015) (lf 1827015)) (node (lf 9445881518900173848766) (lf 9003074047650059616292) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3020234789) (lf 6715326490739862650896) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117039) (lf 9371846801737359360040) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 7674692312553558081592) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 954870333050617872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 1080943083728535568) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 8855392014166615818286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 1062953972912341004) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 819749701120606252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1089971177395601554) (lf 9371846792941266337816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192721) (lf 8855392028460266979400) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 9002866873271107174420) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 109964250021960) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 7600959365160463040542) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777865) (lf 1153037514090479652) (lf 1777865) (lf 1777865)) (node (lf 17248952513) (lf 9002857875967457067046) (lf 17248952513) (lf 17248952513))) (node (node (lf 100617059377319) (lf 7822176171160722800656) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592313) (lf 8855220876281263800364) (lf 4362592313) (lf 4362592313)) (node (lf 1876133) (lf 9002812823478508863496) (lf 1876133) (lf 1876133)) (node (lf 3457353) (lf 9445795916415010439224) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 8781713133058793504830) (lf 1138821)) (node (lf 92919941079177) (lf 783705506442493968) (lf 92919941079177) (lf 92919941079177)) (node (lf 140750441922748) (lf 7822320301741961707564) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892521) (lf 846754799297871884) (lf 1892521) (lf 1892521))) (node (node (lf 110512261243017) (lf 927848735823216664) (lf 110512261243017) (lf 110512261243017)) (node (lf 91277957943849737030778894) (lf 7822176175558769311768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960662733) (lf 8855364996966898057270) (lf 130306960662733) (lf 130306960662733)) (node (lf 9372026984762365821102) (lf 8781478919489890746382) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957261) (lf 954858789453594670) (lf 5435957261) (lf 5435957261)) (node (lf 7852040213) (lf 6346436652957855711262) (lf 7852040213) (lf 7852040213)) (node (lf 1990867) (lf 1080977167783559246) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 6789203550022498926628) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080563215) (lf 131952334995552) (lf 2080563215) (lf 2080563215)) (node (lf 4362575917) (lf 9372026940224896368670) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 950363987328352312) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 8707691958588081111082) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 9445831973799331790956) (lf 1409359877)) (node (lf 129204361732267) (lf 7822284257551779889168) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412670172896167502018) (lf 954857685445673004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846266603) (lf 936838887815544844) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652990688889487364) (lf 878301993499017246) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485289) (lf 7084333434206809341976) (lf 3154485289) (lf 3154485289)) (node (lf 131405666967695) (lf 7600977398250670227520) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248952559) (lf 6936714443421567451156) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 107214598307894) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8855211861385427648542) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 950373879711924232) (lf 974937) (lf 974937)) (node (lf 115457138711704186634747998) (lf 7674692301558441803812) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6510092313) (lf 7084234350616960499728) (lf 6510092313) (lf 6510092313)) (node (lf 69823216672815) (lf 7084369471799921393704) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 1153037517043269712) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 8781496953679609561138) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 878288798419763216) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 918813497142902800) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101460473106039095364) (lf 7600923345159537033262) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110016824881924623227781164) (lf 846777889042399244) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 96216999387271) (lf 1144021518340046878) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362412049) (lf 7527136356769936703512) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192783) (lf 105561438552128) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443547861) (lf 7674647256766074994708) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282175639) (lf 1080969474624847936) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 8855256897381701435422) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1004396186398179364) (lf 1630359) (lf 1630359)) (node (lf 70927023841377) (lf 7010528451209908797478) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 774711505958748292) (lf 7822131135164449013776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325175) (lf 1080956277062631464) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 9445579743632896262200) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 107212048400400) (lf 40134926016521) (lf 40134926016521)) (node (lf 129754989961386) (lf 6346391613663047041048) (lf 129754989961386) (lf 129754989961386)) (node (lf 15772262603) (lf 1144009971320225838) (lf 15772262603) (lf 15772262603)) (node (lf 69826438094895) (lf 1153035862406725644) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842271574581174406) (lf 954857689941966892) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7852204083) (lf 8855355973274968883224) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595529) (lf 1144024264971616328) (lf 132505178595529) (lf 132505178595529)) (node (lf 17249001657) (lf 9445795896623801139220) (lf 17249001657) (lf 17249001657))) (node (node (lf 119307280490633) (lf 954875282128011340) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495894168) (lf 900806795214782494) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007699) (lf 950357389318963242) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 8781505954281794551846) (lf 3252619) (lf 3252619))) (node (node (lf 8486322024707362447522) (lf 9371702673355143708688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362575929) (lf 7527091331768779194412) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 9002866895261339729980) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 9445831948510564352062) (lf 1138823)) (node (lf 101716168319113) (lf 7084369458605781860368) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 9371846803936382615596) (lf 1614019) (lf 1614019)) (node (lf 1876137) (lf 765693303332175884) (lf 1876137) (lf 1876137))) (node (node (lf 7379454317793297612932) (lf 1080971123154092056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105904783) (lf 9371702677753190219800) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027697860) (lf 100063880413238) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856946257) (lf 8707709957593427836942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 663569) (lf 1080971124630487086) (lf 663569) (lf 663569)) (node (lf 31339772796967) (lf 756691605259616286) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 116556554829908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926889558125) (lf 7674647265562168016932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 122056462221454) (lf 139648916504672) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953559213) (lf 7084324435803647606824) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 1098994319904112696) (lf 1810645) (lf 1810645)) (node (lf 3359007) (lf 8781496949281563050026) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 9371810759746200797200) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 1080958476085887020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 846767993437601804) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270329483268) (lf 918841536971112478) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362461225) (lf 8855220865286147522584) (lf 4362461225) (lf 4362461225)) (node (lf 8781650092566125297862) (lf 918839885421969472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 9002749779680795328532) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876933) (lf 1144014371850010678) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 7084333437505344225310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 116009885581324) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457101795695841518534718) (lf 7231979450987862016036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 7822104113566684741648) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 7822284270745919422504) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 828737101985054728) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 9445588747533616136242) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 927820696397660176) (lf 4094009357) (lf 4094009357)) (node (lf 13490512009) (lf 864786794288775214) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 1153022668266995724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113811198713999) (lf 878307491728326696) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215908652483279650832) (lf 8855301930079440338968) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 62127843418185) (lf 1144019866925105216) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023667) (lf 6936804515414115024916) (lf 2023667) (lf 2023667))) (node (node (lf 12282224791) (lf 1144019869408149568) (lf 12282224791) (lf 12282224791)) (node (lf 35737953443865) (lf 7527136360068471586846) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 950362886474530852) (lf 6510288981) (lf 6510288981)) (node (lf 70927023611969) (lf 7674674288259443916838) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1026915284114751620) (lf 9371657637358869921808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105015642808479) (lf 9372026945722454507560) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315693637) (lf 9445471630853560107016) (lf 7315693637) (lf 7315693637)) (node (lf 3162431) (lf 9445588750832151019576) (lf 3162431) (lf 3162431)))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154468903) (lf 7379409281792660979736) (lf 3154468903) (lf 3154468903)) (node (lf 15772246155) (lf 7379562420672666271798) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058063) (lf 1153055653616320524) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140973581) (lf 1080958479508570156) (lf 1140973581) (lf 1140973581)) (node (lf 3422855189) (lf 8855364980474223640600) (lf 3422855189) (lf 3422855189)) (node (lf 114912724066449) (lf 954875277631717452) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248985273) (lf 6936723459416915230756) (lf 17248985273) (lf 17248985273))) (node (node (lf 972878684850667668) (lf 1080976073842098252) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685041835) (lf 8855355976573503766558) (lf 12685041835) (lf 12685041835)) (node (lf 1810643) (lf 950367284923760682) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 8707800042780114944038) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 7379472327789397770256) (lf 1384489) (lf 1384489)) (node (lf 8657575997) (lf 8855256905078282829868) (lf 8657575997) (lf 8657575997)) (node (lf 7449927719) (lf 8707709954294892953608) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 8781532987974186729532) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 9003074065242245660740) (lf 1204363)) (node (lf 828755251310133384) (lf 7822239221555506102288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 46734412161093) (lf 8855355984270085161004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1646761) (lf 1062930883167813644) (lf 1646761) (lf 1646761))) (node (node (lf 1006739467) (lf 1144021517937393688) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 7379472332187444281368) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 1144014369366966326) (lf 1695823) (lf 1695823)) (node (lf 70926084186193) (lf 8781587005880947834894) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114358941237384) (lf 1144021519413788718) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855654) (lf 6420241643651337650206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 1144030862041382996) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 6936804524210208047140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2080579601) (lf 1144046259834699888) (lf 2080579601) (lf 2080579601)) (node (lf 1564735) (lf 7822194198753371848744) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 950373883201585212) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 9445831937515448074282) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 4094009387) (lf 900799096754339856) (lf 4094009387) (lf 4094009387)) (node (lf 13490512007) (lf 9372026947921477763116) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 855777391849848844) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 86867861331998) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583834159) (lf 7379517368183718068248) (lf 7583834159) (lf 7583834159)) (node (lf 8781650092016033906830) (lf 8855365002464456196160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 6567806583544469602324) (lf 16846332147) (lf 16846332147))) (node (node (lf 954846693886673028) (lf 918839888039215168) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 783713203023888414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 140752454680588) (lf 1777815) (lf 1777815)) (node (lf 140204310388927) (lf 8707745998485074772004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368227) (lf 9371630615761105649680) (lf 1368227) (lf 1368227)) (node (lf 106115691372719) (lf 9371810772940340330536) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876131) (lf 1152996279987568648) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 9445795913116475555890) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 900827137522073616) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 9371900831738748370960) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 918829987938271278) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855504637150434525356) (lf 1062952873400696844) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911367) (lf 107213659013160) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835160998084624) (lf 7600959361861928157208) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 62127843418129) (lf 8855355999663247949896) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783987) (lf 9445561709443177447444) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677893641) (lf 927851487487967304) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 8855301933377975222302) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 1004417077119418404) (lf 6510288921) (lf 6510288921)) (node (lf 70926084087873) (lf 7010609516003201613862) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 30239724199943) (lf 7084306408210998558736) (lf 30239724199943) (lf 30239724199943)) (node (lf 9371810785588483047582) (lf 7379481350381815316524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 9445480638052814864392) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 8781587028970692018232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187370119) (lf 878297595049787416) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243495) (lf 8855148807692109463576) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 8855301946572114755638) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 8707610878401625505806) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361898505) (lf 1144008874291871788) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094107669) (lf 954846692208443416) (lf 4094107669) (lf 4094107669)) (node (lf 941365585509941392) (lf 1080976068271931468) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105561) (lf 6567806592340562624548) (lf 2105561) (lf 2105561))) (node (node (lf 14832607381) (lf 954876383787122766) (lf 14832607381) (lf 14832607381)) (node (lf 16845889707) (lf 954849988864278558) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 1098994318964588586) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 9445795906519405789222) (lf 3178765) (lf 3178765))) (node (node (lf 3825541159) (lf 774698307187736592) (lf 3825541159) (lf 3825541159)) (node (lf 1056833) (lf 7600923344060025405484) (lf 1056833) (lf 1056833)) (node (lf 1892519) (lf 9445588724443871952904) (lf 1892519) (lf 1892519)) (node (lf 3539285) (lf 8781587031169715273788) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 9445804925813288452156) (lf 90117)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624304824) (lf 9371810775139363586092) (lf 106115624304824) (lf 106115624304824)) (node (lf 1974503) (lf 9002947931467330224136) (lf 1974503) (lf 1974503))) (node (node (lf 92919001391241) (lf 900827138058944536) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449468943) (lf 7084306412609045069848) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323595) (lf 7822338321638029361206) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372026984762366017742) (lf 8781451897892126474254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361882121) (lf 878307492130979886) (lf 44531361882121) (lf 44531361882121)) (node (lf 4093943829) (lf 1080947481775046680) (lf 4093943829) (lf 4093943829)) (node (lf 696403) (lf 954876377143345230) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315))) (node (node (lf 14765490324) (lf 1080980471888609364) (lf 14765490324) (lf 14765490324)) (node (lf 137451571396778) (lf 86869740879902) (lf 137451571396778) (lf 137451571396778)) (node (lf 6510321749) (lf 1153037515030003762) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 9002812842170206535722) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 9445804936808404729936) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 7379562399781945344016) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 117111478853765) (lf 8855364991469339918380) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742763) (lf 828752495148040204) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 783715955963707422) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 8855211858086892765208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929432590) (lf 8855337980866691924032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194349) (lf 6272631656766815633428) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 927841589735833654) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7600833264370896437278) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 1004380791356112904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852565098911132447113276) (lf 9002839860469435924516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6510092319) (lf 6346364587667236257808) (lf 6510092319) (lf 6510092319)) (node (lf 69823350956079) (lf 7084333443002902364200) (lf 69823350956079) (lf 69823350956079)) (node (lf 8657838173) (lf 1153037515701092412) (lf 8657838173) (lf 8657838173)) (node (lf 3227943) (lf 9002839868166017318962) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 734170311808974864) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 7822338300747308433424) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 819750796135940142) (lf 1646665) (lf 1646665)) (node (lf 68726792429645) (lf 1062947375842476044) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 96216999387275) (lf 89620801880094) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362444817) (lf 819738703387082776) (lf 4362444817) (lf 4362444817)) (node (lf 44535523155985) (lf 954868682440998976) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 6789203541226405904404) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 7527091324072197799966) (lf 3825655833) (lf 3825655833)) (node (lf 2023647) (lf 1153044110086504468) (lf 2023647) (lf 2023647)) (node (lf 9408965512754617893054) (lf 9445795905419894161444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 7084261372214724771856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 918826689403387944) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990891) (lf 8707529810309797806088) (lf 1990891) (lf 1990891)) (node (lf 3522869) (lf 8707709980683172020280) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 107212048171024) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 9372026932528314974224) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 9371900848231422787630) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 1062957271447273484) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600770206283894702214) (lf 864785697394393132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094107699) (lf 7600977376260437671960) (lf 4094107699) (lf 4094107699)) (node (lf 114912858317001) (lf 1080973869248675912) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249001717) (lf 9445588731040941719572) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462613) (lf 1144024267454660680) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526441) (lf 7822320294045380313118) (lf 12953526441) (lf 12953526441)) (node (lf 14564270233) (lf 1153044111160246308) (lf 14564270233) (lf 14564270233)) (node (lf 141304291786944) (lf 9445579733737291612198) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 127005875364007) (lf 756683908678221840) (lf 127005875364007) (lf 127005875364007)) (node (lf 532543) (lf 783720901484331052) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 6936804508817045258248) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 9445831945212029468728) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 9003074061943710777406) (lf 1204357)) (node (lf 11342766245) (lf 8855220860888101011472) (lf 11342766245) (lf 11342766245)) (node (lf 140750441922744) (lf 900814489917128748) (lf 140750441922744) (lf 140750441922744)) (node (lf 1974501) (lf 936826793187459084) (lf 1974501) (lf 1974501))) (node (node (lf 6198790635083801870468) (lf 954852741401444376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105904807) (lf 756688306724732952) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629957) (lf 954863183003811894) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762097385646) (lf 9002839848374808018958) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 139273) (lf 95668451147822) (lf 139273) (lf 139273)) (node (lf 11363716799950966112276) (lf 6715371534432717832222) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1728659) (lf 113258019946574) (lf 1728659) (lf 1728659)) (node (lf 2089211) (lf 6936777502612443775012) (lf 2089211) (lf 2089211))) (node (node (lf 4228112399) (lf 131954482479200) (lf 4228112399) (lf 4228112399)) (node (lf 8389140541) (lf 1144001175227432990) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1004407182856798264) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 9002839863767970807850) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 864770299735310352) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 8855392013067104190508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726091) (lf 1062939679260966924) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797105876965343236) (lf 864780749256523806) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362461229) (lf 7527055291976643887128) (lf 4362461229) (lf 4362461229)) (node (lf 131405532717255) (lf 7822338327135587500096) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 7010501419716539875348) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704458261) (lf 1080963977066709046) (lf 5704458261) (lf 5704458261)) (node (lf 135802505339063) (lf 774706005648179230) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 1004417075240370184) (lf 729111) (lf 729111)) (node (lf 115457138711704186634616894) (lf 8707709969688055742500) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6510092305) (lf 7379382255796850196496) (lf 6510092305) (lf 6510092305)) (node (lf 69823216672799) (lf 819747497601056808) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 1153055659186454644) (lf 876645) (lf 876645)) (node (lf 3195179) (lf 9002857882564526833714) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 878294295977984016) (lf 2617319431) (lf 2617319431)) (node (lf 4094009381) (lf 9371864802941729341456) (lf 4094009381) (lf 4094009381)) (node (lf 99135164195684672269221896) (lf 7822284274044454305838) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057873101) (lf 855785088431357964) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113809185431687) (lf 774711505823563816) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583834153) (lf 7600923333064909127704) (lf 7583834153) (lf 7583834153)) (node (lf 53331750412305) (lf 1144019866924875840) (lf 53331750412305) (lf 53331750412305)) (node (lf 134706416615636) (lf 8707664924895688933396) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 819742001921966110) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 950357388916310052) (lf 2023575) (lf 2023575)) (node (lf 70927023841345) (lf 6789203551122010554406) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1026915284316102818) (lf 711647912404434960) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819226783) (lf 92367299018792) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 6936714436824497684488) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 8707718987882426777656) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 1144003925214478352) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 6420178589958019465240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1080959576402952238) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 1099008059235991564) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574514024582) (lf 954870334929666092) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094058533) (lf 918817895189413912) (lf 4094058533) (lf 4094058533)) (node (lf 114912858284177) (lf 7822347340931912024140) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023609) (lf 9445831925420820168724) (lf 2023609) (lf 2023609))) (node (node (lf 119309428007061) (lf 954875284275494988) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819341491) (lf 9371846796239801221150) (lf 12819341491) (lf 12819341491)) (node (lf 1007691) (lf 950360687853895722) (lf 1007691) (lf 1007691)) (node (lf 3318163) (lf 9002866883166711824422) (lf 3318163) (lf 3318163))) (node (node (lf 8486285992611741450374) (lf 6420241635954756255760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575929) (lf 7600878308063751618604) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 9445561702846107680776) (lf 16443547813) (lf 16443547813)) (node (lf 3408207) (lf 9445588753031174275132) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 8707800059272789360708) (lf 1204359)) (node (lf 12416524453) (lf 7379517363785671557136) (lf 12416524453) (lf 12416524453)) (node (lf 1630403) (lf 7600977387255553949740) (lf 1630403) (lf 1630403)) (node (lf 1974473) (lf 801722100888010764) (lf 1974473) (lf 1974473))) (node (node (lf 7379454317793767399558) (lf 89620399226904) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458746027) (lf 6420241640352802766872) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062970472298815690) (lf 1144014369366736950) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584211053) (lf 8781496933888400261134) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059465) (lf 95668451377198) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930791) (lf 8855193846986918133790) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1144030862041153620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926889558077) (lf 8707664933691781955620) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 122058542669974) (lf 139651063988320) (lf 122058542669974) (lf 122058542669974)) (node (lf 1581245) (lf 7379472340983537303592) (lf 1581245) (lf 1581245)) (node (lf 1810637) (lf 1153037515432656952) (lf 1810637) (lf 1810637)) (node (lf 3277089) (lf 9445579735936314867754) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 7527172381168909221904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 94566322274348) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 801734195516096524) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 927848736225869854) (lf 1171471) (lf 1171471)) (node (lf 3154452497) (lf 783709906368053272) (lf 3154452497) (lf 3154452497)) (node (lf 8191291231262545068174) (lf 9371864829330008408128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952529) (lf 9445471637450629873684) (lf 17248952529) (lf 17248952529))) (node (node (lf 14295441557) (lf 1144021519950659638) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 7379481342685233922078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 122606955347980) (lf 1777875) (lf 1777875)) (node (lf 141304358953199) (lf 8707718976887310499876) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 352291) (lf 684626314640162832) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 864783493874843688) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 846751500762972168) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 9002893911361545863218) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 954842292282884112) (lf 7315365933) (lf 7315365933)) (node (lf 14027399365) (lf 9371810776238875213870) (lf 14027399365) (lf 14027399365)) (node (lf 132507057627309) (lf 855787287454646284) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 927848736896958504) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124835161132335144) (lf 864774699660869656) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 44535388905489) (lf 7600977402648716738632) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089207) (lf 7674674278363839266836) (lf 2089207) (lf 2089207))) (node (node (lf 12282159239) (lf 1144021520621748288) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 7600923336363444011038) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385289) (lf 1004406082002976804) (lf 5973385289) (lf 5973385289)) (node (lf 70926889525345) (lf 8707691956389057855526) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1368103) (lf 6346436645261274316816) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 1144006672785571880) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454791) (lf 774708756306296856) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228243499) (lf 7526983234382605828120) (lf 4228243499) (lf 4228243499)) (node (lf 8634004080183119200394) (lf 7527136373262611120182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 6567779558648170446862) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140973581) (lf 1080971124496269356) (lf 1140973581) (lf 1140973581)) (node (lf 7852154917) (lf 9371873814539030609944) (lf 7852154917) (lf 7852154917)) (node (lf 132505178579089) (lf 8855392030659290234956) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007257) (lf 7674593222366639472676) (lf 2007257) (lf 2007257))) (node (node (lf 7969822186296669536392) (lf 112163273277516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16845873331) (lf 918821193724297246) (lf 16845873331) (lf 16845873331)) (node (lf 1810635) (lf 950373881993625642) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 9445669805729839185958) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 7527046280379342618640) (lf 2751782949) (lf 2751782949)) (node (lf 532537) (lf 819749698503360556) (lf 532537) (lf 532537)) (node (lf 1958119) (lf 9445579717244617195528) (lf 1958119) (lf 1958119)) (node (lf 3424597) (lf 9002893916859104002108) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 9445795923012080205892) (lf 1335435)) (node (lf 1400875) (lf 819734303461523472) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 918828890305691692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080990369708572840) (lf 1098959680723648524) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 2885787659) (lf 756694358199435294) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 7527046284777389129752) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 7527172407557188288576) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657969261) (lf 8781713106670514438158) (lf 8657969261) (lf 8657969261))) (node (node (lf 13959831694) (lf 864791194952532022) (lf 13959831694) (lf 13959831694)) (node (lf 93696104730989123407855638) (lf 6715389548831227346974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 131949717749856) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419804) (lf 7010591500505180471332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362330137) (lf 139648916504700) (lf 4362330137) (lf 4362330137)) (node (lf 35738356211759) (lf 774711501327269928) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 1062965523153518652) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 6936804531906789441586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 3020251149) (lf 8855337954478412857360) (lf 3020251149) (lf 3020251149)) (node (lf 15503843527) (lf 1144008871808827436) (lf 15503843527) (lf 15503843527)) (node (lf 68726792478797) (lf 1062942977795899404) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863667727) (lf 86867861594142) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583686673) (lf 7527091320773662916632) (lf 7583686673) (lf 7583686673)) (node (lf 1712209) (lf 927847084676726848) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 6789167512429386874900) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855220868584682405918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 950352989393338382) (lf 1728711) (lf 1728711)) (node (lf 9445881521099734106334) (lf 9002893903664964468772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400995) (lf 6198817656675055681552) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 7527172394363048755240) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 6936615357632695353352) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 9445831941913494585394) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 1080943082923098128) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 7822347324439237607470) (lf 13490495625) (lf 13490495625)) (node (lf 1080994218401956012) (lf 1071960072789655564) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113810124955783) (lf 1144021519011135528) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 7822320290746845429784) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 927851480844189768) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 8707709960891962720276) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 109964249792584) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 864777998195752990) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 1062965521542905892) (lf 14564368585) (lf 14564368585)) (node (lf 17249067249) (lf 7231970444888118886438) (lf 17249067249) (lf 17249067249))) (node (node (lf 88858040197222780681601030) (lf 7379454313390888255504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 7600842279266732589100) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 7674611221371986198536) (lf 1941733) (lf 1941733)) (node (lf 3375433) (lf 9002947957855609290808) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110512261111943) (lf 819744752580083736) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154436111) (lf 711652312329994264) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162573) (lf 864791192335286326) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 8781397854696597929998) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139279) (lf 1144021519279570988) (lf 139279) (lf 139279)) (node (lf 7852236857) (lf 9371900836136794882072) (lf 7852236857) (lf 7852236857)) (node (lf 8855378520966094717072) (lf 112158508318796) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2105529) (lf 6789167521225479897124) (lf 2105529) (lf 2105529))) (node (node (lf 1540244) (lf 113262784675918) (lf 1540244) (lf 1540244)) (node (lf 16845791403) (lf 8855392005370522796062) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 1153037514493132842) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 9445804913718660546598) (lf 3195149) (lf 3195149))) (node (node (lf 2751782921) (lf 8855211853688846254096) (lf 2751782921) (lf 2751782921)) (node (lf 106115691421881) (lf 7822284272944942678060) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 9445669817824467091516) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 9445831947411052724284) (lf 90119)) (node (lf 3825541129) (lf 7527055287578597376016) (lf 3825541129) (lf 3825541129)) (node (lf 1153027620231151800) (lf 7527172396562072010796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175128777) (lf 9445669789237164769288) (lf 16175128777) (lf 16175128777))) (node (node (lf 110511187435657) (lf 918841536568459288) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 7379454317788934766616) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 918834385984782390) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017710) (lf 6936804512115580141582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 139277) (lf 900827139535339566) (lf 139277) (lf 139277)) (node (lf 7852236837) (lf 9372026936926361485336) (lf 7852236837) (lf 7852236837)) (node (lf 1745107) (lf 8855392031758801862734) (lf 1745107) (lf 1745107)) (node (lf 8523849851) (lf 9002776810074652622884) (lf 8523849851) (lf 8523849851))) (node (node (lf 14765490324) (lf 1144030864524427348) (lf 14765490324) (lf 14765490324)) (node (lf 137451705614506) (lf 1144001175227203614) (lf 137451705614506) (lf 137451705614506)) (node (lf 6510321741) (lf 1153044112099770418) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 9445534699940041080874) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3187075) (lf 9445831958406169002064) (lf 1089541)) (node (lf 11745468587) (lf 7527136352371890192400) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 927836089560449068) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960491) (lf 846766893925957644) (lf 7449960491) (lf 7449960491))) (node (node (lf 111062084075659) (lf 878297595452440606) (lf 111062084075659) (lf 111062084075659)) (node (lf 1071961176664260750) (lf 774702707113295896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405666967751) (lf 900825486912454720) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363565) (lf 6567779561946705330196) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 927848737836482614) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 7822194193255813709854) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 950352988990685192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792886373586534460) (lf 9445561718239270469668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362280977) (lf 6420151563962208682000) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956063) (lf 783718700582027304) (lf 69823350956063) (lf 69823350956063)) (node (lf 8657838161) (lf 1153044112770859068) (lf 8657838161) (lf 8657838161)) (node (lf 3309863) (lf 9445561725935851864114) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696851320965) (lf 878285499884830736) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538124898317) (lf 918813495263854608) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120453641) (lf 7379562416274619760686) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 1098976173398310924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431691) (lf 107212987924510) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583834157) (lf 9371765728147973521432) (lf 7583834157) (lf 7583834157)) (node (lf 53331750412361) (lf 9371900858127027437632) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566549) (lf 6936777493816350752788) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 105564055797824) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558569) (lf 7822239229252087496734) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967)) (node (lf 2105473) (lf 9445831934216913190948) (lf 2105473) (lf 2105473))) (node (node (lf 95119098552453) (lf 7379409277394614468624) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 927833888658145320) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 9002677715489687502856) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 8781496956978144444472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 1080971122617221136) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365704237220) (lf 1143993478646038544) (lf 103365704237220) (lf 103365704237220)) (node (lf 5302231115) (lf 1080959575597514798) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574767) (lf 1153029265336860684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842263877932630150) (lf 878307491996762156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825623077) (lf 7822338305145354944536) (lf 3825623077) (lf 3825623077)) (node (lf 132505178595533) (lf 109959485063240) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 9445669795834234535956) (lf 2023669) (lf 2023669))) (node (node (lf 101715094462601) (lf 1144024269602144328) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 900806793335734302) (lf 12953526425) (lf 12953526425)) (node (lf 1777817) (lf 950352991003951142) (lf 1777817) (lf 1777817)) (node (lf 3187075) (lf 7231979452087373643814) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 8855193839290336739344) (lf 127005875298439) (lf 127005875298439)) (node (lf 8657575999) (lf 7084369473998944649260) (lf 8657575999) (lf 8657575999)) (node (lf 15906676933) (lf 7231952413996934955016) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 7231979464182001549372) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 9445795919713545322558) (lf 1335429)) (node (lf 12416524455) (lf 783705508321542160) (lf 12416524455) (lf 12416524455)) (node (lf 140750441906360) (lf 8855337969871575646252) (lf 140750441906360) (lf 140750441906360)) (node (lf 16175112393) (lf 1062927584632881164) (lf 16175112393) (lf 16175112393))) (node (node (lf 7379382255801213173892) (lf 107212585041944) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218744414351) (lf 8855193843688383250456) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 8855392018564662329398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372022478413690945710) (lf 7231970431693979353102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957257) (lf 107214061436974) (lf 5435957257) (lf 5435957257)) (node (lf 11363716799950965997588) (lf 7084306415907579953182) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1744981) (lf 1144027563506270286) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 7010564478907416199204) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572064459407374) (lf 10939760736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311917) (lf 6420241649148895789096) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369933) (lf 1004417078461595704) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 7674692304856976687146) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 8855301925681393827856) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 954857687324721196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 1098968476816801804) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121270329483274) (lf 878307491057238046) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3154485265) (lf 7822203197156533583896) (lf 3154485265) (lf 3154485265)) (node (lf 131405532717199) (lf 918839883542921280) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952557) (lf 7674584206371291693076) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268876947) (lf 1080971125167358006) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 9371720695450234617886) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 116009482878988) (lf 974919) (lf 974919)) (node (lf 115457138711704186097745982) (lf 9002857874867945439268) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1297089473536049168) (lf 7526956208386795044880) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 69823216607263) (lf 7379562412976084877352) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 1153055659991761012) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 9445579740334361378866) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 878296495001272336) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 927820694518611984) (lf 3020201997) (lf 3020201997)) (node (lf 12101460473106039078920) (lf 864786792409727022) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507057873069) (lf 1062950674377408524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938927759) (lf 878296496611885096) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583637521) (lf 7822284261949826400280) (lf 7583637521) (lf 7583637521)) (node (lf 62127843434513) (lf 1080969472007602240) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 9002812830075578630164) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 105564056027200) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 9371765731446508404766) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002143725928598) (lf 950360687451242532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70927023743073) (lf 6936804525309719674918) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8412490009117514285188) (lf 8855148803294062952464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1144006672785342504) (lf 17114325167) (lf 17114325167)) (node (lf 1597603) (lf 7674584199774221926408) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 8781505964177399201848) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79790579942186610048679940) (lf 1144021517400522768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129754989961380) (lf 6715326495137909162008) (lf 129754989961380) (lf 129754989961380)) (node (lf 15772278987) (lf 9372026949020989390894) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 1153051255569743884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 94568939520044) (lf 1187857) (lf 1187857)) (node (lf 4094058517) (lf 9371864807339775852568) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595473) (lf 927853679867445324) (lf 132505178595473) (lf 132505178595473)) (node (lf 2105589) (lf 6567788577942053109796) (lf 2105589) (lf 2105589))) (node (node (lf 828746454143238280) (lf 112161125564492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819341483) (lf 7822338308443889827870) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 950362886877184042) (lf 1007643) (lf 1007643)) (node (lf 3350935) (lf 9445588740936546369574) (lf 3350935) (lf 3350935))) (node (node (lf 8486322021408760414342) (lf 6715389541134645952528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532541) (lf 7822239236948668891180) (lf 532541) (lf 532541)) (node (lf 15369543845) (lf 7231970428395444469768) (lf 15369543845) (lf 15369543845)) (node (lf 3457359) (lf 7674728343549600366652) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 9002947964452679057476) (lf 1335431)) (node (lf 11342749833) (lf 7527091316375616405520) (lf 11342749833) (lf 11342749833)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 1974441) (lf 828743699054886924) (lf 1974441) (lf 1974441))) (node (node (lf 7379454317793767399556) (lf 107212585271320) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384971407) (lf 6715389545532692463640) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464516) (lf 1080963974449463350) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8657969263) (lf 9445579720543152078862) (lf 8657969263) (lf 8657969263))) (node (node (lf 9731948680) (lf 107214061666350) (lf 9731948680) (lf 9731948680)) (node (lf 34638307680295) (lf 756691607138664478) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1080980467123880020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926889492541) (lf 9002812838871671652388) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122058542669966) (lf 131952335093872) (lf 122058542669966) (lf 122058542669966)) (node (lf 1548461) (lf 7527046293573482151976) (lf 1548461) (lf 1548461)) (node (lf 794719) (lf 1153044112502423608) (lf 794719) (lf 794719)) (node (lf 3293473) (lf 9003074050948594499626) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7600959357463881646096) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 1144008871808598060) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 828755793682972684) (lf 16846250155) (lf 16846250155))) (node (node (lf 25840603766799) (lf 954852741804097566) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583686697) (lf 9371729699350954491928) (lf 7583686697) (lf 7583686697)) (node (lf 8781650092566125297806) (lf 7822347334334842257472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 6936723450620822208532) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117108257235077) (lf 900825489529700416) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 7527055295275178770462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 122607894986764) (lf 1777863) (lf 1777863)) (node (lf 141304358887615) (lf 9002866882067200196644) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 417827) (lf 8855121781696298680336) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 8855301938875533361192) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 936823494652559368) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 9445669812326908952626) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 8855391997673941401616) (lf 7315234829) (lf 7315234829)) (node (lf 114912455598217) (lf 900815589428756526) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152652) (lf 882808885621522444) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124955787) (lf 92369916264488) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124825265393434640) (lf 9371810764144247308312) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 62128917192781) (lf 7822338331533634011208) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 8707691946493453205524) (lf 2023655) (lf 2023655))) (node (node (lf 6715326495144419672198) (lf 918844288233209928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 7822284265248361283614) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385241) (lf 1004410480049553444) (lf 5973385241) (lf 5973385241)) (node (lf 70926889525313) (lf 8781478932684030279718) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833759) (lf 6715398563727063498796) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 6936723444023752441864) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 9445615772429915291704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 878296495538143256) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154468879) (lf 7822131139562495524888) (lf 3154468879) (lf 3154468879)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 6936723447322287325198) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361898509) (lf 94568939749420) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852154901) (lf 954846690329395224) (lf 7852154901) (lf 7852154901)) (node (lf 132505178546321) (lf 954875279510765644) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007225) (lf 9002758795676143108132) (lf 2007225) (lf 2007225))) (node (node (lf 972878684850667656) (lf 1144026466477916236) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16845873323) (lf 9371864810638310735902) (lf 16845873323) (lf 16845873323)) (node (lf 2056413) (lf 1062965521945559082) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 8781713119864653971494) (lf 3227913) (lf 3227913))) (node (node (lf 31338833174565) (lf 7600833256674315042832) (lf 31338833174565) (lf 31338833174565)) (node (lf 8657575993) (lf 7379562415175108132908) (lf 8657575993) (lf 8657575993)) (node (lf 2023655) (lf 7231979435594699227144) (lf 2023655) (lf 2023655)) (node (lf 3473749) (lf 9445615774628938547260) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 9445804930211334963268) (lf 1597579)) (node (lf 10994466657705893576714) (lf 8855256889685120040976) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 97926681115943859833552900) (lf 9371864818334892130348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1153002877057400844) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 878294296917508126) (lf 2885804043) (lf 2885804043)) (node (lf 131404458745999) (lf 7600833261072361553944) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 7600959383852160712768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194641) (lf 9003074035555431710734) (lf 7584194641) (lf 7584194641))) (node (node (lf 114358941237384) (lf 878307492667850806) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 7084324430306089467934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1144046255204073568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852675792889672658419772) (lf 7231952429390097743908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509813785) (lf 139651063988348) (lf 6509813785) (lf 6509813785)) (node (lf 35738356211743) (lf 8855211866882985787432) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 1062972120223285308) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 7674674294856513683506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 7315234859) (lf 900799098633388048) (lf 7315234859) (lf 7315234859)) (node (lf 13893165191) (lf 7084369475098456277038) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930637) (lf 1098971775351734284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81605370651179753903570950) (lf 107212987695134) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4362444841) (lf 7822239225953552613400) (lf 4362444841) (lf 4362444841)) (node (lf 44535523156041) (lf 9371873836529263165504) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 8707628896098669903892) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 927847087293972544) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 783713204902936606) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 1004417075643023374) (lf 2023635) (lf 2023635)) (node (lf 9445881521099733975230) (lf 9002947946860493013028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 140200686117047) (lf 7822320299542938452008) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 3260721) (lf 7010609525898806263864) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11208417415) (lf 927848735286345744) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 79173159485456) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311039013001) (lf 927837187193028654) (lf 119311039013001) (lf 119311039013001)) (node (lf 1067481769849749676) (lf 1098981670956531724) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113811198697607) (lf 783720904101576748) (lf 113811198697607) (lf 113811198697607)) (node (lf 12282388627) (lf 900803494800850968) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 8855365006862502707272) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 9002857866071852417044) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 1080973874818842696) (lf 3825410057) (lf 3825410057)) (node (lf 12416639145) (lf 9371810767442782191646) (lf 12416639145) (lf 12416639145)) (node (lf 1777877) (lf 1062972118612672548) (lf 1777877) (lf 1777877)) (node (lf 17249067201) (lf 7674692302657953431590) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120685952419553314) (lf 7527028265980833103888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592317) (lf 7822203208151649861676) (lf 4362592317) (lf 4362592317)) (node (lf 2007269) (lf 6789203534629336137736) (lf 2007269) (lf 2007269)) (node (lf 3408201) (lf 9445669815625443835960) (lf 3408201) (lf 3408201)))) (node (node (node (lf 84122371432581) (lf 878301993096364056) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449468967) (lf 9371657641756916432920) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 9371810780636921724982) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452495) (lf 9002758783581515202574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957263) (lf 819750800632234030) (lf 5435957263) (lf 5435957263)) (node (lf 3825508373) (lf 1080947480969609240) (lf 3825508373) (lf 3825508373)) (node (lf 1080978823360118928) (lf 1144026463994642508) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248755897) (lf 6936741473815424745508) (lf 17248755897) (lf 17248755897))) (node (node (lf 1802388) (lf 113262784905294) (lf 1802388) (lf 1802388)) (node (lf 104466222563498) (lf 954849990743326750) (lf 104466222563498) (lf 104466222563498)) (node (lf 2056403) (lf 950360688390766642) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 9445831935316424818726) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174537) (lf 774698309066784784) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744829) (lf 864785692898099244) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040911015) (lf 9445615746041636225032) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 8781713131959281877052) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 7674728344649111994430) (lf 1106053)) (node (lf 101716168335525) (lf 7822203192758487072784) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 7600959372857044434988) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892553) (lf 9445795890026731372552) (lf 1892553) (lf 1892553))) (node (node (lf 110512261177481) (lf 927831143637172248) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 7527028270378879615000) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 8855355989767643299894) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855513644349823500462) (lf 8707691943194918322190) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957261) (lf 918841538044854318) (lf 5435957261) (lf 5435957261)) (node (lf 7852236821) (lf 1143997876692549656) (lf 7852236821) (lf 7852236821)) (node (lf 1728707) (lf 9371900865823608832078) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 9445498667844487168036) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1080950780309930014) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 950362887816708152) (lf 8389402717) (lf 8389402717)) (node (lf 3375385) (lf 7010591503803715354666) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3219847) (lf 9445804952201567518828) (lf 872488965)) (node (lf 96218878664843) (lf 7600923328666862616592) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111747289221) (lf 9371873825534146887724) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 855774093314916364) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 819744752982736926) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 9371720692151699734552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 9371846814931498893376) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 6789140490831622602772) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 945853788350218387) (lf 954863187500105782) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015777091751) (lf 774706003769131038) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 1004406080123928584) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 7231970443788607258660) (lf 2089087) (lf 2089087))) (node (node (lf 6509764625) (lf 6715299469142098378768) (lf 6509764625) (lf 6509764625)) (node (lf 34638307647519) (lf 8855220874082240544808) (lf 34638307647519) (lf 34638307647519)) (node (lf 106390194929471084095537232) (lf 1071979319612260414) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326247) (lf 8707709977384637136946) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 734173610343907344) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 8855355968876922372112) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 7527136368864564609070) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 1153019369732063244) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365063) (lf 1144003926154002462) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583670289) (lf 7379562404179991855128) (lf 7583670289) (lf 7583670289)) (node (lf 62127843434569) (lf 1080969471202164800) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662549) (lf 7010564470111323176980) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 107215269396544) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 819742000042917918) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 950352990869733412) (lf 2023623) (lf 2023623)) (node (lf 70927023841393) (lf 6936741474914936373286) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125905692598437) (lf 7526983229984559317008) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 954855486422417448) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 6567779555349635563528) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 9002857885863061717048) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852274697) (lf 89619862355984) (lf 40133852274697) (lf 40133852274697)) (node (lf 129753983303844) (lf 6198817661073102192664) (lf 129753983303844) (lf 129753983303844)) (node (lf 13893214411) (lf 95665833902126) (lf 13893214411) (lf 13893214411)) (node (lf 62129856700463) (lf 1062963868517138444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574581174410) (lf 918841537910636588) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825623061) (lf 918817893310365720) (lf 3825623061) (lf 3825623061)) (node (lf 114912858316945) (lf 1144024264971386952) (lf 114912858316945) (lf 114912858316945)) (node (lf 2105591) (lf 9003074038853966594068) (lf 2105591) (lf 2105591))) (node (node (lf 101715094446217) (lf 927853686511222860) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 8855337962174994251806) (lf 12416524441) (lf 12416524441)) (node (lf 1007709) (lf 1004403883113906214) (lf 1007709) (lf 1007709)) (node (lf 3219847) (lf 8707718977986822127654) (lf 3219847) (lf 3219847))) (node (node (lf 6715398561535624495238) (lf 756683910557270032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8657575999) (lf 7379517379178834346028) (lf 8657575999) (lf 8657575999)) (node (lf 15906676901) (lf 7674674271766769500168) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 8707718990081450033212) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 9445804926912800079934) (lf 1597573)) (node (lf 11342766217) (lf 9371729694952907980816) (lf 11342766217) (lf 11342766217)) (node (lf 565315) (lf 900814491796176940) (lf 565315) (lf 565315)) (node (lf 1876169) (lf 738671705165299724) (lf 1876169) (lf 1876169))) (node (node (lf 7379454313395251101828) (lf 1080953530968047640) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384971431) (lf 756688308603781144) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280989769924) (lf 1080963973644025910) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1974385) (lf 7674692289463813898254) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1080959579020197934) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1080980466318442580) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 7231925407792333471780) (lf 2056427) (lf 2056427))) (node (node (lf 105014031999119) (lf 13087244384) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 6715389554328785485864) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1062965522885083192) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 8707709972986590625834) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 864770301614358544) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 9371900847131911159852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 1153011673150554124) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270128132100) (lf 900827138461597726) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583686701) (lf 783709904489005080) (lf 7583686701) (lf 7583686701)) (node (lf 131405532684431) (lf 8855355995265201438784) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177937) (lf 8707601874500905631764) (lf 16175177937) (lf 16175177937))) (node (node (lf 14295408787) (lf 107214598537270) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 6715398556030482104350) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 122606552645644) (lf 974871) (lf 974871)) (node (lf 115457138711701987074490430) (lf 9445579732637779984420) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 303139) (lf 7600743184681767469072) (lf 303139) (lf 303139)) (node (lf 11732696719620923899950) (lf 7527136365566029725736) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 106994141370981130044981282) (lf 639585914816921608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 9002866889763781591090) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 8855364976076177129488) (lf 7315234853) (lf 7315234853)) (node (lf 13490512069) (lf 8855301942174068244526) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823949) (lf 1098979471933243404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124972175) (lf 864783498371137576) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583834129) (lf 864774697781821464) (lf 7583834129) (lf 7583834129)) (node (lf 53331750395977) (lf 9372026958916594040896) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 9445534687845413175316) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546503) (lf 107215269625920) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 7379562407478526738462) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1004403882979688484) (lf 1777753) (lf 1777753)) (node (lf 70927023743041) (lf 7010591501604692099110) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1026913085091496068) (lf 711647914283483152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325151) (lf 1080956277868068904) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 9002749773083725561864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 9002866893062316474424) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605864921497911300) (lf 734173610880778264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1144009971320455214) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090831) (lf 1153052355081388044) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9346855575561) (lf 107213927219244) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236851) (lf 927825092565123096) (lf 7852236851) (lf 7852236851)) (node (lf 132505178579145) (lf 8855365009061525962828) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248985305) (lf 6789149506826970382372) (lf 17248985305) (lf 17248985305))) (node (node (lf 972861642219094152) (lf 112163273048140) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845889725) (lf 918821191845249054) (lf 16845889725) (lf 16845889725)) (node (lf 1827037) (lf 950363986388828202) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 9002893904764476096550) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 7084324422609508073488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575997) (lf 819749696624312364) (lf 8657575997) (lf 8657575997)) (node (lf 1892455) (lf 7674692286165279014920) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8707746011679214305340) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 9445669822222513602628) (lf 1597575)) (node (lf 12416524425) (lf 7600878292670588829712) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 918828888426643500) (lf 1613893) (lf 1613893)) (node (lf 16174882985) (lf 846758097832804364) (lf 16174882985) (lf 16174882985))) (node (node (lf 1138699) (lf 1144003925751349272) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 7084324427007554584600) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298815684) (lf 9372026953419035902006) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584211025) (lf 8707800029585975410702) (lf 7584211025) (lf 7584211025))) (node (node (lf 114358941237384) (lf 1144009973803499566) (lf 114358941237384) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 9371702681051725103134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 9372026969911710318676) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926889361469) (lf 9445534696641506197540) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 999903581552427150) (lf 131954482577520) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559213) (lf 7600833269868454576168) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 950363987596787772) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 9445795908718429044778) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 7822320286348798918672) (lf 3020251173) (lf 3020251173)) (node (lf 13893181639) (lf 1080958476891324460) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 846770192460890124) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 954870333990141982) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362461201) (lf 7084369463003828371480) (lf 4362461201) (lf 4362461201)) (node (lf 8781650092566125265038) (lf 927847082797678656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 9002758786880050085908) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408773) (lf 900827140743299136) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7822203200455068467230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 116011093688332) (lf 2023641) (lf 2023641)) (node (lf 140204578824383) (lf 9445588739837034741796) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351843) (lf 684626316519211024) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 864783495753891880) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1062924286097981448) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 9003074055346641010738) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 878307490117713936) (lf 10134610055) (lf 10134610055)) (node (lf 33538124849165) (lf 954842294161932304) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 7822338317239982850094) (lf 14564270277) (lf 14564270277)) (node (lf 1080994218402152620) (lf 936852081955274764) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113811198697611) (lf 107213658783784) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124835161132302352) (lf 7527172385566955733016) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 53331750395921) (lf 918844281589432392) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023607) (lf 9002839851673342902292) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 927851485340483656) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 864777996316704798) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 950373881590972452) (lf 6510288969) (lf 6510288969)) (node (lf 70926889394241) (lf 9445561719338782097446) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 56628540153895) (lf 6715371526736136437776) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200551768223) (lf 7084333445201925619756) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 8707800052675719594040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92919001325703) (lf 783715955561054232) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449468971) (lf 711652310450946072) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162629) (lf 864791190456238134) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507191861423) (lf 7674593210272011567118) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1140973577) (lf 107213927448620) (lf 1140973577) (lf 1140973577)) (node (lf 4094107685) (lf 8855392002071987912728) (lf 4094107685) (lf 4094107685)) (node (lf 1080978823360118984) (lf 9371900864724097204300) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443449529) (lf 9445480653445977653284) (lf 16443449529) (lf 16443449529))) (node (node (lf 972878684850651272) (lf 1144026468625399884) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819259563) (lf 8855364983772758523934) (lf 12819259563) (lf 12819259563)) (node (lf 1827019) (lf 1071972721200316458) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 9003074048749571244070) (lf 3293449) (lf 3293449))) (node (node (lf 22542605918217) (lf 7822194185559232315408) (lf 22542605918217) (lf 22542605918217)) (node (lf 8657575993) (lf 7527136367765052981292) (lf 8657575993) (lf 8657575993)) (node (lf 1892551) (lf 7674701293364533772296) (lf 1892551) (lf 1892551)) (node (lf 3490133) (lf 8707800054874742849596) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 8781713142954398154832) (lf 1335443)) (node (lf 10994736874783114616866) (lf 819734305340571664) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 117111747322053) (lf 7822347323339725979692) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 765702099425329164) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 7822194189957278826520) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 7822320312737077985344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657969233) (lf 9445795893325266255886) (lf 8657969233) (lf 8657969233))) (node (node (lf 13959831688) (lf 900819991971561526) (lf 13959831688) (lf 13959831688)) (node (lf 105015777091763) (lf 7379472335485979164702) (lf 105015777091763) (lf 105015777091763)) (node (lf 8117540287063797563540) (lf 139646433460320) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852675792889672658288700) (lf 7674674287159932289060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362330129) (lf 5829855753602429288464) (lf 4362330129) (lf 4362330129)) (node (lf 69823350956087) (lf 774711503206318120) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 1071972722408276028) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 8707691962986127622194) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 9371846788543219826704) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503777927) (lf 7527091332868290822190) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930605) (lf 1153014971685486604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81605370723237347941498886) (lf 1080953531370700830) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3020234769) (lf 819738701508034584) (lf 3020234769) (lf 3020234769)) (node (lf 53331750412365) (lf 954868680561950784) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 9002776801278559600660) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 4362543159) (lf 9371729702649489375262) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 1071979316391034894) (lf 1728663) (lf 1728663)) (node (lf 9445881521099197104318) (lf 9445669804630327558180) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 6420178585559972954128) (lf 1351717) (lf 1351717)) (node (lf 106115691307167) (lf 900812290893873192) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892547) (lf 6051198663690790535176) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 7231970454783723536440) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 1143993478645809168) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399305) (lf 954858784957300782) (lf 14027399305) (lf 14027399305)) (node (lf 1080994217999302828) (lf 1153024867290284044) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113811198828687) (lf 878297596391964716) (lf 113811198828687) (lf 113811198828687)) (node (lf 16308953267) (lf 900803496679899160) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 954873078608461896) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114783927) (lf 9445579723841686962196) (lf 17114783927) (lf 17114783927))) (node (node (lf 84628054252196339615170568) (lf 109962102538312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 7527172388865490616350) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1098994318561935396) (lf 14564368537) (lf 14564368537)) (node (lf 141304358904001) (lf 8707709970787567370278) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811084653856798556166) (lf 7600815242275805528080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592313) (lf 783720899605282860) (lf 4362592313) (lf 4362592313)) (node (lf 1876165) (lf 7674647250169005228040) (lf 1876165) (lf 1876165)) (node (lf 3424585) (lf 9003074058645175894072) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454789) (lf 864780748853870616) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228243471) (lf 6346436649659320827928) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947140) (lf 900819987475267638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 9445480641351349747726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957193) (lf 878301994572759086) (lf 1140957193) (lf 1140957193)) (node (lf 7852204069) (lf 83571205996568) (lf 7852204069) (lf 7852204069)) (node (lf 1080978823360086160) (lf 1080976069077368908) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1777849) (lf 7010528450110397169700) (lf 1777849) (lf 1777849))) (node (node (lf 14765490324) (lf 1144027568137027662) (lf 14765490324) (lf 14765490324)) (node (lf 137451705696434) (lf 9371900839435329765406) (lf 137451705696434) (lf 137451705696434)) (node (lf 1126021967398977738) (lf 1004417078058942514) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3293453) (lf 6789203553321033809962) (lf 3293453) (lf 3293453))) (node (node (lf 3825541157) (lf 9371720687753653223440) (lf 3825541157) (lf 3825541157)) (node (lf 141300197744825) (lf 8855301941074556616748) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927)) (node (lf 3473751) (lf 9003074060844199149628) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p31009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1347008dbd205e070c11087991bb6209c31982950f720dc46f783dd05a60ebc34787270d0940be0578dcd049a36d21a9cdd7037a02bc6e6902f05c21aec7018353015e37340d790551bb60dc41828deea0ab1ea43cf821f043a16b400281dea05f1ea4091902f015e373482a8353849608dc1a95055815e37340d7821f20a940be0578dcd02461ea43cf8dd7035e16b40ef8005205e41566ed837120a540be0d78237043920663478654902f02bc6e681af061e0c846eb81f303b92056191812505c1204e2ad854c8f9f1af43dbc6ff0a991eae2ee861a8f471a8c30d479380be07b23c8c6010a991e3e02090488eff06e40578dcd1bde414c17583051bbe380c19086bb20591dee413877a8edf0ef4342476d85020b4a168c79f104a1edc168476b8bce195a3b3c18f01c10b5e83f82d68bab103c2ea850f08391d960db902e8917122c242857e8cbf1dbc3c74517836e145a311c5e7039f06dc0e744418bf207b402e805f0df21b9c2a64431882210c21bdc5f30c35097e02c81ea8447209c3dc41e58bd6072e0db81ca83931de405440af815e07220e8c76d102d06d6412879e815f06c40d981b51bae376c6ef80af040e379c0e881c704be37bc17c82fb07d2370470186bb045608b4112837706f607920e8c1b11bae02bc1038de7036a377c0d98ddb036e41546e0803f03a217ac701837105f637ba057c1b31bb606dc11180af0bce09840e54223836a377c0d987911bb502be057906f0eca380a0e4c1b70446072411a88190395072611181b70392179c0e581cf04c600fc6f78dc1060e0be42208e028393088c30e8dfb036e37fc0578e03039241bc3b28ddb0bc2073c0128db5013611f482f461d836e010c2f681ce839302bc7018dff036e187430f86231c02376c3b2905b039237ec00482331b6a124414a847d0cbd1d960db825f1bde0c1c6e0803f0a2f17840e740af9bfe06dc2f581cb039e003c0128043007e36d46fd8dc10a2e02bc30e861f0c4638046ed825f1bde0bb46ef86bb0be6173a28bd0831bfd02be6ff85d108fa191c40a876b0efe02bc04d8ddb04be37bc17c84418dea379a111c1f10446377c3c982131bce0b8c17382e90a2e11046f78dc11c06376c11a81c504c641ec6da8dff0f521eac31187650ece1edc40987a10f9e420c1698647067e16a40ee90768ed31da43d148199b6a179c12a8dfe888306dc17382e91b82110470147938446377c3c9820b207d1f3e23a847d209237ea3c9c51720f9146640c87928a2f06dc17182e705d237bc6e08e0304be110601f85eb03a10cb6209805b095e17ec2204223836e088c6e0803f065a17840e84353a0ae376a196d07d044637040db832d205a1aec70182fb210d0cb628b8ddb038e08d41118dc1024600fc0f88d291a560c3c196907b0f521d943bc87b70f9e42141318def1b6a0bec1f4809b1c060b4c347835302ae04e428d85191bf600cc057847521171954844c6290c5615fa842c5171bb60cb483d87a90eca1edc8429087872a37ba842cdff046a07c417d83e91c060b4c841c69b0dda3812196cddb207e09cc1968df6a10305e42bf451784463704130825f1bde071c1bb837b044a08ac11685170d76380c17d907ca0ff1e7c41287b68a2f37bc6fb83dd1bfe06dc81681e51c060bec38c8de7040e0d546eb827918a107960db902d1bee048c01f8d291a56145c0f284150afe146436541e58b9e008c0f285cf00461b840a983388a2f06dc8168123007e34a4695820706aa0c8c192835b1bae04e413c8517120615342e7843f0045088e1118ddb20aa097c6f782f920f9415682a8de706e237bc1838e0306ba41fa3c8cdb504a2415a111c791061e088c83f8e03060241f283fc1b70bd61aec0e8800b05c11e463c88223844641f61098de6844708d410d82f9060237bc70182631b6a37fc04d862304461ea43b287b7041607c481f86ed1c0a1a6c1fa82d28f23084c6f382f9060237bc3c88e02a0f736d483cc09b047608723c8c1f1036e17ac35d81d1001e00940218db51bf60dac04d823b1bee09cc10e87a90f561d943b387a10f2241de1058dd68f2307742f785f10f22173c700847d0c4e37fa83ac1b703a141ce20880430bda10b2838c411008617b4217506f836e17840e5506d8b22149224bc8250f51124624b8573092141ae2358492a0d32054833c8030efd41962ad90638b22148282fc22320be1ea2830c77d0faf20843eb505f8eca1e4282ec1b70391416e0db80430bda073282cc8210f35415e1b88deea0ab0be41738def06e2377a3c8c779015d197e6da8dbd023203cc4f9465b8cb616cc32f40e9906e1e42073c0e7002203a2829cdcd1bde0c0c6e05051814615fa3f0c81f0fc140fe6eb82711bb5373e06381909b8b0b3c15b8ab09b7f36fc6e282f11b9d36fe17a82f31b7d115e2ce903e889f115c227854ca09f18cc34346358c6a08ca826c38320971c3c38685cea093104428d85e9086118c60db85ed03a118be318862f0afd411e2b18174a08b201c821c82d0fe14106416880689c7167421b846709c612ca81fc437096d40f6385873e967f119c246468b87660edc59f46898d1616ec344503b86be40e62b28174a06f08cc31a81778c6e15fa0b6c1770a7205b281ac14b032d40ce14d81eea06304fc095815ea05f00fc0e8502d82460b82815c1af0385) (ReplayFast.packedGroup 6 0x1b440b88175171e04cc038902d173207b45cf86c51fc63df41888fbaa11f423c3e485ad219e1c0429c90cca19f433c8475085828a43325c8c4ed096d23365c888cb119a068c0d481ab161229fc4e985652109434636b8700971b16842cc86cf0e561ca41cc83a90cc62e345cb80df032943362d090cca19f150c2a590cd876a064a3e4d0ab1742423c1b2835914fe2e3c5cd87c90e8a1d841ff8b9d173e1c142c385590d9e16640d3819d13a62c242d08195019a033c5c68b970752132439590a10b4d1f268478b9b06b22e3c1b28a7f21562e840d3819d13a62c242d087c907320ea40ca80cd17191f268558ba10b5a423c1ac90c917360d9453f819d16122e7c3828b8f027e1b3c19e85990e5620ec41187c906360ed41c98feb05de4042865c3051e2d43265cd90ab17421d245cf50c78636431641187c8a1871b5436885cea15b04bc011508f9722423c5c890ad17362e4486181a914fd430e5c888cb119a42140d589d2a10b16840a281910326373c060908302de01f4011908502f543063628b98a15742ac81f8b90a17f167c1e18192a17b1c2438385cea177142438386c0a0db141483650b98b3e1c2c1e78742a16f033c25945218a0a163c29050b58a0a148228ec41f0a3942ce2c984e708ce123a858c5db0cad42be282851c901b203c40650ad8aca29fc0d48b9aa157167c5cd81a303522c2453f814521530f3c0c950a78b3e0f5c33a8740812b10e42a640938126001c04a466d8c1619b23d1c5f30bb61e8a852c12902662e6428185510a29421e33d867f0b9d16b65cd90a5161216b48438b908b5b16b481f8ba0a10f16b45d0859f210e232c46681a9035629fc4e981451b9e0644060908302f542962d68ba1210e068c5c8875d033a29fc848c365081941562b28170a083199439643bb8b420eec82a4df78aca37da6e7c14f1b9d1fc606081908b5b1fc45c885ad211d376e0f1904a8f131e2428a47cd8faa1f32415c38b1bb51fc68488b991736154428190870d8620ac0bd81290a2a429482087f0a14b16b45848b9b033a29fc1b29087173e1c143a49095171e0ec420150a38c5a08ca850c805213f20dc41a509d8b321b3c1cf872a8b5b16b45cf509b8b42064c1bf814b02a20b822d6d087030242445cc882b210e2e6c3a485030d8615442d68807105a1fc428a9099825205ea2d6c5510aea1c1428185990d86169c2d69099106a20dc3f788290b26144438d8477172916b62d088cb03260dfc0a581510b5942662cc8399078e1cac3678b8ea12316448485097826605fa84ac5990d9e0eac39550938462173a848d0870301423e58481a317354236367839f20a5421e46588cd07262e445cd81a9034606ac53f8b0913a615940a285a11b9e064c0c880c1210605bc03e8023210b142c1b58126a10704c409680229057162c5cf47f3905a20aa38fc7f30e3e208c417507d889a41ee3f8882d0fb941de2b28365205d417e41187f2a0af0f1c82ac1510325414e2cc87050e96376c39590499056410641688388f131fc44168788a07f1c2c369859f0eba0edc39e502f828a05c2701c5f30e7537ee820882a8cdb1b4c2cf86030b9e1c24336873a9bef05240b84de78a0a1b2431785ce9bbf052436f83349bb71d2c6e6c7050e3d37060a28192838715743804037806e070a6dec55b0b22147a694c58f083e147a3d4c06f0f3f1e7c41287708f2718cc34247918e161b7c39e4601837218043c9478d8daa1e42139c80f0f1900c60188272815f08d432b40318062377c05782e51b9909ce6f380311bbe02bc6e686f505e6380a018c0311bce02bc6e682731bb60dc481743af8bf236f2139c273209237ba139d03f1bee09cc1b980af1b9a08dc0188de703fe06bc17e82ff1b82380c1d78d2903861e5c41287a920f534ae2f1865c9a5302bc6e68d291a5637ea824c0311bce02bc17b8dcca07f00c46f380af1b9a0dac817c2f71bdd37fe2b0854c9bf717642e98dfb1bfe010424590489c03164c2474dd78b86195a6dec05903dd36d60a4903a902f038402b854c902b068456747d18be61a123e7c1390f3716440c0441d881e11f420e477f837a16b635d82e08a3706f435f82e0889f176c32a43538ae60602169c5b50b861972111c5f50b9d027621c8022806302bc6e6803103e6375c0f88321037a17e40f6805d00be004c6948d2b0f9e0b82018c1bd06a60c8404e8ddb006217e410681ec806301641698dbd0d7600c4701409d86a602741378321037a02bc6e68d291a560a3c14583711c0237dc6f7824b04461a54702820d0881027619081bd013a0b4c10681e685a70c8410ec1bd00260b8204ec321037a16f435d81ef1c0601646de80311bb60dc43bf4031815e37342eb81af04ea08dc04e821d0f5a20843cd80308447113c1ee879904460b4a1a9cdd706a640fc13c83771bed0d4e0578dcd035e0d4c4128797205e146c018c0310385146e0578dcd0bae1bd4701444f837a02bc6e681af070e092c1828e030d7620542278dff0ba6070c8298025006e40b40918dfb0a3640ec09c444f837a1aec40a80af1b9a06bc6948d2b0bc60ebc0e190530bb240b46fd83250822010428d844f085d0ebe0578dcd006300c46da43539bae0ebc1a945a9813203cc05443af8fa21ea43cf80af1b9a06bc1878817063e076c2f785a90b5a17c46fb8001000a)) (q (ReplayFast.packedGroup 6 0x41e20edc3b50d1506c60d881da883706e481941df8362077a0eec1b103b908860d98220843f06cc10f440f881e106a24fc597093d145628185148a23140c28845a78b2a169a395c5990e5506362cd818c8e5b166439647298b321ca2398c5990e61128e2cb84a2893b165c24e44a18b2e12823e1c7d50f851ffe40788008eeb20843ba4799904e1e623f3c81f0fcd1ff641187fc8fcb20b43f247d38fa6206a3ecc7d30fb11e5640187948f0b200c3c2477790061dda3c1c8250f0516be40885ae8a631ffc29847fd8ffa14c2400c8010a612e5e2ca8b969b7b1aec092832305c114762ad858f0a391cbe2cc872e8dbb167c36e4d8f8ac643aa41bc35f1bed17562828dbc806b00d42ea43af83720eba12fc1b904bd20d62d08dce8c6b06ec31a47c58b3e40f2214c411085110be208842e8d83142436041278a16049a0e6c1b7039907b60dc81ec83df06e40f741eb837207aa0f4c1b903d1079e0dc81e68a4b1414292451f8a0a147a291c5050a4511ce20a847288571044215442d882210b2259c59d096508ce0dd8232896b167425a44b18b3a12c225bc59d096d12e62ce84b88e87167c3a1473b8b3e1cea39fc59f0e7d0b860de82e08f1706f481641918b42064239ec59f0e791d062cf87408f13168481a45a38046420c0a1816e832b021408f4193952e16b45fe9111033a069c58e89ef032a064c2d285a30f162f941a487888f17380c88d47898b5a184c5fa806b0b42373c4718be50f1214e40c880cd17ae079c0ea8f510226374a3c4cc010e8a15643a490f518062fec36985030e021b0c818812b0f11064e0ca8a9717fa067458e81a713de16b41a785a11b9e2a5c2d681930c262fd40358d8e832716845fe85590b2a1d6c6008c030b0e1c143c58be502a2064c0c8839907a2033c5eb8bf90cd21cb441a8837100a169c26290fb17e91e2e3ad8c0318021c145fe85870ab2165409f87c5106e1e1c40285a70c262fd403584cf222d1106094817c832b2ff45ff81950ea630020caca970b5a0d3c5fe8a97034e27bc0ce8b1d0b42373c2d6878b17ca11045fa806b032a363e6f58091007200f4880911521b63f52220cbfd033a2c740d389ef0f162ffc86c85a11b9e16b447184411fba13c4303845f03da37ac88f8c0088832ff40ce8b1d0f162f942d6844103291e2e5ff85a10b5a05440c983d121c506565fe819d163a069c4f7813f18022ff45ff90d90b4215642ca85870ec6169c40488230f16057c094911517ee196c31e8fd71bd2044c872819488832ff40d389ef033a2c74600806322422fdc5ff85a10b5a238c31e87630cb6363c7018441223d4486278811ea23f2ffc5fb865b0c7a07ec7a9511d82a20f440cbc5a1032d446e60187491801446627684f317f22fdc21a84190895445e5fb815f02524452888cbfd152e067458e905706d11f1641a87c50b4204fc367872b21760e648888bd6a22b164c0be511397fe300477284f117ee196c31e8ee8a1c3135431e9020a1b3132487090d8a22303340ca510f80720244886c0130271442e2338492a213067458e5107819a44161e591038b420652701c59f02a20f540c946dd8dba380a880c591026e05f287fc54b02e143f62ce84370a9943ee39386130ec543e60b68063089943de18083091e3143d62ae88e311ca1d243a98c0317fe1b4c38086c70cd91fc62d087f088a311442a650f38fee20ca878c5e10c3543be0ea8f62a1db41ec22440c78182031c01147df90461f7a875c145010a05ba874c4bd182d439e41b8599106a1caa85bc5a1086e13ac85b50e587ae438e15a8bd6a1c3033c5fc50df8fd21f6a289c5030a2543763698700a1b72fdc20c8bfaa1b3135426d84c917ee2fd42718bf8a1af176c2e750d5810a13d408e47918b3e1e42869c54902dd1fde40787f68fd320dc3f450cf85960b244fd50a38376428a85dc3a9214914ae85d866c863b14ac294831c8a3b141428e4d298a0a34a2860c5390a961c026e0c3cf0b3e3702855c5a11b8142a62d08192a14b075418e509789d2115a199c4670afd0cc6198854b0665424e09981490abe05c2832c57506fd415e2d090568f230f243c85063810a411a820c07d00e2008a81dc50520c92e8628184190a212e7e3829094973b20dc3e24b9b8b22425a33dc67b17292e6621a87fb906e1fec2984b958db21b742e74b938b3e42fc1e1854b0e792e3e2829062971b20f43f6c81f0fd92c262d090a88b5b16b45cd4a7fa096424a4e9c599075a4102466c3b10f930e4c20145ad8b5a23345cf85870ec22e743a287c921562e842cc8b8d171e0eec584819d034229fc4e98149207637dc042813317262e645cb86c51012417c8524b8d8b5a23345cf858721562e843828761173a1d142cc90c116122e345ca88350ac220dc5c98805172d43062d688cd173e161c8558ba10e0a1d845ce87450f9216640ce81a1212a29fc4e98835106e1fbc4028b9717260214860816c972f155c26d85a6972b16b44668b9f0b0e42ac5d087050ec22e743a28599171a20d441b87ef100a433c53f8559034e169c4e984c909b613545cb8b93172a033c27150cf973e161c3e4814502e2430609990c121494326284857ea1270f141bf838105be424a847c5f90c35232e06980228b5b423c58490c917361f242d688cb033a068453f89d30aca1c042a586d70daa) (ReplayFast.packedGroup 6 0x4e28c7c04108614636367918b8e5e42842d345f78b1214522fac5f70bea15328c4c5830a29460e2a885550aa62b728bbcafd23062e02865d1772312432c7d6518985de0bcc79751779e8a45dc802518789aa439e87385a6a30b2afc5a3819914351f363e687f8a307066452d45138832144a8c0d0f31b9945fe0ce8b4ca2fb1af43c5517b8d761e2a31ac37f0c6a0df28bcc009046545de1758fbaa2eb0ecc8b9c225070145c62c98180a2df08b42e748418f9a21023e0c7f70f8145b636790c7a18e20ea2eac08906b605248234423884604dc2ea516b8cea1d02873d0e7100945a62fc81eea2cf0b7c365408d801202328b2c3b9080943461ac90d097cb154c5f25163813e008a8b0c6190a011dae316876aa2bf135c26e8c04a2bb19d43e2515b8ce612c28acc5f32179455e31385cea2ab1d7486e4c018dbe19f460051538e160dfa8a8c5930305453e14d8686a2774184207423184620e02601c5930afd30061de90bd0e792ffe33e86790b9d2ff62f2842c97f703540c84bf988d612520cac147011d01fe0ca807f17ef04cc8194bf58e161d0a5ebc43709612c760a4817493df0a5482748e5810a05b20cac1951801238e36886c0832b2fdc094913b0e8a2ffc0ca8bf517fa2fec2c185510e92300c36986c50a2a1fbc3f4870b0e7619cc47184c517f1238e03f88e311ca1984339867517f22f5c21a84a3017602e458e913713dd453629b854b02dd45262f4842e97ef44ec3a28bff032a2fd45fe8bfb0b061544600874918061b4c362911517ee133c20c85110fde1fa48a4914b8e161cea8a4c6610ce62fe489fc435172144ee0ca8bfd227644fc60051478b061544267841921d945160658022a27f04a45fa8bfb0b06154403f913f0a2a410c40385a70976137426284cf13de2fe45fb81312287164c8598467228310bc2f28492a27f1b145fd513d81a60364011441b80b2106a89dc19517ea2ff45fd85830aa2300488a8bf7226b133c20c85a7100e410c89a4b3f89ca2cfa89cc367010605b289bc1450fe220d484150318da61cea5ffcbfd032a2fd45ff8c010ea62fec2c18b97100e410c2a89135083240c45fb51358d8a1442818cbfb0b0615446009031222944ce16f86c0a2631b3c395512f8c22173a896c5ed086144ae0a28190832b184c0ca51298a9605d2893c7ed101544960a28174a237412c2bf419597f62ff45ff819513de13842c1855118021d4c2d3880720861fcc818911517ee18f488d91238e4a0e1c0bd511f828e168a88dc6c51801446684f87e90e0a198c394852d0945065603f8085032a445e25d811e832b2ffc600875300fe02142c185510b4e201c8219031032a05b45fb865b0c7a1bd437d86c5205140c60949030832b13c40ca507d8be61a1a54bc4190b1241f4289407f80fe27bc54b81a717f9444e09f834302bd4446879871aa2131b1438d50fb81b6064287bc54b215143d62c5812b206143ae30c8611085943961e790d98e161cf204ac057012941ee38287288cdf15ac394446d88da19bc258503d80720232226c44d0c5f41ec28844ad8c5e12b42395035886e12ca6e1c46b091d165621a849e88d300f421541938bc6195a0a9c4690afd05360a9814c80ff165425d8193152e2ff403f8bf7099e12fc5fa8bf9010e370c08e407f832640f45fe85950976238c47290d917ea13145fc811f00e601fc81a50d98326165425d8087023d42b68228510a07b2a5c5fe859517fe4364884503588ce164c8598493023605f432780c5215a10ba6e1c0cf22112e365c6849c97cb1064289878788fe1f9c3fa4595952e2ff40ce8b1d0b2a370c089819102a22f94881903d00c640d45fe8c01073215641a183cf02be300c3c387050e921b3c8734dc3a06a2a5c5fe819d163a20d42ac85950326238c4728c0121ca370c8758bfb026e04bc01180c1022943ae5fb8bfd21ea185483cc61909ed370e54b859517fa067458e903521ca2fdc60085870ab2064c8198bfb21ea2fe4875815d1b8613d483c8bf50fba10646f44dc397ee30045ff865b0c7a370a87ac58709d613b45fa8bff08321d4c876d0e30a2543ae24c861517ee30045fe8bff0cb613dc31e875322263b5437886c51dcd439660085870ab2238c47284f317fe1d4c2d38807208643948188bfaa1cb164c0c09115106a16842828137025e008c23580c10afe0dbc8815035952e04a48199034a1c7410c86dc8070b4d433e2c4841921da144a85dc14b00451cae382872aa0f313d488c8bf4a07b04ec09e8191163940de2f4842ca06b04ac5fd459597fa2a5c0ce8b1d106a238c472859517f64404819812f0046030408d50338b2205f2816c14b024d16565fe8a97033a2c7441a819311c62394816811f00fe021c5fa811b019e03045fc8023086a052c2818c010b0e15642ca905716121b145f28c030a2a04fc36787fb0fdd40c63628514a05b04ac54b4df78c5e1a1a6f4d0430a25379e2ef842c9b9f078419c4631808618c25c8c465093920b6020842c904f119c25948258cca0ea43974823890615fa410c70513a5207e01c803d0a3d015602a854c829b053401147e3898218f423f849d0fd21f8a40dc6c71bcd20560dd903690231b3c85d466d8eb619b2407c1991029200e2aa903090030c1c87b47d5857a433a345c59d172100de2ec8036883b174420e41b38366))) (q (q (ReplayFast.packedGroup 6 0x164c32b92c7872e0602962c6c522214b0e208841509294b067668ed705ca3ac295fc68509714af6059806302294aee95d88630332223295dc19d0342211295cc6670cc6246295bc4f5256509660df824504b208fa95ac237049e3e224b3c363081925664b384bf099e25624b3c967098a25528fac55f23e9202e3f3880aa567104420980850ac611828d2c4ed2349482e2b1920aa543393411e8e34a34b1054209915a878713d40454155a5421d343ac87530b9e1d144a783c3133a05548d2817c82ab167c20886d302aa4aae2ae85910a3d055646286cb02aa15940ce889482ab4aac0aa52b18aba147a0aac5070042104c00b854d0e020d940aa43c38e9a1d4c347874507854abe2b2850708261b5c0a4854c8787173c0078021133a1b4c9578133112a069c0ce8869118a0f0c3a091032432033c8e852af8d9604e41b2856521b94ab61b29054a5570d6438052a98342215a953c19d11594a862e792a1128e1d544c752a5833622f2950d2a10b9d4a8e1d98408a543263c3a3903f13254a7e49d841912854a76062846f09654a6e3ad9030a533484432a86290e754a5e2a885a6a223162c8888514a52b07841e28338a13b1d2c84e512f879a4362392c609225d1c7638e85670e49487604f863324394a4e3a2840ca5232a94947c19d18654a365dc8b0d07562ea2945ca2b195a4a262698ca0a50f06844d45285a4c222b2941c1a1033a26e269fc18b1a7d4a06003800901d5244e48989150b9d49fe664927d96b60674569527b837a06ec1c152798d82173a93bc19b151549d60d48a68a4e7066c59352718336068c550526f864e49b62fc81e8a4d730cc3a88c3a91ab235c46a9040a4d318543b152678bc2085401d81cca4bb083c92e4d538eee1e72690cd210ea2346a693cd270402354a932c45f011d498e1dc8402a4c30674440525f8bf207b26b3cb5508322d3a6a2d25f1a8a07fc6b3525f83f207cc6a7525d8bf2496e02981eca4b333240d08b5aa4af17f40f4525580b2079a636cc6d0e921d1c6325253989202dc50152518c3e191a927c3a5075630f2926c7570e9631a2925cc4d0e92314a924c039011d48fe2fc923ea48f014c0f5523380a6079a69ec5f903d5348e2ce80ed020204246918d3d0d5e48ca922c0ef009201b2921c44309ed49062ab8c9ea47f07ac00b85cea47b419c054523b809648aa91cc5fd03d5077618981dca46f1d643a787551a3d48d602780eaa467117c27f52318c4a0882917c04d050e48aa916c5f30b3a167c31386a30d0548ae2f881dea4531a3c9084a67a4522c4453381a7137548a6914819d03422682914ca8b0332278a913c5fd04bd14be02c80ea86330be417e8f2c862f0c642978316a44b15842b28090a447027c1468232a0c300cc207906101554886015902aa29f189c2fe86a70952453a90fc45520e5487614a8232a437026c13882209d87486c76183031e11486e17682eb1d4d48661df8d06a42f19a43965215886a131424f4ed38cce13242504ec9833a068c5664ead9d5a3b4c78f82f11f39337666e8cd9098a33ba756cead1d920bf47884ead85ca0b9c756432f865e0bf41738f12865f3c841788f9e824b049419782e099a7135466952138982131c66b4cd38992136c6694cdd897e133c66e52118c4e1952907c1130a0143863a990e08ce301440b08256891b19c421d84b0884b163c23384e50c9e1094246520d88b6177c01e842ea41702140b7860d0a9210c423052098aae13142d352078aae48162c385a6a407132433192010e5214a429685a7224e1272900c83d107e1fb4406849d0a4e169a8ffc55709b6439a8fec03d0bbe116c21651fb8c5a179c1308658a3f3068453651f784c247828fac1330a3d3bf6786818b1ce5095e01c8090848b091412b8e370486389212bc2491df9091672c8f2b04823e3a11fc23f048a095c781423f9c7608fc7154a8d951a067458951f3851e07a28f8cf29049a395a77ec25b1df947be11d8e40a3db3c1411e8f40a3d738b412a8f40a3d30bcc77551e79c5e09547a14fd19fa20b9479b4ef99df208f411b8f129df33e041278ef89d9b479c7668f1506023a92766c2ff05fa3b328f3cfa31d860c2478451e5847608dc71051e39c66093477c51e18bce072a20dc5fd0835477e8ef84d709c22ba28efc9b509aa26b28eec0410045476e2c285a6a3b3161426a85a6a3af161426785a6a3ab036c06a8022a3a700fc021851ea3a316fc2e28686a39f16cc34351cd8b2242ba8e5c591234147262b5849c919746d481990a9220604dc0a788caa38f15d41c051c58f1a07ba8e1c4ff0ab613f2694c46f0045156e2ad8d28830b164409b8184971b19a421a8465171a1cc2063d1b5018e440a8e0cb950e8146fe06180c900451cfe85e867b8e7a19ec39f51bd872610228ddc087023946e61da8408a36f13d45b451b5829642a28d9c2ef063546c627a811ea35f052c86651ad844a09a28d5c7e9097e46a623284a0a177053c85d4d07819a440a631cd070cce318a8d3c539217d46962ba8b929733165c5cc51a381be440a8d0c39302fd1f060d389ce861714543e0830aa33f1914390519da33a08dc126824b1c6d46768ce8e1f04a23bf28cec23b047238928cdc237049a38f28ccc12102a94436003910ca32f00fc8cac5eb20e9464e5808b850332297a8c8c0090032) (ReplayFast.packedGroup 6 0x123a9e0c2ab058628328b4c08302ea08640a39168a77f13cc24853bd8b6e008a9ddc4f302354be623384e7092525763f9895c8fab1f5497c92f713c92fc6322863d17e14ee631f871ca76f0164070513f897a44fa6e2cdc5134a0ae44da53b583362bfa9d9c67527314ec69d886730cea31729d8cd090d0231929d7c41919154eb61648bc8903f207c0b953ab872a060a9d4c6df07922fd29d3c5e508514e961ca817aa74710dc27592dea7430af44f1519f8b1a0e348cf539f8ed21df28aec3cd22b94e762968b90813b104c04e5305871a4c129cdc6390e394e6636f83d30e854e5e31e871aa72b04ac38f5393846e3cba828d05110294e461d2839d19254e3e9c782b9058a2f7a9c7cc65055630c29c6d38d18ca0b2c5d2538d85620ae45e4538b8aea060a9c4cba5055616b29c3c3a5074231a29c2c3a1073a310a9c1c3c5054d4e062758456a5fb130405d92fca6ff066c55f537d9e8a3bac1788fbaa6f7047c2548114a6f349c403f537783362bf29bac19b16014dce7e383031e453b0e7618f191f360bc47684e9d81f63a729b8c1ef087617f425c534f8b624d3a9b7c3af04314afe2df84130b8a105495f536d99260e9c634536b82920ce28b5c3c122d546c604291b0a6d32a2403489b0a25b010c8965367885601040bd53658bbe10a29b1c6a70e754d8601f81cea6bf00fc994535d887a15329adc1e703d201743c65359836e06ec1325357872e196a6f3c4531bcd4d563858380a6a717943158654a6a318b432a534f8b7619529a6c03f02714d2e027808a865f0cbc76a8eaf05ca3b2a9a4c2bb18854d1e4d982bb155d4d162da85c30ca94d0e23284bf0cd24d06900872ea67f069c4e0533d897e476a99dc77f07054ca62f390748ebf0e4c3af9328a28b03148a253398ebe102a99bc22b07014cd6322838f0e394cce0cc8a08a66317ac0e753038d62046a81dd03b26054cbe7c9824b1e0d4cb62c8857ea657066452e44b58cee034425a42a1844a0a82994c3b708114c9e26784d713554c96414909f173d4c8e1cb817a8c9b19342e75321834e2742509c4cf09ae284a98fc1a7137d4c761db90d8a63719140538480a63344dc6c75317897e32e298ac66924014c4e0678190a623069c50e530f8e0a439a986ccc716b20674568530b8bca463a94ec43725394c26029808ea15b133c20c90ad0b4d4c1e2cf870b20a20e02982c6450e394c0e83985249477133c51d52d18d86369e2af92d086ab0d544664d3f9a7e369a980c39503014bfe15c82c515254bf633391a8a5f7001c00480e0a5f31f5416185aca5ef0b2c16285aca5eb427c84a52f3825e04dc01152f1879a1c2c8b9c39522e54bbe20985070a99447e8fa855f206e4b4229cc539223d4bb673882f31c8d4bae7ea8fe108fa39428f6d1ed049e08dc7ca50ff8a6e43fa030c14700c14ba623780a4a5cf38641278e0ea5cb06f40dc8336a1a714d486952e387e60fb47e452e187e60f8c1f68fbca5bf118496ec5df08614b6e0d181ab139d4b6696c819f03562de296cc9c90346294a317c4d909aa130452644498c5e1122498c9331262420a96bc14901060d6c0ba4dcf87a61b7c0a4835b1b9d4b5645388a900454b4e0a3807902dd4b460998b8ea59f0f2c854503581a213ac81a46d98dbe1b6417052c981a21a0425b43d182a20f4485451bb89ea46ea289c5890a254a5e0a781210045493e2e081b90376171c34182a0a437486c0cf923f834626ca90dca770356267a90ac0c900e60452909c1b9247d348e0798d22a4071d3490151198e8e4462256c57309592a5e2a98a96a19f154c86751f3875a493a8e4c23b243533766698cdca2eb132490948258d9e20920a5c14b03210c661808318a1eb0e448ba48218e8e2082407c19f101d200e1a188029f53167c7d4509d8b064a5a7f9c7052139370e2fe91f28d7f164c6e141af8aaa43d201bc1af006d1076019841c8d7b1af42e185bd0d0e1afc3a14fd38cc647243964d29896e12d421e8d2890271414409449d898a10d424e4fbf8a0a16442bf84ad814212b23f1c4650b1a1f8a7d9c46524293ea628384130aca1b4c2a64fa79f86392423e8fbe86c30e4c1b08fa18ec210321b0c39322e20d8420891f5001e16dc0e785c90d96171432a826d11ce3d2e9678f4b05f60c147904f4b9f863ffc17f8f2a86c30e4c20891f50b9216dc36592cb0b8a00842df8017010636d4206840305c21d841d9868503de06042c992c91e963fcc1b082e91f8639249688fbe86c33ea47d3869306c2265a7a5c5bf082247d42e485b70d964b2c2e286851fa63ecc17d8f4b1f3e3e8413e869312213f4e17782e31fa53fce2088ff31cba4b447ff4fb388223ecc72292d11f6d3f4e20891f50b9216dc3658fdf1fa6393c968c36108fa25ca473c8e711ee25cc3208996a59f3f7c7a082f71ffd4736041861aa247104420a859309e6123a38fc6c50e3e14524c1c365080525762c6912292ab15748e64361a586239c1cb817b025209b4208800f0b6e47d496781cf06c2020c201840d07321d146da8619030216044ae896f12e225dc49089550e0a1b3c8ff495d8c7a262c4c1914712b9239e473863d0c8a23ca473c9710c7e239a961c59325854b3e00785b7072e09b40e78361259b0edc20151f58b2247d2965c3650aca4552962c55125894b262e285b70caa)) (q (ReplayFast.packedGroup 6 0x1c14367836510c2217c3b08a5523fe503451b89f700f2420c11581810aea164c1c18269268a1e2a521ca53293a28a4430885f02ae52a4a5894b32322295c0ce89c9076a518c85491af0b26419494b82e114861dfc01f94b50ec229549a2863d0df63d2aa5ad49d237228a2a59c17b296352741c98a28a95352a482b89c8a95f0efc20454ad877e100a8aac75d0e82455439e867f0bba42f2a55c3b9081552a60ce8a52a94f1d2452b54a58cd211949009216a93b527496c8a53035226c4a51c145259d054e0a985cea943017c0f5466d8cda1c1c94d549d940e527452a82b10c2a2782a4fc4a11009527652992d9035226c40a292cf0572281aa4dc3c72155411e1e5837e80f3051c03c9046a933193c2e7549782a242a2a4ac3b30465505614685f904bd4da6a0a8cc719961d1c6644bbda6d22ef40358065146d4da69b48adaa927177c2175491846a19622ddc5bb0c35523e3ab8c30a91b194c24852898c0207b402e854ca4a34a24515425d84c2499a123c16702f509160088009011508fe122823f04ba091c70f4f278b4a28aa6a9cf2703e63d6a348c69124a11ec60168d5300dd1e9e3d387b103bf077c0028220a3470efc8d14fd3a13e1fa433184a103163f4a220d043088106560b8819502d9472e09991caa91728944e381a314895226a4482fd05e23e92a44ced905ca3b3aa43c07f034a06a44fc5287a43629bc9438acea90b5214a438eb305da3c5aa43c30305d63b3aa42cf2f1dbe0bc47d640198026006407254838012520aa34c3b328d1520e04f94329aa7354c01b546b8cca51729c4d38905620af45ef54318c4609a482e53bd901a427285fc145217d3db60db93bd039d37e67b681fb03e637e479b8fab8076145a220c4410a2510862c9842081df012401380ef00dd3e8ea35943083bb07e40ee4f15a9063c547d582f71f45520ea418f2d05ca3f1aa41c2e305d63c8aa40cb4d03422882a3fc1750a7e15142bf547d834227eaa3dc1a1118151e6a0f8d82a8ef04c40bd44a18fd2427c2505475a15605fc1fd902ea593427c3f4866925921ca2a39c62d0c520e02a38c5650e014ac695886caa8df013413d81dea8db3a9c17a8f22a8d7093c125824d1cb150c6a358253286151ae71582511e5551a61c88402a8cf1b3c3a890e6a8cb141428486caa8c70e4c0c044a189461284296866ea8c315240c8545f86ae418aa2ec3a903aa3da2103c327040d516e1309328840f0a5c10381e6a8b3015c02d854d02d61574886545781da501c65084df198d3b467688ed7060a3a9aa2ac6c528a71c7c2949052a8a318dc119544f833a2a4aa26c1a300fd512e0678bdaa89331443a98c4ea88f31e43a98c7aa88b246c972c1490dae4b92a21c74918f54b961af92e49a33510c3a887571a31510e6618749198933a667487490eae329a9a9c057233146262a891888a3f154428f51338db644ca242c48526a5144e2a98512a5a7158c96948d5810623528ffc74d23fd2e3625e8b8c889b154c226509ba7be426a8b5c6d30eba45aaa20c6bb0d9545961ac9164a87f50fc3a8875914c550fe518874d145950f635986ad0921345668a875919855046a088b0699d332943a88ce8a8770d341a18c7aa8730f345fa54378cea4a6aa1ac5eb0d9550ce134862304c950361c7940ca8630954712542f8d8a4ee2a16c5870aa21c7aa15c021001e04e29a6c12326992ef64f08067177950a62f08764a84f0dac19c54258bc61b2aa11c71b05f61c82a10c7050e41382e0808e0aa83f142c28482e09fa71cbc2968fd2a83b18541b4541b8eb61e42a0cc6eb0a99505e11780a4a82b50546688753199d50563a687491999504e3a48ad2a8231d343a48b02a7f70d2440853f3a7f64fcc65153fb89b64feaa07c4e70231503631f87208a431574290539d875a485a964c4bf27394a7627592c88c1b13ac94e46058c1a18129d9c70b2765181630285cea817161c3905407a80e288c2708ca2a8131254248846709fd09267838f43049238ba9b1c6b126c5501e26e84db145950162c38dcca52b0d6c94a451f8b061442161c2c3059216b2212c5050b3a119c2728424866716741994427884e147a59fc067006112362ce848d219111b635f80e088431394233848d0b3a10dc23690c90c9e108459f50c98b9e412c86443bd8dbe0ef43a0515b88ce13948ad540389da456a16ec43727b1049e16e8126a7e7136c9f95401a24e48229ffd1bf02294ff60619082a7f7132464e443b887615329a1c58526854fe60e08f24a62f04cc0b6512989aa4c5a29bc53722514fde1d68c4ca7eb136c26a8c9aa7e7131465c53f18bca10c29f7c19d158d149682e861d026e14929c1c1e127054bfe20c8af4a0ff4bfc55882ab154506c616a907f03614fb63e987a6a7d700fc82e514389ce450a9f4c4eb01d54f9e9d180c509c54f9608a811f016612ec24f53e383f648ea9f0d2f7057a2f22964c43725914f7e0de81bb06f94f7601f9330a7b7066c56e53d981a219dc345511b8ca609b2212c425091a446a9ebc435097a112a9eac05903d942960a083a721494f4e2f285e3215d209e2738826a35312fc05d91a8a7a3067456453cf8b76195a9e6c39322e14f2e2c5871ea7930ef420553c7901a48229e2c63904aa4a829dcc38f27714e562c59394891f13c420f848ea78708941325141a282) (q (ReplayFast.packedGroup 6 0x4d0c61248f5981e2cac9bc88f513fa06ac6194c0f986623d48aa49b18ec226c247acc3311ea303ca7b807f07820d945fb8c2d11ee4f3460d48f7899e492247ad4f700fe0d941e08c3329ee01fc2b180852a0204a447a8bf7185a540ca7f8b2b11ee52f49f38c250c2630dc264909d100a201c82191890d864b2c7e98c3aaa0b0d5c58e5501810a53dca80807eaa070214a7b807f026254061b2816ca9ff53dc03f814511ee23d489b92aca9ef30cc47b88f529ee30eca7f8b2b028a441ca5c949b26262f8c60d8bf3184a1b3c49654ff834630caa7bcc331b8253daa7ec55d171d53ce0449310a9c70f5c683510581be4412a6cc63d204d4f969eb806327c95356a71846902d9529e8e991948893154c20c84bd086a11228afd15f13e6133c4f8548f8dae15320bbc17707094fee27684b0a6f3421403f5339828e05d21dcc3b9248d4c7698e8f5103e63c7a98ec1ff03f23bca939c3b5081549ae09f93fa87830f04935807f24e61d148eec3930819374e6e981f31b91469e0d389eaa2d70264a535159833a2a7a831c43d00c119d6042906300f205b40a191dc87830f0481f807f291e23d447b866d0c2a19d42d682b117c545560d089fca1ef066459343c1a9e60f04a7e86150b5a1b4c98e8bde9583410c8c448f397ee1b2a3e2c6d30f8a456439e43c1a4e643dc56087530eae01fc1e086d322d6159447888f322a92b0687b88ed11de2b0433a866c958323bc476948f00fe1b4c56050f7a4e643dc3a9875700fe4ce403f83c124e62a8c47888f30da645548d394d8a1ef49cc3a290f7291e01fc1e0840aa1ef43dc9bc8b26a1ef1d141eb90f7214d4de68b59378a4e71d14a6a86d3225e53549398bdf17c653f63ab94f0a9f7167c92b935b0afa40c2939d4d50da649cc2d6931d8e8a4c74a7cc2b100fd53de0d18b2aa9eb1d1464354f3a91e53c681f807ea9df15d40c054ed8532495aa75c32724ad53a601c8138a9c7010421554d5a9aa49ac03f54d7833a2a52a6ad4e306ca5354553874915495356a7194e929ae538ca74874929a953a63a294e7876a46f2212c58f0849538e6198c3524e61d14a7194e587264a8aa71c35917de0d94550813f0b5a2f7c9fd87c7208606bc61494e18b22518a465c3bf1195537e0b581630a99537692a910289d313a45eb452583ca1492a6dc19b00fd53560ce8b2aa91f523c6198759186d523e3aa948ea4e71d14a6a9273190d535693594d4a9b330c40ce8b28a4e70d8c1b3807f29b249cc0d48c32a4e70d8c03f836724d653643ab836300fe0f3c939526ba4d61d5c3a58c34a9b301fc5528757154143a6a6c84c521d1536660584bf1809535e0ce8b2ca9ab0d8c03f54d38bb61a8c32b54d1989e31943ab8c6a82cb01440b2808aa99f00f45fe54cd8b86178c36585912111532e23c8a32a993020c988529582924a5281ed03d02f932266448512a23b033488e54c7a1761532a62c6d70aca1eae3d58700a623159498853e5886a11949f254c38106045299cc3c12671527e0a28fa8a637119498d5475a93e4272988c36702e914ae369852aa1b71cac26b883b21ce431418e4c97a086147a64ac5910266157ca3a4c8f80c615940b74c8da41219a440287e9213e19be337849c99131fbc3f4913e990f1b4c86c4c818e021c941b44c798da643925a4c6690e612b061e083650aca455250ec2551be124b63a883a3268524ae4958c948e3f162c2a9871e9257323c64b8c8918f224ac4968587034606a40d58b491582287498c94b917ee32046438c8d0aae44d264bcc8918f21d5c6474c89a1b62b045c98b49033a323a5c9d0db1582323c1da8c890e8a32543a48c9717261f14384931122064864067907c9913436c5608c8f26220e4c1da910321b62b04647855922e2033c3cd8c87191232342c284bf0b4e325440394c1a08606baa5dc56121f952962c284bf2949436e8428b4921b628740d08c8ea5bf164c96350dba79a323c1b2856528c6164464a8c8d0d8a52ec6468551190e16148568c81010a418c4728549025204c42fb92df208612ec86d54bf82864152a5ec53902e952ee64a8749207e325aa5cc593226e05f2a5bc593260152d68e38180a96706f40dc8330a9631d343a38bcaa9531c2c1e78380a94f03fc05441df8be2189414281dea93b400c7c982851ec54f3e515874914614dce36b835f0aca1c042ee9440a52f44f414891b4a1f7051c87d52498832154c2c485a7228e202409487df21f1459e1728fb6a1a3014c92450a582524f2a828c13102f91f563ea807f20a22ed416389d8a0a30afc1608a2c9f37051c02a4ed18b624f3a6ffc61b0dae37fa0facfc91e5e07d47b14a598aa6444252bd35b1ec529562f9862702a9294e3a38c6690033b44400937294870c1478442ef85de3c5251bca3705d20bfc7854a379e320bcc7cd4a2987621e2a50cc4af01cd281e1ba90508cd709f433549f78fd2427c5c8852d0e5127860a4833493930d5c466485f94a65274514903f14b2529c42f49b18dae0ec41b28149066a159486885dd22cd217ea4e8a29072605eca4e8a29148626c41b288cd293a28a452189b1072642144e48365207e296450c86cf0756295c898883b218a217c20383b3140e21844b389e090c30d04852485f94325274514903f14b20e4c52189b114ae42144e483ab226220e43f98a530b0e) (ReplayFast.packedGroup 6 0x22c446288c90e921c1439442a59d9a0a940d088c90fcf1b4c3ad914a8d4b01fc9788952854b1a940d087050e92132c2e285b711621ca433488a5054a228432e8645014e3832352c4cb016e492445888c528d6161446487490e0a1a943948661054a228498d8645014e1f9c73688310ec2467c45647298b0a119490089f70e52201429485a68d4b02dc46287492492132c2e285b70cba1a94152c225054a0ecc74446a58d4e1a940798e6890b7216c27e8017003a038c42e884d099617142db86551d323a5ca3d81a121eb22c431e88c49d3302dc744c1ab1159216e27e8017003a038c42e884d0b8a16fc81f868310b602dc45888c11a7f2324432c84b1189216e2db85c50caa132c74b8e990d2651ea42cc57d109a216442d90851d11216e2be8859129e15f40d5884c90b32164426885d2596069c0d58891110a2204425903f11312166426801d002e21640d381ab2582220242cc01d002e0ed41c9910328da0392426d15510b621344328859207e21b43b0885d097e104442492bb10d20e4c8fa87490e0a4a8c42f909d109e4b244024c0386c607b242cc85722aa3da2426c85d10b621a4425886d207e215c88c8f68909716142328705240515f6601912310d2448ca39857d1ed2215a2bec587224651cc424885d207e21b43a487052446214c1d88859100a201c84f87f3273a213c95d8149255e104c36b85650afa40fc4368705001e16dc94a90f51096073c426940d038221943b08d6290b3448c4368017003a51cc071884910ba17142df9209033a21644228613255e1a0c43286631a7d488e3a4858708222e7c41f880d033a482442288590c2647d4911909d10bd51ce891915590d2446600e80172582161c42e801d002e455442288570ab240fc1da886d22060e4c3a480b301ca51b491188650b4e44644024c03a246007400b81a1034e06ac6018871110252dc1da839310ea440c072946d058e2242a36c761295d300e891801d002e300c96088ac980752dc20891f51806164c84291a1119222dc4508129118a1d24382838f285919be367866ea8d71b4c3ad912ea49302dc92454678cc61b3c394466f8cc619baa15c61312214f9e369912ea7cb23143ab88ac925f24bc3a48932a6f31b4c87291d121714b0e96187510eae2672961c94f0e92254a872c6d30eb64392891c5c50b6e448c96194b70cad300e385859f082a141c60152cb803a005c960d12b29460392952c80726794a464c78973294a2672947c21326c1492605c88a4a2ab06a48aa52238996132443251558356211286fc19b111942b60d48890a14f3d0c73682411f2d3ea689188849ed3068c0d58848819b03348954f49834622c2791c4f329193bfe1cc90aa9daf069c4a34ecd834223125c9c3bb17253ade2a890ac84b307bc12c4e89834e2252741ceb71d9a0ba4179946c9c7316344c74e0186b252aa188c4c528e909667418e89062239ea11fc259047d290e71c8eff0476389a4bfcf1512fa290c51b497d9e2a0bec51b497b833e218a4bcc34b11ad24fe362908c924b06ac42f48d383524a92459c6d30eb6429a444c55507164e5242ec85d1112234c49f81a912f521764bd88d3127e21744bf8fa9028a22ca42ec97d0aca234c49f885d124a1b5c7b488b290bb1c1420891f512f2160c2a888d3127e10541cf9467035612ec42e8e011e9122ce0d188b29d6f3b3496082e705e23c8a469c8d3124a0d64a70897b1d6e50ac1b083bb1dad3ade46989251d6e20dc4444f59842a3eaa75bc5b70b925384365897912fa1b14007812b1d6e3ac499190749daf3d644594eb791a624941ac94e112f225f436285b70b921b2c0958ed705ee0e4c76e48d3a9c225e400785c9004216fc2db8017061e437c4448139025615541a1897d0d961b140d78ed70ff20d8c32f88d303da073c8898eb703ee3ac286fc365003a005c4bd836121be22cc0a290ab03220efc07250df833a0684444836110b93dae36b8f698b4205449774f67825220da7acc1a110b93d3e1b283609e9312ec95989588afb15f42bc854c8beb15bc2b885f49c73093411b8e389de318b49114e3587260df2629ccbd0cce314a6fcc5b70b8a1952326c6510c99372e84490b08fc710d420c87e29b7b3f841718fb8987717aca204c39834e217a61bc0fb1b7530ce71182371c69127e21a841908ca4f5c86f849e985b1d848484c258d8a462260dc6c506151f6e2cb8531886a140c20c87fb0a621f6c3f693e491e3051498948df9b9607ec77848dd8aa2439a200c3b50802237488388df018e00248da830f072623c431ac6350466170c17048f1872652d2200c5ad061e09bc1da94dd29ce23c43ae81d506820ad47a784011eb209bc1e090cd220623d4060863505b636f418b8f6b218a1c6441d8f67226251cc61c82330d4a3d2413b8f68981f1af417048f1a9ce1d74a7383a90b5a1d8415a8c3891bb16b447890cd0a9606e42d683c1220e43941da88dd11f20ea46fc48f18b8e06e42e087610eba23c447c9107076a2374342946a97e70514a644be38cc627da595c4c90cc651d2552c3a9268527f641e87ed227d23d64fe8bf311ea2a945f18b2b186606a41dd807e97c723d494849fd91ea2a944fe928f165527f661988f5154a06a40d3807f13fa2f8c81f8c3a97c748645f186cf075248645f183c1279a0ed48818c1b019e))))) (q (q (q (ReplayFast.packedGroup 6 0x45cc16288ee84b3038c0c488bd0b8a16fc2db8727054a251c25183930a5a12844c5868304b24f34201896f0caa0d6431e89290756402212cc5c90b9a16dc2e285bf01c612844c581550e4e1a0c29682a5128e062445e885d003a005c1d983b1121a03ac05d8ea107fe0962250c52d01c60a944a383930e4e062445e885d0b8a00742df80170ec212841d983b1121a03ac346892903de02ec73d81d512ce235a250c0e3054a12844a345318ec21022296c0e3054a251c1c9885d0cc619a44c5890d0a4f1d8495142598b9200842df801712520b8412c44a381c6263a152c0e3031222f442e84a3131e0e9420882a5130247d486f42a58e0a1d2c2c586c5111220ac4468829054a427c90b890c894722f420889290336067c446886323ea448c4c0896f1c72263c205c38b127d0a9636b83c5255e4a541af89791b1506260718189054a4b2c44642a581c6062443181a505490b1e0538e66854b038c4a380e3076a062400e80172206039415283b5207e17142df84a10d050a961da905710c60a9447782c713160e4ca3642a58b7e005ca348c0305410626071885d0b8a16fc00b8189128e42141da903f0776486444689931252243434681ef0cd20ea4a2e88d706c60d0c7e6418990ba038c0c482a50e4e17142df9057220e24a4486868d0d9e0e7c33484750e4e0f6c2e285b7131e1d2c3828b8d12b6184c4c586550ec65362152d12312dd0626293899301c715f40718189054a102c251852d21ca184c4b2855707b6161420881a9113247d44c392c3226a2672296c2a50a4e128c42e85c50b7e26643419107257224642e485cd0b6e17142df81550b42005c82b893303de06a444c8565028a2fcc97788db068a07547aa86e91ef5128e42e84650b8a17242e685bf0b6e128c293899912a6055484283b52432440c44c891901661564769912723b1149e8839378894743944a983b509431d848de440b8e4e15f40718189054a217425084a30816415c49744a38e9219a4883891488170c3c3a485c50b7e1d143938017220e1a340f7891525860ed4a2e88d906c6102a250c4bf0b0a1194250852d0d9e4d0436784a1094612fc2c285970cc614c42ac813f0b4e439c40285690ff610d488385268a63128425185310aae10d425f85850b2e169c8738805101215a43f48fb30ffa02cc09d912b032e0f2c43c45318a62528c4488613110514c643c8911256e2412296c4a320ae441c47f44a18732128c25f8585220e440c8558879016615642d388050fd212847d986630a4f50ac48244a3897e161433487290e0a11fc9a18c8d07320ea488180b3094220144b0933d0ac215647b590ab10f911fe25f85850a5214b42d3912717210a9642e847f20ae441c4909379120e25dc33483a90d9e14c4152872f107a20fc3f6880d0b4e149c2ac84a3110a02cc89545318e9225ca23fc85d099225643098970854b159c2c392908313038c2be8189054a11fc0ce81a30a6111fe2db85c50afa038c0c4884d08fe1b4c393885d054a40fc32a88592872198442d87dd0822068c35291f512861f8c49b86190582234242dd03f10b5216681f885d003a005c07591d110b2216e0d1894e90b318f40d189030176199c74d484d88fe0a9481f81a3129511fe152847f0346252c0ce8f4f112120c61d987c888ff17142df885d097e0a9420885c90b9a16dc0aa847f033a068c440895323ea3f4c4a187eb900a42723eec1a324c111fe152847f033a216a23fc85d109606743f542a590ba22c446082a5118222c442e88ad0fba20c446486d308fe50e433388a490632194460447f8fba00840078017003a11fc96a885d116212fc46085c50b7e16dc36994390caa43d445281ef203e3dd427b81d50c3222723eec5c50b7e230434186870e160f348b982c5114111fe2e285bf11822174458847f115a20c4341859f0fb920c69d48d3e8fbb4abc0d4887088ff230442e82a5a07e34fa0c4c0e30afa21743098959054a11fc0c488b10fce232433488a50c2622bc0078021003a005c3ee92d5106222b43b094e490631b3c2ab85850ea20e7c873870511891f7630988af0822213445681a90ea221c41af91f511ee22da0c4c85d0afa038c3098959054a11fc208819d034614c441885570312213444092af23ea36d42b78943253e018c22087dd27ad21363b083590762102a0c4c1a3033a1f9c0c4885b12a50626309819d034620c42988669031120c64fb89368a6324ec7a788848313155c21a819d0b2e14c43b08831109a20143f48fb303122164a7288fe90b3427c36790950ad21fea298c557034606742cb8411110224748fa81410d9e14c44a1447f8c261f9c23f81a310b224dc49d8557227e1fa440292c3267921660ce885b10b227de7a7888290b73d3c44c4859833a20c442688050fd2427c250849d031615ac396484d8aae476c903897290631d243f5cf4f112911fe30988b1115e23242c2913f0fd2201423f9208854b184c42e8661054a22c44578585227e1fa4402920927ca40fc464847f8e922312152c47f03460a9449d447f8c26161442e84650cc22564208819d03460a9449b88810aae44fc8fa87eb0fd2250c94f87e52086201423f851f0b4e1c444a742a58b8a16fc3b0903f29ca1a32071c57d10ba007400b884d10b2038c42d82a5106240fc0d08e889063198442e84cb0342) (ReplayFast.packedGroup 6 0x445409891429c7310b42914e1fa202031a709d043254938362c387532819377e3858384974f0b1415e8ba69af30b941748f449aeb4a1c6ba8d79034e06645ab4d79a50e06946ba4d778c7a1d5438e4d75a50e35d40d4819b139535d6515819d138535ce1e791528f3f0a5402784a902261e7a6b8c5d10066103a3cfc09f01c901b6036879f247535be67184191a1d2d9e0d18b669adb33f43a58cfa9ad7167c2ce86889ad334946268c650eaa319a6b2c1bb06ee49e26a3c55d0a9935062f986270d0a1cdc91685df091648423b3c0570ecd34ee73480ff1c0934c62b084609a4b51243ab875918d51cfe07186870e7e1a0a131c5e704c61d9266cc28d02291c263838709210e470266bcf2505ce3c5a3a0c55d0e8132366fd871a9867177486047418bbe177485745478a8e1d02601c00b011d1f660a4945e8f2f09948ce83c082df41040b7453f8aaa0c2a20dc41b1ec5145e01f85168a670d7c6ef450b8d26187c23e864684f306ec28485070c5a435a0eec27903b90f960b9923d0f5d05ce13b9230806b0f946a38f5907ca351c5d081731ad634942f086f504262f946bc906f0c3a4d840128d31046a098c6b88d41020235d423e8035092b1f643c080b082e734941f28d47067a1e5c6a0815b0a6614fc0b982050a16082c6988ba107ca351c2bd857120de18741318d71092a35d423e8a868a170cf45d0850b05ce35a2285c5090a1614f429f942705c130060da8d7a85a335ec13e81fb05a12f9610985168f2f1414285853f0a6600fc0ba813887cb2f946b583e51a7e30ca1f2cd250056336411a8be51ad608046b687970f3206d43dc83e51ae6043c6008d770d2e35ec16a8d6504de0a0446d8d6e980334941f28d73021e00ac1008d6d0f3a1ddc28285f3180232340dc800d1aca012c0378443088e524c6b843e59a4a00ac1008d6d0f321ee466c81bf07ca17cc6018d3b01ee335c6b281b9191a099a66bccd9046a2f946b5827b05aa38346ba869b19ad38362f98be51c2635aa601cd2518060f943558443005608046b6879d20ce336411a84a909fe13dc0768475016234c21f2cd251806110c01582011ada1e5c0da8be51ad635dc6bd8e0d1aca03dc10685f91a76374c1f286931ae9300e692802b040235b43ce877719b22f946b581bf180634ec6988267020201bc0258d65229e35dc70f83e59a4a2f946b58d7707ca335a70fc69519ad386e0378e15800a02a21f2c02b040235b43cc87b90f2e06d466c823517ca35ac6bd83e51aca35bc14b88da9c2732340de86f51ad20bcc6bc4c0198023362706c02b040235b43cc87b90f2e06d466c823517ca35ac6bd8d65041a17e46e98d750d260b54137828304be34ea6e9c5db0d5e186a6bdc27d27c535b666c823517ca35ac81585d70dea35e26adc5f3191934fe282850b02ce53a266cccd9049a34c266ccbe51ad60f0466bc6fb1af5323628485070bb6455a619c57102f9300e02480f700dd30060df826697cb0bdc17f82e51ada35e46b4836b1ade25c46ba8d3104b60e541c983e100fd2e862b881809723126c3d2d22f0f4a1e1405f4b8d888e11e44ee86171465293e11c8e58946f08d411e87651c2127de9e292a104763e224cec99d049a095411d8f02933b266471582371c75266611e824f1c3d25fe12682551ab525e683993dd215d25de17f916692e7155488849718bc651924b2c5b10b661a124b0c4dd09c233624acc505265924fe2a98ba0926724cc26c84d5147124ce51984e119ad1ce62a38739096120064008e65202e11ec80d492f9fba3fec17d90249003200481084791cd9200623b847d1cd10c6604f80e0850b200414283191d520bfc76e42ef85de28dc78a42ef85de25fa490d4090a010a16400831905ee0bec758421f8c4a0a1410f490d8dae1b4c1ec490386f215fa36dc027020601ba111c6db0445229645282b7059e3192452ca090572296a43ccc33049a08ec77d484f921a213c490890301c606a40d1887911e22292490c921114a213c486819d1e9e21e2490c84f0a5a038a427c90d109e24840d381a110f242144524921921a213c0d58902923307045e44915804e49122b4c58d0ad111262c4844892231d844b349078b0a3ada3b5c2610ed524162c28e3891ff0a64a7548f78c4e534a46dc20d24dd236695f80e2895b15ec25648d781465142468d1a501c5231615b82ad00fd227696b9168912313d490543bd98020ef2444c45326c921f62c48be48b1f1d24a02448f8b1e123a1dcc5f9041e0ee492e486583c60ce23b6c70d22650f961f2876c8863164c2c8843090bb0a6c913485b83f607e46e9485985e20bd47a244278b1e109a426cf2104aa388a3fec5a10afe14fc85447e39d66383c757825507811f7625f8a4e8e5f170c2d986ca8e53477c4d98afd09b22b9a352c09f2205174e99389b309a62b722cbce151c360ba4709457d8ba648822b4c4c32635159e4f489e30e92279a2a5c7830ef114b61da84a3819e440a250d2a9128d102e33483a30e5d0a9685c854b1611096642f81898b16102a071c18901c6217400e85bf002e09644c982a5079a0f2448680eb03de22f449480bb207e251c385859f082a141c2bf85911302263c2e485b703362234365833f0d8a39f474581d506ce235a152c0e304b2264c81f89470da617142df8c8717ea1d6c343898b0e16)) (q (ReplayFast.packedGroup 6 0x316220dd00308363a5294acbc70562317a05bc0b5016e4ec2918d23114b938ee07180cf1c7623628a0c009228147068e08a09056e0ac44f1529188fa4002943c5e7242145062359140a4f3019c0348a908cd717c43354d29896234a24ccc255133125f619e897c9a4334849b450df8e16437a6b8c47d1ae1081e02c8206895b15dc256466f8e9a19ba33ac4110ce949be258866c8a571d6c2954a07872a281a52ac5db14a949860dd9296a49315549ca467b87ae19ea0b7d02d02dd41ae279906a88771674370843aa48b129c2a6523ba8021656232859482df05143f8816e8e13104c20a89b08cf71c2433d4e39883e1242290c5211c7105de82581770b9d2cfe26e8b3ea46f1abc08f523381c613b42584595897a16521a8c7510eae2e2a1a2c3510689488682093fe99330e7464c4d19a44234643a58d10803300643c4523185922f2a913c2cf2759488e3ac875714c127f6339929a82a7412c0a9492d8cd227f490b447f8cd211fc496508b8a0a4f4c84552219a32344a67fd2210eb21d5c67f522199f21d5467d520b87b625a468787551a21481e4958c6503aa2f22901cc59190a07545e152018966038a1a8c34706a22eaa24fc553097a127a8f3c0e3237d479620c8ff4a3c71d2c5c1433586da0dc419a51d38daa1b4432651d187460e9459c51cd867e0d2c5d551c185920adc5d251a5922e213c01143118cd20c428b4d1a522d146ce3ab8a5ea34b1d2c3a88c90a2d332643ab8c92a2cf2c1c3ab8b00a2af30d48aac2bd1799278636b89e0a29f1e3419b513f828e01c40ba5135a1760642899c6d725291e362a6878d294144668c085149a4348dc69050cf8dae05241af93730669348669087570e96347221ac435097a433a1efcfeb07be3f2287ac2330012073286fc3cf07090d161a28abe90c7218c0d48844868b0d145454ee58b7a3b92843c68101c6421a863d0bd20613ca616782cb13c53b962e18686904f033c4134e018bf617f42a686fd0671345e49587590eaa324268ac681287134165fd80db004533de1e7910299eb07cc7944cf38ac602149d14ce189aa133c6704c638c7a40ea25ac4ed0969318632088f498b7318c6308d050cca316a631cc631a2d3186334866318c133c601d826499d71b4c2ed9298954b1b3c5524cd5a64a3732655c3590eba4f224c3c35f0dae51c24c2c987130a008a641c0852399315e3b08e00982b1d344124ba788d6030ca0b4b6d8c965262572c2ab174d26c625c80e28e871b4c3a1496b86c6100a4b4cd150eae1d4c660468b99e225a4655892521be2db487a8cf7220e315c3458cf492d333c44b4885f12d62db484281a715c925ae4b4885f034233c24b4d0f519ee33c41c9896916da0ed484290572152518c90c852d15ca320c09d906519ea315c67586cf06860ea416d87050e92431c90b496999e244641c990f519ee33c44b589690aca0d94a3b88310302315c67a85810e0a1d244d88839107e1fcc4068fa119e62e5c7068cd5182a0214a5e81150c32520a4d8d0f519ee33c467a8749173e208464189b119e524be4978ffb1fba0bdc17c8f3f27ba3b9288cc19d15c943d687a8b6d21be40fc65550f5a1ea370457250f599e240fc0d48caaa1bf068c678468ba1be1984332866919e61a2c67550df99e21d2c382896b12d2161c0d48ae5028a3bfc98c93130e5a335467593c7107d40ee38286cf02820eac84a883910761fcc862871b0e42508c8d94979a3a625e4998903aa1af00ec3114a81a1ae0d3419f8a80a1af2ea41a18a82a1732b54a098acea15f346465f502597721d245d9501f8352225a804c0cf09da046a345c0cf28c21a2a796cf2d0496093472e4f2d9e5a09447164977a0123f341278976a0130b9417491ea9af335e47d28f1705fe3eea751cea31c1d3f3671082551e2535e66bc8f2505e63f8a7d9d1e523c53e3e7c788789f23495491981149f1f0b941748f049f173e441418e809c77105471d4f8384163e0a11cc2391f26094471f4239847608e472f4f838bf24f526f5cf831bd649740ff81f31ead3e0e792820503f2374492e8ef69eff37ac79282051ba137ae10081ff1bd51e163c287be9ef74cbc11c93928963104c20a84b101c53dd67ba825104a639327bace4904aa3f0a46bc413082a038c27688d69e133d6408a48d78962487433b88d7096524fe2c4893e980f43a46108c13099e301a71dc4131e12038a71bce37049609447174e379cbe09347974a4f9c6e38ec11d8a4e9c7738dc7c782511c7538de1298255047a38da7a3c27b1e8d3c2627684b287730ee419b4ebf9e12093c7cf4ebb8e9a476275cceb91d763e2c17a8f7e9d733ae475f82e71f053ae618082e91d7138f671e82551f293dae11d823d1c313d56a5390ae9e4308dc1268e3e8fa3189c35187d09df74ad477d4f059c5a08ec7824efb9df608f47904f4f9d6208f47574cd7a912335c7594d5d84aa357278ac2e71c41352e1748d4a9e0738bc11d8f069dbb09547904d359a6a09346a74ea384763a8a753c12b069e3a9a766c20b20dd3ade01d905c9d633af41278ea29d4308ec70e4e0b821e03dc7054e279cc2093c7134e9ba3ce093c1268e6c86fb0c841be4e998f1a491a745c75328213a264039043213246224f3c9e513ba18f44f3451b86fa146c1c04e7d8da61cf273dc75317a539a603e816c9ccb) (ReplayFast.packedGroup 6 0x3a5489581d50172019c7b18cb724ae425a0d6c0b50c2a470205bc79b10bd02d60179057268608d40178187016a03b441a8c792602441c72f86690ae6164424c80cf216e4d9c74a93711fea02647b193c5059200cc0ec854a816b4d0c9a080b7114a02d205bc3cb01be08943c4851a816b539c9c2402f805e02dc0d6915d03c602d41e28feb27be0f7c1ae8297074a264c5e69157253608948b982690ca2376c7b14297878a0f7c58882bd25362c9c7b1822506f902d60f180b5035a0b6430a915d27223fac1a28b9b052e2f0c5e391b126ce1f4a14bcb9b057a4a6c7b18297051643549b38ff508364e94098943285b345745c2879b168e2de40c48b8283c706b405a845903c618545d941e3878a0c9c5678947128a0b6494d8f6303c60c8453f837f20ca1d043818cbf2492332222cc3270c2a0d2663b8acf17660d249c34327973646c43d393ac83af154c3ed41ada3e606b40eb8615064d106e6058c17083230a2193c41b25c60c9c1af927688372ecc19382d99f92184c16c834f159d0b665cd94d527610ade9f5817a83af06b48f980b507b2075c30a91cd1f920da43f394ed1ec6480c9c486730cc22e6c8d893a5252a4e8c5df812919122f120ebc3d90fce19cc6268cb701763a5430a90ee835b2ce45ab861505622c4205bc02f016a03b434783db08121d7c95183b1016e30b448893a317962eac5e18bcd15161634382924920762f1c3228591260216b205bc399117622e45b78b39035a2e145c18b47083614643ca858d22623e4c3de883906ee1fcc7d6932f1b9a1adc32286430c7616bc16c85ef03ae07c40f48f62816b369405a80b71aea0adc1e293df255e180c3058a7e856f185415b42c9990a4ebc63f42b7816a02dc15b8d7522ba0b2450d8a5f14562e6c918818925b10b268ae93911fd60b240cf8bb285934a6c7b1829727250ade05b89cb16ae0b2430a8b10816f4a8c05acda31b4a02dc6ba91f3016a0f640a4890d06be159430a914f17364dca05ac0b7056e02d474a81b301cd0ade4e58b39056e2d5a05bc0b707620d64202421f84c2428a05bcda31b4a1034488836500ce299c2b0929b14ad02d605b80bb016a29340d9c6730fcd02de3478a09016e1f9a017cda5268608d410f80ed1cbe11a41378225235a4f0c7c985e7013606cc3d7906701520094017802700663b7c6f98ff5105a4c2c22c8431211511a610f8469212244cc1ae861925c63432234c21f212247948f983d908d21c2c8489297226603b49a18181274a489c2c8841b1f261eb48185297a52e32b23d6ce5f26d21eb41368ffb269e27be25489eea44f31340cd92e306ce2aba234d09108d244ca8f2cb8116720ae45ab44699d2a060408d81150ae61644043807308d213dc9b88ff51ec609ec9e25133a71a2ecc66382b5189942469a18e5f01da4c8c2048181076e0ec42c8866912ce3e447b192030f5a4da47fd8f2f04da13ac0f993a7178e1f4e8f28bbe8f5b11e423d8ff5261640023d3ccad197e1064650462583362aba10fd34321224bc49ca8d751e52489c10f8feb22664e4210fcf2903e24d0c1128f9304de4d0424c8235278e3a5414e829720063d8c312821f0be21e9c3d687d30ed219ac6bd869726f14f1e79493c714560d9c97153c781fa03dc9bc52279702272c1678b569e533ca49138cc7059a2eca794ca5b1e5228aa9cad2a321214e469c88ccb075631da848d091114a4e166638a2b057631328f9cfeb272a47cc3c891d127ee332a8f9d38523e6321c665539596722d5c8e8839b0f222d1a9bccffb1be602242805091a12245dc2069379268e06641b18a09056a278a9c9c0fb1d290d161a2938680cf4e4c0498df3272a0194033539381262a2c9c98df2a78b316462a841918bd43be63b8c4d24aa43bc5d952919fea4a4472f538786d23f228bad17519b613446764d0d995a32843cd9367270d152e054854b017931762688a448cd319a434490031a1a199462e4d0d9a1a199c634534189fa3fec9a08cf914b6130c68446699a12347434490030cd231929a0c4fd1ff618bc9a04a8393522b1c0348a82a4a74f1492980b50176289a9e2c9c316a602e459852ff95ce4bfc56e53b1995a4e1c6504327864e4a6c7b153ada6ce3fd29d1d29b1f223d8a94dc1f303f64a6c7975395947201ac4f1406780ce2efa9c9c9b300d22b729c3d1e5197d4de65c08b390576272a20dc27104ea09dc20d5369a25a3fd4019847d07ca40029a1c65b18c240029a0ca4509fa33b42668ffaa65f1634a104f4f96a218f45ad4c619e9e346c6308cfaa65b066c57a43e58cb608d48fd85e71f26484404d83e520053d3e9968c310c7a305a6ebc5b51bad3ac67a782371d61359e6b38b50a65b18fc3228cf8a64f1c14924531b83f63bda62ec66318b9412612a8e1c9dbb093476e4eb79d6e417401f816c90cb412489846e18dc22192989c3a922614bbe9778b030c8a2ba2977c63f0c822baa965ce2b05e6390a964d2c90c7e190465852c9999a191465752c19946106465752bf8d9e20944208860a577124c08b846b20810ee61b281490dae5414867937307714ae62b5887ca56f1b1449f52b5a56a27640358a22a56b019c0328bac98934ad4332866318914ad665c8669189d4aa641d90c510214a863b08404a5373d646f94f19849a3c628e8d38723a22e1294bccf90572))) (q (q (ReplayFast.packedGroup 6 0x291c51683f51f4d125e6d98df11bc637b41fa847d195d00be0808e5b1cb200bc718449584d2293c1e04469943a36ca22cc1011cb1107604780930aca3e6a20dc3f92619103e54587491521077e24b81de87cb492c62843df821630da1bec74917a106b62fc86ff035909de7c5827704ea3a4a1a2c1e300090b0e1458408852f0a2c46d425f91be08040f98dd4822304447fb425d84fa48aa11cc41313610886221842c843f0a349db40f7821e03dc74741e39f4609b41e0402f8c3e00ba07cc69b0d2a3ff205fc0f705a9012602480f9017d074611a88f6800b45c40024183809e078a04bc45f012d03be0b38256817b0a6439f40978d5602f2033c297008f135c4b040378fba291a017cd7b27da19aa002c0051fea47f40028ff5008e00dc021945b0472019c0028ff501de011c01b80051fea010c01781f10c4500be6f98e5f020200147fa80370086009c0238067088600bc0e887bf012e1df43ba86db0096188c1058f62812f02c405484d5012e026c16a8f9304de087a01bce5f1be6009c0028ff5008e179403384431e5e38dc0808201006e3cbc81585d7200a1e3ca4286bb0306164436541d1804e419c3bb82c30151011e0028ff523fa00147fa8067008e03be2298ffa808f37cc72f8067000a3fd480081d104aa03bc74a81010bda010c218912d036e009c208844308f602c43be8775039e18c40f882690db6027c02392f3030507fe11a863081df00147fa85ed0086397c0138067088645ac3be877501de07c40e741d19be6009c2218f2f04b60404100857d006f1e7483387771c3500160338005088607fc72f81d12002117c72f8ffb006e061611a9266806f11e40848033006e02c42d58779092e09740c28f9283a3110c2e8825503a107fe0028e5f00ce110c79785d91c6e074601b845f1ff500de019810908f244ec058400580ce110c72f8df30202001401b900103fe074411c41ff9cbe019c2218df3000a07fc0808037200200cc35783e483ff110c6f98101006e40040198ffb08f202c43be87790fae125c20785ab030a3e4c0e8d1fb0c2e47da0c2c09b239208847b1826f04ea17e4105825f1d2900de019825508fa12546b840059cbe04040198f2f1c6e080401b87b10f3a001491e4173807e05ea033c06702e647f47fa417380ce397c0c281d103fe00ec0b98327846a4ca20b9c173064d078e089808e82e700cc0f18779092e1a8c12e90031f26026c0b941ff83a2061472f803300ce38dc0ff879d20ce078c193c6af1ff507fe797803703fe07cc7e48f6324ba0c8437a90ca83a3061472f803300ce07448fd8f9304720c9c7fd850101da0f92193c09b0066078c3bc8497017a05cc80141d19cbe00cc7978e3703a21e7483385a91d2a078c9078ffa83c704240f180b083a300dc0f881f31ec6176c84741859cbe00cc033802f200209542e8847d030a3fec1a2868f06fa0c9c076811301623a540bd877d0f02026409487d703a2418420e86490c8e155c1ef4327a002174412a803308363a5419385a8883700ec0278215011d0df61a2868f1cbe400423e85d104aa00cc017826d180a155c1be80ed016205ec3be878102521f5c0e8841d0c92191c1efc62127950df6800847d04aa04144f94345830a3fec72f900108fa174412a803300ce00bc28080ed022602c474a817b0efa1e0404c81290fae0744830841d0a16155c2c1909d2006201c8218515068a02f62f980bc868b397c800825504da0b6636288f4830b397c800847d0ba20954019806702121a7416c80b120061df482c85f3030a3d6472f900104aa3cbc1368037180e07c40f98677248e3d8a0c2cc1904da02f610a90f080cf02f47fa81851be602f47fa90731e5e080471b841100ce397c01381011b463694800826d0afa1e7483385a901523a5404b809b1f2605ec9b381bb0082164409791bf102902f61a28ffb1be6397c05e90010d5e397c6f98345017a40047fd8027020213dc24c837d23f63e4c11c809b01521de424b878302e6400c2548e95009209d405f437d9cbe37cc01381011e5e38dc10085d920561e7483380a901363e4c1a4c62d089d02f67fd8027020200bc12a85d108fa02c43be87790f021dd43c181d10a16400c35584f7093212a474a8049013202f405f826f04f609fc7b18feb11b63f24102819d12290d1688b80668587001436d40679be600bc03382c31ff61abc28042c39cbe04041618ff520e64e9c2f28e370b2220b49d5915e852f0a5c26a8a3a8587111ca6540679cbe37cc0138101005e368c6d2900104aa0b0c34780671ff60d147fa90731e5e09b4100857d0f3a1e6483387b901520b5404b809b04de3e4c444859110290d160178df305860954013810108fa174405883278f020744355850b2005019e72f900104aa040423d915f146609b4223806685b302c48348690859308d432d4185a74e06145fe42c38a023fec081847b052f291c26d8a3283c711ec23c9001299e3fd20d6c6eb251102d631e8b2080cf41cc7fa402f805e019c41a9057220e02d40f38f63035a539c0eccc77189a07545d941ada20e31e471d81ad271205ec9ac9136835b0f6c82b8344816b185405a4067805e415c03340b985864e844fc4067816a00bc03383cb295e42ac30a8349295e0f2c85586150689019e01794e7016a00bc0d68a2b18ee313430a90ef1766) (ReplayFast.packedGroup 6 0x1f446758483091216bc2cf80ad0bb617cc6ad861909fe1a042a58d690b9209d448187c48fbb0de401780ad0c4e176c2f9844f09ce1a1c13f8f090f2d12f666e8ce319f212f468441e383c61e5a34fc69f0fba3d72138c69f04e123fe077817a9173179c32a47d1a07e0de2323c627036e179c39f43798c8e259c1bc463b917218ea341d39116ad191e1bc8683015a00bc32387d091672a345e446c199a645d2341c6c1005e02b431385db0be61e8c34184e30ca90de63608d20868b0de41a240e1a9ce03823a7c6a3005d1b0601786a3015919263a4894c86fb104c20a9200868b0df470440ad868a02b2310c6af02350df607e8e5684bf1884a1f8a2b0e9e297a046c011011903e601c864901dd02b607c802f04be0df469080ad23ed0df601783498c2a47da12fd171005e03e412f834886f304240798e8e84bf03e40dd802f0c5a1abc25885db04be180c2e790c3081a1bd4204837906ee1b0212fcd2104be00bc07c86af093222cc47f865323fa02c46a9847906f923fe017862d0bb645c432e437d9c6207cc712425f932e097c1b1821884bf23fc12f837c936335441268d36932f348447fc25f005e18543578101023e159a24cc6150d35040624c8109020237ba24cc1011b6503e624c896701f21e5a45cc8ff0e9a22e224cc7971eb212624bcc6150c26023a24cc02f0f2e12642f38d210da61ebe8b89298893300bc3cb85e7036e185435786130c0612c4863869b092a1ebc9b086f50dfe478432980b120e6148c35b85a9093207ec6f649658f2e00bc27dc5e709f5258670b8e550a1e39723d7c7af1baa08147a64933994212f465b48ff94ca1d4c45c45ef8bde23fc3a68a5291ff31a43a98c6e8273003400f813891bf1d2c52e45d78072175a45dc1a714c922e652f8a5b0e8e2972459ccf51eb922263aa8a5c905b28ac3a98a2e8f6317843d8926c841b083420648178416117c01d93088f6317e469e805f0f611e663c88d208f271e643c942d784fa0b5c6bd47dd84f63a3a3edc4430a0104361fb810c8faf17cc254904e8fa70244028c05100a91efe01d93308f7b1b94379845108391ebe0fd81f91bc501be025806e8eef072c82e85b322f11d662f9904e821b0434793437d8f5e0df22d7c7770b5d16ae3ac85aa8f6301746ff47afa96239ec5e647ad9a2e511c63b47598f5a1d543ac8bca8f5b2ecc3a98bb68f3b164c97c47998f22370a1bdc5e106f51e56832818083c71b4c6b58633037617cc30881e30d0d1e0e0d08a788f033a2c57f8747160108e62e48415210e08e23bed2ab0d951de634a88168eef1ddc3aa875913191dde4a287531299137e26f89328b5f26544c487571291125624a85ae8eeb16846ba4711916635d2375c4d309ae2efa34dc69b204a1d5c3a58bcc8db70bf478582e71d510bf617282fd1d891ade68c90ae881f103c547449599d212543a58ce68d372f2c5e98751176d0f961f2924d18ce1d4463746438a0a351a2d4c6b7083234622a5c67917fe05542d4449799fe32bc6588753195912566748ce4889b16aca6881d512550fd6379854c84ff1a0407181bb05261f120e1c6c7038500be8b8802e83c7164c233867d17fe42f42848774805f190c375802f000a125c9f3903f07ea44cc692827f03c6125213fc7590ea60ad45db41e383c60fd48998d250b560ac4666827f195e078c6928c870e6e046c2cf885d0f22511c7df81d5225a3d7c7ae84771eb509fe89982b1195e1614319844d20fa32bc27584a90a9641cc6518cc108323a3413f827b0db623fc7ad444d897618cc22684eb20f91136657854b20e6328c6608fa7083208147f787110899125e002802f0dd6190c9f383f5207e3ca469284970eb20ad415d89d8892f16ac159850a87eb259c24a93e703c6125c34d869f1fee17cc109820b13de3f0c7af8e9107ea09ec6928c4c892f125c3bb808318f2106a3bbc4970be64dec827449792ce125a138cf8d04e23d7224bc49703c5142e52d92231459125e3bb86190426085483985010a16040424b47778d361a7c8b08ff68eeb240c39e46438dd600bc00281e3092a1d9c690864312ca13ea3b3c9671a411d7e5078a0d0e9228223a0c9b9136e1d244d946eb800a078c30a860b09f51b6e7f28fe708fa394a35bc5af083242ba34eccbd0e9232ea34ac5a1298d1a461fc8668832f42ec0cb466b976606845864669a79e28ba324c0130f9d09d613a8e8104e239d2323c29d081109d613a8f468203043c0808e568c870a4c20440f781ee37bc07e8dba8b572ed45e48757179d16a64a589970eae262a058c5ab0b5102b6109840c800702b400180b08c77298c530874914b518865168a630e96298230fc21309f500be8b8802e8bdf31b463545d9a21a48922ebd10d01150df65e7837d179101be013806e8ba31c2c818421f813e087a1a2d4ef206100be1a28f59005d16be6748ca08b5735b43ab87511a0116a66588cb30e9232b22a5c55d0b2225e2017c345005e03e628b817a805f18641a28213081a001401780ed068a082c10990730a960fd42f080f9036e1854304894b0afb431c690454b9bc639247ba8fc51f4e3d340138d7b273e02c228cc09f05221d9a017c3450bc200bc27dd36102f512667b08f5b0a1e3ad2017c005068a082c10986150c3241cc20680f9092e142c017810f0202126427d8e568a17)) (q (ReplayFast.packedGroup 6 0x20124b3c2cd05762e8a4b2c5bf0b8a1a1425849338cca462a481c4f7023d02f627080bc91ef132c65c44518dce1142444d09d208a462242dd25503211d9e3b38a6080330064607476f90b613543b7485b95d21324571482d8aa2306a413c6cf07522d2231ac6350a351926324895090170f3c147c2a5051e52a23ebc4c117c50d76347835c8f031a3c3c047b184161ec23d7c23527c11b0612a87ae89bf1d3459544bd8d8212f217ec0ed09bd0a5614a87d685ef0bdc17e47fd86be27820e1c6d103851f763198d648fa31b54700410382062e323d7ca3713311e5e4b894cc8f270d7ca62478da3363c120e9c1d310b51c3e06f80e3227908c638782308edf12fc5784767943e299460a8a0c805f1d14017474f899e288a39cc19d16951c8e0cd8b6e8e430e64683470987522192383c0cf28c2209a353c1a324e91a7e0d58a3e8d233c84781467f835206745ae45d19c7e096c78345698ad206a42e845698ad22b4a33dc19f14b5191e15782c1174518862a892408bff068442a45fd837a06ec86f451988ce1462199c593066637da2e8c1a7145d16a60d48a7a8afb069457f4569835626da2a5caff034a29722a3ccc916b60684517453f89ba135c64d452f901615a228cc6730a321ce48a545198ce6151c8ad450b9ca209547f0450988322b1a13fc74704fd12be2c684ae89f737f46dc847d1c0d139e39190f3035d12be20c85530d8a460428844ad8dae05241af8336895318fc3228b70844f089c974445b82920d6c0b8408d811a005c81e408da07a02340038015009e44d2202c58d0a2621f482f856b105e1c821fac34118f50f7ea1d8ad2877b162c362853e86f3042c07d81051b5d0d766248c52868b027c146852e858f163481d42c3820a042c6d8429d96b60eac63d4299854a0f3c86f828fa43a440a145c1af10bd09fe31e932e84ef0f346ef4271873e0e945a5422389b21904163420d8e160f3c15287fd095a440a0f0c58b223103f607e81091b5d03de93c8bc0817b13545124005805e0012056c4d713b500be05680bd01ee016469e80ad017a03dc017828d051d03de30a80f6835b06b405840f7815a083c07b80ad017a016401781e106c60d740f785b10bfe1ebc69041e181ee02f4106936f0f220782106c20b015907862068d2081ef02b405e81e1051a3e0c3cb40bd815a03dc05e820d00a634f2106c0ad041e03de14580f7015a00bc13880bd041a1f9c1ef87090372159c3af82770c5a0b0c69385f90bb634f4936921304f2088c02e878d0de61db207bc27101ee40fc13f428b805e1a8c05e820d015a17f40f5801724ae00bc31381b90d0e1a1407b85db0779083610685d107be09c430a863a841b0f7c138802f12ce1a8c0f141ad8b52125207bc27107be078a05ec02f017a1a8c384820d0bb602b42fc82710372184c07b8053012649744bc835f130e00ec3cb862d0516173c35d89e081ef00bc05e86af01ee02b40dc86a30e1219b40d682710d2106b610680bd015a06e401786a30e1219b413886af22ca497407b856724be001c2ed8299078207344d887971a4e0a2c0d684048533083405e80ad037200bc35187090cda09c4357916524ba03dc2b3925f000e17e4326850905321e5c693828b035a4a8214cc623005d097e01b8a5a817b00bc05685f90bb606e412f80bd0e1215f212fc0ad037200bc2ed85f9041a459492f801704be431c92e827104ff0f7c31d425fa4be005c2fc85db0c3615840dc86271ab648b48619288841b1854106827f0e1202b4107802f0bb617e413881b9218e0f7c12f427f841a02b401780bd8bb6189c05e420d841a02b2138c2710c4200ba138c27f0ba2348414c840d04e20a7405642c38c5a09842f390f4853b0d647c84299815a0b0c1388964851f13ec3cb427f84e202b401785fd04fe1a9c08c9247051e435c3cb427f815a09c414c802f0c4e1e5c2f3827f053a0d1405ec0bd1a410d162fe8687248e503a14ec299250e1e5a14cc5fd051e1e4a13fc0ad04e200bc31384090bfa53b414c876e84eb24cc26784bf193909c6056820f04e200bc357811884e309c43848767015a06e401785f90bb6431a138c767015a00bc2fe86270bb6484405e868709ce083c08c40bd8bfa06e434080bc82034b0466040ad815a1d3c056802f02021e8c31385f30bb61f4413a81e30b5e0de413f829d0d0e12a42a585c904e21f1213fc34508be0f7a13ac0ad005e04043d18627089e13c42f9837904ea1a1c890845b216509d62ed829d04fe04647ac879684e30a7436986270be61e8c6ad86870ac212bc87e8d411a6214647d5879683c7142c41692231111040601780ad06f209d414e87d10da616bc2cf86270bb617cc6ad86190d0e0cb42a585c90e0e1f140f181010f2e14641fa8d648203078c056802f0fa20de413a829d1ad2191c3b58215020209c428541e386f200bc2ed87d10b5e02b42f9862704ea0a74343854b0b92113c0f1821526f50a76340829c8c8f09d41bc802f015a189c254829d0d0e4d3c2448180853b19fc14e82950c8e1e5a13ac02f015a23dc13a83450fa2240c285867b0d3e35a233dc02f015a189c13a87d1068a240c285844f06f20df42ed85af0c32295436987dd04fe19ec3cb8213038a070ca498d75262205b40a386bf2105240e13a811a8fbb176c10a827f0f2d09d63ee802f06f2) (q (ReplayFast.packedGroup 6 0xed44594729a13a201c8218c248ba708042e98b3705762dea2e9c7050d9e1d242c38551213a439c40383a90fe62cd459d86c5272d14d642f8551296e1b3c1599085134a1ca41d490e6856714d44e69187138d076e0f48a6701de53840fa81db0e8a49cc4d841f5872e03bc7d041db94ce07a4a5b81f5072e03bc20183b503b62dd45bf86c5120e2dac30c82b3162d07d64e89085137107a63e6819d0342299c0f4839701de52dc0fa87c714ca28345248a3d0d9e161426785571f4218ec4998a6083eb52dc2c381f513721d044d589ad0d9e1c141d585570ba6439a0fac39701de472c7d088b310be18ec0338399213a2014362909f2262292c4838a3e83d30e5c53f87610e8a07a453394b703ea26dc3b38a611492472c41f84d5277a217a0fac587296e1d843a2861913d2279c81d41e9830e299c0f88a050c0e07a40fa839701de3e8439c41f5830e07d43a08341151907d60f8839701de166c7d0863b03ea0d047ab8f2503aa0bac52b8a0e940b061c53387610e72161c3a294b714c6283c5058c631409298e3a282b514c60d0452a4a7f81de1032533c0ef072e4b32529c39701de52b2523c63d191a476251dca3b169528ce17c8eea937f01dc99c45358a6a26fc1d48a7e916703bc2014827a69224aa3e6c0ef28d11f2e2778e388f8f0e9c1d58c6e8f7f1efc1d483ab16711efe9b68b848f034d14a1247398c76273c5328a0d257e29822cdc5650f7e1c042a4cf590a6d14d61d58a7e89d314d42a48174881f16142c1868a87230d94145c28b0f82294a145c9b711662bfa100c4d7146502060408115023e13ac94041f383e6080498d41f39ba207cc6ec4273972a43620afccf1286503be20783590e720d6414593010b2216042b985710ade4c8c1c8917104e60d8c81f8365148e0e640778a8b16222e945e58bab178e2f3409e859b0a0615540d787050d9e1fbc84f87fb1042209c398843317922f1433093fa81df03bc3e68a7681df44348cc919102520cf42cd8781027a03bc6338c9119f6347c68886cf24d6140c2aa87c70f96410c3ff8513086633942b0941881df03bc6348c4318be2a243f787f9213e197c89888030bde01ac3098c5481df04f4094833d01de322c6498555035e1fbc3fc909f0cbe20840af892b00d6184c63f40ef82520cf4533870514aa1b3c935802f0e261d1c3e390c5208620ec39888270cc22a1c6818d0f09da13a4077811e950f155428a4a679a2606bc3fc865f1006018c035811f022a4fa46734781957e2bfc5738af516022abc0a088110d8a29543e3878120862bf42fb86132305291e1b2839120ca1024091878b0ec21f3c2da803f148d0a2e1398363067a4b1c2c88a8f076e0ec41b28a8714ce1f34995918523264ccc09e828b10212a3e963859104e60d8c1c8833d20ca0b6c81f835906ca2a1c5338a8f0f9b2ce45c28b83168e2de493587cd035d2a3e09e932b230a464c36783ab06360a2e3e3904303320a2a544c1af18bd2a1e54589b305662aba10ec1e903ce16f410e4a53a6562e0a139c35904e61ce61d98391044a471c71a91730e1a1e2c8d0427384e6103ea7383b507221d8420794ef2135103e96f8363072216d4529817a84e70d642078a870e722a1c2ac840f06c60cf409f903f033a2cf458a8b8b24d61f2c86282731076069c60a89cf170e4c8c094815f00c601ac8db811e8f8306743e04a87881e2a1c1b28ac2950f103c81f8a87260216449918129072245c41b1833d02820d945598a8f160e2bac57c88110aa21f1c3e59043101a144c75d8adf0c262c0a543c36514f5294e9b08a469167068453d440f872240fc2078a5322e24c8c98081290b2222cc3a4917e916715640ce8b4d16862d1438286c5228e44444598b4094a7103c2ac903f06c60e44529917126464c040948591150e1d240ce89e1162e2dfc0d787f90cbe444c035861316d52a1e2ac819d150a1c1454383a9108244c458794c110712a1e59a8b370d8a451c8888b330c7a184c59d4a858ab2161c5bf81af0ff2410c32f88072226169c031911694a70d8c81f8365081e294c3a4819d2641294e533819d2642210498f440f86ca40fc2078ac5296e1c143a48abb26464c040948591157a1544362914722222ae4459c63d0c2624aa207d4b706ca40fc2c38363067a2c3499193011f2204a42ba8591221a46645298aab150e103c5488a892076451c31e88b30c262a12529ca7d14a629d43a48ab5a2622ab63628ac110712aae1b2812907222e84a5b903f06c60cf45558745005e1d24389871508122ad457d9189073207543f78b9d062e0b6c17583830dea3ddc1308ef495572ab42a88af3173e295441c8aab20861b142fb4af38aa2161c5768ab5228e1b1457085150ac21fbc8218b9d100e218499e86cd21fa2bca586ca670b0e2c345358a7d133e294c53981d50e0a1d2436790da961b2a343a49282951b4a0c0d08a8c95c7067499f4aad94ea2bec5448a5515592a364d28a55133d29fe50083ad1381295e0a083ab22da2e7a420d26b075221048984a5582824aa45cf4a5394da0ea453542c78c7a0b1a526c2e105dd291e132826d045a195211cc0e301a208e251dc1a1143d28de0098c02946713845b84a1d8e5a44c43328b2e93c326c45c5874d170d276e0b3811e847316dc11c49b18ea61d245c447bfa7ba1efc0b64997a356) (ReplayFast.packedGroup 6 0x1fd43f093d71842451419a92e88adb23b4477840f13f205245fb8db5106e01c4841835f0dae4834225846b0d7e044c19a80a4889705ec099813b025a04c4094840f13f223b447785650ada05246da86d700c602140c08c0b0ade15c42c985530a9a305c21984190a261fd43f0844b0976301c8a2811a8adb2c9c5f7817b026604ec096818122e223d42c086c50cca01fc1ce838b0312197c61a856d22a61dfc7f4466591ea45c41e08c2d207e318481d8c348cbf04cc09d86c507820cfc1c58fc90dea40122b6c56d186a40fc1e6875b0c634e3c03f456d91ea0f040c4903b00fe1d84630455f831223d229ac6fb03e5103e29a8aa1081e157c5f7863107660edc5ef8c3511ea1b3c8428b27239604ec1c983c10b162e7c81d883b218a21842d689110ad918c68428b27239604ec1c983c111ea162c81f8365186a101c81d87610adb45c4630455f8a6a2a844e4840f80fe103c29a8aa1294623145ef453581da521c1c98535186a0edc0cc828f164d14d687b851987260f041dd83b5235e518c47a851b0b22164c38286a502760b1c31a946d18c1129e4fe8c2088474bdc618440f833e2c9a1cbcaa129b60bf61d883590f91079e2c3930e813b108c04e8812827730a409d807f05fa079c09dc13b164a421454f8c3902762c941b0c3b522060e4c8d783bb220e030431a42fd83522a7a0f3c07f124a04ec592912b016623ac47483c1263252e40678c090d16103c91d8c1e8277079c61783c105fa2fb40ce8a9f034601fc1b2839311ea2e7c41e87ed0342217c9e6883102763e843458bdd183e316c8d442fda2b22724a2641e7834653c209dc8eb11d20d8460482fd106e4ab409d81e710622f7217ec8e911d60d846048c290aae399434583c1099e476c402909f0aca44dc592883117ba0bf46558c2f11ea0ee4410876118550d8603c88e50c1a420a17ecbed0282079e13788eb088639943458bed11d20f042b28c29227e155c20784cf0b4e20145ce82fd0b5a079c1a081d51eae20443ae8c2e85fb44e4a6180c521050be6272851884b706ac0d1884683eb06ec8b740ef8abe03ba0edc09f1029063631893be82bf18c47aa41359e8a40a412d8e7081ef03dc4f440ef826a207a074c1f5072e03bc29a80e8827b156490240e985fa4c8c09480ef081a1d743a2883126024f34466815f0b2203a467d8d1b15fe347c6338c911a22209441c883b20864314289926b19ca18645e540e9a60216442c0815f01de23349e6883105fa100c1cc840d0eba1d141b080e905f220e4821813d035e322c5bc8c631a1d04f60d7868a81d3076c980859101de23349e68cfd1a3a2e146498d130c7a04f40d782c70fde1fe42b680e90cbe063495e880286c32b9c53b8b0115fa318c55f42fd85fa03bc2018399081a1d743a2883126024f34466815f0b0216441b08559033a2e2c5b98b87167a2d2c26a866523190d865758b0716062acc56184a715f10bf62c381db01de100c1cc9323025210343ae874510624c049e688cd0b22057c1b086a10ab21d043b382fd16f62ad449542fd8e0a0bf48ec4767966a2d0c5b8868b155a30523a0ca8516991a865398a7d14da29ac53c8a75094f1b3c33284d50aa2462a1b0d323025206741b086a10e8224ac2538af68e83161c31e874120762af23a0c70525891a8655d868b094f2ab45cf436195f62bb45828551184a41148ec415f83b64c042b993cd01de20c49ac840d0eba4c8ca3b856506c204b489f815f2106129ca4180c520f1130626087d70cc6207435047398d8e1db2269c0d123cd057e9ac8965023e008c041822b02bd129e46c873900450bf68508a1c85f31c14898872d125619946214067822a047c25380ea808f011c0338a3918ba296a17bcec305ee0be41718ea485d737741758dc8808f011c17e8ce309a633e239cc22b014917be972884283b7076c07788cc83d3426428941db8e72076c0f48a3b19210b1e362812b12e507a60ed81e90f9a286c1cb80ef1f42209a0f4c7cd03b607a457181f50e0a1d2449582c723f2138438287490b0e472ca5b82bb188230fc362909d0c7a3232163c3971382269c50089d3107e20345cd917110be285426a909c83d3076c533948083b703bca3481db03d20e5c0778fa11a36297415d8c6683d31ce41cb80ef1f4203bca348a6703b652dc163874103d206642f742c783d2055c0ed8a67232507a61cb80ef03d23e8452981db210a4d1c57e41e9872e03bc7d080ef28d207a40ed8a67296e1d0416385ef96720aec5c042c78ece316463285ef058d1d9e3df839701de4a4c89888391076410c862876705762bf45e48cf92396186468792b719c51d9e36788608e83272c31d8a5b058e29120f4c0ef28d2299c0ed8d1d14be0aec63441db872e03bc3a08fa114a64b7c0f4855903b6299c45d81a70d9e2834530863b14920ea4332858509aa462a3a0c1e903b61f020f4c1e90e730e5c39c45d389c224ca0f4c1db03d2299c1cb80ef171629ec4e78fa1170e278427086cf01de472ca5b946916fa103c59e85510cca0ea48c542b390be04a4a1641db872e03bc7d081db034e174c0ed81e901de51a438286cf0e9215642c3839701de52dc29a82b28ba7299c0f481db034e0e5c07789d10a6b0ed420141db83d20e5c07781db1f4203bca3483970f361c143a485870a6a0e5ca5b85d30e73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d403f81a3025d02d605a813f02e20ad454c417193920b7205ac613059a0b741ab8563029205c409487d9016a23d43828401025e15441e086c527960e5c0d0838722e227ca200d47d025d0b3630982b515460b3409488f5025e0f0438286c5072e2a6c2c991a0872f15442c18a46859b2a8c0978551078223d438286c5222218f49e68a9a856b0e5c05ac2dd077604fc09785510b060f0458f80b5137a0ad459484e10b4e201c821844b025e15442c183570292158c1668170856b04fc16e83bb0c262c7a05ac8f505ba0eec09f8b1f016a0ad417ec61316510ad61aa82b50b5902d638282dd077604fc58f87d914d20f0417e84df279a02d416342fd85ba0eec62b8b1885bb0f041c982fd0d9e0b74402909f0802102447a8b9f22624c4c83d83990cc2108424f86630a62137e594921917c1127e591921917b51086296938101a22c62204c2dd100a427c17e83c10812108416e8805213e0bf41c9812f078226f447a91310732069c4c18a688897069c534442191ea421416e8805213e0bf4367839307824c4c83d84211526468c54e866328da2a8a210c2fd0d9e0f0416e8805213e41ec9898393025e469c09791a3034e27d4a36866313f5100609f812f080227c40d08b1f210a069c54c440185ba201484f82fd027e0f042008b1f08132e7c47a44018782486447a931317b10b7609f812f07824274204819d034e4f3416e8b1f13e214b460342dd825e0f0420481a7033a0e4c2a882dd137a27cc8d783b522064cf44fa91a301aa18d216ec3c1025e10240ce909d0aa20b7420091d909922c842968c12880304bc1e08b29183214b424f42dd85fa04bc204819d0726154421082dd076a25ac20042dd825e0f045908b19267a0b74591442191ea0f0442086170b5910261e0812f213a04fc210840909fe112c26f44ff878204bc84e855123b2132427f93cd180913fe1c9850d22e227cc2118c1289bf0e4c09785510a1a0f0460689fb279a108c60c849fa67a308a225c40f0811108ea3b8cf2881304fc1e0812f213a10842a889a315324f3454d84d5267a2a8c54e82dd0a5a2a4c2048a68884304bc0d084e109ae132c211908510ea21cc54c8a9b153a108455144239646227c58f88a11652108459042fda79a2fa409f8be7025e15442c183c111ea1c14309892b17e2476440387f322110b3609482d90a2904fe17e8423025e160c1e0813f172e201484f87e90d1e110c1c988f5093e112c28c896b0b5a137c5cf866f059a42148d1809309fe2a7459f89f489bf04bc17e842313da137c0d08b1a89bf04fc097858307822e5c402909f08460bf447a844b0a32127c88191a30166137c5f5444b825e0f04412844b13da42140d38a948a3304bc1e08bd513d62e7c58c9085034e2a4a24fc3c107320ed41d9913108962f52166c2cd1379108e17e88f5025e160c1e0813f172e201c8218805213e1fa4211844b093e2e7c58c883106ca06bc534449f825e160c1e08b97100a427c2258bd5025e0f049e6883117d20d948a3812b1529112e1e08821104a2c6a211c12f0782108c41293cd0a5a2fa44258bea884748640978bd5076a19bca259102827f112c09f8423025e0f043b08393279a46e45908a690256451a225c13f0ec2539409f8423089610263b088f5025e0f041c984091f4224441d8833d0b5a2954a6b444ba89e04ba211c13f081f0e4c616413f827e04a41e0812f228e4f3460c413f825e15442c183c1222a306426784190b4e20243ef813f16520e5c551836521f10e5e0ce812e827f04bc2c183c10aa2445460c84cf0b4e201484f8503172641dc36788f515464c4c09f8be11732468c611431ba36a1c3c881418fa14a05fa097c12f164e108c938807f031e40fc61a418f88462a840c78bef068604bc593927100fe0f041c993cd11ea305c2c6903b18c21d84951891117be29542d6418f884604bc1cb8b26825f415c2118aa117de04bc880813b031e30d447a81890a3201fa0c7c8f5031e108c550812f220204ec095855517de0d0c2c586c506160f3c1c3828e831f103c4fc812f220204ec5f7842315420f0416d910711ea2f7c0d787ef213e4c4c14c8c34825f108c5508bef068604fc20789f9106a23b447783c1018e0e640c787f10046112c61a88f50d9e44c441c883b208643140d7831b02760b6c097902c88972c240c7c8ef081e27e447680c7031e0f3c2118aa1186a14641e58630831f103c4fc9009184223b447780c7031e046c9dd84f5182e302c1e78399078230d447a8705125a0f2c5ef4423881e27e447688ef084652e498c9137225605145fb8c17181602cc067813b1842323c24f4423884615b45f7844b164e0e4c5fb807f11ea04ec1ce833f03121b1461a86d30cbe51ac89783cd18c2196c80586f11f95197e225839300fe2f7c32f85ad0c2a4e3a32fc44b072653e2211c423081e27e447693cd00fe197c5ef938f0c2a0ac42d6465fa22a04b42c99051094f134c08a4423881e27e447688ef010a01c40418bf70b5a108c2c99115210645042798c31056a2e9c5ef4423881e27e40428c0b17ee04ec2a9808300c615b45f7844b182e10641c9807f11ea06243628c35127e1c2c3fa87e127ae129c211456d8896103c4fc88ed11de05246da88370dae0d7c5fb8063010a01f40388129025a04ec60590830aa615b460b84190a26) (ReplayFast.packedGroup 6 0x10541d1894706de24dc27592b3216e4a121b7c0e1224608fc49d89050b7e17342e485b70b8a04bc4a58155128e2e5c8a3880712861fcc1b743c1822e05ec136800f004216dc9b083670f9d0e8e1f683f31f850dbe15a894e822f08fc0709123025e038c00784150b8a00842e68413003a045c119823909a612e447387631a420a4c8008e9f1a0e40341ee818b1159045e03f800f0b6e045a1b0c23f025e252c856898a85fb08fc09785c50b9217342df85b702aa00bc1f7894a85333ac477c82f523d908fe09780e1224617142db80e90cb2038c00784150042173400e8017047e08cc81a84d310620e4c08a836311fd04be14c812f0826038c07093d911a238ec17e92a7128d0bf607091230b8a16dc07488d70cba08fa14cc12f01c2234414c8899081e254a14cc12f05322234207894685330a64097841301c603849ec884f11a238ec276859d0822448c17e92af23ea103c1ec891d12764a7c2679007074e22b217ec0e122460a6409780e309da17142db8fa91102133c07480c70ec2197444a87490c8a408214cc12f0826038c07093d911a238ec309893712b622bc207819d110504be070841301c64f644688e3b0c2604bc4ad81a3115d04be20980e301c24f644688e3b025e264c0f7c1a3119104be14c83db0826038c07093d9109e0e8c09781ef0826038c9ec88d11c76448c7a441ef87b60a6420980e301c24f6442783a3025e1d442ab92330cc2234471d859d120a133c0d1918b10e21b3c95788a8827f155c8eb412f8b32104c07180e127b2213c919866111a238ec276859d0822008400e85bf002e223445e92af23ea448c09f8929025e07bc1ec898112de050439885030832154c41f8f65200e1ffc0ea844511aa37d214cc41301c603849ec88d11c76234a09fc705131d038614c813f01c2220442281ab11190ad6071859d082210544aa86c30e361c0c4ac429981c204fc14c886310ad0a6607081a51dad09ae1da91c681c303a400785b701c20e4c83a82d8847f03a4063800f0b6e41d44ce4117a0ea08fa070c0e901c61714209801d0b6e005c32e865722b60ad43b080e1022d04fe2db813f01d2003c83a85c5002e0a644bc826a853316dc2e4841123ea1b2c074800f20ea0d942b285c502ea43043b0826ba1620e4c16c413f827e09ac4248299115909ae250826b027f10448fa856501c61674957850708260514a4f813b215215344278399027e1b3417e836105bb24a44c082dd128d0d8696181ab1286253c2c5855103ce174c26e894b0c2624da17ec9530356264a16ec189131d0b667d1807e859b293c134c26900fd0ad607184e50cee12c214cc1ab117909ae7b4897a82e30fc4017413f90be21b443488530312215a09dc00f00421734387912a825f24a43678992822f038c46c84e506f902d6135823f00ff045c09780c700fe06ac09f80b513fe37040b840c7825e04fc05a80c7022e27fc0d38aa7192a04ec2a88583028a44ac47c88fb078241dc094812d0262341416c8c272312132c87140c7818e04fe08b80b5025e04fc4de8b2d035653c209fc117016a04bc0d181a100fe40fc4ff4117822e2fdc097813f05321a9c03f4299a9c2045a09fc1170b2204fca31807e827f045c05a812f03522a9c43a8873079e387a08bc12f11ea161c09d85510d8a04fc03f81a903460e2c15a811714d2380c54a82990252445454d812f07820f3c15291030cc202cc0678a9d132e4cf214cc33f025e068c0d48a690aa20c2c16d8298822f0b3409d88f50d8a04bc09f807f03460e2c2a883c1010a0b74450889f06c244542788129025a04c408b9189279602cc26991450fde15ac58c8b230fd23b4c17e4361825e04ec36282dd034615441e08b2106c204a4098918919e6410c9528b2286c304bc0d185870d8a0b7404281a9056a0e2c2a883c121a605f42b983610b4e201c3f98d7705f90d8609784d5097e2ca4a018b2285bb04bc0d481a31b820ad2166c13b11ea1b14097813f00fe06a40d182b5059a2c7c6e08a98859b04ec47a86c5025e04fc03f81a903460ad41c583c1120e0b345348a9b222a04a48c4871f054a1c1c3f7856b0cc22a743f4849c859b0f0447a813b0d8a04bc483813f00fe06a40d182b50b0e0b342c98dc1222a4144094914323122c8c821880724110b366e08b20856b02d409783c111f623e45538b2d29724c6460e8907182104fe47a813b0d8a04fc81f80b5025e04ec2a883c107264f3460e8907182205ec2118129184e384c8c4413fa07e02d40978aa7033a0d8459640c78726202a060d1a301c6232a05ac0c100fe02d4a70813a818302d409d812f035206ac0d1813f0182031a09fc13f20ae29a209fc0b517ee04ea063cbf71529030605a813b0b22141409783c111ea161c7f988390fe604fc43a887314d2268c2d09101106a1e6c41580c706de1b0c1e5857f0aba2a4c83f8463216a0ac480492f30b5a2a74060846b237643a498a413f825e161c05a813b1b4e1b0c41540b5825e02d403f82b5027e415c0d4855f152904fe15a813f016a01fc93a812e856b23d415a813f0e0a02d403f812f07820e2c0c4942d1ece2c6a15ac8f5056a415c05a807f025e06240d589ec856b42ac1cc94a320ae02d403f88f50e0a06243938e3b2256033c09783c111c22f545f594b9294a2fa20b8c07f025e06a40d589a2827f)) (q (ReplayFast.packedGroup 6 0x7c2b2894d056a25242d7808f019a215445584e1003640ba034c6c300d103360aa801f056a17fc047c00d0b8e16e404794b70cae1e72047c155003e0ad400a85cb036e16e40de808f11e63a0a006c155003e0ad44a68015127a03344a484c90b5e172c0db800d0b7206f400d8e831d5a1b2c8e192ab11ca4454216401b8252006a0dcc5fd12a1033600f8155127a055400f9445002a0ad40dd81b70372185446783410c2624d4262931d0d5e3bec133408f825216bc4a4894d1272135400dc1330e52250200ac01f02aa253400a85af0dea06e40db8367119e14d40b3801b00d31b146d3894080371bec0664015803e05541b388cf0aca253415a81b7001a06e42dc81bd0df61bd430980150c9225440f990cb0e0a059c1c382990a42250200ac01f02aa184c37a86fb06ce159415a894d0036005403481331282023c2fe88ab03422154a3582f901d64eea047c6c5126a00342dc8939085a17f411c88aa80d3007c0aa8935129a0ad400685b90a42250421786c500d2445449c8449047224f480488aa80d324d446781b7001a06f400a8855011e01a46df8de0847311242678419034224f480a84ed10a907be432858e826b069c42a401f856a0c440f7836f003e04a41e08239070e0bdc15a825b0aa21b140f0839502690dbe15a83c10b0e08e41c382f7072a01fc1be8311056a04d40f7c1a307b904d603f801f06220f040f782f7056a172c0db85b902661b2c0d188c7116a1d6c30986150fce1b143d1813486230ad41e0858704720e1c17b81bb037a437c188836f072a01fc80f837d837606dc7f988390fe62664a10436f862206f40dd90df003e0f0411c83950266528c03f836f03120aac484436f8556245a188c1bd0376437c00f8129078208e41c382f7056a006c00a831104b6526c2a886c503c224c2188c2b520ae0dba12dc15702660c4449340cd836e06f49be401f84720ad40d180cd035207bc17b81b70372007c12d88c710de44e43ad92e51136229ca35839511460df403f401f837606f486f82b5019a06ac0d483c105ee007c006801b002a225c43590331b1e44544c2896312ea10063628906819b033481982b507821c140d581a90346161c0f782f706221b14415882925ca17bc84f886f201244740a890a9110e21dc1cc921686234b9444542998d8a50b442c8fba819b0ad41e0858704720e1c17b81bb036e03348468ff30d8620e43f994210c720a64133c26700fd033615a81ab0352068c0f782f7003e003400d801510a24b5443d9009019a363c8959033124623f448f80b30622249a1e0c3c1112608e41ca807f056a172c2e385c10b72068c46194a30556244a1e0c1a905690df60ea81c11ded0d866d3885e84ef52dc03f41ef856a068c0aa82f706fa07bc1c585c7037606e42e081bd04ee22fc48790df0ec61a14a4e839506c109de0f781bb037a09dc86f82b9114509de0f7801f001a006c00a82770572469213bc2b503520df40f7838b0b0e0ae4451905711fa062484686c3080107be15a81ef04ee06ac43581a3220e231a0f7c2b506fa068c1e0838b0b0e007c006801b002a06ac42381ef078a4b540d48189211a21bc96888b483df09dc0f743c1879642ac68381a907810df615a840906f909de0dd81bd04ed10264ca85cb0b8e17042dc84090572244a204c3cb2156341c44981a710cd100643b8da712110fbe0ce82b487bb06a443743c18356210a17bc2f7056a1d5c1bec1a311850bde15a87510eae0bda1b7c1a910f50bde0dd81bd21be266a15ac2b505ee06ec0de870b24f60e141e6839512160d86155807e85fb1c2c93d423f836e06f411f42f782aa251211fc23f1d850ad611c801d02aa25144c8898d0e96171c0dd81b70b7208d44ce86910d5a195a14fc85923d23aca14cc1bb036e06f414c423f836e06f417b86da847306ec0db9359233a01fa0f7c1bb037207ba0aac39302a907be92780d1053d055607480c7037606dc8ce413b8b62473a097d2f100fd045e094801681c7003c1b380830aca44e44df93fd0229038600781bb22c5018621e80cb00c100868f082cc803b0e5403f4017a74a01fa007c23f01c2448c09780e30b3a104400785c50b9200842e6801d0b7e16dc00b813b1296251c49d8155022e220495791f505c233cc4a18937253e451c483812906120bd489c8f6d1e1d045e2df85cd0b9216dc2e2812f047e04ec4a5815501c2448c49d89470ab2476440387f32086241408b8395129e239c0d782b5128504ee17e812f03de04ec4c541ef83de527c0978239027704ec15c884e85bb1b4c5fa41ef81c204ec427812f1c7607bc15c8239834623020f7c12f0572262a09dc23f01c2448c071859d001e105401085cd082640d411c84d309720df433084bb05fa055c957911f027607bc16e899283df0d8448281ef0ea2068c1ee88a90aae1b3c1cf918a86c303848918f4912dd0bf608b839500fe0b141b04117822e038409791231bf1045e070836f0782038c20a82fd034606a408b84eb256642dc43842fd81c20dbc891812f131625bc31e898e822f03841b783c12246068c0d483dd022e0d84442863d1129045e070811702f604a41369123001e008400e8017223e0bf47b68bf31162451c45b43dd81c2038c45788f111050f0611f80e1224604bc4a5893b0c7a253a1b7c3c101c205ec094823f01c6) (ReplayFast.packedGroup 6 0x256425586428bd3365c68786c51fd217a43778fe521fa35ba2fec5d11c0634722f7c49300fe346c663838b072a00ba1cdc5d11a3a124c03f8cc707364bc463245d18e4e1d8c66385d11a360e2c00245d1892600722d6c7450f31124e66385d1170216b41e590ab1a0e124a2e8ccc726ee331c33d8cc7131216b407187ae8b5b08d49c78cc68927124c57e45558336331a299c74518f23482249c1a514b50ff65c083fd198e3474a4d892b0312346a1fecd1d07fa421457e43fd81d2031c2aa812b1a361b141c781e0812b2fdc1008745037e331c3b181a1145a3334369859f001a159466083fd222a164c3628129025a3094821905f100e20bc8b8909d070e12ec38e86392216124c2d693f30af6028404a84b087fb08046668cc10d8a331c2a88745037e06845168caf120e328c1fe8129026230946799043254a32e21fec201199a330436281bf0e8a331c0d08a2d195e241c65186fb11c90ce62c586c5074a1c14a29420184020c361c9817a8533389c12a829884030d943e480e9018e0ff48b8865b28523e8a0dfc1bf210a06fc6e08762837f2e040df8b590eba06fc5ac80e9018e2e1c3a2838f171208042c9830d23962dea186c70501d2031c1c7942d02524682100cb8705b2273407480c707262dc4100813d265e20cc5cd880d213a2dea0dfc5d11b821d145c381bf067224ac1868b810da614cc5fb8b7a8a672e1c1c586c50aa22e1c68a92f116ee01fc29988070fe61c7488a813c8a674cf42f7430d970222fc094813316f60e2c19f86c5184a1fe40d587c3139a4bc418680e300fe070458943399702161c1e98dcf106e14cc589812902660b6c1a5838b105a2dea0dfc5d11b822e043698565037e05241af81ab139a0f249d492d7227e48e419c41bf8ba2370459d8b81170e159449581bf0356273489c82b1162517be88a8b70837f2cec5c0812902662dec1c5833f0d8a30940d587f9139a1f0c158830d162606fc1b3889c8ba30f6c3b145cf801a12c2122c5cf04a2094c7318e6b0a1e38620efc2450b6d06d60da81de8b9f258412a8edb1fde143c7ff45cd805e40022e5c77700411726178824f04bd1716319824883eb1b5c0a68338801f003c0fa416f801e05ba2e0c00f23a909ce00782728b7f003c3bc45b9801e1a522dbc00f2269065e00781968b63003c86345ad801e4aea0a9c00f02a505de00781768b4f003c91045a3801e474a2b6c00f16d9158e00790c28abf003c3ee4557801e19322a9c00f0f8914e600794bc8a57003c8a24521801e42ea28cc00f24c1141e007852a8a0b003c33644ff801e1812278c00f21911236007848c884b003c21244e5801e14e226fc00f25e50536007814c8997003c39244c7801e44da262c00f0b45130e00790408963003c84144a9801e206a250c00f2179127e007904a893b003c8264249801e173a011c00f0045090e8538249048617420f4d04303d11196232893f083219143c3440d89ea13b42798ce51a16075c67d42d986ca0e4c0bd8393081a04b4a3b93cd01d2031c3b085650cb644fc7d182cd1d6e0384a614135826a47aa08ed25d023909b613682d8891f2a041a0834b069e2ada235c4430c35112e1c78389176d11269f98ca1196e131c66344458bc65102216d40728ae28aa211c2ff1a9a36441798d7c85ff0bfc6a58d5e85ff0b9417f8d80884336546b182e51b09102611d8d2e87df3ae420483ee882b46d482b82e121bd104e2098e4f05e63902209c2e505fe3912208d0ff28e1103e7d9887905ca0b9c751440986020bd48f743ef8476165a1eed1b506d640b21e0c00f0b860034a1292f306dd0df6699824d1a9104f6254813c862308f418882e70d810c4612a8e3282b741240ad82551b710be64fb831105ce0be21b7c5c30ef90bde17b836f1f3e0bd47ef436f85ee0c041738fb68623390c11d8f8085f33dac75e42f79dce3b2c1748ed4856b50a4774837105ce3ee214ccf33049a389a12fcfcd049a390a12dc24d25cd04d61268134847f15bc0be4239a102357469741b99aae35642bf41b38afe1774a32415592fe34b209ecb870c822dca09cc24d026a093c9654135849e39aa066c9771d7e3b7472782f31c45023e7888f3d05d23c7a034cf8f1f65007e034801f011e130c2658cf8811f097c034c62f00d213242668a4480d318bc520803789c233b200fcd09006e135c677401b8f2e34aa00ac00f190200360de81bb02aa0ad400f80151156003486f8648801b055400f82b5001a21fc09a8155003e003443f8015115601a4047909f00362532047c94d0fde06bc819894080d3007c0aa801511560ad4006887f0ab225342c38139034e21540669009127a01a4402882924124cf449a89390a3a45c43e586c3070e4e6a00dd0571236023c00d40cd929a069c42a80cd100a01a60349057123503364a48559129a161c09e8b9723b2132449a8939127a119c247406980d2023e1cc8d0712020ea40dc4069a13e006e89881b8802b007c0aa800d07de21fa006c01b001a055400f82b5002a06cc324401582aa007c4a68069003600542b29445056a161c0db81bd011e22ac066823f19ae0e1c3ad8cd512a103360aa801f129a01a400d8015056a172c0db85b9037a04a409989410d9615441778d79070e1d6c0f08950811f42ac81785fd073204a40998951156a250200dc01502aa))) (q (q (ReplayFast.packedGroup 6 0x18ac672411d87b60b142e8819b0d9e05041878601001a2bfc5fb8d11081a047406480c30962445467d91b103ae339208ec11d054d18060068aff1a16038c9ec860101a20a9e151836d054d18ae5fb81d71a2112d62768677096a1ad4315864b8c160992296c1d1133912363a684c91fa61faa23dc4b102f9119e1e5831a884f04dc21344158bce02ba1ebc5630c850a96319868c851f391c70e82f51ce108369e98264818313b400684670b261e74325864f0919029e10685750182197453c80a7160a04bc1e7801d1ae60a3c84d9103019e1af2147c0c1054a02ea106c28f04190a96074852c851f030413b420d8cba29e4053820d16090276290809c81830a3c060839315a103060538b050176197453c82a529c60302152c0a7160a197453c83cf0cda0a9488183bf019e377c35e8414851f197c0538b050cba29e414783d708f62b42147c65d14f2029c1478b048cbf198c0538b0522e2197a331c65d14f2029c58283870cc62c0c1c68ad1076a0a3a336c9b50ccb06ac05d4663960603a41c58ad08cbb19742978ad08cbf0b24977875d0b991976053903f1609172e0d080ba87fb0e2c19c40a7814e2b441fe8a790a5f068c05d43fd8176029c568852f20ae24ac8838ab11606062457b859105560ff2297c0a70a5b2b44060c1ab1369029e58193cd014e2e4c53c892b07260d649318ab1075a03a416492ef07620e3c7f340a7814e02ec3a480e925de161c060903b14f1030605d80c10a5a1dba060c6cf01761d2407492ef0726161c38280c114f248643cd8ab115ee0ea446e40c18e92161c81d40a7817626d43c180bb23be2ba407489b5014e0b249778749076a030455883a91cc10306074888f0182468c57b8af10a5e427211ac2350b950b4e11a880a856b08d415a4227846a0b4a010c2350041006e11a801a83b708d40ed407f844e01fa292c2350a49003e007807e831b08d40c6415f846a057a32dd33700fd03a6074807e817308d405c4635846a18d2147c235051d196611a8ed0856f08d415b4657846a375a2d1c5a300fd194e11a90a28ca308d4a14464d846a3b32324c2352161190611a87d48c6308d43f1462f846a372a2abc55700fd181611a93ea8bff08d483745fd846a3bc22f7cf2300fd17a611a8d2a83cb08d40f24555846a5252150c2a100fd14ee11a93888957446c03f44a5846a46520c9c2350325124e8d6807e88f708d483f446f846a4e3a203c23526bd0ff6980807e877f08d490e43b7846a47821d3c235232d0e5611a876486af08d482d41c5838a01fa1aac23520e90986130807e845308a403f422d845a01fa0e5c2350395073611a81cc869b194c03f4265846a1972119c2350465071e0e3807e8457194403f422584ca01fa100c22500fd031e115807e8177058c57e80c7125602ec0748b9317020d646558d1d076220c49e6835518ca196c6308bc9075a0d3c7e5416381760e4c05d80c712560ec41ab8201080d031e68d80bb01d2031c1ca816317020e3c8b88cf918c20d321cdc02f1f91058e1cd839502c6296c05d80e9018e26241df831b02f625ac8b8803f19f2196c6308919014e38aa1cdcc65072a346c05d80e9018e0e3c017839b074e2e0485f8c9507fa343a1d3c395017603a40638d1b071e00bc1d391cb1a1e162c362846f076e335468e446f84023faa1cdc16322ee0e5418780bb01d20ed48669103235e053c31a851b001203821cac3930175058e05d8393017603a40638d1b071e02ec0748163279a31820b1c163170202ec1a693cd19f10d360178d1b017603a423a865b0b9a1d7468e9325265d058e05d8d1b01d248648b88c6519f2196c630834d0b9a058c3ae8d1c869b02ec68d80e9071e031a0b1c02f0e124cba05dc49300fe174468e92f1198e174468e816316122e0405d856526ed02ee2e88d1d1a36331c1c5834d12560cfc0b1849300fe0e545848b8118ca17a423d839b1a1202ec37d8e84873711ec2e88d1d0b3e346c663838b0bde0d34495833f0da6058c249807f072a12ac29d870b131210f48e2839b0aaa343c4ac8b8f08de137a23dc5e90ba234742cf8d1b198e0e2c2f7834d12560cfc3698163092601fc1ca84ab0a762c245c08c650e16452c72f8e950bf602ec1998d0919f233ac252900108f63fea2f4c5d11a3a167c68d8cc7071617bc1a6892b067e1b4c0b1849300fe0e54255853b00b647142f480050737331c1a6892b067e174468e8d1b07160e6c249807f072a31943788fbd1e9a1cd413e8fc48bd3174468e859f1a36331c1c585ef069a24ac19f86d302c6124c03f8395095614ec02d91c50e1626242aa8d0f12b22e3c05084de8aab331c1a685d11a3a346c1c58163092601fc1ca8b091702067c52d86c503363d8457e94c9240d12ae321854d1a1e368c6c386c50de236820b1ccc71a360e2c249807f072a0014249807f072a174468e870b198e0d34495833f1a360e2c4c484ab079e2e042aa8afd17ee050c0a38d0f274a1b140b184b11f8e08ac99d44ab892601fc1ca834d12560e6c663833f1a360e2c37d8fbc869b346c663838b0ba23474249807f0e160f241ca92f106fe31942fe8b81074212ac0a4832315fa0d347de44ab892601fc1ca85d11a3a0f2468d8cc707164bc463287910bfa2e041d08d970e160dfc16f935527521b7c2cf87d1001e413c1998cf90bd2) (ReplayFast.packedGroup 6 0x892192c32522f90b7e1e293df093e0dfc11882df049106f60de86bb04910dbe2638145215205bc1b5817a81f3059c07c43339ad60cca198c70507165152189c00d225646442db4311883e17442ad42ff859a101c8ce42f98bde41c425542e9869a124215ad2b5150509be02780e083ff115c51b8d2881fb382c07e803082b7176c13240e380961ea46bd4009874e0794004815b187650d42e180e3067a17ac0db81ff03260be41b686ed0aa60ad41c9826e83ff18540f2415b83fe0e9c955400982b6002410581e4846731f405c8b4c82b7038c2f58311074e1aec0ff82e880130e4c252800906e2079401d80e3067a07fc1d385eb06da0dbc198823302da1bb49f3861504de056c05382c50c7e0f7a071c1e50426038a174d2ab286909ce71f823d1cd9038e1c986ed01c627dc0ff83a70bd606dc174836d06de09ca174c0e30a160794137c6151a4103f670580fc83b7269c4dc8189136d038e0ff84a50012001c2f580e30b260f04132410d8be61712055c1db067a104c0558e8307e6043433182ff12fa0034174806902f204b4082836d140e42ac11784c30962270c0278efc83b7043419e8e83015600e4331841312fa0bfc00680691f9a05e4316836d140e197c1ba826f0636238c6ba81db0d5a1d8c16482dd09060efc08d41db867a00346bc85db0c9e043e3018248821b0e4c4be40ab8cda047c19e84130cda023c6e3866312fa02ac0668393021a1ab478b40ab867a104c336808f1b8e043c10286631d060bfc4be8179019a0ba4034815d07e602ac73981db0bfa0a44776821906623c3418989d68157009c04c89150ee61dec055847526ae11ba336c4130cc60cf474182ff12fa01a47e6866d0906197a336c66d1f9a18b435785db292119b619e80688cc700744be441392fa007419e866285d3104c1744663849a104a32fc375210119763bf917b297d193e69093e71ad10f761ee877e8c9b0d2c1a790b885d338841748e2c8c4b217c5118419144916e60a883c706750cb619685b880ab095c33880548a7718944dd45298a7614a210ec3210439183630694788c5706a452e462581722762306cd6105e636aa295c4f70a560452300c4d1194117e609884b11f3614e22e8c6bf09bd139e1c386c50b16139a2d6cd851ac60bcc6d644898912208a1e1c0390786095a1c2c49f07090a7e6bf82e51b19036614f8f1701b23eea29dc53b1e6a0bd4786453b86120bc47d745299d8e3aac1798ee089a7404479b83091dc511ee7ce8f1f05e63f6a06cc3091d9d034e89580d901a611ea264d25109ae1d3a237c46f1456136405d446f89ae135451643db87b623dc516440d962202e45d943db87b632dc2668a2a87b713842648a26874302ec8948cae86ab272c05c8a2a866f4b6442f8b55034232fa19acac7135606ac56e42b1817606740534163a7a232b209eca7503522de2077d2c9017204f2071c3a702f903063568762817302e4060814906be1b5c19a801d01c60f246da818510f20f8452140e3818202e400e835f02921b5c19a80e301de17fc1af887881df038c06080b90346058c1af838706962f345e580ef0672424c5e340e387b649a407140ef81823d9c05c40e3818202e47b380b901820d7c0d18163003a052436b81270c9a0ac407189870bba51941af81490dae049c2fc800d070e18543098bcd17962efc382871f178e04cc8fa85910e7203bc6a18153206d0ac61a593f882c70f6c3a28791003a16b430a82bd0d35049ea138336818717841aa40b981720f6c00e81a301861d148b487ad22ba185429d40c3817203040d18c91003a0e1c0618c93033e286c5fb8c8b067204a489c82bd1755038e1628162818702e40d1801d0182030c071819f1435038e00680e30819030e05c81a3003a0aac62140c181821d140d185d10f224dd43a593b48183030c0d1932d003a1744060826f03362bfc09384d303ad049e2c586c5070e0e9419c8dcd20a604a44198529222a1fdc28892ff0c32049a060c0b926fe030405d82c500390306a0d9375030e47441c3819b15ea2abc57f819f0d8a162c38289b31b9a414c41488330a52427c3fb939d0a220ac45778a8b0182186497f40c3834611bc30680c3074a0e840cd84d396024ecc55740c38c1a11bc0d18187001a066c00e8aff28362c04382921b018620e43f9919f15ce189430040c3834611bc3068aff28362c040c3921b0e0a1cb433080c3155e0ac430a8a8a8187440400e800d01864e0c093c2bd1515030e06480c309a6137c0a681268c4b44545d393bb0192137a306c1a30ba302e49bf446f803a068c0eb4241a112179413240b98172007208ec0850aca13ac21b860d08c21bec33a40b98346047416280b90c2a02ea08ec11d001a09042e8846f03362c047f9874b0e0a062441c8af50fe6467c15e8ae7151644545d3921509bd18061558aae8ba3075ca35846f84820aac3124241801a090420680e30c2a11ba206c53b28d61eba120c3db023a0cfc1ce830f030e10340c486c522aa0034071836722720f646c58d891c9605e47e78a07074e3e1c1208f1a881b00345fb82bd05562f1c0718c5e823b04740ebc2c5017504760eb811d28d6347a153c75b1cf9047608e81d78556319a08ec19f14ba066c367814107b6003416285d1023a19dc57f8d0b03ae2e9c9dd9115019212c20ebccfb2362)) (q (ReplayFast.packedGroup 6 0x1b3c14c81e722e22894233846e85ff21541cc83a905fd10265188a110d9e19a414c90ab17360e6442f85830aa228bc1cf87052262079c41c90430fe63094288871b025211dc20442b385320acc225885e8567284451889c3145619a414c8a2f173e20e4821817b02523092107c6691462083c82b8a2f0e0a28ac6ba814906be0acc1c79055145604a4612904304ee201c512909d08cf184c264420f88ce217c82b820e88cf119c09990571ae9119e14c817a841f143451689c31462083c513848d1455083e2ce8d750ec615940a4835f163a261c86793730bba0f142569465041e3a62225cb9b1ae9109e8b88a24884b35d40bf8425084e28942c9817d026e217c51781af0d8a417c872882f04ee28b40f193b8884f05fc6ba8a2f084a109c0bd903310be06bc362905f105e31e400e87452669109e2128a2b0ab204dc42f81af2086201c63c90e50e8a4764516442594560a64518866922e228940bd8a2f025204dc382885f0d8a451c1cb8a230c2628b2204d151144903de37580ad099e278a032c0f7081228fc0328ae0815b2efc0568bba881303dc93c806b02fd0ffe0d28a3887eb4e2c1bf429d853a3342142c28514990f0e0d581a9016d0ee60cf81ab16210e7e1868a2e87230e241c783f508950e1e1199093219d0d9629f928a86c3332c0d08b5c846708cca218c7686b33ee417a8ee885573e1476082f51f310a660af8a3084d7057c4e841ef8b2214920cac6330c4e02d20bfc1d3032a26e40bf871103a626a40ca89b902fe029c162812e83a7065481f89b8832b074c4d480e9136e0e3c0e989a901d2057c0bf89b7032a18fc29380a6832b07bc414909f03a626a44db870502be06540bf83b304d626bc201910506b2269c84a899e84d705fc0e989a9076607bc414909f03a626a44db870502be06540bf840306b2269ca339095014e51b44cf41ef936e1c140ca940b1365074e0f789b682ff26dc0bf89b903a626a40f7c0b71365074e0e989b283b7191480041d382fe26e40ca89b7134a074c4cf83ad03b609ac0f788290762427c5cf89a684d7076c0bf89b9134a074c4cf83ad03de0ec44d3817f137206544db81d3133e2e7c41d90c50d9e03a4382815f134a383443080a7122226820f7c0e902be06544db838f1fd5076e4d280e90ec20abc05341d382fe26e40af826a82ff05fc81f89a921ca37120bfc17f207e26a20bfd23f133d036e7018d74816f0e2c0e980db02be1c9c0ed80b681b7074c0af80db22e226b206dc15f03a62e840d1899f07a226940a881910dae210c0ca8457135e2fec06d94bb135612bc42f859109be05fa0e9c1d30e0a06541c582b283a7068c2c381d313823fcc41c87f3061a20aa0e9c15f1736217c2a890ab073205142d085870e0a06541c5830d0312063c2c790530ae2164c2b288330d9a2854406854d23b64cf45098437142d057e0af905703de0e4c6ba415f872607bc0e9815f142206a44d3415f855607bc1c3819502be26a4517932710be40cc0ca81ef13520e1c0e98a2f264e217c00e8705001a04dc14c913126260e6417fc31b14050a662c38839107e1fcc406940b1c1a19145168a25084a184c51392091445057e0e981ef070e065439381a9073e00744db81db0e0a3fcc42f855d107216443f9815f281618e44cc836d05310aae15581ef03a6270c0d4899e855707bc0e980b9033a26a20f7c01d05fe07bc15589cf028a4b3c9e042ab83a60e1c0ca87050566074c1c3830d03de161c84682ff003a27040a292cf055628020f7c2ff0726074c1c38195138628bca4d90ab061a28441cc81ee85ff0e4c0e98387032a02e4517830d0b1e20a417f909f173e2842186c6c30d8a0d8217fc393017228bc38281d3070e0654159c35f106e424c15941d383a6217c52e839314560d540c4828ba0ae286a0e9c01d14ba1c140ca800d072628ac1aa905714363fcc41c87f30aba467c52282ab084e119c5044195832a1d4446f41958e4e19a41c9819501d21d14017838f29ca09ac14541958e8a1c9c2b2863b032a0ee4393863b0c2a1c9c31d86130e8a1c9c2b382ff06ca03a40e9853721fe43440c281c106823bbc0ea94e50ebd074e3a285670c760d94301856501d21c0430581e5061a04c4a3281c10682353c20e928903a63bba17fca1b0e92287a0cac3650aca04cc8fa93170c2a00f4309819480230e4c00882ff0c5a03a411382650bce178c2aa840280230d8c074840905fe18b413285e31e5a0b240bd84910022027c25283ff076a38dc017871307220b6408a83c30235124617f8491094b03a429882c888130bfc31684a501d10bfe1c980e905fe0c321f7ceb904760fbc2db8e4e86fb0df411b84088b6f0fbc2cb82e71c89156e2ad82511e31156e724824b1c450a16142812305dd15561428a2905dd14862588565137d142e8da85c1220501e603c84b0898742a43528520895718b4057405180a2022a252c5e704c9124631683c08907089c170447f8bb6158a203c40702f5008601083a687771abc136426ba35e0eec0749463076a09ac352863488af1d4423f441f813e194a209c67324dd07d6a5981f481df0e4c07743978ea60e5a0f3c74903cd0436a1883a68037006c00e40d783760432030c07100c101fe06b807e852b1aac14a4267933a099a0c9c19300390f7e2f4801c8783155407443a7a33a) (q (ReplayFast.packedGroup 6 0x54c1b6823c817301a40aa801c80d3036430180b1008a04c400e8da7011203bc34d81c1017201a413c80348173180c006857911c6184ca49856d035a3552034cda7016203bc35b80890d360114098812d02f2007407f80690f1a059c36280b905520f92069c15f14c902e60bc800d01a6129c05c854681ff0074006836d140e08bc26185a702d903be0588045026204b40bc801d0182261c006860d1af216b40b380ef1ba238bc07f869106da281c26184a7037503be06080ef00390366058804502f2007406089871a4218342d6862f01b103be12692ec81b303040588d211d360072058c01d0182321c369914b06da14b2022c01d0aca00340608045044e05bc88a80b10a0e33ac07782e68163011400e80890182036434d8227222a02c46d386b707a21594006816f130e46c41fc82a9092a0f9425a8275046614a41b683da846708cc2c486830d3a0a7c3628464844f030406c8089001a1904283869b057e0a62022c36b21560304643801d011201140dd816d09a60afc1f1866a82db06ec03ec2bf0d3501160608089003a0dac64390ab02da0dc46d38987222a06e434d81c1044e0ab403e80450c264d92156c69b03822244215823d835a08f2113c6b7044e0b8400593f1112206b47988f3b07ce1b14119829f99a20eac5ad41b981821a420b6c0c11a42445416480ef1e8640a41848ee881470d2c1a08232811f03042a49470811303041b38089082202241b3816d018200740c2808301120d9c2b2861508b6197466b83930182193c15681e2811304a41b38565001a03040bc812d026204cc2908089262230cc86086150c3210bc89280c10e5e1b2c0c986b917f251fc23d83930a02011c050837903c60bcc80b4089801a0d9c2908133025a05e406085650106022404786150e0248347ac861128ca510439786cb03261ae41338bf91242028c023857f053e06e2047c6d10dae0b8436885430a7a02240418367001a0adc047857f014611c423f8266856f50d415b408f8da2150c0068615241a1b942658629011d0ade1b380c128e2085429b4253a9ea348205cc0b906a2478c5c241d3834e029a040c081091a061407440818182129413680e9018202041b182b6810303040e9840301d212b408a83b5013e0f042d9829104a6020430c81cc84a712440e9811f0ec213dc0608403022a0ec41da82d90dce1be40bd8ba126a6109a0e9c1d306f2030407484a504a605fc328816c84a73dd40ae825308d1074e25681d30182100c25280b5013e0ed497d80e70632167421e8ba10dce1be42df41d38182100c256829106f203a42528f750bc2074c129839502fd094e0ae825304a236da0e9c0c1080603a4256829106f212947ba85e1072a074c0ae8468872b0e540b644af8e6a1a22256c0c1094a0b32246c48d094b0044248c0c122e11236060826c863700241978371063511ee006852b023d11b621280b9027a1b14233c5a91705109693f86c5084a04f221fc0a30cbd109e2ce924485330af414c44259d9232fa11bc24d046e3842211c48b04810fbe0d58b8286ab111413342f789aa1802179c33729160d54312914701722712173c2e705e63edc1788ee685e70c241798eca85cf3d0475782f51e2504f609e8b5484e715fc051824283a33f447d840cd82460dac36c873c815704c4734408f92425024066804701560b9404740cda81209ca060c01d03a2030417f80090ca20b9c1f7825505ee1ab43b540c18726074400680cd0182176c35686570cb2167c37d82c90dda108c2c98152819b1bec0e886ed019907461c981d0882f143c42f41d1803a105c1b8836b05ba074413386510635105e0608371003a1d8c30586150396099a11ecf39047a3c021acc32522990cbe17b825505cf105c2cb42738a02011c23d40c39d3609cc12a8251047640047cb80092052030c01f837106b109ce1398e6d04a6397c00480c3007e0dc4147425f8e0a18f4260424f849e0cbc4268fcd04aa0b9c973424f849a093c72682e504bd105e20b8e4505ce393a20bc30105ea390218dc009063610947b5823d082e39aa212c009063638f4708841786020bfc4fb431b8476095418d4409849a08dc1848e1087b71e347d982f305ea3a8a1ebc36d190d0f463b18d2101b10e163cb819286771d8c690824286373e5418d86511d790c6e1808f8905ff084c2ff42b1814e02ec15881a916b10ace04f82668473055411c426b84ce178c1c241bb853202e413540d387a2034c1b4414d829a0cea01ac035046e08ec696416382c62d4202fc00d0d8e1b241eb843f0491017602f805d291e4d6a05ac1b7037602d205ecbb9176e2ec45d687050d8a296203bc4b1028e01dc9884019817a35d410783cf017a215487284250986142c18d801921bd02f61cf8a2b145e02f45cd885f05663a240f18a2d14562e6c42f855123b2109a159c20f1b821c2c3698a110eb651ac4fe86150fce0a9c501925301ce2764a7681d51cea39fc38a85a51cf24d8c73b40bd803a083c369839f145628bc6e082b3145a078c9dc8833101a1fdc05e81290266309442f40bd945a083c6e08a2b2066217c2a892050a3e12ec05e842d07b6105c9698d1508da138a159c20f28d6185450182a90a75083e107905705fd083e14c8d75041e2e6c42f420f841e0aca17fca2b081228445178a31084a0bfc515817f0ab2) (ReplayFast.packedGroup 6 0x261c9801d003600240608533008a193c157841a8037006c01a801d0c2a0eda01ac035003901566b387a7033a1424764403580360bfc00d86510636006e1c9801d003602c40048055206604ac11b8ea280370e4c00e8055003600d403d401b80fa18a400480b1008a348400e8069003635d408f84f30c9501ee00e805506fa0024058804500fa00740bc8d21003642242bf842301160f7c4aa919108e601ec276811e811701f400d8489023e01ee0228d7500d302c4034800900f60fec1e38d210c2a04e203dc39300d2525c0d9800880bf00e4051401b80d2085c1c980090162348400e808f02f2017c0348d3f02ce015409c905704ce0df403d801b04821e344aa846c80f700e40b393bb009e184c048405f80d201ec074808f1a7e01540bc837d04ce0044844803902ce0d8c049808b0bae059402f851c80f7023c0348d3f0072059c058805502ee35d40bc85a1011a099c844807b003a18e4004800d037634840508561034e06946658cc90e0a139c35b820d09de0c42047c0ef00aa099c00e837d011d03be077805504ce445400840ef803a015407784091d4602c400494fd025503be02a878d0039034e1999030815f136426b80ba80d30074022805504ce21e41be8069081e043c069406980aa0df401a826702f242240778069015d03be02a85db04cd01a602a88790726185400480c100d21e4424740d38f1a10241808ea281430024334815f2366034a03ec05504cd002600e81930012098c05040098012007402a80c11d423b02004c01d00fa00240c9407d826a0704094801d00aa0304348807d01de002c0be90570b26120a09ac1c10252011400e8393026a05f42c98d75246e0b220e0c0a1003906e6893813e80fb0154060807c821f1e5c2f1810f0709064e02a80c10d2200720bbc00d1aea4d2c0ef410f821e510209cc04506d104d600e813500aa06e209ac03b003a03be19380a18182030a03ec2ab04760a3a02ac01d026a064c07785e30c5a18e409c839306da05dc1b881290012030402286f50c26043c03e910d00aa095c0508f7f07c602f203ec1350326185407740558bc600342b1804512e20f7c004869b00d201f415482bd0cd20f9427993bb0dea047c06486131a6a00e49128054832705dc09a80090726030474d8d21008a1bd430a869b00d207044264139827205de06083d6827304d400480c106e204e437a8cd6827304e4126813502ee0e4c2f1862d07be164c1ba8971047e122c95886c70d6e01140dd819300121bd430a8ea70d3505de1b88135001205dc127412b808a1adc09581bba172459c3a5875115fd05de37a8134827304d4004817706e21bd409c417786e204d400481770b92096a0bbc1c1026a00241c9862d03260dc424c8176826b0e4c09a41399c463c54707410f801a03040e1810e826b00741b8837511c6003409a862d0bb6043c324413583760db400e837106ea238c0608c87001a04e47e68e9b026a348417a860b0c0618c41248637047106ee00e8371037607441098651065d07462ff801c837718b41a48414836703040228c87283a34820bbc0c11c8e38bc1788e1c82df074c05d416d8a8217ec254415584fe37ec75d4153807e2f92093c38f0712333207fc389071e330a077c5e30955036664c8b8a81733f8c1838ed8815716d42de861a814715742ec40898836169430040698c9a1a6a022c0690182028c022808900d203041b58c8701560e4c05c81bb00fa00743bf800b26620dc40dc40b9872600743bf800b26620dc48bd86bb17ee509488a80c106760ab412140ab808a01a4055917b07b902ae03480c101472fdc9b9408fa22a006a034c0450dea01a404780c10da6003402285dd0aa60db48a5808901560074998852c811f01a40448565227e023c36b8149024e033469e408f808a00340348bf70e5e00742b2913f011202ac998836f05b2028c258808f07b20db45d383df04cd028e055933117ee0b640608cd711ca445434d9149035a07040518f1c811f0364022800d00d22fdc397801d0aca44fc04480ab26620dbc16c80c102f203bc21080b9011e180c0f680ff07c237ac94640ff81823d5c7d28f25062a07045d48b0b03461032077c01d00d202ac0068565008a0224998836f05b2348434d86030382028c6a78d4d087e09aa06cc01d008a022403480ab266200342b2836f05b20304050869b03823c6c1fb8341070d028606081d0811f0304690819304860dd41394069818202242cd839300d215940608089011e40bc66b81bb00fb01f400e408f872601a42b280c1011e180c022800d026205e406c912502ea14e40dd854518660de415980a10f2e13c206cc01d02c204c406c816102f204c41c98069011e180c022808906da0dd43fe925b01de06cc2bd87bc81df03042108d450d350366022808903ca00d41be87bc819b0f143fe4069811e003406080450bba154c28286a3003a011404481e500d102e60608d611b060b946c9408f803a02241c9864080d30db413340458726007402282ff011d011600e80c1130e02242b2804500d20dcc3c5837106d6033436890ab0e02059c13386570d5e1a4408f816c80d3007406080691d3601a40588045003a022434d81c1017215dc2bc82388173007404480b10d36070405c806901b2180c022813102f2369c006860b0c26524c24f88e302ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2411a41ed80120bf20f4c00903d1063e004818e83bf00241a941dd80124d520edc0090cb5074e0048230805f002401740f9801203e20e8c0091ee907360048f2c8397002449741c18012146a086c009021906f60048d72836700245d041b18012124a0cbc00927bd064e004927a831b0024134418b80124c1a0c2c00925c5060e00492e0830300247a5417d8012471a0bdc0090f3505e600490ca82ef002484d417380121f3a0b8c0090939059e0048f6082cb00247fa415f80123fb20aec0091fe1056e0048d9e82b300247fc41438012396a09ac009200504ae0048f2e823b00246cc411380123b7a088c009030104260048224820f00247ae41058012395a081c0091e9903ee0048fc081eb00241c140e980123e32071c0091f7902fe0048ffa816b00247b140a980123f2204cc0091be501ce0049004809f002407483b306c608d2026c25104aa0002025c009070101260a18022807700241d3400580120012014c0091ef618b4014815a805b002471b4029801238dc1a64027801205ec0c0857129bd009600480b50d6a13fc27c4003879e065a000c0090b9a020400480011ffa173400183e31fce1cd43548762800700242e6800300023ff40138d9b1b3a083c39a8fe7004a42ac4e1818b1d22083c39a90ab0e6600640a4802905360d7c9b540298e6628642b2854c804b083c06d8018800700240128009000600047fe80a10f3e11646f8402581f63a42001c00902210006014802d0012009400080031fee01cc0228661004e1ad40c2820b1be20d5c72c943d02063fba016c00900063fdc34b802500e60114013820b13c9009600480031fee01cc7af8697005200b46f882d70256002401d80031fee3d7c34b8029004a09f401380a105221854505403b80123d7c01480031fee01cc748811301323962016c0a9000100a600480030221009600480031fee00940848e58804b0024022800106ae3fbc0018ff700e617840c281cd1be2009422380e2800300240018ff71cb2041c004800100523d7a000c0091cb2000c7fb80730d2e09f416a87bb0f721da43bd825d00023852014c009005203a40398045004e0b34146802d050204d47f3402d84162752014c0091cb2000c7fb8073008a19840138e910132126c07a804d1ebe00a46f88697050602fc3c28048805306dc01d82090239000e004804f000637c425d8073008a009c085802f020a05644ec89e307c6068c0d48fe7137605fc8958b9b040e217c7af85510b0642740258807005200b46f441598006013c0798105801237c408580271f860e8c0ae817f1b6a0062079c2130089013e004804e80070024001804f81021732001c009059a00240398045015239640ac8f5f0be2013c0828e9128de03cc04c87a10ef6000a082c009007608449988fff004e060c9a5845d08aa059c7f78edb0a46041420b4159808a009c40b404f801202a472c81590f421dec0278e9101e60264001404f808a00ec013804f042a49920acc00904fa17c47e18073004e07749178fe71d220a441d18105140502a60c280448007002402280a9000600cc23a921f1fdd01ce004804500e6002416681f1008a08140fd8fc31ebe178414b928f039607c41008009043a0fd209ac28d004e087c1d7813507aa083a09ac00907460f8c14b8fe6823b07fc4ef404d809a0a1c3d24113809a0a1c5c8406f80124262036c0090bc2187a013c00904da009c784402b8bba06f2013c00900de0b3414a800900de044c6f88e59004e0b34136802b01da366c6ce8ffd0bc201b47af804b02ba05647e1928f1db501b614687b0809707ec025827d00d901be004806f22e247f408f406f801201bc0408ff7023a1a5c7fe813522e2186437d885d1f860e8c7af81f9175e13545d9413580123fdc08e8fef00de002404091710f361bec1d193f50f4d0476004806f1fee02d401581350012020405d813922e20e84067811d056104e60d181a9037e029a09ac0091fde01bc0408ff7005645c405d84bd019e0ac40df81a3195e4b045fb8ce080df00242e6402b826a04e4015806f00120b34a0a8118827300247ac826c8057002413680091ebe00ac039cf591be100ae0fd800900de00ac09c844302be3fbc004807320e609b20afc009088e04d47fb402b801200b40158fef0c3a3caa09cc00901da173400486a901c63ff2037c00900de09b2095c3e31fcd01be00482151be204ac1668e5903e201cc0768617041641cc7af8fef026a3fdc08c8447077e01bc7fe8c010ee104d600486b30b9904ae004812b042a37c2095c00901da04ac2e64073801209b400481b7031a17bc02185ed039e164c8a8906b026a021c03984df05f104d600480ed031a17bc02185ed039e17346f8812b801207c434786a90426082c7fe8fc31ebe0b4413e804b067e06c2087c00905a503de00491f10496094471440ef95ca191c62782a91769023e004802f02e2023a056c0f7015a277426e8bc2818312c40b39062816325a465f40a39a421c2c004826d01460d5c302824520da25a49058cbe814702841298d210da61cec1bb88e30c6616bc26540a180120b32049d3ef169d0246004838f03b5023e1c7927e811b0024177408b8ad2152c664407d999228bc26e8ca480f700240b840418082524a034c00922e10116004826c806b00240b9401d801205ea00dc6b70185) (ReplayFast.packedGroup 6 0x288c653849517ee1c1464f86210d8a01a464d811718e236d441b8071025250b4888838f0c7212c4063818c822f1b142c38b9f07561b3c81d883903ce11dc64b41018022329408880110b26326c00a81091946164431091d9100e410c64f8101035e2b1a080c011194a0044651801502122fdc64f8101100e1b1482187f3184a4ee408b41018022328c00a8109193e4274224842d1cca4fd2079c0110aca003408481a30e4e0f0c0ca836f0292040408892d701e61d8c2b8843b0f250656006856506de2d8c0c48b4082cb04240d181a916d22b7c4af856506de05920b6c10902da526c0ca81a316d10656a4d81a3020105b608481a9024a415c5384165835628f209dc1a9021104960d18109802232840b68ce7035a31fc084812515b904260088ca102f6337c0ca8c55057202ec08487ef035e3392084c01102ca28e40b68ce7035a31fc3678ca1032a315409d8b650212427c2059009005905960088164835b0044650816d0276415c5b24195802232840b6813b16ca528c1e58add1a0e0ffa0b6c01119421c2c0b6812f286e075a0b6c0ef18aa004465082b9017505960d28ca082774f6c673810919ca049463f835f074a044400e90930b0204a41988cde824b33940c48bf719bd0426008849482031d5c5fb80ef16c620dc5b5855107161b1409481e081ef27140d58b6481e72d9401680f716c62fdc07940f781ee01a45af40f78aa21d5c99e880720861fcc36285f7260a045a079c1a914e101f60d48ae0805b336c0088c9d005a2d844ab81a915b206ac2b2836f146900b600881a3193900a61f980fa80430424080401b802203bc30a80f30042187430281e503de0edc0fc801a804303cc30a8029005a0084022862d0bc60492016c02d005e0734182830704a2383a014c01101e61854309860b0c06011401486af005e0e3c1c482050722087407b836913b601f204cc1650132111c05f40f38c2a02ac079412ba5b62972035c0110d3606ec24a81ad00d60d3c6f240b981720bec519410d821a00d401d408f8022023a092d11504c9042618283031dd504067a2812b060e3aca079c201007503be30a800d0a0a1a8c061c0450157145c00e40a3805a07ec06140938022123c1b48226811300440498ca080f70b8c7da40558022123a027c209023d005e6e9811a802b01a400887451a42125c67580a3015e078c00a807b009e005c17b84d50d32186494e8acf0b560d3c3c881d924da02aa00ac01100aa3484369859f04a616bc3a2870b27ce452c772813b002a1b2c2c8816d0c86022409280f4802b004469086d30e8a0052051c07b0022028c00b8d2104a60f3c93f40a38022005c3a28d2119d6028c3c880f306d1028e0088d210e8a015486e86d30bba005c0278753159e00bc38a8ceb0b3e1c2c3c893e70c9e452c36e87ad28ca0d0c7eb804501421ec44f78f5304f63a1a044c2930eb1015600882531a42125c1e780a30aba15842b2802f07e249fc044842500aa4d9438a90150f02404a051c0111a42158427b87450da6452c33c844f002234842b084f70da61d148a5867d0cf21c2c12985af014603bc12486f311c60ddc05040ef80221d1469086d322961e442b086f30b6a18441bd821e814700443a28d210da6452c3c8870b0aca094c1b486f70146028402281c70abd03062ba8110802b005438040b1802235d2040c01124b1005e00887450c9e013c00b82bb03c5005e00887451a421b4c8a593e70aca2fdc2f9801721ba1cbc2ee8c8326f61a1a027c0111a421b4c3a280810162013c9f38ee502762fdc365801728e1013e0088d21009e094a058c0111a421b4c3a2914a8103004469086d30e8a452c0088d2104a61cdc05d85a5010102ae1b48f528103004412983cf056200443a290310f22094c1e78b590b96078c2d7856519d602041b380832272437489f917b0962045404f80f4810300442b2867d0d0200bc66687150da61d1492b844d1ee213ac00b87aa80c3004493f401780220d7c3d683670b561d1432781d50da6452c33080150dee094c1e694fb0e161b0c1cc833d17ee1cbc05885f30d0e018400b80f518760d5200bc01106be1eb41b385ab0e8a193c0ea8253073216bc10d828901de02cc06380c1002d0186008802f0f661ed482190c5063a0c5c17691890a2a1c5c66440158022094c00a861900c20f241b440618022005430c82530e8a16bc30786070b621b4c2cf83cd00d233ac0518017004e145c21b904f04cd0056008802f07e2094c00a835f06ce01846648713071e0f3413b88db03b2369c9b287a71edd018601783f1002a0204008801506ce08bc01783f10da6094c2d78745079a1c2c63c914b11b61b742a387a306f61a1c03080a3002e099c06384b0810300441b3835f005e094c3a98713071e0f3413b8bf711b611349b281011edd00560088253002a013e1e782b0802b004401783f104a616bc3a280150426184430485b10942065426588e3009e33241c783770211013e0088753079e49f200ac011015608bc37f86d304a61d141e48014802302048de91dd279a00440278044845f16cc2dd400980124a42113c009073508960049046843f0024142421d8012156a0cac0090329085e004844a841b00241bf420980120eea103c009048d081600482de83ff00243ca41fb8012101a010c009004107e6004824483e3)) (q (ReplayFast.packedGroup 6 0x113a092d34d03fd04562768115013e03ac00d86b103a206c208ac6af0141004e08080572072004c00381730039040608a810082073364146810186f2000a071c21b0c7a085a04ac0bb0272025206dc72304b503560d48162816f1bec81c409d87720af2045c46703362bfc0d1846680d729cc0d1821a80a7057423c8142808f05641f58fd88033017c0284003800600640ab80b080330064001806b02fe014c04e817f00a6011c00c800300d6286c52f81890116217a04ec0b703462742029c019013a068c077806b013a014c001808b10be035441987f700de309205ac04526a200ea04ec0190006272c0238a1b073a01ac19f80ef013a0d9c144409d8716038c1e688a480a7006408080ef0029011e04e80b50032000c03589cb01620e2c41b835f025204cc42f833914be011c1e98182808f006404e80b5000602c46da8837026601ac1c589cb0252217c19c8a5f01de02ec06d805300d234f414085d50c7a00b4023840481b70d7c36b83c926d502d600c806b0eaa040407780ba813b00640d180b50032027403540d58032000c03589cd07161b14a178d7704ee271a05ac01901b60d7c1e48182813b000c1e189d0803301a413a820f04a6006425d8255055212fc209824680330954001825105ae0064169883704ad00661698257041e095409480ef002a006409982b51112217a00cc0db041d000e06a830f0032007405a81bd024604a41e782dd01aa37040bf834705b60c3c035941f0db20e2c00183bd10bd000e0de812303da0f3c2d08591026e15740c5809d000502d606a806b020204ac0d483c302fe02d40348a4a816b2fdc42f85510b0e02d41c5833f061a01bc18540b585b62fdc42f8551028a0c3c1c5833f061a04944838225005a283ca7989e910b6075405a81030de2059a095c0d500d6297c0bd8258820301ac3a591b281ab01ac82b8257051606a41e1817f1b822882035c2df00d6219c1718a0d025629941278a5d00d2292422b8a5121f644ac06a810085c7528c035412b85c605fc1278dc102550b8e315824e85bf04ac12742d9886e00b216bc19d02fd0b56a5d802c821318fc08442d3861e0062154c2a904b6094c270825c802300441b2429d80220a72093c011024d03fe00880fe859b0044341413d802204f215fc01112cd0af6008866a817b004405e42b780220d82158c01105610ad6008839e82c700440b1420f8022083a06dc01101b500660088018856700442a342ad80225072155c01124f90aa6008846e854f004419b429f80221dd214dc0110cfd0a66008835c852f00447a7428f802244ca144c0111e510a1e00892c8850b0044624428380222432140c011291509fe0088ec884fb0044407427b8022252213cc011176509d6008885484e700441b4426d802231ea135c011196509a60088ca884cb00445a84263802231ca12ec011195d096e0088cac84af00445084255802228aa129c0111449094600889c2849f0044517424d802232d2125c011159509260088b52848f00445134245802232da121c011198909060088acc847f004463a423d802232fa11dc011197508e60088ccc846f004466442358022330a119c011196108c60088bb4844f00445d8421d80222eda10dc0111591085e0088ad2841b0044567420580222ada0fdc01115a907e6008876283e7004466841ef802231420f3c011188d07960088c4a83c7004462641e18022313a0ecc0111879075e0088aa8839b00445ab41c780222d620ddc01116a906b60088b30832f00445ad4195802229ba0c7c01107b106360088cc082db004466740ad8022332a049c01118ed022e008821680d7004404540418132024c309910f01de180c020851704120ba4008800d008a155c3b6836900d637ac05681ca8133184c8878517009d024e00d80ef0126184c9ee910d284a16f40f5834d26161114094910f002200b4a1285bd0c72374c37a806b03e602640e580bd07d20bac2238fd481274f7402240658022175c9ee872f0036443400681290d9651042b185bd0e1a08340f58399022216042c9918f00ca16e46ba406580220da4049848f05d60044077861300d62ef403282b50662022a052c023018e02920b2c085005904ee2a890ec82130e3400040f78ade0442079cbd700590226981804480070f3c0cb832d000501f605088b9007500b603e80f7005a04245b380ef011101f6079802d00fa0f3c4b18109031a2b842b2836f0d3d04962ba8703031d01f6079802d21560424092870b00f9049685580f701e6063457082a7014d03de016813b0022049407b8089079e42ac19a40f781ee04960448165025e0494347802d02aa0ae45994165858a00b207bc02d024a03da0aad4e30e160f3c0de84a30d7a05da044c10901e600b434f80f312c600b40448b6b003a131c03e4125824a00b2079c0f3021205b40b2802d035205ec0538adb00d215441c5815515ad05b60b2802d02da06340798ab9031205ec56d40f382ca00b45fb80f2831b04ec016416582ca00b2080c4b1003902260d1802d820203bc008818d18e202240848ca50b0e040465384950e0a1b3c0ca8a2302f601a43108c9b201200b413a8aa521ce1c846224195802206346388ca70d9e02246528109034e2b1c5fb90ab0c420e640f380690a7d063682b8089802232940808109126a2d3c04481a101de) (ReplayFast.packedGroup 6 0x4dba069c5b50169027e04f80af807600fc8548121215605ca04fc0692152053c0a8812121560094881809f01c2006406d803f02060114003862d04320ab4227403780d602bc266803680e3051c03840c98be611aa05dc0870005029e06a8db4805b0b64047802c812b0694012409185b2023c25b408381920402038c0830a9901ae038866500d501d687d85ce80df4b74016406b80e201ac82b806e80e30094035406f925601ac0378c7902da1b3c0b6806b002a02ec0d380a721562fdc1cc818d0472162c2a8870521ce135c034825c80df01ac0c381bf02dd01ae03a82b100e20d9c118806b1256025403786d3047200549f3914b17ee078492b818d03aa1b1437a8f7c80e301ac1588565012a01bc3698075047209ec00a859f28e219742ee94650aa60f34385914b0dba03d4069921104ba024406385f9003901ae1588075047201ac0388db481cf0b6425940e581da1f6a06ec0ed09f9036e07680e481b303b40734003823e000a047c08f0005021e043800281ab059400140d181a2000a064c0c90005032e0658002818b03140014025804a000a067c0d903e5030e3a583fc817b36f400040b18b0604ea055c74704bd029616782be813b110c214402d88c200b204cc4530059023e275802c810f021c016408b8c0e00b2044c60f0059021622f802c810710e401640818ac200b203cc74d0ba501d6297806b8176071c09c806a80df02ec0378075034608e203ac06f03f202ec297816d033a14bc05d8015014e01c46da800517ee24ac093818d04ee154408b825c80e302ec00a81a1000602145fb8069005a0634200825c80df07e4035c1c7170e0e2c002406783ba03d41e4878a80cb1864016405d80ba07aa030c0830005017e08c800280b70284070810080b304f413f8af5033608f2028c0511de63cfc0fe86fb1e3d014610181f71ee61bec7a84039845200ea012c03901de009201cc155004b009402880690072033c00382150c32240a01cc1110b22007402d80c10326052c0fc801d002a077c41a806900b2029401c810080b700fc189405985923a6a028c069008a176c05a40418d16090c11e823f049a2a940f2402f8102067c1f740278aca13949ae84c4802b0054012c615000d008e0378434803f0fb405f401b84fe06ea00cc01d007205ca00bc11d1ab61a5c0ad40138026004606a806a801f02fc34b8134800f007400380390022003c0d9805f002e07e42cf86d30fa605cc0908450802f001c00e800f02221644309910e801f003c008810d003a001c01c800d00e204b40708023002e022430280c6802f001c0078069010a02ac117844f0089003e008800f000e007400b816902c200e4088856f0ae2114420e400f800e007401c810d001e004400b812d04de05840c886e30dae1b44170821f0c0a080402c4017803a05ec2eb4011821a0044007801d000e00e40068f59008a18b42ed8563002e006c14f81b30031006e0018f59008a176c006862d0ac600e4096816128e209bca3287bd1a4634e200bc007003a3d64022810d0072006c0428071022204b40b0816901c217d400b401b82f6001c00e8f59008a176c086862d013201a432a401381b62b9a008c0c103be00442d08959002a1d1400e800700720434189826f0a3204b40098040802300543a2801d000e00e400881110b220434137812d011e0102008c0071eb2004400a82090235004600d8015005e003c00e800700720034001810d01620fc404e813302c205a415982a70d8a1c540888201018e09dc2b785711d3201e4008801f008a1abc98e401fa7ba188c74e401b803600bc1c783890565006e088859100d20054017801d0252046c27684f5005a0e3c07f8389046610d411d400f800e081c00e8039001a043413981b30dae017c07c9057003601d400780e1013e048409194bb246a0d14148814c803703dc028400f88be046a003c00d003a040400d85a1022201a42b88007021a027c0138273025a04c40b590ab09621c3c2e0837728b2004c0de86d10daa1ba411682a5001e007c1b78002803f03b4012801509fa007c69d402584560092013d0570037001c00d859d02020074013810d013e0a4408880610ae21644139910d06560ca418c80670f6d009e00d8101001a0074086809f004e034406e84b10161009e080810d013e006c2ce801d0252018413981b3022207fc19183210dae52ec2c8934d221a011418c80670c72047c276937b0a9a005416e86fd0a6a001405e838b009d006e0038101003a006c0968131021a038402d80610522007408881ff0ade0c940134061820200740968131021a038402d81110ade009c1ac8059850607fa00dc0b1023e040400e81110b22164c086910d232203ac1008605008a0b24358801a809f022c0304007800e0404086829102220ddc2c885930026030c130804f268a5094046404f8202043400382910026030c1308377013e0034046822b0b4604442c885710ade0074379804f0d5a17e4032401383e2107c02240078202003400e810d013e001c022801309be12c40924007821a001c09540558e8607e2003c1150202043404f80070156050a003c00700b2015c0fa903900a9050e080810d013e0454006801d09620154a4b804f01610456080800d003a0b0c001811f002605ec0a18115098e02620a1c10d01560114095c62d00d2))) (q (q (ReplayFast.packedGroup 6 0x14441c883f0fe6203438d909d0d86369c0f240518d9e2e7c3958eff0359011e004813903ad00b60088065011616740408727002a02bc07c815b1b520174052801b005a381401b861d00a20872004c009008e002401281a700e5018e00881550e4e037407780b72045011e1e5801380320072004c0150012055c02780110026011c0ce8244808f02ac0084013849207ac0e640098e4e00240088197015e07340ad855923b6201c009801b006e07a4079403780220204047802d01a606fa004c009002600d604780ba801306640088727015e0024008815d0036001c08085db02fe02d4316803500c5004e0d3811a802300440a28011002606ac08e4013804a004c008811c802700440d1812a802300440ab801300d60254008c01102ee0044037816300d6051c005801d071604b4098819f02d244ac85580750e1e00dc0a780dd026a04f405f810d008d01be0088bf702da01ac084802502d20074094800b018601b40b7401180d6051c0848011001601b4057818480db1b4c2cf801d0aca003406081110ae217e406380670b8601f2008c011035601aa008c025002101ae00e806b00da050a035c00b025201ac5fb8131002a05940b687290976053404080d509d201ba036c06b004a055c009406b82ca01ac057806d02d6370403b406d83420592035c00b02ca054400a806d0d861b14035816d026e25540d981d1039501b60b2806d0aa215640b68bf7028501b60b28151002a48144028807213e1fcc0ee806d02ce06840b58c7902fa1c140f8913103ce04cc1cc81730402037c3c481c080db05940438143293601b2043c1a702c901de0d3814280e704e40f1406d834205aa005c6fb0015012e362818302b64274394880702522572010c0fd03120082005c015001500861c78000801701b400581830c721bd4133801d018205e4192837700321cf401080730d8a05b46d380128043060c0c487190716404410081f702660eb40be400b8dea0084814807301b6033c07085db0c5a18a400540218dea01dc06d80cf01c2176c3168629000a002e006817100960c7c3c582e10042002c10981ce80ef000418283071e86054c774406b8172027c08980a880c706dc062801d00ee0482004c0a1008a010c40080092036062c80e8295012e0402004c0450086002440080a1001a018c736818b030639bc2f080d700d6023c20c80c904264bac0e183e9046901ae2f9863300d60a4c0764063800e11f405180450086200400480a1010e13ec1098fe107d2018a043c4bb003608440c240638bc2084c1058fe1017a3de417d82d12052409c35d80d680370094003801d010e018409481110b22018c058801b0832047a058c0b100b1018e031823d152e0592079c17b0375034e2f280d3037a03ca035c11700d50326064806a821b045403540e5821a01aa034c06901ca01aa081c06b00d2040a06ec06b00d2037202ac05500d500de034803700d501be034806e802f005c035404180d20102007c00f00d500460348010802701a400940b580d601a405a40e380d2038c035407d80d201f403540a5814a01aa055c0ab00d503f603480fd00d5080e1cb806a80f301e403541fd844601aa0fcc29900d507de034829700d503e607c806a83eb4afc03540f780d601a407b40ef81de01aa0f8cc1500d503b6076806a83d7212c03541e7a8ce01aa070c06901c201aa0f0cfd300d507769dc806a81b701ac03480da83ab4bf403541d180d2379a069c0d300d5033e03480cf00d5071e8ff806a837f438403541bd80d601a491440eb81d601aa0dcc82100d506ce03490ea83632e5c03541a980d21e3a05bc0b700d50696167806a83370b2c0354193858201aa0c8c2af00d50636162806a83171a4c03541898c7e01aa0c1c63d00d505fe034881900d505f6034826a82ef01a4573417380d209a20b7c06919f905b6034868a82d701a4132416980d22dba0b3c06904c50596034825a82c701a44b641618d2e01aa0aec4d100d5056e26a806a82ab1364035415189c201aa0a7c06919d9053626d806a82971d1c03541478eaa01aa0a2c0690465050e034821a827b199c035413b857201aa09cc2bb00d502be057806a826b01a462c413380d2079a095c06916e50426034806b01fa0422093c01d00eb05145fd807482270c04089412597ee06ea087c20102fa044202bc10f079e1c2c0ed805680d701ac003400380060184027412383721652090c0c1003a03d40918172817702ec003411f80d2086c0ce8264823b01a467d411b8332073208cc1a1034e065208bc68f0eb1032634780c8822b1a3c257410d8d1e11aa072c68f01c9040e347924281bb1a3c06e40558d1e015201bc68f006d02d634780b480fb1a3c03e40fd8d1e0b2207cc68f051d03de347828681df1a3c14240ed8d1e1cfa075c68f0ed50386347844e81b71a3c9a740d38d1e1212067c68f268902de347868880d7185403540af8d1e07e2024c6fb016e26fc0244057961233dc02b80da813f02e40394099887a032c259403d807a0a840bd920d008600ec04c8291015d00f60218099013e00f401d828d015f03f402f409f8bbe027a04ec29d04e2033a04cc099015e1794243822122020272057c045008717b4021809f8862044200cd103015e027c854814f02a2048485580e101be01a40608019007e05dc0698007055a) (ReplayFast.packedGroup 5 0x4400a81a1005900c60088027002a056c06e81a1034e00dc81080af002207f4733812f01e2015c06c8e96805b00bc0258030804f0044016801502b6427440390430aa2007409485f70012009c36281f2804f00440168015004a009c01f804b055500fe36981110ae215bc00e808101aa04b4038813100b500b60088025001204442c88243046a01640c1800b000203fc0364027804e00442c28015036207a44034027804e00fc012802d02f601040ce8241046a01840058227032601b2020c02501e500fe0088585002a06c4403815b034201a40d38037204207a4057803100270f3c0094031824a0462013c01102b6009c0348030806f0044004818303ee038c6e081f28063042c01840278022161400a81b1100e410c012802d03da009c01b8011004a04440ef801d00be164404c8129018a12c42898058806f009c02f80110b0a00540d88807208602cc0918111003a164409485130499009e012802d0da6040c68a8026805b00442c280150362201c00481e904860a6c5fb81fa804f004438581030b3a161400a81b1100e410c3f2815b004e03dc0f4804d032212040f2846312b1009e00886d303da040c2ce80250222007405080450ae21644094803f018e144c01380588057069c0fd4023803a003425880610105006e01180108013006c00494a3005a00dc0158196806f0024016801b294600ba015c0090e4e006c057802b00221c9c00a802d001208dc0ad8bf7046a427440285510a06006ca51859904da1b3c0a087fb086602740f0823b01a2004400a815b213a201c2a885892316198404884b90ae61102016c0110036002439380af00562fdc382858d294600dc11e81bb047e07ac0d086cf075609340e3802c806f004400d814b00121c9c057802b0e0a16340c194a30d8a1c6c101882901264bd40e640098022006c0048015042e038c020858d032a00dc81d82048083006c8828062806f0f14010810e805705241e2835f019a261c0e986e1005500b606a803680370044393802d02ba01040128015015e006c0238db5031e01441b3800b043a07bc0cb81f504d901465fb85650a6e05d43808c33288207fa023c011002a002410b81d7041a065409f90a103710106008802d02ba1c9c00a80af008e014403480a5017e0d6c7ee8bf726e601ea016c0110e4e00b405b81f900ba009400a80af00c62fdc0538041031e403c166804b0139018e0088009042e08340f5824a80bb1c9c00a80af00c500b639380af005a12ec047804700a205244c386d70112519416a4051808e005403980110b0a01440f7826d0d9e0ea403c8bf70aa208d2028c0110b0a060c382813903b2)) (q (ReplayFast.packedGroup 4 0x4ec0cd815d02b601945d240018012004400281830032000406d8147021206940cd800d0bb6038400b81bd0c5218b401c803d001e015405786e70df20f4c0158f8300420584029402182b203a40af8105020e026c01981b5039100160028069004d001600380110012060c00c8001004205fc31680db005a040401d80050df2171c08481c500ca040c0628049024100b6042803b042a0392015c59f27320a8c1059288804300440c180190bb6000200cc38b0011004e0d58009803a002400c80210026073411b800b025e078c369870b0b3e003401683c9006245ec07a80c7005500c60088019001208dc0c1800b0062024c4aa823d0d8a00d47ef9019068210640328278806b1c2c067878b00ce03ac0464031808606a40468181019e1e2a016c0090032008400981cd046e002c09781e30da61c2c2cf800d03b600ae08880110252060c00a8591047a1b14015854f010244440ae92b8805700442c8823d0ae204a40c180150bf2083413e81af058e1fbc2b587e903aa091401a815d10f9002600c8009015900860108236803300640708019019e007407e802b0e1608b4033402b803a00440948015001204442c88243228e009e0328006803300240138031003a006401b80750055006600e802d079e0062016c02d004d00de00482b6805b) (q (ReplayFast.packedGroup 3 0x2002c07f0046001a001c025004e2fdc0348003002600a400d802080030064002802b002a009c0d8880700022fdc008800c805b0094000c001009d00460f48010805716140084009834a0022014c0011a1500860008d10803f000457f401d8276002200cc1a30011005e0008c66801b00045be400580022e0a001c003000a049c005c001005d00160018009000206ac2be40038002009400188c3001a0014005400f831a0022002c0110012057400a801f07da0fcc002400d818a032c00e84b1009d002e0ef80e6800b1bec07d4003800200140c38003000d00160cf8008800300240058001000a006401480090022) (ReplayFast.packedGroup 1 0x8157001200b2000c001003e000c00e801700162fdc01080070052003c00240078036009a000c013004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31009 : (runProg 6 (evenMask 217) (s31009,get4 s31009 0) p31009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h70 h78 h88 h90 h93 h112 h116 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z7793,(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),Z4814,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1664,(R Z5471 u126 126),Z1664,Z1664⟩,⟨(R u113 Z2617 113),Z6871,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z180,Z4084,Z180,Z180⟩,⟨(R u24 Z1157 24),Z4940,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1967,Z5676,Z1967,Z1967⟩,⟨Z2833,Z7098,Z2833,Z2833⟩⟩,⟨⟨(R u24 Z365 24),Z4382,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1323 26),(R Z5050 u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2101 u112 112),(R Z5837 u126 126),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3101 124),Z7416,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R Z4676 u112 112),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5303 u112 112),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨Z2329,Z6526,Z2329,Z2329⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7839,(R u65 Z32 65)⟩,⟨Z1065,Z4848,Z1065,Z1065⟩,⟨Z1769,(R Z5489 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2686 49),(R Z6935 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4196,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R Z4961 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2020,(R Z5756 u112 112),Z2020,Z2020⟩,⟨(R Z2861 u52 52),Z7171,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨Z2204,(R Z5871 u126 126),Z2204,Z2204⟩,⟨Z3182,Z7449,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z786 16),Z4735,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1580,Z5326,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6594,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,Z7694,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,Z4876,Z1101,Z1101⟩,⟨Z1833,Z5526,Z1833,Z1833⟩,⟨Z2750,(R Z6982 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z328,Z4240,Z328,Z328⟩,⟨(R u24 Z1214 24),Z4998,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2052,Z5775,Z2052,Z2052⟩,⟨Z2942,Z7226,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),Z4566,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1415 26),Z5249,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2235 107),Z6182,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3262,Z7484,Z3262,Z3262⟩⟩,⟨⟨(R u26 Z894 26),Z4772,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1607,Z5389,Z1607,Z1607⟩,⟨(R u113 Z2514 113),Z6758,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,Z7735,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,⟨Z1128,(R Z4899 u126 126),Z1128,Z1128⟩,⟨Z1885,Z5573,Z1885,Z1885⟩,⟨Z2787,(R Z7012 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z347,Z4322,Z347,Z347⟩,⟨(R Z1304 u90 90),Z5028,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2069,Z5803,Z2069,Z2069⟩,⟨(R u107 Z3045 107),Z7270,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z593,(R Z4616 u126 126),Z593,Z593⟩,⟨Z1456,Z5278,Z1456,Z1456⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6346,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3308 124),Z7537,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z967,Z4793,Z967,Z967⟩,⟨(R u16 Z1631 16),Z5427,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6837,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3656,Z7765,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7812,(R u65 Z20 65)⟩,⟨Z1018,(R Z4821 u112 112),Z1018,Z1018⟩,⟨(R (R Z1675 u80 80) u88 88),Z5475,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u124 (R u116 Z2663 116) 124),(R Z6892 u70 70),(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩⟩,⟨⟨Z187,Z4096,Z187,Z187⟩,⟨Z1174,Z4946,Z1174,Z1174⟩,⟨Z1983,Z5689,Z1983,Z1983⟩,⟨Z2837,Z7134,Z2837,Z2837⟩⟩,⟨⟨(R u24 Z369 24),Z4398,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1327 26),Z5193,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5843 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),Z7434,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4694 u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u26 Z1530 26),Z5309,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2334 45),Z6538,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3433,Z7593,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7851,(R u1 Z37 1)⟩,⟨Z1072,Z4862,Z1072,Z1072⟩,⟨Z1778,(R Z5494 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2712 113),(R Z6940 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4208,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1202 24),Z4969,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2032,Z5761,Z2032,Z2032⟩,⟨(R u116 Z2871 116),Z7193,(R u116 Z2871 116),(R u116 Z2871 116)⟩⟩,⟨⟨Z459,(R Z4496 u112 112),Z459,Z459⟩,⟨Z1392,Z5218,Z1392,Z1392⟩,⟨(R u43 Z2213 43),Z6006,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3232,Z7455,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z796 16),Z4741,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1590,Z5353,Z1590,Z1590⟩,⟨(R u49 Z2490 49),Z6670,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3517,Z7702,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,(R Z4881 u126 126),Z1105,Z1105⟩,⟨(R Z1858 u52 52),Z5544,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨Z2760,(R Z6992 u70 70),Z2760,Z2760⟩⟩,⟨⟨Z332,Z4252,Z332,Z332⟩,⟨(R u24 Z1218 24),Z5013,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2057,(R (R Z5781 u112 112) u126 126),Z2057,Z2057⟩,⟨(R u124 Z2986 124),Z7242,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4574,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,Z5254,Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z6300,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3267,Z7493,Z3267,Z3267⟩⟩,⟨⟨(R Z930 u90 90),Z4778,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1611 93),(R Z5408 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2518 113),Z6783,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7740,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,(R Z4044 u126 126),Z160,Z160⟩,⟨(R (R Z1145 u70 70) u88 88),Z4922,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1924 109),(R Z5580 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2807,(R Z7026 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z351,Z4346,Z351,Z351⟩,⟨(R u26 Z1311 26),Z5032,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,(R Z5816 u126 126),Z2081,Z2081⟩,⟨(R u124 Z3085 124),Z7289,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z606,Z4626,Z606,Z606⟩,⟨(R Z1460 u90 90),(R Z5283 u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2307 45),Z6406,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3322,Z7543,Z3322,Z3322⟩⟩,⟨⟨Z984,Z4798,Z984,Z984⟩,⟨(R u24 Z1636 24),Z5446,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2556 113),Z6844,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3680,Z7774,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7817,(R u65 Z24 65)⟩,⟨Z1029,Z4839,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5480,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 (R u116 Z2669 116) 124),(R Z6904 u70 70),(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩⟩,⟨⟨Z191,Z4108,Z191,Z191⟩,⟨Z1188,Z4951,Z1188,Z1188⟩,⟨(R Z1992 u70 70),(R (R Z5700 u112 112) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2843,Z7141,Z2843,Z2843⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4408,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1362,(R Z5203 u112 112),Z1362,Z1362⟩,⟨Z2176,(R (R Z5855 u112 112) u126 126),Z2176,Z2176⟩,⟨Z3169,Z7438,Z3169,Z3169⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4706 u112 112),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1547 93),Z5317,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6562,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3460,Z7602,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4867,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1782,(R Z5499 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2719 113),(R Z6950 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4224,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 Z1206 24),Z4975,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2043,(R Z5766 u126 126),Z2043,Z2043⟩,⟨Z2880,Z7200,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z496 78),Z4510,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1407,Z5225,Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z6050 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,Z7461,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4745,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1599 93),Z5376,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2506 113),(R Z6721 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,Z7711,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1109 24),(R Z4887 u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u116 Z1873 116),(R Z5549 u126 126),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨Z2773,(R Z7000 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z336,Z4276,Z336,Z336⟩,⟨(R u24 Z1222 24),Z5017,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2061,(R Z5788 u126 126),Z2061,Z2061⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7248,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4586,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1430,Z5269,Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6314,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3274,Z7525,Z3274,Z3274⟩⟩,⟨⟨(R Z934 u90 90),Z4783,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1615,Z5414,Z1615,Z1615⟩,⟨(R u49 Z2528 49),Z6792,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3606,Z7747,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,⟨(R u24 Z1149 24),Z4928,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1936 109),Z5663,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2819,(R Z7036 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z355 16),Z4354,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1315 26),Z5038,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,(R Z5823 u112 112),Z2088,Z2088⟩,⟨(R u124 Z3091 124),Z7402,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4636,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),Z5288,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6422,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7553,Z3351,Z3351⟩⟩,⟨⟨Z989,Z4804,Z989,Z989⟩,⟨(R u16 Z1641 16),Z5450,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2588 49),Z6852,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,Z7779,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7828,(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),Z4843,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1742,Z5484,Z1742,Z1742⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z6913 u70 70),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4120,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,Z4957,Z1192,Z1192⟩,⟨Z1996,(R Z5707 u126 126),Z1996,Z1996⟩,⟨Z2854,Z7160,Z2854,Z2854⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4420,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1382,Z5208,Z1382,Z1382⟩,⟨Z2200,(R Z5862 u126 126),Z2200,Z2200⟩,⟨Z3176,Z7444,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z782 16),Z4720,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1572,Z5321,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6578,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3489,Z7632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1097 24),(R Z4871 u112 112),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u107 Z1819 107),Z5505,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2734,(R Z6963 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z310,(R Z4233 u112 112),Z310,Z310⟩,⟨(R u24 Z1210 24),Z4993,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2048,Z5770,Z2048,Z2048⟩,⟨(R u113 Z2924 113),Z7216,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4558,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1411,(R Z5230 u112 112),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z6100 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3255,Z7470,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4750,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1603,Z5381,Z1603,Z1603⟩,⟨(R u113 Z2510 113),(R Z6730 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,Z7729,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,Z4893,Z1113,Z1113⟩,⟨Z1878,(R Z5561 u112 112),Z1878,Z1878⟩,⟨Z2783,(R Z7005 u70 70),Z2783,Z2783⟩⟩,⟨⟨Z343,(R Z4308 u126 126),Z343,Z343⟩,⟨(R u24 Z1227 24),Z5022,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2065,Z5792,Z2065,Z2065⟩,⟨(R u107 Z3037 107),Z7256,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z576 16),Z4596,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1446 124),Z5273,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2249 43),Z6328,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3284,Z7531,Z3284,Z3284⟩⟩,⟨⟨Z953,Z4789,Z953,Z953⟩,⟨Z1623,Z5422,Z1623,Z1623⟩,⟨(R u49 Z2532 49),Z6805,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7756,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z176,Z4068,Z176,Z176⟩,⟨(R u24 Z1153 24),Z4933,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1956,Z5668,Z1956,Z1956⟩,⟨Z2827,Z7091,Z2827,Z2827⟩⟩,⟨⟨Z360,Z4366,Z360,Z360⟩,⟨(R u26 Z1319 26),(R Z5045 u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2097 u112 112),(R Z5828 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 (R u116 Z3095 116) 124),Z7412,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u78 Z716 78),Z4652,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 Z1507 93),(R Z5298 u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),Z6442,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,Z7563,Z3372,Z3372⟩⟩,⟨⟨(R u24 Z994 24),(R Z4808 u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 (R u16 Z1645 16) 24),Z5466,(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6862,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3715,Z7784,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7795,(R u1 Z4 1)⟩,⟨Z1003,Z4816,Z1003,Z1003⟩,⟨(R (R Z1672 u80 80) u88 88),Z5472,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u124 (R u116 Z2659 116) 124),Z6872,(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,⟨(R u24 Z1158 24),Z4942,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1972,Z5681,Z1972,Z1972⟩,⟨Z2834,Z7125,Z2834,Z2834⟩⟩,⟨⟨Z366,Z4384,Z366,Z366⟩,⟨(R u26 Z1324 26),(R Z5052 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5838 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,Z7419,Z3105,Z3105⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4680,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (R Z5305 u112 112) u126 126),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2330 45),Z6530,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7841,(R u65 Z34 65)⟩,⟨(R Z1067 u29 29),Z4859,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1772,Z5490,Z1772,Z1772⟩,⟨(R u49 Z2688 49),(R Z6936 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4198,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),Z4962,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2021,Z5757,Z2021,Z2021⟩,⟨(R u116 Z2867 116),Z7189,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4486,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨Z2205,Z5960,Z2205,Z2205⟩,⟨Z3183,Z7451,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z787 16),Z4736,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1581,Z5330,Z1581,Z1581⟩,⟨(R u16 Z2451 16),Z6598,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3501,Z7695,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z4877,Z1102,Z1102⟩,⟨Z1837,(R Z5527 u112 112),Z1837,Z1837⟩,⟨Z2751,(R Z6988 u70 70),Z2751,Z2751⟩⟩,⟨⟨Z329,(R Z4246 u126 126),Z329,Z329⟩,⟨(R u24 Z1215 24),(R Z5000 u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2053,(R Z5777 u126 126),Z2053,Z2053⟩,⟨Z2946,Z7238,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4568,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1416 26),Z5250,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2236 107),Z6232,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3263,Z7485,Z3263,Z3263⟩⟩,⟨⟨Z906,Z4774,Z906,Z906⟩,⟨Z1608,(R Z5392 u112 112),Z1608,Z1608⟩,⟨(R u113 Z2515 113),Z6760,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3570,Z7737,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,(R Z4032 u112 112),Z141,Z141⟩,⟨Z1139,Z4900,Z1139,Z1139⟩,⟨Z1890,Z5576,Z1890,Z1890⟩,⟨Z2795,(R Z7018 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z348,Z4330,Z348,Z348⟩,⟨(R u26 Z1308 26),Z5029,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2076,(R Z5807 u112 112),Z2076,Z2076⟩,⟨(R u124 Z3079 124),Z7271,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,Z4618,Z594,Z594⟩,⟨(R u124 Z1457 124),Z5279,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2277 107),Z6348,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7538,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z980,(R Z4794 u112 112),Z980,Z980⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5429 u126 126),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2553 113),Z6839,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,Z7768,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z7813,(R u65 Z21 65)⟩,⟨(R u116 Z1019 116),Z4822,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z5476 u112 112),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u124 (R u116 Z2665 116) 124),(R Z6895 u70 70),(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩⟩,⟨⟨Z188,Z4098,Z188,Z188⟩,⟨Z1185,(R Z4947 u112 112),Z1185,Z1185⟩,⟨Z1986,(R Z5693 u112 112),Z1986,Z1986⟩,⟨Z2838,Z7135,Z2838,Z2838⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4402 u112 112),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u26 Z1330 26),Z5196,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5845 u112 112) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7435,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4696 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1532 26),(R Z5312 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2335 45),Z6540,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3434,Z7595,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z4863 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1779,Z5495,Z1779,Z1779⟩,⟨(R u113 Z2713 113),(R Z6942 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4214,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1203 24),Z4971,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2034,Z5762,Z2034,Z2034⟩,⟨(R u116 Z2872 116),Z7194,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u26 Z475 26),Z4498,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1393,(R Z5220 u126 126),Z1393,Z1393⟩,⟨(R u43 Z2214 43),Z6008,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3234,Z7457,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z797 16),Z4742,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1591,(R Z5358 u112 112),Z1591,Z1591⟩,⟨(R u49 Z2491 49),Z6710,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3519,Z7703,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3988,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1106 24),Z4882,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1859,Z5545,Z1859,Z1859⟩,⟨Z2763,(R Z6993 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z333,Z4254,Z333,Z333⟩,⟨(R u24 Z1219 24),Z5014,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2058,(R Z5782 u112 112),Z2058,Z2058⟩,⟨(R (R Z2997 u90 90) u126 126),Z7244,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4576,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1424 26),(R Z5256 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2240 107),Z6306,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3268,Z7512,Z3268,Z3268⟩⟩,⟨⟨(R Z931 u90 90),(R Z4779 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 Z1612 93),(R (R Z5410 u112 112) u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2519 113),Z6784,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,Z7744,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,⟨(R Z1146 u70 70),Z4923,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1925 109),(R Z5582 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2810,(R Z7032 u70 70),Z2810,Z2810⟩⟩,⟨⟨Z352,Z4348,Z352,Z352⟩,⟨(R u26 Z1312 26),(R Z5034 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2082,Z5817,Z2082,Z2082⟩,⟨(R u124 (R u116 Z3087 116) 124),Z7292,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨Z607,Z4628,Z607,Z607⟩,⟨(R u93 Z1493 93),Z5284,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2309 45),Z6410,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3326,Z7544,Z3326,Z3326⟩⟩,⟨⟨Z985,Z4799,Z985,Z985⟩,⟨(R u16 Z1637 16),Z5447,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2557 113),Z6847,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3682,Z7775,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7819,(R u65 Z25 65)⟩,⟨(R u116 Z1030 116),Z4840,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5481,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z6906 u70 70),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩⟩,⟨⟨Z192,(R Z4114 u126 126),Z192,Z192⟩,⟨Z1189,Z4952,Z1189,Z1189⟩,⟨(R Z1993 u70 70),(R Z5701 u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u24 Z2844 24),Z7142,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z386,(R Z4414 u126 126),Z386,Z386⟩,⟨Z1365,Z5204,Z1365,Z1365⟩,⟨Z2177,(R Z5856 u112 112),Z2177,Z2177⟩,⟨Z3171,Z7440,Z3171,Z3171⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4708 u112 112),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5318,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6566,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z4868,Z1091,Z1091⟩,⟨Z1784,(R (R Z5501 u112 112) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2720 113),(R Z6960 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨(R u24 Z1207 24),(R Z4977 u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2044,Z5767,Z2044,Z2044⟩,⟨(R u116 Z2883 116),Z7201,(R u116 Z2883 116),(R u116 Z2883 116)⟩⟩,⟨⟨(R u78 Z498 78),Z4512,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,Z5226,Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R Z6052 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3242,Z7464,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4746 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1600 93),(R Z5377 u112 112),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u113 Z2507 113),(R Z6722 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3538,Z7716,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1110 24),(R Z4889 u112 112),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u116 Z1875 116),Z5550,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨Z2776,(R Z7001 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z340,Z4288,Z340,Z340⟩,⟨(R u24 Z1223 24),(R Z5019 u126 126),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2062,Z5789,Z2062,Z2062⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7251,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4588,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1438 u60 60),Z5270,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u43 Z2244 43),Z6316,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3278,Z7527,Z3278,Z3278⟩⟩,⟨⟨Z936,Z4784,Z936,Z936⟩,⟨Z1616,(R Z5417 u126 126),Z1616,Z1616⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,Z7752,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z173,Z4062,Z173,Z173⟩,⟨(R u24 Z1150 24),Z4929,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1939,Z5664,Z1939,Z1939⟩,⟨Z2821,Z7071,Z2821,Z2821⟩⟩,⟨⟨(R u24 Z356 24),Z4356,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1316 26),Z5041,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2091,Z5824,Z2091,Z2091⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7405,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨Z615,(R Z4644 u126 126),Z615,Z615⟩,⟨(R u93 Z1499 93),(R Z5290 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z7556,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z990 24),Z4805,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),(R Z5452 u126 126),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6855,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3710,Z7780,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,Z7829,(R u65 Z29 65)⟩,⟨Z1042,(R Z4844 u112 112),Z1042,Z1042⟩,⟨Z1754,(R Z5486 u126 126),Z1754,Z1754⟩,⟨(R u116 Z2677 116),(R Z6915 u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z200 1),Z4190,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1193,Z4958,Z1193,Z1193⟩,⟨Z2006,Z5753,Z2006,Z2006⟩,⟨(R u24 Z2855 24),Z7167,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4474,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1383,Z5210,Z1383,Z1383⟩,⟨Z2201,(R (R Z5864 u112 112) u126 126),Z2201,Z2201⟩,⟨Z3179,Z7445,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z783 16),(R Z4730 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1577,(R Z5322 u112 112),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6586,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1098 24),Z4872,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u107 Z1827 107),(R Z5508 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2742,(R Z6967 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z320,(R Z4235 u112 112),Z320,Z320⟩,⟨(R u24 Z1211 24),Z4994,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2049,(R Z5772 u126 126),Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7217,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨Z1412,Z5231,Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z6118,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3258,Z7472,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5382,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z6739,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,Z7732,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R Z4894 u112 112),Z1114,Z1114⟩,⟨(R u116 Z1879 116),Z5566,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R Z2784 u126 126),(R Z7006 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z344,Z4312,Z344,Z344⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨Z2066,(R Z5797 u112 112),Z2066,Z2066⟩,⟨(R u107 Z3041 107),Z7261,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,(R Z4604 u112 112),Z579,Z579⟩,⟨Z1447,(R Z5275 u126 126),Z1447,Z1447⟩,⟨(R u107 Z2270 107),Z6334,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3295 124),Z7532,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z957,Z4790,Z957,Z957⟩,⟨Z1625,Z5424,Z1625,Z1625⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6812,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3652,Z7757,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,⟨(R u24 Z1154 24),(R Z4935 u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1959,(R Z5670 u126 126),Z1959,Z1959⟩,⟨Z2828,Z7092,Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4368,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u26 Z1320 26),Z5046,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2098,(R (R Z5830 u112 112) u126 126),Z2098,Z2098⟩,⟨(R u124 (R u116 Z3096 116) 124),Z7413,(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R Z4656 u112 112),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1510 93),Z5299,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),Z6446,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,Z7565,Z3373,Z3373⟩⟩,⟨⟨(R u24 Z995 24),Z4809,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1652,Z5467,Z1652,Z1652⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3716,Z7786,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z7796,(R u1 Z8 1)⟩,⟨(R u24 Z1006 24),Z4818,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1673 u88 88),Z5473,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u116 Z2660 116),Z6873,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z185,Z4092,Z185,Z185⟩,⟨Z1161,Z4943,Z1161,Z1161⟩,⟨Z1975,(R Z5682 u112 112),Z1975,Z1975⟩,⟨Z2835,Z7128,Z2835,Z2835⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4388,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u26 Z1325 26),Z5053,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5839,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3108 45),Z7421,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4690,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5306 u112 112),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2331 45),Z6532,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3388,Z7587,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7842,Z35⟩,⟨(R u93 Z1070 93),Z4860,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1774,(R Z5492 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2694 49),(R Z6937 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4200,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R Z1198 u88 88),(R Z4964 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2028,(R Z5759 u126 126),Z2028,Z2028⟩,⟨Z2868,Z7191,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z4488,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨Z2206,Z5978,Z2206,Z2206⟩,⟨Z3184,Z7452,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z794 16),Z4737,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1582,(R Z5335 u112 112),Z1582,Z1582⟩,⟨(R u16 Z2455 16),Z6600,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3976,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1103,(R Z4878 u112 112),Z1103,Z1103⟩,⟨Z1844,Z5542,Z1844,Z1844⟩,⟨Z2754,(R Z6990 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z330,(R Z4248 u126 126),Z330,Z330⟩,⟨(R u24 Z1216 24),Z5001,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2054,Z5778,Z2054,Z2054⟩,⟨(R u26 Z2965 26),Z7239,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4570 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1418,Z5252,Z1418,Z1418⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3264,Z7488,Z3264,Z3264⟩⟩,⟨⟨Z921,Z4775,Z921,Z921⟩,⟨(R u93 Z1609 93),(R Z5398 u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2516 113),Z6762,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z7738,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4903 u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u45 Z1892 45),(R Z5577 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2796,(R Z7021 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z349,Z4332,Z349,Z349⟩,⟨(R u26 Z1309 26),Z5030,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,(R (R Z5809 u112 112) u126 126),Z2078,Z2078⟩,⟨(R u124 (R u116 Z3080 116) 124),Z7282,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨Z599,Z4620,Z599,Z599⟩,⟨(R u124 Z1458 124),(R Z5280 u112 112),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6350,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3318,Z7539,Z3318,Z3318⟩⟩,⟨⟨Z982,Z4795,Z982,Z982⟩,⟨(R u24 Z1634 24),Z5444,(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u113 Z2554 113),Z6841,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,Z7769,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7814,(R u65 Z22 65)⟩,⟨(R u116 Z1024 116),(R Z4824 u126 126),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1677 u80 80) u88 88),Z5477,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u116 Z2666 116),(R Z6897 u70 70),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z189,(R Z4104 u112 112),Z189,Z189⟩,⟨Z1186,Z4948,Z1186,Z1186⟩,⟨Z1990,Z5694,Z1990,Z1990⟩,⟨Z2839,Z7138,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z371 16),(R Z4404 u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1333 26),Z5198,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2155,(R Z5846 u112 112),Z2155,Z2155⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7436,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,(R (R Z4702 u112 112) u126 126),Z750,Z750⟩,⟨Z1534,Z5313,Z1534,Z1534⟩,⟨(R u45 Z2337 45),Z6548,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,Z7599,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4864,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1780,(R Z5497 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2714 113),(R Z6944 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4216,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u24 Z1204 24),Z4973,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2038,(R Z5763 u112 112),Z2038,Z2038⟩,⟨(R u116 Z2877 116),Z7196,(R u116 Z2877 116),(R u116 Z2877 116)⟩⟩,⟨⟨(R u78 Z486 78),Z4500,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1397,Z5221,Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R Z6042 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3235,Z7459,Z3235,Z3235⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),Z4743,(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1592,Z5373,Z1592,Z1592⟩,⟨(R u49 Z2495 49),Z6712,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3521,Z7704,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3992,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R Z4884 u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1863 u52 52),(R Z5546 u112 112),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨Z2764,(R Z6997 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z334,Z4256,Z334,Z334⟩,⟨(R u24 Z1220 24),Z5015,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2059,(R Z5784 u126 126),Z2059,Z2059⟩,⟨Z2999,Z7246,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R Z4582 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1425 26),Z5257,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2241 107),Z6310,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3272,Z7522,Z3272,Z3272⟩⟩,⟨⟨Z932,Z4780,Z932,Z932⟩,⟨(R u93 Z1613 93),(R Z5411 u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2520 113),Z6787,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3579,Z7745,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,Z4048,Z162,Z162⟩,⟨(R (R Z1147 u70 70) u88 88),Z4925,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z1930 109),Z5583,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2815,(R Z7033 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z353,(R Z4350 u112 112),Z353,Z353⟩,⟨(R u26 Z1313 26),Z5035,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2085,(R Z5818 u112 112),Z2085,Z2085⟩,⟨(R u124 (R u116 Z3089 116) 124),Z7400,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4630 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z5286,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),Z6414,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3328,Z7545,Z3328,Z3328⟩⟩,⟨⟨Z986,Z4801,Z986,Z986⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5448,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2558 113),Z6849,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3684,Z7776,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,Z7821,(R u65 Z26 65)⟩,⟨(R u116 Z1031 116),Z4841,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5482,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 (R u116 Z2672 116) 124),(R Z6907 u70 70),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩⟩,⟨⟨Z193,(R Z4116 u126 126),Z193,Z193⟩,⟨Z1190,Z4954,Z1190,Z1190⟩,⟨(R Z1994 u70 70),(R Z5703 u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u24 Z2849 24),Z7144,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4416 u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1371,(R Z5206 u126 126),Z1371,Z1371⟩,⟨Z2178,(R Z5858 u126 126),Z2178,Z2178⟩,⟨Z3173,Z7442,Z3173,Z3173⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4714 u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5319,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6568,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3473,Z7628,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z4869,Z1095,Z1095⟩,⟨(R u43 Z1789 43),(R Z5502 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),(R Z6961 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z308,Z4230,Z308,Z308⟩,⟨(R u24 Z1208 24),Z4978,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2046,Z5768,Z2046,Z2046⟩,⟨(R Z2890 u88 88),Z7206,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨Z1409,Z5227,Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z6064 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3246,Z7466,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4747,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1601 93),Z5378,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2508 113),(R Z6725 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3539,Z7722,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1111 24),Z4890,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1876,(R Z5554 u112 112),Z1876,Z1876⟩,⟨(R Z2781 u126 126),(R Z7002 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z341,(R Z4294 u112 112),Z341,Z341⟩,⟨(R u24 Z1224 24),Z5020,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2063,Z5790,Z2063,Z2063⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7253,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z559,Z4592,Z559,Z559⟩,⟨Z1444,Z5271,Z1444,Z1444⟩,⟨(R u43 Z2246 43),Z6324,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3279,Z7528,Z3279,Z3279⟩⟩,⟨⟨Z941,Z4785,Z941,Z941⟩,⟨Z1617,Z5419,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,Z7753,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,Z4064,Z174,Z174⟩,⟨(R u24 Z1151 24),Z4931,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨Z2822,Z7086,Z2822,Z2822⟩⟩,⟨⟨Z357,(R Z4362 u126 126),Z357,Z357⟩,⟨(R u26 Z1317 26),(R Z5042 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2094,(R Z5826 u126 126),Z2094,Z2094⟩,⟨(R u124 (R u116 Z3093 116) 124),Z7409,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4646,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1501 93),Z5291,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z7561,Z3353,Z3353⟩⟩,⟨⟨Z991,Z4806,Z991,Z991⟩,⟨(R u24 Z1643 24),Z5464,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6856,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3712,Z7781,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,Z7831,(R u65 Z30 65)⟩,⟨(R Z1063 u29 29),Z4845,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1756,Z5487,Z1756,Z1756⟩,⟨Z2681,(R Z6916 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z206 1),Z4192,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1194,Z4959,Z1194,Z1194⟩,⟨Z2017,Z5754,Z2017,Z2017⟩,⟨(R u24 Z2856 24),Z7168,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4476,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1385,Z5212,Z1385,Z1385⟩,⟨Z2202,(R Z5865 u112 112),Z2202,Z2202⟩,⟨Z3180,Z7446,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z784 16),(R Z4732 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1578,Z5323,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6588,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3495,Z7691,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1099 24),(R Z4874 u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u107 Z1828 107),Z5522,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2748,(R Z6969 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z322,(R Z4236 u112 112),Z322,Z322⟩,⟨(R u24 Z1212 24),Z4996,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2050,Z5773,Z2050,Z2050⟩,⟨(R u113 Z2934 113),Z7223,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4562,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R Z5233 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2233 107),Z6148,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3260,Z7477,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1605,Z5384,Z1605,Z1605⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3548,Z7733,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1115,(R (R Z4896 u112 112) u126 126),Z1115,Z1115⟩,⟨Z1881,(R Z5567 u112 112),Z1881,Z1881⟩,⟨(R Z2785 u126 126),(R Z7007 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z345,Z4314,Z345,Z345⟩,⟨(R u93 Z1292 93),(R Z5024 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5798,Z2067,Z2067⟩,⟨(R u107 Z3042 107),Z7263,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z582 16),Z4608,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1448 124),Z5276,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6336,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3297 124),Z7533,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z958,Z4791,Z958,Z958⟩,⟨(R u24 Z1627 24),Z5425,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6829,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3653,Z7758,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z178,Z4076,Z178,Z178⟩,⟨(R u24 Z1155 24),Z4936,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1962,Z5671,Z1962,Z1962⟩,⟨Z2830,Z7093,Z2830,Z2830⟩⟩,⟨⟨(R u24 Z363 24),Z4374,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1321 26),(R Z5047 u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2099 u112 112),(R Z5831 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3097 124),Z7414,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R Z4668 u126 126),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5301 u126 126),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,Z7566,Z3375,Z3375⟩⟩,⟨⟨Z997,(R Z4811 u126 126),Z997,Z997⟩,⟨Z1655,(R Z5468 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2614 113),Z6868,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,Z7791,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7797,(R u65 Z19 65)⟩,⟨Z1017,Z4820,Z1017,Z1017⟩,⟨(R Z1674 u80 80),Z5474,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u124 (R u116 Z2662 116) 124),Z6880,(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩⟩,⟨⟨Z186,Z4094,Z186,Z186⟩,⟨Z1167,Z4944,Z1167,Z1167⟩,⟨Z1981,Z5683,Z1981,Z1981⟩,⟨Z2836,Z7133,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z368 16),Z4392,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1326 26),(R Z5056 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5842,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),Z7422,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1519,(R Z5308 u126 126),Z1519,Z1519⟩,⟨(R u45 Z2332 45),Z6534,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3432,Z7589,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7850,(R u1 Z36 1)⟩,⟨Z1071,Z4861,Z1071,Z1071⟩,⟨Z1775,Z5493,Z1775,Z1775⟩,⟨(R u113 Z2708 113),(R Z6938 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,Z4206,Z263,Z263⟩,⟨(R Z1199 u88 88),Z4965,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2029,Z5760,Z2029,Z2029⟩,⟨Z2869,Z7192,Z2869,Z2869⟩⟩,⟨⟨(R Z455 u77 77),Z4490,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1391,(R Z5217 u112 112),Z1391,Z1391⟩,⟨(R u43 Z2212 43),Z5996,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,Z7454,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z795 16),Z4739,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1589,Z5336,Z1589,Z1589⟩,⟨Z2456,Z6620,Z2456,Z2456⟩,⟨Z3506,Z7701,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,⟨Z1104,Z4879,Z1104,Z1104⟩,⟨Z1850,Z5543,Z1850,Z1850⟩,⟨Z2757,(R Z6991 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z331,Z4250,Z331,Z331⟩,⟨(R u24 Z1217 24),Z5012,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2055,(R Z5779 u112 112),Z2055,Z2055⟩,⟨(R u124 Z2975 124),Z7240,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4572 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R Z5253 u112 112),Z1419,Z1419⟩,⟨(R u107 Z2238 107),Z6298,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3266,Z7492,Z3266,Z3266⟩⟩,⟨⟨Z922,Z4776,Z922,Z922⟩,⟨(R u93 Z1610 93),(R Z5403 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2517 113),Z6782,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,Z7739,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,(R Z4042 u126 126),Z159,Z159⟩,⟨(R (R Z1144 u70 70) u88 88),Z4921,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z1918 109),(R (R Z5579 u112 112) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2797,(R Z7023 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z350,Z4340,Z350,Z350⟩,⟨(R u26 Z1310 26),(R Z5031 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R Z5810 u112 112),Z2079,Z2079⟩,⟨(R u124 (R u116 Z3083 116) 124),Z7288,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨(R u124 Z1459 124),Z5281,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2300 45),Z6364,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3320,Z7542,Z3320,Z3320⟩⟩,⟨⟨Z983,(R Z4797 u126 126),Z983,Z983⟩,⟨(R u16 Z1635 16),Z5445,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2555 113),Z6842,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,Z7772,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7816,(R u65 Z23 65)⟩,⟨(R u116 Z1025 116),Z4825,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5479 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 (R u116 Z2668 116) 124),(R Z6902 u70 70),(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩⟩,⟨⟨Z190,Z4106,Z190,Z190⟩,⟨Z1187,(R Z4950 u126 126),Z1187,Z1187⟩,⟨(R Z1991 u70 70),(R Z5698 u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2840,Z7139,Z2840,Z2840⟩⟩,⟨⟨(R u24 Z372 24),Z4406,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1360,Z5202,Z1360,Z1360⟩,⟨Z2175,(R Z5853 u112 112),Z2175,Z2175⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7437,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z767,(R (R Z4704 u112 112) u126 126),Z767,Z767⟩,⟨(R u26 Z1537 26),Z5315,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2360 109),Z6554,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3439,Z7601,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z4866 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1781,Z5498,Z1781,Z1781⟩,⟨(R u113 Z2718 113),(R Z6945 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4220,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u24 Z1205 24),(R Z4974 u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2041,Z5764,Z2041,Z2041⟩,⟨(R u116 Z2878 116),Z7198,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4508 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1398,Z5223,Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R Z6044 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3236,Z7460,Z3236,Z3236⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4744,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1594 u29 29),Z5374,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u49 Z2505 49),(R Z6713 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3524,Z7710,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),Z4885,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u116 Z1866 116),Z5547,(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨Z2772,(R Z6999 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z335,Z4274,Z335,Z335⟩,⟨(R u24 Z1221 24),(R Z5016 u112 112),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2060,Z5785,Z2060,Z2060⟩,⟨(R u43 Z3018 43),Z7247,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4584 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1427 26),Z5268,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2242,Z6312,Z2242,Z2242⟩,⟨Z3273,Z7523,Z3273,Z3273⟩⟩,⟨⟨(R Z933 u90 90),(R Z4782 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1614 93),(R Z5413 u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2521 113),Z6791,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,Z7746,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z164,Z4054,Z164,Z164⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨(R u109 Z1931 109),(R Z5586 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2816,(R Z7035 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z354,(R Z4352 u112 112),Z354,Z354⟩,⟨(R u26 Z1314 26),(R Z5037 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2087,Z5819,Z2087,Z2087⟩,⟨(R u124 Z3090 124),Z7401,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4632 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5287 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6418,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z7550,Z3339,Z3339⟩⟩,⟨⟨Z988,Z4803,Z988,Z988⟩,⟨(R u24 Z1640 24),(R Z5449 u112 112),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨Z2575,Z6850,Z2575,Z2575⟩,⟨Z3707,Z7778,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,Z7822,(R u65 Z27 65)⟩,⟨(R u116 Z1035 116),Z4842,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1731,(R Z5483 u112 112),Z1731,Z1731⟩,⟨(R u116 Z2673 116),(R Z6908 u70 70),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z194,Z4118,Z194,Z194⟩,⟨Z1191,Z4956,Z1191,Z1191⟩,⟨(R Z1995 u70 70),Z5704,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u24 Z2850 24),Z7159,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4418,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1381,Z5207,Z1381,Z1381⟩,⟨Z2197,Z5859,Z2197,Z2197⟩,⟨Z3174,Z7443,Z3174,Z3174⟩⟩,⟨⟨(R Z776 u77 77),(R Z4716 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u78 Z1559 78),Z5320,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6570,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3488,Z7629,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),Z4870,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u107 Z1815 107),(R Z5504 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2726 113),(R Z6962 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4232,Z309,Z309⟩,⟨(R u24 Z1209 24),Z4992,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2047,(R Z5769 u112 112),Z2047,Z2047⟩,⟨(R u49 Z2902 49),Z7213,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z503 78),Z4556,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z6066 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3252,Z7467,Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4749 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1602 93),(R Z5380 u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2509 113),(R Z6727 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,Z7728,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1112,(R Z4892 u126 126),Z1112,Z1112⟩,⟨(R u116 Z1877 116),Z5560,(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R Z2782 u126 126),(R Z7003 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z342,(R Z4296 u112 112),Z342,Z342⟩,⟨(R u24 Z1226 24),Z5021,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2064,(R Z5791 u112 112),Z2064,Z2064⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7255,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z565,Z4594,Z565,Z565⟩,⟨Z1445,(R Z5272 u112 112),Z1445,Z1445⟩,⟨(R u43 Z2247 43),Z6326,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3280,Z7530,Z3280,Z3280⟩⟩,⟨⟨Z945,Z4787,Z945,Z945⟩,⟨Z1618,Z5421,Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,Z7755,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z175,Z4066,Z175,Z175⟩,⟨(R u24 Z1152 24),(R Z4932 u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1955,(R Z5667 u112 112),Z1955,Z1955⟩,⟨Z2823,Z7089,Z2823,Z2823⟩⟩,⟨⟨(R u24 Z359 24),(R Z4364 u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1318 26),Z5043,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2096 u112 112),Z5827,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 Z3094 124),Z7410,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4648,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1503 93),Z5294,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2319 109),Z6438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,Z7562,Z3357,Z3357⟩⟩,⟨⟨Z992,Z4807,Z992,Z992⟩,⟨(R u16 Z1644 16),Z5465,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6857,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3713,Z7783,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,Z7837,(R u65 Z31 65)⟩,⟨(R Z1064 u29 29),(R Z4847 u126 126),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1768,Z5488,Z1768,Z1768⟩,⟨(R u49 Z2682 49),(R Z6933 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z4960,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2018,Z5755,Z2018,Z2018⟩,⟨(R u24 Z2860 24),Z7169,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4478,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1387,Z5213,Z1387,Z1387⟩,⟨Z2203,(R (R Z5868 u112 112) u126 126),Z2203,Z2203⟩,⟨Z3181,Z7447,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z785 16),Z4734,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1579,(R Z5325 u126 126),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6590,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3498,Z7693,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,Z4875,Z1100,Z1100⟩,⟨(R u107 Z1830 107),Z5524,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2749,(R Z6970 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z323,Z4238,Z323,Z323⟩,⟨(R u24 Z1213 24),(R Z4997 u112 112),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2051,(R Z5774 u112 112),Z2051,Z2051⟩,⟨(R u113 Z2937 113),Z7225,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4564,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1414 26),Z5234,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2234 107),Z6160,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3261,Z7478,Z3261,Z3261⟩⟩,⟨⟨Z883,Z4770,Z883,Z883⟩,⟨Z1606,(R Z5385 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6749,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,Z7734,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1126,(R Z4897 u112 112),Z1126,Z1126⟩,⟨(R u116 Z1882 116),(R Z5572 u112 112),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R Z2786 u126 126),(R Z7008 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z346,Z4316,Z346,Z346⟩,⟨(R u93 Z1293 93),(R Z5027 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,(R Z5802 u112 112),Z2068,Z2068⟩,⟨(R u107 Z3044 107),Z7264,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z589,(R Z4614 u126 126),Z589,Z589⟩,⟨(R u124 Z1449 124),Z5277,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2272 107),Z6342,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3299,Z7535,Z3299,Z3299⟩⟩,⟨⟨Z959,Z4792,Z959,Z959⟩,⟨(R u24 Z1630 24),(R Z5426 u112 112),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6833,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3654,Z7764,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z179,Z4082,Z179,Z179⟩,⟨(R u24 Z1156 24),Z4937,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1964,(R Z5675 u112 112),Z1964,Z1964⟩,⟨Z2831,Z7094,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z364 16),Z4376,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1322 26),(R (R Z5049 u112 112) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2100 u112 112),(R Z5833 u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z7415,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4672,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5302,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6512,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3378,Z7578,Z3378,Z3378⟩⟩,⟨⟨(R u24 Z1000 24),Z4812,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1658,Z5469,Z1658,Z1658⟩,⟨(R u113 Z2616 113),Z6870,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3721,Z7792,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31009 ok31009)
