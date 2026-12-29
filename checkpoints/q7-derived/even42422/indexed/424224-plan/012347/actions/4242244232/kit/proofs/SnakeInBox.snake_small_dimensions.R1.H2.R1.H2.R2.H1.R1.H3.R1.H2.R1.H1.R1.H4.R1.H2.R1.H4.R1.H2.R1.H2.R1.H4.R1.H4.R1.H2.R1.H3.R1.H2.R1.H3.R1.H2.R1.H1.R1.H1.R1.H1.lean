import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27835 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204071) (lf 8317830188539960) (lf 3589)) (node (lf 85543) (lf 16803886) (lf 85543) (lf 85543)) (node (lf 17062723131) (lf 16246167885892) (lf 17062723131) (lf 17062723131)) (node (lf 52837) (lf 6486176410133524) (lf 52837) (lf 52837))) (node (node (lf 20573393541) (lf 202083) (lf 20573393541) (lf 20573393541)) (node (lf 14645746213) (lf 16517134606390) (lf 14645746213) (lf 14645746213)) (node (lf 10890808841) (lf 8316449356544008) (lf 10890808841) (lf 10890808841)) (node (lf 65918635) (lf 14318389207096) (lf 65918635) (lf 65918635))) (node (node (lf 28093784713) (lf 19352542224) (lf 28093784713) (lf 28093784713)) (node (lf 5514450355327091730) (lf 14595940984908) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8389164117101710) (lf 12254897001484) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 124531) (lf 8599302482993188) (lf 124531) (lf 124531))) (node (node (lf 7612489329617032) (lf 11840968480798) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8739122713) (lf 28363014180) (lf 8739122713) (lf 8739122713)) (node (lf 108231) (lf 6907426000357390) (lf 108231) (lf 108231)) (node (lf 33354353) (lf 8598478654572586) (lf 33354353) (lf 33354353)))) (node (node (node (lf 83595) (lf 213303) (lf 8390123615475772) (lf 83595)) (node (lf 48587429) (lf 27674057774) (lf 48587429) (lf 48587429)) (node (lf 34275686071) (lf 5217063493704712) (lf 34275686071) (lf 34275686071)) (node (lf 124579) (lf 8599300335509524) (lf 124579) (lf 124579))) (node (node (lf 13904191757451) (lf 209263) (lf 13904191757451) (lf 13904191757451)) (node (lf 16243075668650) (lf 24997052474) (lf 16243075668650) (lf 16243075668650)) (node (lf 14871377054856) (lf 12938336279564) (lf 14871377054856) (lf 14871377054856)) (node (lf 31869737645) (lf 32791128168) (lf 31869737645) (lf 31869737645))) (node (node (lf 7120103955) (lf 19358842896) (lf 7120103955) (lf 7120103955)) (node (lf 15718443571) (lf 28486725716) (lf 15718443571) (lf 15718443571)) (node (lf 15192072721) (lf 16791205077004) (lf 15192072721) (lf 15192072721)) (node (lf 64349412) (lf 8597103728156710) (lf 64349412) (lf 64349412))) (node (node (lf 49627797) (lf 12803061609502) (lf 49627797) (lf 49627797)) (node (lf 5658706694147429402) (lf 15349719267364) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 31765065) (lf 6627325411094542) (lf 31765065) (lf 31765065)) (node (lf 197891) (lf 12668033331248) (lf 197891) (lf 197891)))) (node (node (node (lf 51712645) (lf 222127) (lf 51712645) (lf 51712645)) (node (lf 5370334616419582986) (lf 31490100) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11263474171670576) (lf 12665894236168) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64342693) (lf 12116950016038) (lf 64342693) (lf 64342693))) (node (node (lf 4865508142411944966) (lf 51150894) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468059663) (lf 27412961344) (lf 8468059663) (lf 8468059663)) (node (lf 14651005453) (lf 23664287756) (lf 14651005453) (lf 14651005453)) (node (lf 34288819919) (lf 6274934884556836) (lf 34288819919) (lf 34288819919))) (node (node (lf 8139287) (lf 19359920144) (lf 8139287) (lf 8139287)) (node (lf 15717386773) (lf 14523736024072) (lf 15717386773) (lf 15717386773)) (node (lf 43603) (lf 25260226572) (lf 43603) (lf 43603)) (node (lf 31779433) (lf 8598478117701670) (lf 31779433) (lf 31779433))) (node (node (lf 21650814607) (lf 14589760677918) (lf 21650814607) (lf 21650814607)) (node (lf 33738815147) (lf 14526160865322) (lf 33738815147) (lf 33738815147)) (node (lf 113363) (lf 12116141563924) (lf 113363) (lf 113363)) (node (lf 199949) (lf 16241447194672) (lf 199949) (lf 199949)))) (node (node (node (lf 52252295) (lf 211285) (lf 52252295) (lf 52252295)) (node (lf 8200149547) (lf 14043220836406) (lf 8200149547) (lf 8200149547)) (node (lf 8036632798268098) (lf 6626362533106696) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12674635349150820) (lf 12942925920304) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 10876100109) (lf 51179616) (lf 10876100109) (lf 10876100109)) (node (lf 10703752285149200) (lf 32567360) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 10892383815) (lf 13078728558604) (lf 10892383815) (lf 10892383815)) (node (lf 29678161) (lf 7331015810904100) (lf 29678161) (lf 29678161))) (node (node (lf 9857679021583380) (lf 12802248963096) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 33201943223) (lf 29979867148) (lf 33201943223) (lf 33201943223)) (node (lf 32941386389) (lf 6484114020509710) (lf 32941386389) (lf 32941386389)) (node (lf 32815677) (lf 8315766725174314) (lf 32815677) (lf 32815677))) (node (node (lf 22051) (lf 23117981740) (lf 22051) (lf 22051)) (node (lf 8740170285) (lf 16795918985266) (lf 8740170285) (lf 8740170285)) (node (lf 25475661) (lf 8314801699702804) (lf 25475661) (lf 25475661)) (node (lf 214297) (lf 8388198127935538) (lf 214297) (lf 214297))))) (node (node (node (node (lf 34311) (lf 199979) (lf 16792278847544) (lf 34311)) (node (lf 10351222038742022) (lf 24444431406) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740691487) (lf 31730751592) (lf 8740691487) (lf 8740691487)) (node (lf 58987) (lf 8315763772384276) (lf 58987) (lf 58987))) (node (node (lf 52765321) (lf 201065) (lf 52765321) (lf 52765321)) (node (lf 25413638827) (lf 14181197185082) (lf 25413638827) (lf 25413638827)) (node (lf 14114132489) (lf 14311932076040) (lf 14114132489) (lf 14114132489)) (node (lf 16806894157) (lf 13494292351036) (lf 16806894157) (lf 16806894157))) (node (node (lf 14317315498638) (lf 13763241601040) (lf 14317315498638) (lf 14317315498638)) (node (lf 25146779283) (lf 27412971596) (lf 25146779283) (lf 25146779283)) (node (lf 10892384785) (lf 13491852301324) (lf 10892384785) (lf 10892384785)) (node (lf 64349875) (lf 6204154091426854) (lf 64349875) (lf 64349875))) (node (node (lf 81563) (lf 12803044301854) (lf 81563) (lf 81563)) (node (lf 16257413685) (lf 28366159920) (lf 16257413685) (lf 16257413685)) (node (lf 114327) (lf 6626088460504078) (lf 114327) (lf 114327)) (node (lf 33350209) (lf 16378081366058) (lf 33350209) (lf 33350209)))) (node (node (node (lf 3412485) (lf 201017) (lf 16799526607976) (lf 3412485)) (node (lf 12668049639560) (lf 32555054) (lf 12668049639560) (lf 12668049639560)) (node (lf 34141467830) (lf 6624438387743752) (lf 34141467830) (lf 34141467830)) (node (lf 30724709) (lf 12116681580580) (lf 30724709) (lf 30724709))) (node (node (lf 9434636550935556) (lf 202101) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8468586027) (lf 17479744682042) (lf 8468586027) (lf 8468586027)) (node (lf 20747787) (lf 21513644044) (lf 20747787) (lf 20747787)) (node (lf 16524545464492) (lf 6626091413294116) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 11422413333) (lf 13763254194192) (lf 11422413333) (lf 11422413333)) (node (lf 7126927893) (lf 32244818016) (lf 7126927893) (lf 7126927893)) (node (lf 28105874065) (lf 16241715602444) (lf 28105874065) (lf 28105874065)) (node (lf 64342228) (lf 8597241167111206) (lf 64342228) (lf 64342228))) (node (node (lf 25274954900) (lf 14177439088670) (lf 25274954900) (lf 25274954900)) (node (lf 25685227187) (lf 16795915315236) (lf 25685227187) (lf 25685227187)) (node (lf 56994457) (lf 8316175283941390) (lf 56994457) (lf 56994457)) (node (lf 203659) (lf 6909079831214128) (lf 203659) (lf 203659)))) (node (node (node (lf 13491068014725) (lf 204101) (lf 13491068014725) (lf 13491068014725)) (node (lf 5372024291182003210) (lf 27411912756) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 102083) (lf 21510541320) (lf 102083) (lf 102083)) (node (lf 29151847) (lf 16789874468902) (lf 29151847) (lf 29151847))) (node (node (lf 21378702983) (lf 25007259706) (lf 21378702983) (lf 21378702983)) (node (lf 14914706983) (lf 28479367232) (lf 14914706983) (lf 14914706983)) (node (lf 28105348805) (lf 25543343116) (lf 28105348805) (lf 28105348805)) (node (lf 16524813913294) (lf 7330466055086116) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 40185491) (lf 12527360043032) (lf 40185491) (lf 40185491)) (node (lf 8470687271) (lf 15352396292104) (lf 8470687271) (lf 8470687271)) (node (lf 108227) (lf 16243326221324) (lf 108227) (lf 108227)) (node (lf 128635) (lf 8601226896791590) (lf 128635) (lf 128635))) (node (node (lf 25677344399) (lf 21238956062) (lf 25677344399) (lf 25677344399)) (node (lf 8809175004832938) (lf 16383600024618) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114379) (lf 14315164835860) (lf 114379) (lf 114379)) (node (lf 197903) (lf 8601365677923376) (lf 197903) (lf 197903)))) (node (node (node (lf 9804456457) (lf 214359) (lf 9804456457) (lf 9804456457)) (node (lf 6051088909) (lf 24460165174) (lf 6051088909) (lf 6051088909)) (node (lf 8036632797480068) (lf 6626774849970184) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12674635349149768) (lf 23664316464) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 6581131785) (lf 51181688) (lf 6581131785) (lf 6581131785)) (node (lf 46488209) (lf 8458294947518536) (lf 46488209) (lf 46488209)) (node (lf 6020685853485730830) (lf 16789594458124) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15194169905) (lf 6697971986495524) (lf 15194169905) (lf 15194169905))) (node (node (lf 24872563351) (lf 20432584728) (lf 24872563351) (lf 24872563351)) (node (lf 24608853655) (lf 31733897228) (lf 24608853655) (lf 24608853655)) (node (lf 8600134121530516) (lf 12116139991054) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6885977045520137278) (lf 12667228024874) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 87715) (lf 23116939308) (lf 87715) (lf 87715)) (node (lf 11122667829094444) (lf 28368228408) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 32815693) (lf 8596414117465108) (lf 32815693) (lf 32815693)) (node (lf 217375) (lf 8601228507404338) (lf 217375) (lf 217375))))) (node (node (node (node (lf 71301) (lf 201009) (lf 13494277670972) (lf 71301)) (node (lf 31052353159) (lf 26862452782) (lf 31052353159) (lf 31052353159)) (node (lf 8471211551) (lf 16799283079276) (lf 8471211551) (lf 8471211551)) (node (lf 124645) (lf 7331013663420436) (lf 124645) (lf 124645))) (node (node (lf 3938827) (lf 209257) (lf 3938827) (lf 3938827)) (node (lf 31859235499) (lf 24997036090) (lf 31859235499) (lf 31859235499)) (node (lf 28104298121) (lf 16785836396552) (lf 28104298121) (lf 28104298121)) (node (lf 6561611630829410348) (lf 16380510395452) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 13380115) (lf 12801166832656) (lf 13380115) (lf 13380115)) (node (lf 12806297306258) (lf 27681407054) (lf 12806297306258) (lf 12806297306258)) (node (lf 13040392777) (lf 16790399767564) (lf 13040392777) (lf 13040392777)) (node (lf 16271074869) (lf 11704618472486) (lf 16271074869) (lf 16271074869))) (node (node (lf 41760403) (lf 17475986545694) (lf 41760403) (lf 41760403)) (node (lf 10985779033828404) (lf 14522669618212) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 8670640303869078) (lf 8596688190067726) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32830017) (lf 7330605104653360) (lf 32830017) (lf 32830017)))) (node (node (node (lf 5511685) (lf 199997) (lf 5511685) (lf 5511685)) (node (lf 24742284424) (lf 34124396590) (lf 24742284424) (lf 24742284424)) (node (lf 8740698673) (lf 5780425768183816) (lf 8740698673) (lf 8740698673)) (node (lf 28625445) (lf 13078754262052) (lf 28625445) (lf 28625445))) (node (node (lf 9434640309819908) (lf 199555) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 6589009423) (lf 16519547359296) (lf 6589009423) (lf 6589009423)) (node (lf 61710027) (lf 12251944200204) (lf 61710027) (lf 61710027)) (node (lf 17074789935) (lf 6274522567693348) (lf 17074789935) (lf 17074789935))) (node (node (lf 40184467) (lf 14587881629712) (lf 40184467) (lf 40184467)) (node (lf 8202250773) (lf 34124396640) (lf 8202250773) (lf 8202250773)) (node (lf 28105347729) (lf 13081412923404) (lf 28105347729) (lf 28105347729)) (node (lf 31254071) (lf 6697972254930982) (lf 31254071) (lf 31254071))) (node (node (lf 29577262228) (lf 21238939678) (lf 29577262228) (lf 29577262228)) (node (lf 25416263339) (lf 14526159816742) (lf 25416263339) (lf 25416263339)) (node (lf 47643) (lf 12938347837454) (lf 47643) (lf 47643)) (node (lf 208131) (lf 8386823469955120) (lf 208131) (lf 208131)))) (node (node (node (lf 10231303) (lf 214345) (lf 10231303) (lf 10231303)) (node (lf 31590274699) (lf 28485658676) (lf 31590274699) (lf 31590274699)) (node (lf 5840188786643076100) (lf 6625950216243208) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29150759) (lf 12942120613930) (lf 29150759) (lf 29150759))) (node (node (lf 7258857692533894) (lf 51167296) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737021485) (lf 17483234322496) (lf 8737021485) (lf 8737021485)) (node (lf 31867640517) (lf 31717382156) (lf 31867640517) (lf 31867640517)) (node (lf 29679213) (lf 6486178557617188) (lf 29679213) (lf 29679213))) (node (node (lf 41758355) (lf 16513104898072) (lf 41758355) (lf 41758355)) (node (lf 5588619561984091158) (lf 29973563404) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15725791765) (lf 16793889441804) (lf 15725791765) (lf 15725791765)) (node (lf 66975467) (lf 6626779413372970) (lf 66975467) (lf 66975467))) (node (node (lf 7824008820894862) (lf 23102250028) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8809174868251802) (lf 15349722413104) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128723) (lf 5851895635134484) (lf 128723) (lf 128723)) (node (lf 220433) (lf 8316180115779634) (lf 220433) (lf 220433)))) (node (node (node (lf 9293625259201030) (lf 211297) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 14641550861) (lf 13768355516470) (lf 14641550861) (lf 14641550861)) (node (lf 54366919) (lf 8597237140579336) (lf 54366919) (lf 54366919)) (node (lf 29152811) (lf 12668316446770) (lf 29152811) (lf 29152811))) (node (node (lf 9575653213215756) (lf 10464719286288) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32258742416) (lf 16519547371592) (lf 32258742416) (lf 32258742416)) (node (lf 32132931215) (lf 12666678561804) (lf 32132931215) (lf 32132931215)) (node (lf 32409232049) (lf 8316453114640420) (lf 32409232049) (lf 32409232049))) (node (node (lf 24870464137) (lf 7473126079240216) (lf 24870464137) (lf 24870464137)) (node (lf 8668436978558102) (lf 16795909548046) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 36375) (lf 13078212672526) (lf 36375) (lf 36375)) (node (lf 17557085609182) (lf 6909079025907754) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10280715588487714) (lf 7472853885685804) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 11126790997698604) (lf 14526165583932) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 49759) (lf 8315214016566292) (lf 49759) (lf 49759)) (node (lf 199973) (lf 8316455798995000) (lf 199973) (lf 199973))))) (node (node (node (node (lf 75399) (lf 202035) (lf 8388199470112828) (lf 75399)) (node (lf 43862665) (lf 32241647662) (lf 43862665) (lf 43862665)) (node (lf 8470158879) (lf 12662652016648) (lf 8470158879) (lf 8470158879)) (node (lf 124651) (lf 7331288541329428) (lf 124651) (lf 124651))) (node (node (lf 44899979) (lf 207213) (lf 44899979) (lf 44899979)) (node (lf 31859235493) (lf 14043770296378) (lf 31859235493) (lf 31859235493)) (node (lf 14871377054916) (lf 11426502024204) (lf 14871377054916) (lf 14871377054916)) (node (lf 32408721069) (lf 16244145182788) (lf 32408721069) (lf 32408721069))) (node (node (lf 47001235) (lf 14175560040464) (lf 47001235) (lf 47001235)) (node (lf 8527424342803602) (lf 28486713428) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187876369) (lf 13492657610764) (lf 15187876369) (lf 15187876369)) (node (lf 16807930421) (lf 6486041387098150) (lf 16807930421) (lf 16807930421))) (node (node (lf 49100427) (lf 6556821374921758) (lf 49100427) (lf 49100427)) (node (lf 8471737907) (lf 15348377084964) (lf 8471737907) (lf 8471737907)) (node (lf 23374361) (lf 7330463102296078) (lf 23374361) (lf 23374361)) (node (lf 31777377) (lf 8597242509288496) (lf 31777377) (lf 31777377)))) (node (node (node (lf 18098693) (lf 211265) (lf 18098693) (lf 18098693)) (node (lf 6320051723) (lf 27400372276) (lf 6320051723) (lf 6320051723)) (node (lf 8740172337) (lf 11291504691208) (lf 8740172337) (lf 8740172337)) (node (lf 64346853) (lf 16239850215460) (lf 64346853) (lf 64346853))) (node (node (lf 6316368399) (lf 210303) (lf 6316368399) (lf 6316368399)) (node (lf 14911036943) (lf 14595931543616) (lf 14911036943) (lf 14911036943)) (node (lf 105037) (lf 16787446966284) (lf 105037) (lf 105037)) (node (lf 34288819947) (lf 7330053738222628) (lf 34288819947) (lf 34288819947))) (node (node (lf 28628560517) (lf 19358859280) (lf 28628560517) (lf 28628560517)) (node (lf 15718443541) (lf 28364553770) (lf 15718443541) (lf 15718443541)) (node (lf 14390073069712) (lf 16792278822924) (lf 14390073069712) (lf 14390073069712)) (node (lf 66973415) (lf 8316453383075878) (lf 66973415) (lf 66973415))) (node (node (lf 10069198377858070) (lf 14040011151390) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33738290859) (lf 14523744937002) (lf 33738290859) (lf 33738290859)) (node (lf 63051) (lf 16786641702926) (lf 63051) (lf 63051)) (node (lf 201993) (lf 13492667058224) (lf 201993) (lf 201993)))) (node (node (node (lf 39657095) (lf 215375) (lf 39657095) (lf 39657095)) (node (lf 8245948021818506) (lf 32244817972) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 30789702341) (lf 7329775102217224) (lf 30789702341) (lf 30789702341)) (node (lf 60657319) (lf 16240655521834) (lf 60657319) (lf 60657319))) (node (node (lf 14177456166022) (lf 42793024) (lf 14177456166022) (lf 14177456166022)) (node (lf 8737020433) (lf 34124382272) (lf 8737020433) (lf 8737020433)) (node (lf 16247379040970) (lf 12116652214284) (lf 16247379040970) (lf 16247379040970)) (node (lf 29679153) (lf 8315765919867940) (lf 29679153) (lf 29679153))) (node (node (lf 48049799) (lf 7190139271932952) (lf 48049799) (lf 48049799)) (node (lf 24878343831) (lf 29976715276) (lf 24878343831) (lf 24878343831)) (node (lf 32940337861) (lf 16799258171404) (lf 32940337861) (lf 32940337861)) (node (lf 17488499299514) (lf 8597104265027626) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 42283665) (lf 23102253100) (lf 42283665) (lf 42283665)) (node (lf 16794286651) (lf 14525089216562) (lf 16794286651) (lf 16794286651)) (node (lf 128667) (lf 6485214337452052) (lf 128667) (lf 128667)) (node (lf 205077) (lf 8598067411450930) (lf 205077) (lf 205077)))) (node (node (node (lf 27015844487) (lf 220075) (lf 27015844487) (lf 27015844487)) (node (lf 8200149517) (lf 14592988194870) (lf 8200149517) (lf 8200149517)) (node (lf 54365831) (lf 8597649457442824) (lf 54365831) (lf 54365831)) (node (lf 62248619) (lf 16791485081650) (lf 62248619) (lf 62248619))) (node (node (lf 23798817423) (lf 10877036149776) (lf 23798817423) (lf 23798817423)) (node (lf 15449483827) (lf 26876112968) (lf 15449483827) (lf 15449483827)) (node (lf 8389164252632262) (lf 16240104983564) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16593399685296) (lf 13078739581988) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 29173826201) (lf 14588961663000) (lf 29173826201) (lf 29173826201)) (node (lf 94777) (lf 14524544479252) (lf 94777) (lf 94777)) (node (lf 114393) (lf 16789064443918) (lf 114393) (lf 114393)) (node (lf 8989227831901374) (lf 8386822664648746) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 45435525) (lf 8950872402335788) (lf 45435525) (lf 45435525)) (node (lf 97855) (lf 16247776401468) (lf 97855) (lf 97855)) (node (lf 114383) (lf 6908251439390740) (lf 114383) (lf 114383)) (node (lf 208165) (lf 13493740800056) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 5637) (lf 207143) (lf 8599305167347768) (lf 5637)) (node (lf 10347922430116870) (lf 27400366126) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8740695599) (lf 16795923703876) (lf 8740695599) (lf 8740695599)) (node (lf 54885) (lf 6626913899537428) (lf 54885) (lf 54885))) (node (node (lf 38081157) (lf 207203) (lf 38081157) (lf 38081157)) (node (lf 14641547789) (lf 24460193846) (lf 14641547789) (lf 14641547789)) (node (lf 14114132549) (lf 8386818101245960) (lf 14114132549) (lf 14114132549)) (node (lf 61707947) (lf 24738058296) (lf 61707947) (lf 61707947))) (node (node (lf 28097987217) (lf 19359882256) (lf 28097987217) (lf 28097987217)) (node (lf 5516420955310679586) (lf 14595942033484) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 107089) (lf 12667215434764) (lf 107089) (lf 107089)) (node (lf 30729779) (lf 16239836581924) (lf 30729779) (lf 30729779))) (node (node (lf 7612490269928584) (lf 11840973199390) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 16257413687) (lf 29973626916) (lf 16257413687) (lf 16257413687)) (node (lf 126675) (lf 8314800894396430) (lf 126675) (lf 126675)) (node (lf 33354337) (lf 14316495478826) (lf 33354337) (lf 33354337)))) (node (node (node (lf 99979) (lf 214327) (lf 8601229849581628) (lf 99979)) (node (lf 46484105) (lf 27681397806) (lf 46484105) (lf 46484105)) (node (lf 34275686047) (lf 11014210853896) (lf 34275686047) (lf 34275686047)) (node (lf 8530729332999330) (lf 8601224480872468) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10339228171) (lf 218023) (lf 10339228171) (lf 10339228171)) (node (lf 16243074880676) (lf 17479744667706) (lf 16243074880676) (lf 16243074880676)) (node (lf 14871377053832) (lf 14312731057164) (lf 14871377053832) (lf 14871377053832)) (node (lf 16524545476812) (lf 16799269709932) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 11415071251) (lf 19359891472) (lf 11415071251) (lf 11415071251)) (node (lf 8201201189) (lf 17483234340948) (lf 8201201189) (lf 8201201189)) (node (lf 6056785156821782544) (lf 12668289180684) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 64349396) (lf 7330603762476070) (lf 64349396) (lf 64349396))) (node (node (lf 58016405) (lf 8949633572697118) (lf 58016405) (lf 58016405)) (node (lf 5660817894048293930) (lf 15349987703844) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 23368217) (lf 6908800389902350) (lf 23368217) (lf 23368217)) (node (lf 199555) (lf 8316179847344176) (lf 199555) (lf 199555)))) (node (node (node (lf 43330181) (lf 198981) (lf 43330181) (lf 43330181)) (node (lf 5372024291182269986) (lf 32538676) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 35395) (lf 12940772145160) (lf 35395) (lf 35395)) (node (lf 60132005) (lf 12941583743014) (lf 60132005) (lf 60132005))) (node (node (lf 4866635143709463558) (lf 27431573550) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14914706987) (lf 27674057792) (lf 14914706987) (lf 14914706987)) (node (lf 14654151237) (lf 23932724236) (lf 14654151237) (lf 14654151237)) (node (lf 34288293583) (lf 6486041118662692) (lf 34288293583) (lf 34288293583))) (node (node (lf 6565383) (lf 10878103600152) (lf 6565383) (lf 6565383)) (node (lf 93751) (lf 14524541333512) (lf 93751) (lf 93751)) (node (lf 58963) (lf 16243057784844) (lf 58963) (lf 58963)) (node (lf 31779385) (lf 14315958607910) (lf 31779385) (lf 31779385))) (node (node (lf 25677872791) (lf 14589766969374) (lf 25677872791) (lf 25677872791)) (node (lf 25145726619) (lf 14527771484202) (lf 25145726619) (lf 25145726619)) (node (lf 113355) (lf 12253580518420) (lf 113355) (lf 113355)) (node (lf 203021) (lf 16378886672432) (lf 203021) (lf 203021)))) (node (node (node (lf 6977933276680327) (lf 212309) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6588487181) (lf 24452825142) (lf 6588487181) (lf 6588487181)) (node (lf 7473132551373956) (lf 7330049980126216) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12674084653025352) (lf 13080364874800) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 6581132809) (lf 42793056) (lf 6581132809) (lf 6581132809)) (node (lf 5480322201191733264) (lf 34124394560) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 6020685853485732934) (lf 14315683858444) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29678129) (lf 8316178236731428) (lf 29678129) (lf 29678129))) (node (node (lf 9857679021583368) (lf 14039194304536) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 24878337687) (lf 28371355660) (lf 24878337687) (lf 24878337687)) (node (lf 32939281045) (lf 11291506264078) (lf 32939281045) (lf 32939281045)) (node (lf 16807942717) (lf 8597241703982122) (lf 16807942717) (lf 16807942717))) (node (node (lf 26147) (lf 7190141956287532) (lf 26147) (lf 26147)) (node (lf 16794286645) (lf 16797529598002) (lf 16794286645) (lf 16794286645)) (node (lf 32817757) (lf 8596276678510612) (lf 32817757) (lf 32817757)) (node (lf 210207) (lf 8599304362041394) (lf 210207) (lf 210207))))) (node (node (node (node (lf 9739) (lf 203051) (lf 8601229312710712) (lf 9739)) (node (lf 5299825684776764422) (lf 24460160046) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062723119) (lf 31733897320) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 8597238751192084) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 52769417) (lf 202089) (lf 52769417) (lf 52769417)) (node (lf 31856089771) (lf 14593515618362) (lf 31856089771) (lf 31856089771)) (node (lf 5911824443228325896) (lf 8317823746088968) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 15195216429) (lf 14318926078012) (lf 15195216429) (lf 15195216429))) (node (node (lf 7330465535302792) (lf 16512031156240) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 32664022707) (lf 16520087396428) (lf 32664022707) (lf 32664022707)) (node (lf 13040393801) (lf 14316489167884) (lf 13040393801) (lf 13040393801)) (node (lf 65922739) (lf 6274522836128806) (lf 65922739) (lf 65922739))) (node (node (lf 79507) (lf 21223201822) (lf 79507) (lf 79507)) (node (lf 16255314457) (lf 29976772656) (lf 16255314457) (lf 16255314457)) (node (lf 126663) (lf 8596413312158734) (lf 126663) (lf 126663)) (node (lf 33342017) (lf 16790399799338) (lf 33342017) (lf 33342017)))) (node (node (node (lf 5509637) (lf 205113) (lf 5509637) (lf 5509637)) (node (lf 24742284452) (lf 34124382254) (lf 24742284452) (lf 24742284452)) (node (lf 34141467806) (lf 7328125834763272) (lf 34141467806) (lf 34141467806)) (node (lf 27576901) (lf 12254120535076) (lf 27576901) (lf 27576901))) (node (node (lf 4830535838627795972) (lf 205173) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6589011471) (lf 14183076237376) (lf 6589011471) (lf 6589011471)) (node (lf 54368971) (lf 11289867855884) (lf 54368971) (lf 54368971)) (node (lf 16317982808236) (lf 7329778860313636) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 11422411269) (lf 14038125811728) (lf 11422411269) (lf 11422411269)) (node (lf 15717393957) (lf 17486992433248) (lf 15717393957) (lf 15717393957)) (node (lf 32401366729) (lf 16379155080204) (lf 32401366729) (lf 32401366729)) (node (lf 126583) (lf 12666691153958) (lf 126583) (lf 126583))) (node (node (lf 29569922196) (lf 21231599646) (lf 29569922196) (lf 29569922196)) (node (lf 25685227179) (lf 16797525927972) (lf 25685227179) (lf 25685227179)) (node (lf 56988313) (lf 8597650262749198) (lf 56988313) (lf 56988313)) (node (lf 205711) (lf 7331292299425840) (lf 205711) (lf 205711)))) (node (node (node (lf 69127) (lf 206149) (lf 69127) (lf 69127)) (node (lf 25144153739) (lf 27412961332) (lf 25144153739) (lf 25144153739)) (node (lf 104131) (lf 16239307053064) (lf 104131) (lf 104131)) (node (lf 31248999) (lf 12117486886954) (lf 31248999) (lf 31248999))) (node (node (lf 27821153927) (lf 25007290426) (lf 27821153927) (lf 27821153927)) (node (lf 14910508559) (lf 16521157978176) (lf 14910508559) (lf 14910508559)) (node (lf 31863445189) (lf 26348652556) (lf 31863445189) (lf 31863445189)) (node (lf 17486886587598) (lf 12116666900516) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 41759383) (lf 20417898520) (lf 41759383) (lf 41759383)) (node (lf 8470160935) (lf 16795907975176) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 14319978842124) (lf 124627) (lf 124627)) (node (lf 32831035) (lf 8601364335746086) (lf 32831035) (lf 32831035))) (node (node (lf 7821947101064334) (lf 21238968350) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8809175004832922) (lf 16795916888106) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128735) (lf 21513687060) (lf 128735) (lf 128735)) (node (lf 211217) (lf 6627330242932786) (lf 211217) (lf 211217)))) (node (node (node (lf 9290325648739332) (lf 217431) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14641550885) (lf 17479207780406) (lf 14641550885) (lf 14641550885)) (node (lf 101959) (lf 7330462296989704) (lf 101959) (lf 101959)) (node (lf 120427) (lf 16241460828208) (lf 120427) (lf 120427))) (node (node (lf 10876099081) (lf 10464704606224) (lf 10876099081) (lf 10876099081)) (node (lf 63267501) (lf 14045648296008) (lf 63267501) (lf 63267501)) (node (lf 6020685853350202382) (lf 11704602217484) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29663793) (lf 6909078220601380) (lf 29663793) (lf 29663793))) (node (node (lf 21649238665) (lf 20433633304) (lf 21649238665) (lf 21649238665)) (node (lf 33199842983) (lf 32804497420) (lf 33199842983) (lf 33199842983)) (node (lf 8600133718083732) (lf 12253578945550) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34291445439) (lf 8316179042037802) (lf 34291445439) (lf 34291445439))) (node (node (lf 91811) (lf 23117987884) (lf 91811) (lf 91811)) (node (lf 5696917197384345644) (lf 16246164740152) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 58043085) (lf 6204151675507732) (lf 58043085) (lf 58043085)) (node (lf 218399) (lf 6909080904955960) (lf 218399) (lf 218399))))) (node (node (node (node (lf 75397) (lf 203057) (lf 8387374836385852) (lf 75397)) (node (lf 15829951136902) (lf 27400372270) (lf 15829951136902) (lf 15829951136902)) (node (lf 8471207455) (lf 21510494216) (lf 8471207455) (lf 8471207455)) (node (lf 117411) (lf 8316176089247764) (lf 117411) (lf 117411))) (node (node (lf 11278859) (lf 199021) (lf 11278859) (lf 11278859)) (node (lf 25413638821) (lf 17479744651322) (lf 25413638821) (lf 25413638821)) (node (lf 29180138181) (lf 10189546724364) (lf 29180138181) (lf 29180138181)) (node (lf 6561611424266754092) (lf 16792827258940) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 4938833749578622995) (lf 12801182561296) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16655125669538) (lf 27681419342) (lf 16655125669538) (lf 16655125669538)) (node (lf 10891858449) (lf 12255702310924) (lf 10891858449) (lf 10891858449)) (node (lf 16808995413) (lf 8315216432485414) (lf 16808995413) (lf 16808995413))) (node (node (lf 41760395) (lf 14589757515806) (lf 41760395) (lf 41760395)) (node (lf 48590489) (lf 14523474927652) (lf 48590489) (lf 48590489)) (node (lf 25473621) (lf 6274931931766798) (lf 25473621) (lf 25473621)) (node (lf 32825953) (lf 12255716467760) (lf 32825953) (lf 32825953)))) (node (node (node (lf 9705989) (lf 203069) (lf 9705989) (lf 9705989)) (node (lf 24742283400) (lf 24444431412) (lf 24742283400) (lf 24742283400)) (node (lf 17071677) (lf 6273006981097480) (lf 17071677) (lf 17071677)) (node (lf 30722629) (lf 13491071125540) (lf 30722629) (lf 30722629))) (node (node (lf 73231) (lf 201607) (lf 73231) (lf 73231)) (node (lf 14911036967) (lf 26875039808) (lf 14911036967) (lf 14911036967)) (node (lf 54367883) (lf 12664262633484) (lf 54367883) (lf 54367883)) (node (lf 6597710796861000782) (lf 6485628801799204) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 55913107) (lf 14587887921168) (lf 55913107) (lf 55913107)) (node (lf 15719494197) (lf 32244822128) (lf 15719494197) (lf 15719494197)) (node (lf 32401365649) (lf 13493731356684) (lf 32401365649) (lf 32401365649)) (node (lf 33353271) (lf 6909078489036838) (lf 33353271) (lf 33353271))) (node (node (lf 29577265300) (lf 17475986554910) (lf 29577265300) (lf 29577265300)) (node (lf 25416263323) (lf 16246160021542) (lf 25416263323) (lf 25416263323)) (node (lf 48667) (lf 8316450161850382) (lf 48667) (lf 48667)) (node (lf 209815) (lf 8597929704060976) (lf 209815) (lf 209815)))) (node (node (node (lf 37556871) (lf 212301) (lf 37556871) (lf 37556871)) (node (lf 12804953031818) (lf 31506484) (lf 12804953031818) (lf 12804953031818)) (node (lf 5840189336398889988) (lf 6696318960945160) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770887) (lf 13491876431914) (lf 62770887) (lf 62770887))) (node (node (lf 14175577117830) (lf 42790976) (lf 14175577117830) (lf 14175577117830)) (node (lf 6589012497) (lf 32241664064) (lf 6589012497) (lf 6589012497)) (node (lf 8318658068976836) (lf 31985818636) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 15195757105) (lf 6626916047021092) (lf 15195757105) (lf 15195757105))) (node (node (lf 48049811) (lf 20432578584) (lf 48049811) (lf 48049811)) (node (lf 5588619561984085014) (lf 28363475980) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 16245742149644) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66975419) (lf 6908254392180778) (lf 66975419) (lf 66975419))) (node (node (lf 7824008685366414) (lf 14041878649900) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 96829) (lf 16795918460976) (lf 96829) (lf 96829)) (node (lf 108187) (lf 5992633124538388) (lf 108187) (lf 108187)) (node (lf 210195) (lf 8597655094587442) (lf 210195) (lf 210195)))) (node (node (node (lf 9293625259201028) (lf 213345) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 8200149541) (lf 14043232376886) (lf 8200149541) (lf 8200149541)) (node (lf 60658375) (lf 6627324605788168) (lf 60658375) (lf 60658375)) (node (lf 62773995) (lf 13080633310258) (lf 62773995) (lf 62773995))) (node (node (lf 9575653213215752) (lf 10464720334864) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 91699) (lf 26875052104) (lf 91699) (lf 91699)) (node (lf 27836386959) (lf 12941557517324) (lf 27836386959) (lf 27836386959)) (node (lf 32408707761) (lf 8386821859342372) (lf 32408707761) (lf 32408707761))) (node (node (lf 29173822101) (lf 14039205845016) (lf 29173822101) (lf 29173822101)) (node (lf 8668024526163094) (lf 14522128550932) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 60951) (lf 13490529536014) (lf 60951) (lf 60951)) (node (lf 17557085600958) (lf 7331291494119466) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 10280714512909316) (lf 7262022529488940) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 11126791401138220) (lf 14527776202812) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 48719) (lf 8596688995374100) (lf 48719) (lf 48719)) (node (lf 202021) (lf 8386824543696952) (lf 202021) (lf 202021))))) (node (node (node (node (lf 83591) (lf 205107) (lf 8599305704218684) (lf 83591)) (node (lf 48587431) (lf 31490094) (lf 48587431) (lf 48587431)) (node (lf 17062190623) (lf 12937530972168) (lf 17062190623) (lf 17062190623)) (node (lf 120515) (lf 8597925945964564) (lf 120515) (lf 120515))) (node (node (lf 53288587) (lf 209261) (lf 53288587) (lf 53288587)) (node (lf 12942929384612) (lf 14181209250874) (lf 12942929384612) (lf 12942929384612)) (node (lf 7614145052117128) (lf 12113699413004) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32408718029) (lf 16793901000772) (lf 32408718029) (lf 32408718029))) (node (node (lf 47003283) (lf 14587878473744) (lf 47003283) (lf 47003283)) (node (lf 8202250803) (lf 17483234328660) (lf 8202250803) (lf 8202250803)) (node (lf 15192072777) (lf 14317294477324) (lf 15192072777) (lf 15192072777)) (node (lf 15729994293) (lf 6626778876502054) (lf 15729994293) (lf 15729994293))) (node (node (lf 42284693) (lf 12528167971870) (lf 42284693) (lf 42284693)) (node (lf 8471737899) (lf 14524548673572) (lf 8471737899) (lf 8471737899)) (node (lf 25473609) (lf 8597100506931214) (lf 25473609) (lf 25473609)) (node (lf 31777345) (lf 6627329974497328) (lf 31777345) (lf 31777345)))) (node (node (node (lf 18106885) (lf 213313) (lf 18106885) (lf 18106885)) (node (lf 14373640747) (lf 28476211252) (lf 14373640747) (lf 14373640747)) (node (lf 17070649) (lf 11703821554696) (lf 17070649) (lf 17070649)) (node (lf 62245573) (lf 16377289169956) (lf 62245573) (lf 62245573))) (node (node (lf 10611335695) (lf 211867) (lf 10611335695) (lf 10611335695)) (node (lf 8468059687) (lf 27405621312) (lf 8468059687) (lf 8468059687)) (node (lf 14649955909) (lf 22053668876) (lf 14649955909) (lf 14649955909)) (node (lf 32409245391) (lf 8315216164049956) (lf 32409245391) (lf 32409245391))) (node (node (lf 55913093) (lf 19359907856) (lf 55913093) (lf 55913093)) (node (lf 8201194005) (lf 14519709476872) (lf 8201194005) (lf 8201194005)) (node (lf 16520780026000) (lf 13081949796364) (lf 16520780026000) (lf 16520780026000)) (node (lf 66973367) (lf 8386822127777830) (lf 66973367) (lf 66973367))) (node (node (lf 10069198377858062) (lf 14040012199966) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684698795) (lf 14524550246442) (lf 25684698795) (lf 25684698795)) (node (lf 38427) (lf 8601361114520590) (lf 38427) (lf 38427)) (node (lf 206089) (lf 8317004481071152) (lf 206089) (lf 206089)))) (node (node (node (lf 43851399) (lf 216399) (lf 43851399) (lf 43851399)) (node (lf 16105366963338) (lf 32567348) (lf 16105366963338) (lf 16105366963338)) (node (lf 28641168005) (lf 8596412506852360) (lf 28641168005) (lf 28641168005)) (node (lf 16936995753126) (lf 16790411339818) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 74257) (lf 32540224) (lf 74257) (lf 74257)) (node (lf 15179471377) (lf 32243769408) (lf 15179471377) (lf 15179471377)) (node (lf 16247378252996) (lf 12254091692044) (lf 16247378252996) (lf 16247378252996)) (node (lf 29678185) (lf 8386134664569892) (lf 29678185) (lf 29678185))) (node (node (lf 78361) (lf 12527371054104) (lf 78361) (lf 78361)) (node (lf 33200369331) (lf 28366627852) (lf 33200369331) (lf 33200369331)) (node (lf 29181184661) (lf 11015017736206) (lf 29181184661) (lf 29181184661)) (node (lf 32828013) (lf 6486179362923562) (lf 32828013) (lf 32828013))) (node (node (lf 21650550928) (lf 14041878652972) (lf 21650550928) (lf 21650550928)) (node (lf 8202775085) (lf 14526162962482) (lf 8202775085) (lf 8202775085)) (node (lf 8811378329097370) (lf 6625951826855956) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 206101) (lf 13492935493682) (lf 206101) (lf 206101)))) (node (node (node (lf 40178311) (lf 221537) (lf 40178311) (lf 40178311)) (node (lf 14645748269) (lf 16517131452470) (lf 14645748269) (lf 14645748269)) (node (lf 60657287) (lf 6909074462504968) (lf 60657287) (lf 60657287)) (node (lf 65920747) (lf 12943999662136) (lf 65920747) (lf 65920747))) (node (node (lf 28093784719) (lf 10877037198352) (lf 28093784719) (lf 28093784719)) (node (lf 15450532403) (lf 17481623728200) (lf 15450532403) (lf 15450532403)) (node (lf 7825252091006094) (lf 16377544461324) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16593399685296) (lf 8316590553594916) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 6484940155332744) (lf 20432601112) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8739122741) (lf 14526155098132) (lf 8739122741) (lf 8739122741)) (node (lf 111303) (lf 5992632319232014) (lf 111303) (lf 111303)) (node (lf 33356409) (lf 8316591358901290) (lf 33356409) (lf 33356409))) (node (node (lf 60119717) (lf 23116955692) (lf 60119717) (lf 60119717)) (node (lf 8740697655) (lf 16795921606716) (lf 8740697655) (lf 8740697655)) (node (lf 130783) (lf 7330463907602452) (lf 130783) (lf 130783)) (node (lf 197927) (lf 8317005554812984) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 5639) (lf 208167) (lf 16242520936504) (lf 5639)) (node (lf 10351222040579618) (lf 32241641518) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8740695583) (lf 28374519888) (lf 8740695583) (lf 8740695583)) (node (lf 54887) (lf 6697282644239380) (lf 54887) (lf 54887))) (node (node (lf 40182409) (lf 209251) (lf 40182409) (lf 40182409)) (node (lf 14645746189) (lf 13768878751802) (lf 14645746189) (lf 14645746189)) (node (lf 10890807817) (lf 7331424369671176) (lf 10890807817) (lf 10890807817)) (node (lf 8812479994762410) (lf 16242534570040) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 12116140825736) (lf 12526286301200) (lf 12116140825736) (lf 12116140825736)) (node (lf 5516420680164066322) (lf 16520084242508) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10892384841) (lf 12942094390284) (lf 10892384841) (lf 10892384841)) (node (lf 64875251) (lf 8601226628356132) (lf 64875251) (lf 64875251))) (node (node (lf 7612490269927560) (lf 7189452882466846) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 16255315481) (lf 28364587050) (lf 16255315481) (lf 16255315481)) (node (lf 108183) (lf 8596275873204238) (lf 108183) (lf 108183)) (node (lf 33354305) (lf 8317828309491754) (lf 33354305) (lf 33354305)))) (node (node (node (lf 6836920372497540) (lf 219447) (lf 8601230923323460) (lf 6836920372497540)) (node (lf 48581257) (lf 32241664046) (lf 48581257) (lf 48581257)) (node (lf 34275683999) (lf 5780013451320328) (lf 34275683999) (lf 34275683999)) (node (lf 117349) (lf 11429486808100) (lf 117349) (lf 117349))) (node (node (lf 10346570253) (lf 199029) (lf 10346570253) (lf 10346570253)) (node (lf 16243075668644) (lf 24997064762) (lf 16243075668644) (lf 16243075668644)) (node (lf 104011) (lf 16374323223564) (lf 104011) (lf 104011)) (node (lf 16524545476780) (lf 5992772710976548) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 11422411283) (lf 7191375148781584) (lf 11422411283) (lf 11422411283)) (node (lf 8201201173) (lf 17483234342996) (lf 8201201173) (lf 8201201173)) (node (lf 6056785156821258256) (lf 13080607613964) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 32946899156) (lf 12254374290470) (lf 32946899156) (lf 32946899156))) (node (node (lf 58030753) (lf 13765120655390) (lf 58030753) (lf 58030753)) (node (lf 5660817894048293914) (lf 16247770109988) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31765017) (lf 7331012858114062) (lf 31765017) (lf 31765017)) (node (lf 199939) (lf 8597654826151984) (lf 199939) (lf 199939)))) (node (node (node (lf 51718789) (lf 200005) (lf 51718789) (lf 51718789)) (node (lf 5372023466279846922) (lf 26875039796) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 36419) (lf 13490527963144) (lf 36419) (lf 36419)) (node (lf 16799287838884) (lf 13491339560998) (lf 16799287838884) (lf 16799287838884))) (node (node (lf 21378702987) (lf 24470383668) (lf 21378702987) (lf 21378702987)) (node (lf 14910510607) (lf 27680349248) (lf 14910510607) (lf 14910510607)) (node (lf 14649952781) (lf 24738033676) (lf 14649952781) (lf 14649952781)) (node (lf 34288291535) (lf 6626778608066596) (lf 34288291535) (lf 34288291535))) (node (node (lf 14430743) (lf 10878110940184) (lf 14430743) (lf 14430743)) (node (lf 8470687283) (lf 14525078206472) (lf 8470687283) (lf 8470687283)) (node (lf 42515) (lf 16380497262604) (lf 42515) (lf 42515)) (node (lf 16271069753) (lf 16377544495142) (lf 16271069753) (lf 16271069753))) (node (node (lf 25677872783) (lf 14589768017950) (lf 25677872783) (lf 25677872783)) (node (lf 33737762475) (lf 28364558378) (lf 33737762475) (lf 33737762475)) (node (lf 128733) (lf 12665897381908) (lf 128733) (lf 128733)) (node (lf 206093) (lf 16791205105712) (lf 206093) (lf 206093)))) (node (node (node (lf 70153) (lf 217429) (lf 70153) (lf 70153)) (node (lf 14642600491) (lf 16517131436086) (lf 14642600491) (lf 14642600491)) (node (lf 8036082504795268) (lf 8315212405953544) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12674634408839240) (lf 13492681738288) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10876100105) (lf 51181664) (lf 10876100105) (lf 10876100105)) (node (lf 10703754299202576) (lf 34124396608) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 6020121941324106766) (lf 22038988812) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29676113) (lf 8386546981433380) (lf 29676113) (lf 29676113))) (node (node (lf 24870465173) (lf 14176633782296) (lf 24870465173) (lf 24870465173)) (node (lf 25683650215) (lf 28374507532) (lf 25683650215) (lf 25683650215)) (node (lf 8600134121530564) (lf 11428945218574) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6849877879488034876) (lf 6627329169190954) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 84643) (lf 14041878659116) (lf 84643) (lf 84643)) (node (lf 16794286637) (lf 14525090789432) (lf 16794286637) (lf 16794286637)) (node (lf 24422989) (lf 6274245542300692) (lf 24422989) (lf 24422989)) (node (lf 213279) (lf 16379155107890) (lf 213279) (lf 213279))))) (node (node (node (node (lf 4650039322884967428) (lf 208171) (lf 8316593774820412) (lf 4650039322884967428)) (node (lf 60649127) (lf 24981304366) (lf 60649127) (lf 60649127)) (node (lf 17062723103) (lf 32804497512) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 6627326216400916) (lf 118501) (lf 118501))) (node (node (lf 7047339141565572) (lf 204137) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 25412589221) (lf 24989696058) (lf 25412589221) (lf 25412589221)) (node (lf 28104298181) (lf 8388192490790920) (lf 28104298181) (lf 28104298181)) (node (lf 6561611630829422636) (lf 25274929212) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 14317315498632) (lf 19358836752) (lf 14317315498632) (lf 14317315498632)) (node (lf 32662972051) (lf 27412983884) (lf 32662972051) (lf 32662972051)) (node (lf 10892382737) (lf 22844298252) (lf 10892382737) (lf 10892382737)) (node (lf 8813030826419378) (lf 6485629070234662) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 79499) (lf 21231590430) (lf 79499) (lf 79499)) (node (lf 16257413657) (lf 28366684210) (lf 16257413657) (lf 16257413657)) (node (lf 102039) (lf 6485625849009166) (lf 102039) (lf 102039)) (node (lf 32830065) (lf 8601227433662506) (lf 32830065) (lf 32830065)))) (node (node (node (lf 9703941) (lf 212283) (lf 9703941) (lf 9703941)) (node (lf 23665920136) (lf 32244817966) (lf 23665920136) (lf 23665920136)) (node (lf 34141465758) (lf 8594763239398408) (lf 34141465758) (lf 34141465758)) (node (lf 27576869) (lf 12666437398564) (lf 27576869) (lf 27576869))) (node (node (lf 9434640309819914) (lf 203659) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14911036971) (lf 14595394670656) (lf 14911036971) (lf 14911036971)) (node (lf 61709003) (lf 11702186289164) (lf 61709003) (lf 61709003)) (node (lf 16524543891628) (lf 8596416264948772) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9714463336047620) (lf 14038133151760) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15717393941) (lf 32567392) (lf 15717393941) (lf 15717393941)) (node (lf 32401366673) (lf 16791473513484) (lf 32401366673) (lf 32401366673)) (node (lf 31780467) (lf 8316178505166886) (lf 31780467) (lf 31780467))) (node (node (lf 15143559836820) (lf 16513910210590) (lf 15143559836820) (lf 15143559836820)) (node (lf 25685227163) (lf 14522670142502) (lf 25685227163) (lf 25685227163)) (node (lf 29180924056) (lf 6909075267811342) (lf 29180924056) (lf 29180924056)) (node (lf 206083) (lf 12942911240240) (lf 206083) (lf 206083)))) (node (node (node (lf 3936775) (lf 209221) (lf 3936775) (lf 3936775)) (node (lf 31590275755) (lf 28479367220) (lf 31590275755) (lf 31590275755)) (node (lf 100933) (lf 16789062871048) (lf 100933) (lf 100933)) (node (lf 27577927) (lf 12254925841450) (lf 27577927) (lf 27577927))) (node (node (lf 27824824975) (lf 27669332003) (lf 27824824975) (lf 27824824975)) (node (lf 14914706959) (lf 28485658688) (lf 14914706959) (lf 14914706959)) (node (lf 29717011141) (lf 27959271436) (lf 29717011141) (lf 29717011141)) (node (lf 123505) (lf 8315628480913444) (lf 123505) (lf 123505))) (node (node (lf 40185479) (lf 13764315342872) (lf 40185479) (lf 40185479)) (node (lf 5586648824694721558) (lf 28358748172) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108179) (lf 26333972492) (lf 108179) (lf 108179)) (node (lf 33355323) (lf 6274935689863210) (lf 33355323) (lf 33355323))) (node (node (lf 7824008820896918) (lf 23099104300) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8809175004828826) (lf 14524551819312) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 114331) (lf 16239310198804) (lf 114331) (lf 114331)) (node (lf 215313) (lf 7331017689952306) (lf 215313) (lf 215313)))) (node (node (node (lf 9293624183622660) (lf 212315) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8199099917) (lf 7191380249055286) (lf 8199099917) (lf 8199099917)) (node (lf 20746823) (lf 8315624722817032) (lf 20746823) (lf 20746823)) (node (lf 29153899) (lf 16378899782704) (lf 29153899) (lf 29153899))) (node (node (lf 10884489741) (lf 10464712994832) (lf 10884489741) (lf 10884489741)) (node (lf 32392960657) (lf 14045649344584) (lf 32392960657) (lf 32392960657)) (node (lf 28105873039) (lf 12116920650764) (lf 28105873039) (lf 28105873039)) (node (lf 32409246417) (lf 7331290688813092) (lf 32409246417) (lf 32409246417))) (node (node (lf 24872563349) (lf 17475181248536) (lf 24872563349) (lf 24872563349)) (node (lf 25683644055) (lf 14522663851022) (lf 25683644055) (lf 25683644055)) (node (lf 45639) (lf 12665895809038) (lf 45639) (lf 45639)) (node (lf 34291441343) (lf 8597654020845610) (lf 34291441343) (lf 34291441343))) (node (node (lf 84517) (lf 17477865603116) (lf 84517) (lf 84517)) (node (lf 11126791401141300) (lf 16795920558136) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 113365) (lf 6274520420209684) (lf 113365) (lf 113365)) (node (lf 220447) (lf 7331293373167672) (lf 220447) (lf 220447))))) (node (node (node (node (lf 99973) (lf 197939) (lf 14318911397948) (lf 99973)) (node (lf 46485157) (lf 27669332014) (lf 46485157) (lf 46485157)) (node (lf 17062196783) (lf 11700575672328) (lf 17062196783) (lf 17062196783)) (node (lf 120551) (lf 8597651068055572) (lf 120551) (lf 120551))) (node (node (lf 11279883) (lf 200045) (lf 11279883) (lf 11279883)) (node (lf 31856089765) (lf 13768892387386) (lf 31856089765) (lf 31856089765)) (node (lf 28104297097) (lf 21512068108) (lf 28104297097) (lf 28104297097)) (node (lf 6561611630827837484) (lf 16793095694398) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 39660179) (lf 13763241607184) (lf 39660179) (lf 39660179)) (node (lf 16654588003474) (lf 17482429034574) (lf 16654588003474) (lf 16654588003474)) (node (lf 15192072781) (lf 12668020744204) (lf 15192072781) (lf 15192072781)) (node (lf 16808995381) (lf 8596691411293222) (lf 16808995381) (lf 16808995381))) (node (node (lf 49102491) (lf 21237884958) (lf 49102491) (lf 49102491)) (node (lf 48589976) (lf 15348108648484) (lf 48589976) (lf 48589976)) (node (lf 23374409) (lf 6486038165872654) (lf 23374409) (lf 23374409)) (node (lf 32825921) (lf 8315767530480688) (lf 32825921) (lf 32825921)))) (node (node (node (lf 18094597) (lf 201023) (lf 18094597) (lf 18094597)) (node (lf 87595) (lf 14043220831284) (lf 87595) (lf 87595)) (node (lf 8740696625) (lf 7328538151626760) (lf 8740696625) (lf 8740696625)) (node (lf 30722597) (lf 14315704852516) (lf 30722597) (lf 30722597))) (node (node (lf 6312697355) (lf 212349) (lf 6312697355) (lf 6312697355)) (node (lf 8468585999) (lf 26876088384) (lf 8468585999) (lf 8468585999)) (node (lf 61707915) (lf 13076581066764) (lf 61707915) (lf 61707915)) (node (lf 6597710796861000750) (lf 6626366291203108) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40184453) (lf 14587888969744) (lf 40184453) (lf 40184453)) (node (lf 7664323093) (lf 17486992437360) (lf 7664323093) (lf 7664323093)) (node (lf 32401363601) (lf 24723353612) (lf 32401363601) (lf 32401363601)) (node (lf 66973427) (lf 7331290957248550) (lf 66973427) (lf 66973427))) (node (node (lf 81439) (lf 8458014432464926) (lf 81439) (lf 81439)) (node (lf 33738290867) (lf 16795915839526) (lf 33738290867) (lf 33738290867)) (node (lf 42571) (lf 8386818906552334) (lf 42571) (lf 42571)) (node (lf 198921) (lf 8316592164207664) (lf 198921) (lf 198921)))) (node (node (node (lf 43848327) (lf 216397) (lf 43848327) (lf 43848327)) (node (lf 16105367230114) (lf 32555060) (lf 16105367230114) (lf 16105367230114)) (node (lf 5840189336935760900) (lf 7329637663262728) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62770855) (lf 14316510158890) (lf 62770855) (lf 62770855))) (node (node (lf 14177456430730) (lf 51179584) (lf 14177456430730) (lf 14177456430730)) (node (lf 15179472429) (lf 31506496) (lf 15179472429) (lf 15179472429)) (node (lf 15146256012484) (lf 32791128076) (lf 15146256012484) (lf 15146256012484)) (node (lf 29679209) (lf 6697284791723044) (lf 29679209) (lf 29679209))) (node (node (lf 41758343) (lf 12527362665496) (lf 41758343) (lf 41758343)) (node (lf 25684176563) (lf 28364526604) (lf 25684176563) (lf 25684176563)) (node (lf 6128138514200037396) (lf 31703748620) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65922747) (lf 12117472206890) (lf 65922747) (lf 65922747))) (node (node (lf 42286745) (lf 23117978668) (lf 42286745) (lf 42286745)) (node (lf 8740173365) (lf 14524552343602) (lf 8740173365) (lf 8740173365)) (node (lf 128715) (lf 6203739358644244) (lf 128715) (lf 128715)) (node (lf 198933) (lf 7331292567861298) (lf 198933) (lf 198933)))) (node (node (node (lf 20573393543) (lf 215393) (lf 20573393543) (lf 20573393543)) (node (lf 6588484109) (lf 14043233425462) (lf 6588484109) (lf 6588484109)) (node (lf 52792967) (lf 7331012052807688) (lf 52792967) (lf 52792967)) (node (lf 65919723) (lf 14317583900722) (lf 65919723) (lf 65919723))) (node (node (lf 21647138441) (lf 10877021469712) (lf 21647138441) (lf 21647138441)) (node (lf 7933291059) (lf 26876100680) (lf 7933291059) (lf 7933291059)) (node (lf 32132404879) (lf 13491315428364) (lf 32132404879) (lf 32132404879)) (node (lf 32408983760) (lf 8597928093448228) (lf 32408983760) (lf 32408983760))) (node (node (lf 24872563337) (lf 14176638508056) (lf 24872563337) (lf 24872563337)) (node (lf 8668436978551958) (lf 14522665423892) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6165082517612825622) (lf 14315163262990) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17557083503806) (lf 12942105933866) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 10280715586651140) (lf 8458291189422124) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 49641133) (lf 28369276988) (lf 49641133) (lf 49641133)) (node (lf 65119) (lf 6274932737073172) (lf 65119) (lf 65119)) (node (lf 204069) (lf 8597930777802808) (lf 204069) (lf 204069))))) (node (node (node (node (lf 99975) (lf 208179) (lf 16243057807420) (lf 99975)) (node (lf 46485129) (lf 32538670) (lf 46485129) (lf 46485129)) (node (lf 5733016363415923758) (lf 14311925749768) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 120483) (lf 8598063384919060) (lf 120483) (lf 120483))) (node (node (lf 44906123) (lf 197999) (lf 44906123) (lf 44906123)) (node (lf 8316454742348964) (lf 14593526114362) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14320680929416) (lf 12251138890764) (lf 14320680929416) (lf 14320680929416)) (node (lf 32408717997) (lf 16795511613520) (lf 32408717997) (lf 32408717997))) (node (node (lf 7400970914441363) (lf 19352551440) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664330277) (lf 16521160089684) (lf 7664330277) (lf 7664330277)) (node (lf 13040390673) (lf 23649607692) (lf 13040390673) (lf 13040390673)) (node (lf 6705727369733253172) (lf 12116935335974) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 49627803) (lf 12528183700510) (lf 49627803) (lf 49627803)) (node (lf 8202774059) (lf 15349182394404) (lf 8202774059) (lf 8202774059)) (node (lf 31769177) (lf 6486175604827150) (lf 31769177) (lf 31769177)) (node (lf 31769153) (lf 6697698719199280) (lf 31769153) (lf 31769153)))) (node (node (node (lf 39129733) (lf 219457) (lf 39129733) (lf 39129733)) (node (lf 7931188747) (lf 25198644) (lf 7931188747) (lf 7931188747)) (node (lf 17070641) (lf 12116138418184) (lf 17070641) (lf 17070641)) (node (lf 62245541) (lf 16789606033444) (lf 62245541) (lf 62245541))) (node (node (lf 10615529999) (lf 14041878648867) (lf 10615529999) (lf 10615529999)) (node (lf 6319525391) (lf 16520084232256) (lf 6319525391) (lf 6319525391)) (node (lf 14651005509) (lf 22322105356) (lf 14651005509) (lf 14651005509)) (node (lf 34288819943) (lf 8385584908751908) (lf 34288819943) (lf 34288819943))) (node (node (lf 14588969297028) (lf 16512033284112) (lf 14588969297028) (lf 14588969297028)) (node (lf 15719492133) (lf 14521856968712) (lf 15719492133) (lf 15719492133)) (node (lf 16520779501712) (lf 13494268229644) (lf 16520779501712) (lf 16520779501712)) (node (lf 64868023) (lf 8598065800838182) (lf 64868023) (lf 64868023))) (node (node (lf 10069198377856014) (lf 14177443814430) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 33738815155) (lf 14525087119402) (lf 33738815155) (lf 33738815155)) (node (lf 63003) (lf 11291507836948) (lf 63003) (lf 63003)) (node (lf 208137) (lf 8598479459878960) (lf 208137) (lf 208137)))) (node (node (node (lf 52240007) (lf 221519) (lf 52240007) (lf 52240007)) (node (lf 88621) (lf 12806267106358) (lf 88621) (lf 88621)) (node (lf 30791801541) (lf 6204150064894984) (lf 30791801541) (lf 30791801541)) (node (lf 16270021193) (lf 12255731147824) (lf 16270021193) (lf 16270021193))) (node (node (lf 2285640201) (lf 51181632) (lf 2285640201) (lf 2285640201)) (node (lf 10700453750265872) (lf 32244817984) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 16247379040964) (lf 12666410125324) (lf 16247379040964) (lf 16247379040964)) (node (lf 15195230801) (lf 8597240898675748) (lf 15195230801) (lf 15195230801))) (node (node (lf 7656974857) (lf 12527377345560) (lf 7656974857) (lf 7656974857)) (node (lf 25684176551) (lf 28368203788) (lf 25684176551) (lf 25684176551)) (node (lf 32940337813) (lf 5780426573490190) (lf 32940337813) (lf 32940337813)) (node (lf 32827965) (lf 7330604299346986) (lf 32827965) (lf 32827965))) (node (node (lf 18979) (lf 16515789252652) (lf 18979) (lf 18979)) (node (lf 16793237045) (lf 28366655538) (lf 16793237045) (lf 16793237045)) (node (lf 113245) (lf 6696320571557908) (lf 113245) (lf 113245)) (node (lf 211225) (lf 14317569220658) (lf 211225) (lf 211225)))) (node (node (node (lf 27017941639) (lf 197987) (lf 27017941639) (lf 27017941639)) (node (lf 14642600461) (lf 24459132982) (lf 14642600461) (lf 14642600461)) (node (lf 8106588688450694) (lf 7331286930716680) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772939) (lf 13081438616632) (lf 62772939) (lf 62772939))) (node (node (lf 28097979023) (lf 7189451003418640) (lf 28097979023) (lf 28097979023)) (node (lf 7933290003) (lf 14183617829964) (lf 7933290003) (lf 7933290003)) (node (lf 8389164252632206) (lf 16789862894604) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408969392) (lf 8598065532402724) (lf 32408969392) (lf 32408969392))) (node (node (lf 7610840062175368) (lf 20433649688) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 7664855577) (lf 28358791188) (lf 7664855577) (lf 7664855577)) (node (lf 126681) (lf 6274107298039822) (lf 126681) (lf 126681)) (node (lf 33356385) (lf 13491861751850) (lf 33356385) (lf 33356385))) (node (node (lf 60115589) (lf 23118004268) (lf 60115589) (lf 60115589)) (node (lf 8740697647) (lf 29980414014) (lf 8740697647) (lf 8740697647)) (node (lf 114335) (lf 8315626333429780) (lf 114335) (lf 114335)) (node (lf 200999) (lf 8598480533620792) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 9735) (lf 197931) (lf 16379960414264) (lf 9735)) (node (lf 10351220965000198) (lf 12806265531438) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 17062723127) (lf 16246171031632) (lf 17062723127) (lf 17062723127)) (node (lf 58983) (lf 7330601346556948) (lf 58983) (lf 58983))) (node (node (lf 27017945737) (lf 199017) (lf 27017945737) (lf 27017945737)) (node (lf 23801976485) (lf 14043757707322) (lf 23801976485) (lf 23801976485)) (node (lf 14112033289) (lf 7331836686534664) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 16792290388024) (lf 121453) (lf 121453))) (node (node (lf 14317311564936) (lf 19344156688) (lf 14317311564936) (lf 14317311564936)) (node (lf 5516420955310408722) (lf 27411923020) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 13040393805) (lf 13079533868044) (lf 13040393805) (lf 13040393805)) (node (lf 65923827) (lf 8601364067310628) (lf 65923827) (lf 65923827))) (node (node (lf 15482395) (lf 12528165346334) (lf 15482395) (lf 15482395)) (node (lf 8739121689) (lf 29975199786) (lf 8739121689) (lf 8739121689)) (node (lf 126687) (lf 6485350971100174) (lf 126687) (lf 126687)) (node (lf 33350241) (lf 16240641888298) (lf 33350241) (lf 33350241)))) (node (node (node (lf 68101) (lf 198969) (lf 16795500073040) (lf 68101)) (node (lf 48587401) (lf 31506478) (lf 48587401) (lf 48587401)) (node (lf 25684438174) (lf 6272594664233992) (lf 25684438174) (lf 25684438174)) (node (lf 28627557) (lf 11704364717092) (lf 28627557) (lf 28627557))) (node (node (lf 9432437527680004) (lf 200053) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 6589011495) (lf 17479744679994) (lf 6589011495) (lf 6589011495)) (node (lf 20748875) (lf 16786641656844) (lf 20748875) (lf 20748875)) (node (lf 8460567284127916) (lf 6274247689784356) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 7120103941) (lf 13763247902736) (lf 7120103941) (lf 7120103941)) (node (lf 15719492147) (lf 32243769440) (lf 15719492147) (lf 15719492147)) (node (lf 32401366733) (lf 23918044172) (lf 32401366733) (lf 32401366733)) (node (lf 32946899156) (lf 8386134933005350) (lf 32946899156) (lf 32946899156))) (node (node (lf 58030741) (lf 14039999610910) (lf 58030741) (lf 58030741)) (node (lf 5660817894048289818) (lf 16383598451748) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994505) (lf 12663469928462) (lf 56994505) (lf 56994505)) (node (lf 201607) (lf 6697973597108272) (lf 201607) (lf 201607)))) (node (node (node (lf 51726981) (lf 202053) (lf 51726981) (lf 51726981)) (node (lf 5372024290913567754) (lf 14595931543604) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101059) (lf 14315161690120) (lf 101059) (lf 101059)) (node (lf 118375) (lf 16240118650918) (lf 118375) (lf 118375))) (node (node (lf 27821153931) (lf 27431573556) (lf 27821153931) (lf 27821153931)) (node (lf 8468057615) (lf 27681397824) (lf 8468057615) (lf 8468057615)) (node (lf 5984586550283113540) (lf 25274906636) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17487022118118) (lf 6908253586874404) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 14433815) (lf 20426284056) (lf 14433815) (lf 14433815)) (node (lf 7664854567) (lf 14527762571272) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 16792815695884) (lf 109267) (lf 109267)) (node (lf 31773241) (lf 16789862928422) (lf 31773241) (lf 31773241))) (node (node (lf 25677346447) (lf 21237907486) (lf 25677346447) (lf 25677346447)) (node (lf 6697975103968410) (lf 16246161070122) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113307) (lf 13490531108884) (lf 113307) (lf 113307)) (node (lf 208141) (lf 8601228238968880) (lf 208141) (lf 208141)))) (node (node (node (lf 3359904263) (lf 210263) (lf 3359904263) (lf 3359904263)) (node (lf 8199099941) (lf 24459116598) (lf 8199099941) (lf 8199099941)) (node (lf 8036632260609156) (lf 8596687384761352) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 12674635349150792) (lf 14317315465264) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 10884489743) (lf 42793080) (lf 10884489743) (lf 10884489743)) (node (lf 10703754299201552) (lf 14045642004552) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 6020685853485732878) (lf 16239836547084) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29676081) (lf 8597653215539236) (lf 29676081) (lf 29676081))) (node (node (lf 21649239689) (lf 20426293272) (lf 21649239689) (lf 21649239689)) (node (lf 25683650199) (lf 31730751500) (lf 25683650199) (lf 25683650199)) (node (lf 7755433910044820) (lf 11703823127566) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 130687) (lf 6908804147998762) (lf 130687) (lf 130687))) (node (node (lf 85667) (lf 23110647852) (lf 85667) (lf 85667)) (node (lf 16793233965) (lf 14526164535352) (lf 16793233965) (lf 16793233965)) (node (lf 32815701) (lf 7329776712829972) (lf 32815701) (lf 32815701)) (node (lf 215327) (lf 16791473541170) (lf 215327) (lf 215327))))) (node (node (node (node (lf 69253) (lf 198961) (lf 8386962519522364) (lf 69253)) (node (lf 60640903) (lf 17479744648238) (lf 60640903) (lf 60640903)) (node (lf 8471211567) (lf 16386966215788) (lf 8471211567) (lf 8471211567)) (node (lf 120549) (lf 6908801195208724) (lf 120549) (lf 120549))) (node (node (lf 71179) (lf 207209) (lf 71179) (lf 71179)) (node (lf 31855040165) (lf 24995987514) (lf 31855040165) (lf 31855040165)) (node (lf 27030030985) (lf 8599298724896776) (lf 27030030985) (lf 27030030985)) (node (lf 6561189211801688108) (lf 16243071440956) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 75283) (lf 19359885328) (lf 75283) (lf 75283)) (node (lf 32664020627) (lf 27680358478) (lf 32664020627) (lf 32664020627)) (node (lf 13040393745) (lf 16240641856524) (lf 13040393745) (lf 13040393745)) (node (lf 125557) (lf 6626366559638566) (lf 125557) (lf 125557))) (node (node (lf 95899) (lf 21238930462) (lf 95899) (lf 95899)) (node (lf 10981929802819608) (lf 32804520052) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 126615) (lf 6626363338413070) (lf 126615) (lf 126615)) (node (lf 32830049) (lf 6486180168229936) (lf 32830049) (lf 32830049)))) (node (node (node (lf 18092549) (lf 198973) (lf 18092549) (lf 18092549)) (node (lf 24739661960) (lf 32567342) (lf 24739661960) (lf 24739661960)) (node (lf 8740698681) (lf 11015016163336) (lf 8740698681) (lf 8740698681)) (node (lf 28625477) (lf 12941315307556) (lf 28625477) (lf 28625477))) (node (node (lf 9434640309031940) (lf 215971) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8468586023) (lf 26868748352) (lf 8468586023) (lf 8468586023)) (node (lf 53843595) (lf 12114504722444) (lf 53843595) (lf 53843595)) (node (lf 122479) (lf 6204153822991396) (lf 122479) (lf 122479))) (node (node (lf 9716666117399556) (lf 14175572106256) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8202250789) (lf 34124394592) (lf 8202250789) (lf 8202250789)) (node (lf 32401365705) (lf 12943973445644) (lf 32401365705) (lf 32401365705)) (node (lf 31780407) (lf 8597653483974694) (lf 31780407) (lf 31780407))) (node (node (lf 29577265306) (lf 21237891102) (lf 29577265306) (lf 29577265306)) (node (lf 33738816187) (lf 14525086070822) (lf 33738816187) (lf 33738816187)) (node (lf 47691) (lf 7331287736023054) (lf 47691) (lf 47691)) (node (lf 207763) (lf 8316454725253168) (lf 207763) (lf 207763)))) (node (node (node (lf 10228231) (lf 206151) (lf 10228231) (lf 10228231)) (node (lf 31586604683) (lf 16521157978164) (lf 31586604683) (lf 31586604683)) (node (lf 11428729413) (lf 6274106492733448) (lf 11428729413) (lf 11428729413)) (node (lf 27577895) (lf 12667242704938) (lf 27577895) (lf 27577895))) (node (node (lf 10877042234502) (lf 42778688) (lf 10877042234502) (lf 10877042234502)) (node (lf 90673) (lf 28486707264) (lf 90673) (lf 90673)) (node (lf 31864494789) (lf 41996300) (lf 31864494789) (lf 31864494789)) (node (lf 15195757161) (lf 8597103459721252) (lf 15195757161) (lf 15195757161))) (node (node (lf 48050839) (lf 14039194298392) (lf 48050839) (lf 48050839)) (node (lf 5588619561984091174) (lf 28362950668) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 109141) (lf 16244131530764) (lf 109141) (lf 109141)) (node (lf 66975475) (lf 6486041923969066) (lf 66975475) (lf 66975475))) (node (node (lf 7824008820896910) (lf 12530044394540) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8809037429298330) (lf 14525088692272) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108235) (lf 16789066016788) (lf 108235) (lf 108235)) (node (lf 216337) (lf 12668301766706) (lf 216337) (lf 216337)))) (node (node (node (lf 9293625257364484) (lf 207763) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14645746219) (lf 13768348176438) (lf 14645746219) (lf 14645746219)) (node (lf 5876288089845695494) (lf 7330599735944200) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28628523) (lf 16791216646192) (lf 28628523) (lf 28628523))) (node (node (lf 10884489737) (lf 8454714018508816) (lf 10884489737) (lf 10884489737)) (node (lf 63267473) (lf 14183080959048) (lf 63267473) (lf 63267473)) (node (lf 28105870991) (lf 12254360128524) (lf 28105870991) (lf 28105870991)) (node (lf 32409246385) (lf 12941300627492) (lf 32409246385) (lf 32409246385))) (node (node (lf 29167530645) (lf 7191376222523416) (lf 29167530645) (lf 29167530645)) (node (lf 33201942183) (lf 16246153730062) (lf 33201942183) (lf 33201942183)) (node (lf 45591) (lf 12940773718030) (lf 45591) (lf 45591)) (node (lf 34290392767) (lf 6697972791801898) (lf 34290392767) (lf 34290392767))) (node (node (lf 10277415978025988) (lf 7191378906877996) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 11126791401141292) (lf 16797531170872) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 113357) (lf 6485626654315540) (lf 113357) (lf 113357)) (node (lf 198949) (lf 12943984982072) (lf 198949) (lf 198949))))) (node (node (node (node (lf 71303) (lf 199987) (lf 8317830725410876) (lf 71303)) (node (lf 48582309) (lf 25198638) (lf 48582309) (lf 48582309)) (node (lf 17062196767) (lf 12112894105608) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 6909076073117716) (lf 124647) (lf 124647))) (node (node (lf 40705675) (lf 203117) (lf 40705675) (lf 40705675)) (node (lf 31859237549) (lf 7473130642643002) (lf 31859237549) (lf 31859237549)) (node (lf 29180138121) (lf 11289062546444) (lf 29180138121) (lf 29180138121)) (node (lf 32408721101) (lf 26348671044) (lf 32408721101) (lf 32408721101))) (node (node (lf 47000211) (lf 14038120562704) (lf 47000211) (lf 47000211)) (node (lf 16655124874386) (lf 28485664852) (lf 16655124874386) (lf 16655124874386)) (node (lf 13040392721) (lf 12942899699724) (lf 13040392721) (lf 13040392721)) (node (lf 16271059509) (lf 6274935152992294) (lf 16271059509) (lf 16271059509))) (node (node (lf 49100435) (lf 21238933534) (lf 49100435) (lf 49100435)) (node (lf 95803) (lf 14523743364132) (lf 95803) (lf 95803)) (node (lf 31765077) (lf 6626775655276558) (lf 31765077) (lf 31765077)) (node (lf 32817729) (lf 8386136275182640) (lf 32817729) (lf 32817729)))) (node (node (node (lf 9710085) (lf 209815) (lf 9710085) (lf 9710085)) (node (lf 7931189803) (lf 24459111476) (lf 7931189803) (lf 7931189803)) (node (lf 17071673) (lf 8595175556261896) (lf 17071673) (lf 17071673)) (node (lf 26511909) (lf 22053703716) (lf 26511909) (lf 26511909))) (node (node (lf 6312697351) (lf 213919) (lf 6312697351) (lf 6312697351)) (node (lf 14914708015) (lf 14183613110336) (lf 14914708015) (lf 14914708015)) (node (lf 8247326714725514) (lf 16237689055244) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6597218146260130862) (lf 6696735035905060) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 55915157) (lf 16512031178768) (lf 55915157) (lf 55915157)) (node (lf 15718443557) (lf 34124396664) (lf 15718443557) (lf 15718443557)) (node (lf 16520780028104) (lf 16242520911884) (lf 16520780028104) (lf 16520780028104)) (node (lf 64874167) (lf 12941569062950) (lf 64874167) (lf 64874167))) (node (node (lf 10069194215795726) (lf 14040004859934) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25416259227) (lf 14523476500522) (lf 25416259227) (lf 25416259227)) (node (lf 42523) (lf 8598062579612686) (lf 42523) (lf 42523)) (node (lf 200969) (lf 8598067143015472) (lf 200969) (lf 200969)))) (node (node (node (lf 52236935) (lf 210255) (lf 52236935) (lf 52236935)) (node (lf 16103487915146) (lf 32243769396) (lf 16103487915146) (lf 16103487915146)) (node (lf 28642218693) (lf 8596275067897864) (lf 28642218693) (lf 28642218693)) (node (lf 64868007) (lf 22859010090) (lf 64868007) (lf 64868007))) (node (node (lf 14177456430726) (lf 32538659) (lf 14177456430726) (lf 14177456430726)) (node (lf 8737021457) (lf 32555072) (lf 8737021457) (lf 8737021457)) (node (lf 16245767640260) (lf 11704333781004) (lf 16245767640260) (lf 16245767640260)) (node (lf 15195755057) (lf 7330603494040612) (lf 15195755057) (lf 15195755057))) (node (node (lf 48053911) (lf 7049401782529048) (lf 48053911) (lf 48053911)) (node (lf 24878343847) (lf 28366102540) (lf 24878343847) (lf 24878343847)) (node (lf 6128983214411523092) (lf 32779587596) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65918651) (lf 8315629286219818) (lf 65918651) (lf 65918651))) (node (node (lf 42286737) (lf 12804923353132) (lf 42286737) (lf 42286737)) (node (lf 8740173357) (lf 15349186064434) (lf 8740173357) (lf 8740173357)) (node (lf 104091) (lf 6274108103346196) (lf 104091) (lf 104091)) (node (lf 199957) (lf 8597929972496434) (lf 199957) (lf 199957)))) (node (node (node (lf 38081159) (lf 217441) (lf 38081159) (lf 38081159)) (node (lf 14642600485) (lf 14180665039926) (lf 14642600485) (lf 14642600485)) (node (lf 60661447) (lf 8316174478635016) (lf 60661447) (lf 60661447)) (node (lf 62248651) (lf 16241729263666) (lf 62248651) (lf 62248651))) (node (node (lf 28089589385) (lf 10877029858320) (lf 28089589385) (lf 28089589385)) (node (lf 7395894803) (lf 16519549476936) (lf 7395894803) (lf 7395894803)) (node (lf 32132402831) (lf 22307425292) (lf 32132402831) (lf 32132402831)) (node (lf 32408983728) (lf 6909215659555876) (lf 32408983728) (lf 32408983728))) (node (node (lf 29167530633) (lf 14588955371544) (lf 29167530633) (lf 29167530633)) (node (lf 8668436843023510) (lf 14523470733332) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111315) (lf 21512114190) (lf 111315) (lf 111315)) (node (lf 17556546632894) (lf 8316453919946794) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 5263726381305709572) (lf 14041890199596) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 49640620) (lf 16246165788732) (lf 49640620) (lf 49640620)) (node (lf 48671) (lf 6486038971179028) (lf 48671) (lf 48671)) (node (lf 207141) (lf 7331430812122168) (lf 207141) (lf 207141))))) (node (node (node (node (lf 75403) (lf 210231) (lf 16380497285180) (lf 75403)) (node (lf 48582281) (lf 34124365870) (lf 48582281) (lf 48582281)) (node (lf 25684700831) (lf 16236078438408) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 8598475701782548) (lf 124611) (lf 124611))) (node (node (lf 53302923) (lf 205711) (lf 53302923) (lf 53302923)) (node (lf 16241464267940) (lf 24996003898) (lf 16241464267940) (lf 16241464267940)) (node (lf 14870436743304) (lf 12663457324044) (lf 14870436743304) (lf 14870436743304)) (node (lf 32408705709) (lf 31717382248) (lf 32408705709) (lf 32408705709))) (node (node (lf 76309) (lf 16512031162384) (lf 76309) (lf 76309)) (node (lf 7664330261) (lf 16521161138260) (lf 7664330261) (lf 7664330261)) (node (lf 15187874321) (lf 16241447165964) (lf 15187874321) (lf 15187874321)) (node (lf 32946899156) (lf 8315628749348902) (lf 32946899156) (lf 32946899156))) (node (node (lf 49624725) (lf 12803045880862) (lf 49624725) (lf 49624725)) (node (lf 8471209515) (lf 14525085546532) (lf 8471209515) (lf 8471209515)) (node (lf 25473561) (lf 8386131711779854) (lf 25473561) (lf 25473561)) (node (lf 29672001) (lf 6908804953305136) (lf 29672001) (lf 29672001)))) (node (node (node (lf 43324037) (lf 220481) (lf 43324037) (lf 43324037)) (node (lf 14376787499) (lf 32241647668) (lf 14376787499) (lf 14376787499)) (node (lf 17068593) (lf 12253577372680) (lf 17068593) (lf 17068593)) (node (lf 64342725) (lf 11704633152550) (lf 64342725) (lf 64342725))) (node (node (lf 10615537167) (lf 14041901471788) (lf 10615537167) (lf 10615537167)) (node (lf 14910510631) (lf 27411912768) (lf 14910510631) (lf 14910510631)) (node (lf 10891856397) (lf 22858978316) (lf 10891856397) (lf 10891856397)) (node (lf 32409243343) (lf 8596691142857764) (lf 32409243343) (lf 32409243343))) (node (node (lf 77335) (lf 16512034332688) (lf 77335) (lf 77335)) (node (lf 15719492117) (lf 14522662278152) (lf 15719492117) (lf 15719492117)) (node (lf 108115) (lf 14318905096204) (lf 108115) (lf 108115)) (node (lf 31780469) (lf 13491324880934) (lf 31780469) (lf 31780469))) (node (node (lf 5155429569463331854) (lf 14177451154462) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684694683) (lf 14525355555882) (lf 25684694683) (lf 25684694683)) (node (lf 6237280849675981850) (lf 11703824700436) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198925) (lf 14317300785200) (lf 198925) (lf 198925)))) (node (node (node (lf 43855495) (lf 206161) (lf 43855495) (lf 43855495)) (node (lf 6588487205) (lf 12806282834998) (lf 6588487205) (lf 6588487205)) (node (lf 28642216581) (lf 6485625043702792) (lf 28642216581) (lf 28642216581)) (node (lf 6489413298765219912) (lf 12668048011312) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 6581132813) (lf 42791008) (lf 6581132813) (lf 6581132813)) (node (lf 10703754299202604) (lf 17486992433216) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 106063) (lf 12941289080844) (lf 106063) (lf 106063)) (node (lf 15195230769) (lf 6627328363884580) (lf 15195230769) (lf 15195230769))) (node (node (lf 9857674860046344) (lf 12527378394136) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25684176535) (lf 28369254412) (lf 25684176535) (lf 25684176535)) (node (lf 32941386437) (lf 6202639041701902) (lf 32941386437) (lf 32941386437)) (node (lf 32823869) (lf 12254911161386) (lf 32823869) (lf 32823869))) (node (node (lf 20003) (lf 23116933164) (lf 20003) (lf 20003)) (node (lf 16793237037) (lf 16246163167282) (lf 16793237037) (lf 16793237037)) (node (lf 25475669) (lf 7329639273875476) (lf 25475669) (lf 25475669)) (node (lf 213273) (lf 8317829383233586) (lf 213273) (lf 213273)))) (node (node (node (lf 52761223) (lf 200035) (lf 52761223) (lf 52761223)) (node (lf 8199096845) (lf 24460181558) (lf 8199096845) (lf 8199096845)) (node (lf 102985) (lf 12937542531080) (lf 102985) (lf 102985)) (node (lf 62772907) (lf 13493755480120) (lf 62772907) (lf 62772907))) (node (node (lf 23798817417) (lf 19344153616) (lf 23798817417) (lf 23798817417)) (node (lf 15449482771) (lf 14595934693452) (lf 15449482771) (lf 15449482771)) (node (lf 8389164252630158) (lf 12117457523724) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408445104) (lf 8317827504185380) (lf 32408445104) (lf 32408445104))) (node (node (lf 7612490269928596) (lf 20433661976) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 16255315509) (lf 16246155302932) (lf 16255315509) (lf 16255315509)) (node (lf 111255) (lf 6625951021549582) (lf 111255) (lf 111255)) (node (lf 33356353) (lf 8317003675764778) (lf 33356353) (lf 33356353))) (node (node (lf 15691169481860) (lf 23118016556) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697631) (lf 14527778299972) (lf 8740697631) (lf 8740697631)) (node (lf 12391577405141072) (lf 8597101312237588) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 202023) (lf 14318374527032) (lf 202023) (lf 202023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3538db66454d4f3668c7a3538ce636a99191f6c9ba61a89721f6990e221807222a47db366806211083ca3218db664587da30c8d49452ca9e2a8990e3ebc88e0238c862334d13018844263a8e8a31489ba61a83ca4448f4e4538d1238e47db63e868660ea0fa1f687e61cb84da18c98c600f8cf212c494726e986a01883ca2518d132a88d11251d8b201883ca2518d13643808e32183fd251d912327844263a8e8a31483be26e986a01c8d123668cc244391123d18f4e3fd8fae251800e0974d1326e986a01c9912327806211098ea3a283be3448f463fd8946028985645f988d344c8863149086443914a22a8cc238e897234493f335499154f1d162403530b018844263a868e0ef8e0626e986a088860a40b8f4e3fe902a3d1910e6448c523a28c9e2518cc2028988e366985645fc1f217849bb01883ca02189ba6458c7a0ff49bb60e8d0e021806211083ca26e98c60ffa13e3218c8264389ae262991e63a99123a294913e2c02e12b49bb1388d0e021806211098ea0f283fe3218c82644990e647898a3a293ee26bc9ba2e189ad018c3ca12e852a149850e64598fa60e98c6337812645f930a643888e321842a11098b263a9912327806261a93c64fc88ce1ec8f894fccc4e2238a9e2b1991e3b186663a28e3a45391523d38f52444912e3328d2623f89722324f8b2238f8a23453c70f0821e08b98de1ce868e1239016456863640c86013e2c04a2f78abf25789b11ecc03223a827a2d58941018d91231398ea2238cde60e98fa12e823e01886624f193f263787b225c88ca2348b4e2af894223a8f5f82c83611ecce120498cde0f0815e3df8f8a3d18f5e40391321238d261cb87b218b8e4e51c82362f583614fcd91e3b1986a018812633784ba5a393f2349815e856d13284bd0de3e253f3223897223288d24f9cb4e4f2cbda2b453c7018888e04983c21ce8222123900e3d18f7e3ea815e09789722a788d1423cf86456908d4c2d83a01a852a645898a149850e631812612e83ca10a85d262c9912327930a3d1a1314c2d91660e8c5e221812633783c263e8ff640390fa843848a1238c1661585761cb873a380990a637862e00c803e08b8236067838a0d4517f0498cde0f084ba0f28026013808e021990e61a8886317898a0578f7e3e18f463d4900e423848e22a872e1ce8aa2637991e45ece1218b4d6304984e2057459b4e9917e15f859663198561668132129459b33f991a33c99163418cd65a484a24e9859a4f298b284b8592635990a1d5877663e98de45e93c6210930a4fc80ba35889f24f9517b45e868e63a844262a991231886463678d1e0f8912e4fad15a3f9530b20f930a06753cb33f8d064e9859a128991a33c99163358c2a45f80b6109a15a642856e635842a62a99123188d9e3248d1e4fa91261778f4606993ca44e89be2058d65856c0b61d586ba20f98fa63a93ca0678872635930b07c988d166d91a5a4985627e859a4f9990a358817e4fc88464c26157318806e0fb61534ed917e18f865263a98aa84f98d610ba12d853cd0604f84b1851ce121d8862d84fe13e61aa14611098e9852c76263e6147198863e19c98fa637991e1d8a1433208e1218b80260ff613f02183fe1108c2232098ea647866619098fa637876208b862d84ec13245f83fe30784ad84dc12684c8f463fd900e10284821a185ea1cb862263761333df815d84bd8b245f859e4e9a12b62b8562159a127615991a04ca12333f84ad847cc4a31e99163378dbe121a11b347900e4589125845c75247ec622189802630883fd356d83a167985608381be47e4d533548c1e3566113262957d843c3c2028857a103610b05d9589841d1763f160f783d95b906ac1aa00b81ad840ce1239260ff62a98fa19d986983ed8fa21d98e983dcf1a3bd8f2256f5267486926638c928183bce8283b60f30278c9e10360ef36d8eb659960eb372891257b60e70c6a0e304f8bb5837c1362ed60db04c8cf212d60d732a8ce636560d3176821162bd8b2635854e631586f064a0cd618d86261b865262b5863196865661860cf0c48395828cbf282860cb1dd863230c84b5831c3d61dd862e30c84a93aaceae3aa8c45830e07e0e9a0bf0c9804982ec8e623a8425251cc9e104493b2518af624e4cfb2238ac631f88d133dccfa33d8bb582dcb560c060b30c5831a01260af2d5830582ad0e6334d16e4314ccf3348c0233360a72fd8b223b58bb5828c8e227f609f3a98ee9826cea6385862d825ccfe12d60932fb8b4a0a0871a0dea08f0b1a08b3f191763ee608739d8855820c4a612b831e340830b3418bb50bdc30a2bf82f51e4c76e04e84b11e3c7922ec878d346ccde3464d6f3248ce235b607f0a883220e9607b0ca839981dc6f61fda07317a86a181bcb162be811624f546f04282f94aec3120e647034ae870253386fa52052bb4b492ba1bd92a51c0c70e1c0946d81ad91a6458da6635606730e8c1e818c0860ff605f0f085861cd8485816c22e18a60570ee83e5) (ReplayFast.packedGroup 6 0x63583ca1f7990a83198ea10b98b21598562646985633f813212d84ae1d5851e852d8fa64498d66458dbe21e991663e8dfe3af95b9831c3ca18d863e19098fa61a991e1468d8f0218c820ff4ca72ae8ac62c8893a23dc89202e89ee32988f91f7c06263583ca15b855e15a991a62c985633f842e04c98ea12b863614698f900ac06263583ca00a986a021822e23da0660ff8c2231e8c82816862e64499166478dbe363a14a1f7a16212ba0c604c990a15a9855852c4ca13d906385298c51f7c5be40790223d18f4e403906285998c61d898fa3b187dd859ccde1214d8f00a986a0f2808623d83fe308a05a1a18c82647822e18b80626358d8e63e87621d498c6642930a21a98e9363c66621898ea1aa990923dc02a61a88f636398ea455868662382da1ca4d8f859802a61a83ca363a05a384991e19987ea63e4d8f85983f61858d8e14c98fa199a147390991d41accea33b8bb5363c8f6631806285889ba4038f46407a16612e98d66458d8e63e87528514d8f64584ba01898d621c8dc616f49bb01889ba635483b408906a16f883a3668dbe36b8ece645991a3398d8d858d8c685898d5859c8f663184ba00a986a08b806263583ca45e8622647868645598ea19998fa14c983a6458126337848e40390123d18f4e4078ffa845a16362b85521b29909845d8ea08b83ca18b8e1630f86220218062635a116857c6ca851d9126428dbe21a85bd845c6865a3969262c840602580a2012985604d812e460c34e2ed515745598c523dc02a61a822e01898d60f2851a14798fa64588f645e862264786663b198ea1aa990a218952123dc51e645851a63e83f612e822e021806263583ca1dd878a1e18496126990a21888f630f8e12012991e025866663a842e62c99121578c9e36f840e16f8ac33fd916240748f701898d663e990a2189916108991e1998ec663a842e62c855e50e44230f2a05a642822e021968e5a488f610888962ed8ac23934423311804a1089181461d83a645888e64389ae2629185460cc460128e7a0ac86e923dc3ca816822e0218062635968e5a4842e1ac86b61c998b209e855e2ae91822c88c4623d804900ac02a631a12614683f663e867e845613f00f849618b61270f2a1263078c22320991e19f98fa1d8862e00f84b1849c3ca0ff8022009a12618b8c3212c612708f87621e198fa19f991e8408bda0d8402b01898d600aa11f131983900ac02a1a1a12684c991e19c98ea644846a018842e62b98b2635a13e31e8c868479916643898a60e613f32783ca0ff8026013808e18a983a6438c3284d89722628d5664561330f28c8238483fe0098629849c46a01898d612e83f684998ea10b98b262b9912327a1326458cde3138dbe121900e3d1910e4498cc23468e2a845613312e8062635853263e983a166900e3d1901e3738d4f21e85bd00ac46a01898d600aa12635398e9849c3f619ca11764793f33848e414edd8d662b8dc621f85bd00ad30a63a866219c98fa00a991d4c2c46a455c0626358d4f10b98b262b9912327840a3fe8f4e40489bb60e859b04984c6120402b01898d60f28c8238483fe009802a013808e45e983a643875204984c66428552120900e4048f463d3901e3fe859a62c842e63a991221a85be84c8d9a36f89724fc459b1028c8e328a132311991a2628ce664540630f2806211098ea26e986a166863e84f866219c98de63198fa647842a38483c232098b264483fe327802645e862a60e872e1d4868664290921029156251cffa1f6d166404459b10a89ba61a806211098ea0f298b20ef87da6478c82251990a1a4859a63e83fe0088026644983a3278d4e424840a3fe8f4e404902e45598c645fa146637517f0888601455c1261248cd63388cde64699163778d49424c57642498c5353c72e45e98de1cf84a6631459b01898b235398c61f6991e16680621f6991e32091530f280220ff50373d59035166c3ca32084ae33c8599424c592163a125353c44263a8946642885e62c83be15d873660e812613687d212093c641749471f6991e01889466458d4e63e909263184de454808e60e990e26b898a4ed51531f6991e3208062452c3ca0ff50931f6991e2518d4e63e8c8262c80620f2859b0ff99160f2802202384ae60e990e26b8cfe262850a1669919353d91632080620f283fe008808e60e990e26b898a4ed84e2631875612949471f6991e32098b20ef89ba61a806211098ea0f2894663e83fe1fb801e008872e1d5875264498c66378c9e088868e180902e3d38ffa843988e615838a07c819d251c9461f6991e32080620f2968e5a48d4e6318cf212a84ae1df878204f8bb638ecbde3554d4f1369839251c4421e9a0fa01893b11f6d8b22519912018930a637868611098ea1a4990a34498fa3ae806211098ea4c298de1a1869264287da344c3ca84547db11098ea3a28c5226e986a3278d1233288fe4528e3a4558f5642491523d49066330930a63787da353514f223808e32188c9353c062)) (q (ReplayFast.packedGroup 6 0x4998394edc3c23fd900e103800a1224f834598f81417c59a63183c240b89ba122873a33798fa14c99153ffd0163ffa10d1f4d05e1f44d5b166806262b8d593d0cf420064d5b40b80124e6459b166902e00480620f28d5a12b8cf233fa06a4ed4d5b166902e356518f60e9916223990e26b898a46360c70ef868e1814d5b0088d593d2cf4a0066063384991d55ec38a62353bb393991d4edcdf24ee530b33c84ad47ed14e64351576458ec61f8502f01898d640b991613e983944dcd022ed51032b085c940bd02e60e50ff2218c662a888a940bc4ba01898d60f284c66318cf285b84ad3d9c3ca81849a326889962ed4d8f4589029353c8d26434ca702e8b211f7c88e23445f70308b210feccde0f0812626283f9126d16640843ff04ca0950fee11a12240130fe80121cb83ca12683fe63a8d8e63785f664786721f745f70f2a1410ffc49a0fe80121cb83ca17d8c820ff8026021917a61a98de192873f1fb98f917dc49a0fe80120f2991e17d98de1cf98fa329867e6318d4e61a45f76448c5210b98b2327849a0fe801201883ca17d85ea196986a02183fe31e8c86645990e2218d4e63198ae337840a3058ffa45990fd353e06602183fa004872e0f284b285b8d591f7d86a021822e0ff8c2218b473f12683fa004872e1fb46970f291f9126c3fa004872e01898d60f284ba1a598c61cf98de12698ea10b98b262b99123278ca663e853260e99160498cde3138dbe1f7848a1a1900e1898f46384910e449991e3308e2a3464ca71cb873664286aa1898622384822e647867e61a449b1cf98de0fe80121cb83ca126991614c98fa198866661a991e251c22e45e449b1bc873e637869663184ba0fe80121cb80620f28cde12698fa60e8126251991e19c986a08b8622858848a40390123d18f4e4078ffa84549471a598c612e873e637983a0498cde0fe80121cb806263583ca3848626858848a4038f46407a15e4ed473f1a598c612e83fa00485ea1ce98fa14c983a645812633787de63a8642647863e61a83fa12e869600485ea631873a63e983a04985326458cde1f798ea1cf990a0fc83f601898d60f2968e5a4a16a25199123138dbe347912644a8f463d3900e444848a155855a615991a02d8caa10986da1b78ca639399126358dfe30f991636f887e3a3957a33389ae23f88cd251d8c633798ae122900e3d1901e4ed47df631806210b98b262b9912327840a25184891a5c3f212e83fa0048062635851e146991663e983a1ee849a637864a83187de19385ea61a98ea647842e85a98b26448c9e1028c4e36f900a34a860f3d99135126c3fa00487aa1cb806263583ca183822e61a867e198991e63a8e1210b862662c99121a186aa126460f0fe80121ea872e01898d60f2917a188991e1a1866663a842e1aa98b2644849b6428c9e36f855e84e85bd108d1623fd43fb01898d60f283be0f083c662c98c6637842e63a83fa0fd851a63e8662199887261a991e08b917a384849612687761e2878610843fb0ef98b210b98ea0f198de0f098c60f2a12661a808608b83fe3088c8218b991e1d8866663e402b4f1848d004c02a637a12a00498ea18d863e190a0c636398fa61a991e63184ba0fc853226e983a645900e3378f46449a16a0fe8d1e31399110fec06237198d5004c3fa004859b146851e018a149004e11e644842e62c8c9e84a802a63798c645589ba17c90123d38ffa10380121669916313a121166c42e62c9912327a12a0fe98c626e90123d38ffa103801200280024058f52440900e3d18f7e00a98de45585f20fc83f68478062635853263e983a192864e61a991e166990e33e8972057459b4078f7e3158c16335859a0578972351459b3668d4d0fee11e644842e62c8c9e84a802a637806263583ca85c8022009804e02383fa021983a643986a2218c56192865a63e991e18398c64c2859a84d85f240589722628f5264591023058cd6355460f088990e3158886327a15233c84b2355875625c990a1a5840a3fd8ffa3d18f4e421902e22a860e2a78e023926153643983a64589ae262a15185ce11e644842e62c8c9e84a802a63783ca0ff8c4a31e8c863209916643991e2218e068488d5a631613b409840a3ffcf523ff4d5b0f283fe321990e31e991601898d660e89ae262a13a35661238598cde406910b3058f66442611f01898d6848a11e631612312e991210b98b2327a12a00a98de01898d60f2a16e848991a85c83fe3078c4a31e8c8632084b2645990e64784f6336888638198fa305875643f990a3d386963fe840985ce12212e806263583fa60e84fa6458cf237e8d49848e16e12e83ca848616f12e806263583ca00883fe60e8c7a13e991584ac02a637806263583ca85b84ba36398ea10ba12a62c4d8f0f2863e190986a363991d85bc02a637806263583ca1f798c662b842e63a991218d863e19098fa61a991e0218c820ff853260e99160498c4e36f8cde123900e3d19126347a16b25c898a33e990d1f7c062) (ReplayFast.packedGroup 6 0x1aa990a0ff872e12683d61f48762631857641881ae645983a00498aa0ee990a62c857685990164568fe601983e506bc01262a83ba60e806606b940a12050630ff825b417983900ac3fe00498aa00a991609685021359061096c02a645801262a825a817991e31a83fe1cb83ba60e806644998fa1d898c63378126502848d449c01262a983a019802a645825a817991e31a83fe1cb83ba8188ec6449557b55e819d846d15a3f983e14f0cec64f047e34f18fdd00ac3fe1f8831e00a605f0f58e1218a47e309683d6385862900ac3fe12683d600498aa5a3969200a8972268990e60e8c6e01d81ae41787e147ed0de425505f00498aa13484fe41847e300498aa0ee815e47e8f8506bc11e04998c6145930900ac25a0ff872e126801262a83ba41784ba14b851663e98c660e8066049802a817848e335991206b8fe6456906684587e2818c3d600498aa19ea06218a61173518c723ae991d843c1b6053605f00498aa01990164568fe620e402b14598c660e812600498aa01984ba0ee8dde644991a06b8ce200a8fdd635c4223f741af00481ae62a51270fb8fe645690661f8505f09683d618a861f3088c32355425b0ff801262a803e096861e63e8762413461f12e83d600498aa1338502631930a645425b004822e61a83fe187821e417a0fe4499916096991e31c911b00498aa01b83ba4464fb73ed83ee4378fed096c01262a806e0ee8c6a096512708b8012417a0fe62a83ba61aa1563f9915a419912e44998f962bd0924e6512700498aa31883fe1cb991236d8ebe1f58d1a21998c61dd9909417c01262a822e61a806e0ff861e1cb849a0ee87d21d88752631990a41791261a0991e44a9916859940b40591fb4568fe60f9512b31c8e41449c01262a83ba0fb8fde458900e859991614b9399417c57610d98b11cfccde049847e4f184890ffc73e0f5801262a83ba41786861aa86ae64298b237c99123168c9e0f98fde4588ff6104840a0288576164985663183fe646511b3938a9e0978fb244f8fea1f483ed417c73e0f5801262a83ba1898622384821e08b991e61a8c6a01b8682096c3ee3fa913e3ec825a415c2b61ca504f63184d260e473f12e873e40cc01262a84fe60e502f15d87361218482302800a105502b36d8d193d5ccde3494f4723a8049234c126057456f2218aa2229449b63588d23d1872e1ab83d600498aa3d5902a1098caa644991a3168dae40b98c61d8877663e990a139856e126502f0f5801262a83ba12f855a3388486405915a3f983e601ba05a61a502b1ab83d600c86293d5c72e1ab83d630b8c323848426647802e02d98566448f5663184ae1d8877612e98fa642856a37384993d5c01262a8c6a0ee855612f812a12090164568fe63564f4723486ae0f58f4630b886b21a84253d4cd920da89be0614f470f586ae18948630f58c2a30c842600c863116fcce2817449b3d188623f8849a16f4f4f08b83d600498aa0eea05a18b86861cb876210198c63fe87da12047d300487d262a4f4700498aa1398f45356cd5a0f94f4700498aa0ee8df21f483e537cc01262a8d5b0199839304c12206f814d26ed00e3fd84861208c0a002840d234c012116486b00c862120ec01262aa0561f4cc5a64446072d38b2111fc47e64445bb00498aa0ee83dd166cac6394447f3f7801262a806606bcc5a81540630228cf9004c3ca01898d640b859a63183c2356842e63a991211f801263e887206b990a1cd89ba40390123d18f4e40785be16e8dae6468caa60e81be61580b6109868620e41af01898d6356842e63a801263e887211f991240ba11611fa10e356859a63183c20f2905e26e98de1cb86ca188862600c8c2e109401311fa10e0fc83f6356991210b98ea16698c60f0902e00480626358532645983a4638cde36f8c4e04983fa122990e4038f46407912616f85c2347886a06d81be25c990a623985645388d20e280b62d3940a06b894227b8df111fe10e356991210b98ea16698c640b801201898ae1a1a16284698de84886061ce847e63e8532645983a31387d21c890524158f4e3d5912a4468d1e333897226288fe47e47d3356991210b8e8e63a4607848806216698ae85898de631868684383c240b80123d48c123378606645902a14c8f461f498f93d4e122018859a62ba162637868684383f6356991210b98ea63183c240b801260e8126123900e4058f463d4904e40c87221818e8a380a145848c0626358d5a10b887e63a61174038f46407a115843cd5a10b98ea01898d621fa10d847d026445d15a44558af356859a631806263583ca62b611b01898d637399110cbc3320cb8049843d02e00493b162bc55a155991a6158caa02d8425356e10e62b8d59845cdce16f58af40b859a63198b201898ae6448c9e84593b63d1912644398d614c991660e8dbe31383fa3318d1e64388fe25c914d845c59a01898ae40b80124e6859a6318cde6458532843d8fa166806262b8012635887a500505f16698c6417a06b))) (q (q (ReplayFast.packedGroup 6 0x14b9916337806631899120f98fde458900e123872e3f9915a44b818616f990e40a847e00a8eb66478e1231f83e23938ab20c045bf00498aa0198c620ee83e63f9915a3e1898a057447f0a586ce21343e30f58945025c09618498c5025c02a004845e00a98ea00498aa63e865e12e83ba17487363f79162403809632a85be6469856087cce2162812a122409706182b663e84ba00a98ea00498aa19787363f89166414821e3f791623e4900e17583d60ee9692109803202580b6030985604a83e2642847e162991a120872e1238cd63378d9264589f625587e5120c3d6188447f04a801262a83ba120848a1cb8cd6338884e3d499190f8c12a1fc858211f421f00a98ea00498aa19786861b2871e2179909061c4ba0f5861263183e262c818602d821e63e85d21ab85be109421f0878612631a06a1ec46af08783e262c8612631802a63a801262a86ca642873e63e865e2179401087c3d60f898b2061991202d861263184ba00a98ea00498aa08798fa19785d216f84261a186ca642885e1ad45bf02d802a63a801262a865e1cd8fde458900e30b841a32a991a33885be64286ae00f95791abc3d600498aa0ee86321cb848e0479579087c612631983a049801262a806614b99163378c6212e802a63a83d60ee83e63f78fe245891664039052123872e087990a20787fa6448c3645e991e19b86ad30dc02a63a801262a822e61a866a1ad421f18498c614b991633784ba00498aa0ee983a049900e123872e44e83e262c818602d83d61b2842621485d230b8c8e32a8ece64486326468d9e00f8d6626f81a5061c3e262c821e18498c60f596926158186160858a642991a1b28caa10985d600c80c2364991227d895630d98fa1d4862130dc02a63a88761f999163af883b36d95b91f9c4ba00a98ea00498aa19787363f9915a419887684587e5061c612631812a0f898b208784ba00a98ea0f5801262a83ba1ec98fa197847e1b287363f791624038f9212284823378ce21cb99166468dde32a8d9210989be02581860da884d1cdc01262a83ba30d447f12e801262a83ba6428736120900e458847e60e47b318498c612e801262a83ba14b991660e8c62337806650284890f8c61263184ba00a98ea00498aa1ec883a615812a15e80a20f8866a19b865e61a991e63e8e123d343e3028857a0ee8ca61038c0230283e21f886b1329c3ba3fd8ffa45891663f790120f88c061ac47b300498aa12e83ba64285761a4873e63e865e1ec91623f78c3737c83dd1cfc4ba00498aa0ee852e645873e60e486302c8b2120ed88e07c87230e283b51adc3ba3168e8e0f887223f89166414421f08798391acc12a15e848916ec57e32893b5087ccd618498c612e802a63a801262a83ba0198126087991614b8ce663e991a19785ba3f79162403848e12285be1cb857e64298b21b2886116ec4ba16e46af3a28721087c0121848d0e15198aa318806630c84ba00a98ea0f583ba1ab8a9e1fa862e087822e61a866a3ed825d1abc01218498aa31898c604980663358c3630c8c1e12e802a63a83d60ee86b226286ae6438026022986a19a83ee3f79162403848e1cb862d1acc01262a8c620198c3230783ba0578f864568fe60fb866e4ee46af25c898a353461360e851263e84ba14599163af801262a83ba318806600a98ea63e865e0fb8fe6456906683e87e5126c3d61b286328328c2e00b84250ffc27a06bcbda0d7409304c84ad00ac1ae00a86ae62c86aa64283fe18486161a1849a0f586b209686b6631801283f98fa1cb883a3f78fe6458915a3fd9066024991e62b8516455409361a801262a83ba6448c9e102841242480960038516125918e012809231f911920ec01262a986a01b88391adc01262a986a01b98fa0ee84ce1ec91623f788391acc1ae63e802a1ab98b21aa990a1a1849a00498aa0ee86b21ad84ba14598c660e87b2458847d1eccff6403902d1adc3d600a86ae62c86aa06b83fe096990a42498fa4e693a21f193a91acc1ae63e802a1ab98b21aa990a0ff86120f5801262a9916140983a1ac90921ad990e26b898a4e946b702286b61c982791add8fa00498aa64585022b1991e19e93c11acc01262a83d60ff802a1ac86aa18486ae62c81ae6458d5a3f791623fd983a01983ba1a198fa140900e642902e6318fee437909631886b65a396921258d2616398561ec8a9e1f4990e223808a2ad8ca601247b300498aa0ee802a1a181ae63e85023568fde458900e1ab98b21aa990a3fd902e63183fe12583d6184983a3f9915a3e1906225c898a643888e02288c61ec8049418c01262a80660ee815e00290621044d2700498aa0ee802a1a181ae63e99161408d5a3f7916240386ae62c86aa6428ff640b98c60ff84960f5861260e80663f9915a3e1912e3189186449990e26b898a509940605787c60028d263028415449c01262a83ba022804a0258416418cc9e6444d5b06b98fa00498aa1408c620ee8d591f4c88626288a906bc02a1ab98b2) (ReplayFast.packedGroup 6 0x3054f434588f41427d16244e4f934588f91305d0fa3054fa74418c152dfd0da2df4aeb4358ae93d8d0d22ba48df42788dd089cfa6089401b3d88019502cc9e104c3be10454070a383732fb8371500cb3e2ffcbe22ff53e71dd84aa30c84a64f6c03e18b4acb2d38bd62b253d70c483aa0a58399188c3d618845bb2a385b943fc07243f421f0f0821d024c3d2024486f2fe886d4f4cbfa83353cf0f4a0d94f2cc8284053c30f3a0b94eecbf682753b70f5a0994ecc3d282548c322388c1233c88e2334e1b2a58e191e4c3d21e4423b2a68239109c3ce10944a70f484a52b5ca8e2b54acf2a38acd25bc89625b48c722388c5232c88e23249f72fc89f523ec89223e44b70f484b512ac3d212a44b30f484b112bc3d212b49fb2fc89f927ccbf227c49ff2fc89fd280cbf22804ef32fd8ef13b8cbf63b84eeb2fd8ee94ebc01262a402b00a98dd18bc3d618b46330f5863118ac3d618a46270f586254eac3d681643a32fe83a14aecbfa4ae43972fe83950e6cbfa0e6439f2fe839d3b9cbf63b94eef2fd8eed3d4ce6a3d453a70f4a14d4e8cbfa81f43a72fe83a54e7c34a0ce8bb54e6c8e62c8530b2f783553f9c36e2dd89c91abcb3e2f882c63f986ad3edc2823ed4cfb2fd884a33e53070a286a5455c252455517b45e93d14c0cbda09d8355463c6721a09dbd461d05a3f243272fe832520fc83e0ab86e1064c18a064804945ed3d63c793cd428cbee0a083713f5d15e428486b3f5886a22051732fd8d823b88eea39d884d096cbfa212825945acbfa360819a3b88b164044aab2a08aa9455ce2e1cd512742b8f953d6c01a4378f59420c2820b043df2fd83dd3f1c8e23f14fa34208fa1446cfc23e650af45d90ad43cc3d24c24acb2a38ac9166ca8e16650eb295a0a1433c9562ed50c70a087350bfc26e0a78b520bf50b72e28b8e1e550972a08e262ab509327881a903ac10203a8049410c30e410507f2a393e5410c6a21d29042416d16e416507b2a0889e2a9503f45d903d419d1764338ae9418ce6a39c8c45417ca8e4f25053420907d413d14642d504703482c540cce5e1bfa07140bcbfa211a07940ac89e26350172a58bb5404ca5a27f500f2cd8a3a2ff4fdb4208fd93fdd15e4114fe743a8fc34578fc13f1cd8227c4fbf0a288223ed49472f8830e2ff90e245d8282209894526ec9ba3f14fb72cf8be20c38d4e0dc4f8b3a88e9e3114f532a58e9e3864f4f1629f612b4ca8e2b44acb22b8ac937ccbde294895626a4d670a3873d33ec2ae33e4d5b2a38ac9188c22e1884d4f82282c1349c2821cf4cfb0eb92b9329c8ea2c84c3735c8d7a31149bb45d90e1251cfc60dc486f0aa986d0c9c32606283951f9c70e1f947372cc8a821cd486b43c90791f9ca822cc828209482c23ee8fbe45d916e3f190c60dc8b622ab47d745d91710f7c8420f7426b0c38e962fb828e17a88221d2905a45b8fca0dc426309a826201247b323889411dad16e45a473f2fb87fe0c383711cdcaae0b0871f431916e3ef46d7431916e3f246d343c8fd51adcfc645d90711abcb3e2ff43e701d83e516ecb4e2f68acd166cbd622b8acd126c71a2d282c5121c0da3fd91623da43e332c8cae2c843df3a9825b39d8ee508dcc523a08cc1061cc3230e823618b409731f859900ac09600a8012119409700a98ea00498aa096809619781861d498f9025c01262a983a019825a025802a0ee83e21cb87761d4905e63183de0498fde3f99162456900e3e190661238cd63378ce2645991a377848625c815606d85e1121d8fa845a0fa1f543e30f8802a004845d0f8c3d612198fa40c87363f791623f891664448ff612698c616e991a09686ca0f845bb096900e00a98ea0f5801262a83ba33885ba08798b261586ca02d84266448c8e31686133a38daa330449b09680960f5801262a83ba12984aa00f813230c8cfe18c849a615991a1a198b216580a2101458304e8bb5121c0961fb43e332a8869096c3e209683e21cb990a025802a63a83d600498aa0ee968e5a48612631848662c909226e91623f7873619a866e197986a64798fa37c876a1d983e631b8c62643991602289a233e448700498aa6448c5a18498c60f8990a025802a63a969212186d21b5886e4ec93a219a865e61a98fa1da8ee64f688364c1834281e44871cb990a00a98ea0f5801262a83ba160842632a991a338858612193a24e790161bda119160d90a00a98ea5a480b602f985616093a24e7885e20298fa4c087660e946130f8990a025802a63a801262a876263e865e21793b116fccaa33f8f8a10943e30f88186642991200a809663a801262a93ae21b86b620793990f8c01262a83d602583e2645904e11fccf212a43e300498aa1419839061c02a63a80120f898a9025c02a63a801262a83ba12e81860ad8096144852e631991660e8c62337806604983e63f78fe245891664039052122848e1cb847e642881e1fe871e0f8c66a19b986a0f8991d11fc09614498c660e812612e801262a83ba)) (q (ReplayFast.packedGroup 6 0x37f60eb3a0a0e98a0e28277684d269f628313684ce671627f7b99a1613f9d71899e27e8999a0a13599bd899c4e2899627f6a19de21349eed89ee27a13684fe75d627b68784ce67362773a3a0e989cc4e280b43830e0812e067626f00d803a418626b3728cc5645cb266454fa33e890f5866cb2686662671419d697bdc4fa7bd62631319a45897ccfe12a5cfb73e863a718625b529953e17a94f9895e25689684d61349a51896ddb213899b5895dec275885066805fbf7ef9eba1359dad700dc028959dba19c9bad895c66e19a9c15700dfa670086827685f9f8959fce3a19f9d895ce8e3a09fa5894e25266d84be689625313484c6760624f6809e9a13a9d61825ccaa825624b3c7932d891c9ce890cb5e2ff623f08f859988eceea3bb8e723e24b6b2da8f6188dd11e331623337f89e237b622f021808e2b3622b2f68d59889cd822968df9888c7f235793b987fca4e87f621f3f4904e3f38bee05d88da3d88b6a272621b0c7835d885ce1244a60bf3908c7e2b352bb29a894133bc3e2109459b2d385990e8ccee25b43672f682760d941934ae819106be0b206b419306482ab4ae83a20e782aa82f62134188eed883cbda0c48355882c31a0c5a20704180ee01243530d48b8e0d946af28e86ad880ca5687fcd8237e61fb331a1f74348ff1874c112874426b1ee826987ce13622861ef29a8219457c32245752bb0a892b987accc6036a1e73dd911d40cc94e27346d340c86d264461e30fd90611cdc2521cd51770aa917540cc28e40c61df0c5896e2ed504b0c584811b4c6d2412617f05fa17e0df503320890311cdcbce1cd61db69084d27ac4f874fa8f85875c5364f38549874ca6a24e549b38a8e2652661cf7ac8e827aa61c3870a1d28739ea213f99fd874c4be13a84e668261cf13384d268b61c38709d8a66c84da75761c387099ae13c9d69872c4be13b84e67bb61c713384d67d761c313184c266f61bf12f84ea68861bb021a1b7320914986cc02200f8279431cbbe43152ef2ce92ed353c28235390a186bc08a1f746af03486ad4bbcb2e2d292ed86ad2f22cf962d392cc823924aab2278aa9487ce2e48761a738493a92fac6a61658be9868c7da408584764a98460749ad1238c8e2295894182bc1161c9829e82b619f0c7a14522dc8b609d85b9866c9ba85b6197283894e05f988d864ca66083476b1da8fc9863c02204650ab2ca90a9862c13201261872788a75860ccfe12b617f61b89d185ecc7e392617729389f985cc8962ed616f2ef8bfd85acd8227c616784190e22f861632c783a5857c83205c8379855cf8a3b861530c3a14f2098375852cfa647e88a1850c02285061473a98795850cbde3d7613f42388a1643c17664389cd84ec1760db61374268ff184acc7623261233b88ee635787f284889d1849c8fa2c8612342e8fda0dd5a972279a95846e1060dd611730b8e41840c95e26d60ff3838e4183ecb1625060db23889f1833c29a0be60cb29989b1830cafa2c782f982ecbae26c60a331f88cd827c1760dd49c723689c5826c8ce31d89b1825c0b610960833a29d0981fc9ba2ff607b0a5832621b826181ccaf62c6830181aca6a177893a119808a818cc861f7605f3578eed816cb1e0c1591f41390ed645d9162ab591b2aa991733490e62ff5913208830e501590f2dd836d642c0aa115439b21283990afc2520af98eb2f3825238c8aad637c2ae39d884a1b858c71068e7a32d58b3029811962bc84662acea63b9588f3b98ee21fc8d5e0de89ce61bd04e3f44ca702c8ca5615c2521cd583b2568c455a4c32a0e9568f01e811955ecfce42c8be533dccf627a896d509c95e26a518f23689c945fc08223142b331c8d490a9c2b20a950cb841837942ac89e2aa898e42a90c945dc2a201251730e5832a214516f31f88c9394c95627c4e473948c22391516b236916725389c9458cb76272515f0a88239456ccaa10951473d68fa51c7ce763b942bf1c782bd450c08e3219149271c94e271513f02288c944ec8e224c512323b8f89441c07a0208acd3f9c2b202b8b210a9c2a60124be72f98fe543ed16a45c50df2fea0c1436c3d282049472cf89451f9cbee1f943fb13883f9404c67e4634fc72958fc5403cbf24044be32f8900d0f9cc6e0f9447f0f4847d1acc3be1ac47d331787d116fc3d216f50d7010a13d3b4c3c645f43772fb8375101c3be101460b0f18609180c3c6180440f0ef840d105c3be105440b0ef8409122c3c2122448f0f0848d124c3c212448a322188a1229c88622948ab22188a90fbc3ba0fb49cb2f989c92abca822ab4aa72a08aa50dfcbee0df436f2fb836d0decbee0de4beb2fa8ed1275cbe627549d32f989d1271cbe627149cf2f989cd0fac3ba0fa4f734568f713d2d1663d2508b45990893f8d1663f850ab45190a93e7d1463e74f634578f612dfd16e2df50a745b90a5089d176089506f41b9141434d06e448509b41b9099237d0de23750bf43790bd3ddd0de3dd4fb344f8fb1305d162) (ReplayFast.packedGroup 6 0x902949a52a539b39e9399906c7ea0d848c331d88c1903c29e1c98301223cb560ec826e22d80fa8a3888e90364171c99d0d904c5da04360b70a781161c9a0b5903e0b28ab640b5268e2e58c6407341896d900ceaa2ed563f2c18ee1527ce467434f4758f949e52c48932248f458ffc7161c2946524ccc7624c63fb3e08f6d54ec89e54e63f739d8ee1838e0e2436448783c809e12163e32e2a3e18fccbae0d863ef4038362065a0898fad3b28ef831a2ed63e704489418f8cbb20d863df209942d845cc1a84542a70a988e98f6dfea19d9dcd58fd49e38b963d225c42623b8caa2804263225896609863678d9826187bc0a6067410f043a1ed818c08e81863d73768ee18f4d11a07963cf02190c98f2c22e18b63c70f795418f0cd1616d814a68f63bf04f84b523ac8ea18163bb4e98bb58edc3ca0f485358eccc862b563af3218f65425cb2e42563ab2be8afe1b840ff23a80fe24f63a73078c3239063a37429b9a0ae98958e7c63a704639b39d8eed8e5ce128e04d473088c32351606b044a069432cc7a4524fbb4328fb98e4cbda8ded07e8de638f8418a8988dcbda2ed60bf2f6905f82f905d222c88a88d411b04684658e2c8265fc52132888a2e484590b34c8c45046d90a04662878a18ded8e1cbaa3b861af31da1ad8e0cc82390637f2fd8ea68388799527ce2638a949d8ded14e2b563532d4a3518ddc46e1d3510709ba36244182f98dcc31e1fa835d8dbc01e008819d61bd86e272636b18b86ed455cbca455608b0998276012449b1ff82825fca08a12654778da8e2a38994758dad48638b959d8d9c31a0d761df00f8a9a87763638a38b5245ba35151bcafa2c7946d8d7da422a8995d0a4c29213e84c67bf42937dd84e27a9423b0a482398d6cb8a2ec83558d5cb062a5862e1b95ef71319ef5039cb5604582f9038c0e200080e5040e28e8d4810245b40fb0a680fa0be635309b905d8c1ce7639a86292aacbca2aa62af0eca2a11cdce321cd629304c84a50afcb320af607b0eba07933dcb8633d483720da305871c4c68ab61ab190a291645cbbe645469f19c869d857c4be87160cb4bba1a92a2c28e85748df2f7a0c9089ca8a089488b22288dd1d1cc7e1d15dc302f9dc1509cbde509439b0ab839963acb3263a4fc72fd8fc50f9c3ba0f950a3145847d1f4c06a1f44aaf0948b3e2ef8aae430a106428591b2c98bbe646486f0eb886d0d6c3120ea83598d3ce7239a8f8a30d8ee9181ca8e18151d32a38bda46ecbb633dc13633d491f02b891e23e51ab46e8f2e3c791a946ed1ba3ce91d18d2dfe2697898a7f563472f7835d8d0c88e2258bde29989a98a3cbda8a3633f223889626d62837009c2a18e9bc589fe28289f633b0f6a266140a2791dfc77e2ed62978a58539866ce76866609f20ba09d8a3cb528a35a9b6a88e826a6633768a9a6e1329a058cccbda2b3619b0a78b210dce19a0dc632f6e186566de513b1d4862d063c18e25989f5295ca5644e632b3578ded1d1cac623347431d18b7a1d0574b04ca1815b4d5a25648f0656656c3007802206c544305d94414dfc17a4df56a35d296c25a885025b4632759396663be96698c8c3d60f4879d83cc3be83c574307c81a95cac6ba21656b35ca96b25b084e65a8572b8c8972a13c97418c8c4ea13f97a15fcc30e428574b5d2850613f97f1035cfee3dd80d55d2d74214297498b1c4c68b153df26293dd8c0cefe59743fb31783f9549ccde12248372fe9322549883620a933d549cbf62fe936620995258becbf68c0a2fa59b8f1659663032fd95ca56b8f0657053238c093218c7c836549631b50a817647f63173368d1d4c8cbf62fe9322507881a4c453232fd8bfa1ff88024c854573cb8efe51561a350b8efa50f45c786885c58c4c1ba053630f06e809a035630b3fba12e05363072fd8bfa506931620b943d8c0cbf62fe881620487fa4d162ff02784118becbf63c2a2f73ce8f2259862f302981b18bbcce212255df28b8a1228995dd8bacdae3248cc58b9cac686b62e30288596328840d8b7c1324ec62db438a16f2c9a16d8b5ccc68b4d0d24024ae702d81b11a7c66219a9de91a6c69e2b986998b3c06a228908e05462cb33c851602461fb324a1f98b1c12630261fb316a1fa8af62c33398caa37689e236462bf019a0558aed14e232808211962b724a914d302cce215685c286884892b0c0a232785621708ac21034c033008c0a34762b34268f798abc12615384897e6c8da28589c9770cb1e3b88ee632a86da1095c238a99c2277086527e662ab19a863e76062a78a99c0e19a9dad8a9c63a18f9bbd76ce2a619a863e76c62a777186527e84d7f35f88ee27c49a72f589562938d3622e89a526ecada2b88bfe26e837109ccbde0d841032d4810209c82f98a8c26e8a7cbda0d5629b68b9d8a1419f5d8a5c54a12a6293381a0c58a3c26e2b355d325f8dca24195d18a2dd9e13f9a41765dd967779a8213a9f59765dd9668e84e66725d9713f84f276562873608a72)))) (q (q (q (ReplayFast.packedGroup 6 0x1c386fa5344be75708f1659b473705f8fba0b042bf16695f1099c2663cb8be5099c2820af83de0998f2e2a082c656687021cd42bf3be8f2e4b68f2e4af82820998efa3cb8a820da83b65688a661cd82be1bc80ca1778dfa37f84661188d3e432a0d60238df1099cf2e0998be70b192d109dca1e05d8b362f888da4388aa642b8be5099cf2e0b182822cf991e48f956203ccbf62f7831e2a38ea62ed895e40583de2a782c62999b320d08276099a32201280f26515b332fd8ea64058a9e166994756d94ce50d956620c817e28588da2a98379647cf2e0b19295643c4fa66f55bf1d486e956dd1a65668952562540365181d26cc4d772a68a9618a4a8350082c63cb94b5237cdf22558d762a08c7623755635708f2656d54030b194813c3d5c63c395b54afd2be5728f2656f52bf3c38efa56e52ab64789c94a5d5c6497cefa570523f0da83b5270c9c285b4d773ab8d7624d516342ba10605d837a0dd8ae2458522b0a0837924dcbf22558a4e24d8e5146de3fe4a586fe4aa51af23592b9455c82652e50cf0448465431ce1e8d49475420c95e05050172a4a1713f5c2d61184fbf287955528dca3648a8a4255847b71ed952128dca3a28d923d3eac31e9064eab2558a4e26c4e7f032830135fc95685d49532a38bf22558a4e35f8951350cbf24334b7f05f925d2ddcbde2eb89b52d8d08a4444b5f2f78d421528c8626d47970c387952abc0d20794aa73f4a10641390e289089c92a0cbf235f86a5270e38e43849a73b88ee635787f224583762d88b762ff991e27342c73ce8f323c795ba3c18f3a3c782c65724953269a4011a9cc463aa901517ecb622ff42c717e83de0b18f3a3c78b3a0da92460ed91aa53486a65608bc228b8bfe438a1062a294391a9cea62fd831e2f786a6563895624d89011a9cbde0f794d20a391b23a98bf60c78a1e05d895243886a62ff959e2d78a8e8a3988e2ed88ba2ab495305da10642b837a888990d245cfd2841904e438a245240c956293a16917ec2c63ce8f1e2ce836a49183b6548830e17e958228b8bc22ff90e2841943a1e5c17285345fb0c38f1e3c18f3a572a2fa2ce85fa534829e39d943a05c88260dd8fce8418fd643886a65678a8e2d4a28e09b859a2c8889a55a88d628e8916032a40d1a9cbbe85b8be2287956a56389563f145fb3c78f3a1b494850b1cf063ce8f323c783b22a991aa4b5a2fa46c95ba57294d24af870a1e595822f78a660b1831e3a985fa2a38bb62528956256958e1a9906234d88ba26b46a73c78f063ce95ca3a98b3a62a87f250e817e0de988e3f38a163f0956a88f908117ecf1e3ce959e521947643142c73ce8f1e3cc95ba29994d239792d61c292be3c195ca46b91b62ce95221b499122088fbe3f38fd208f8fc23fd904e0b186a21a980ca01585fa0278902567825e1668faa55a8f42177a1fe083958e05989527e649032ce8f1e3ce92d6534870a4af95226448fce3f082c639788223f2830e3cc95ba2998f0657291aa2fb836a2a08bbe0dc8f62270890255aa3e691147972a98f1e0ec92be3ce94d23c195ca3cc95ba46ca2fa4b591aa25c8e7e4558b7e2be8e6a82f834239a8b162a38ea62f6831e2ed83624ea879e1e58d0604f8ede8fb896d455cbc2548991284190e291b940139fcaa63ce8f1e53483b24b5870a4af959e45594852dfcea63b88d8250ea1965634aaf25690612a9c3b23ce8f323c78b3a91ca47639d83de4b595ba548958250e88265fc8fca3f38fd2841905a3f0904e4388aa62ab823e42087165214aaf54888262f7830e166956a2ab8e922ea8bb2237836234f87a68dd91792abcee243e8d5e563817e285a2452a9cf1e0f78f3a548943a209830e567948651d8aad270ca823348a662f791b23a48baa3a88e9e2df88de26a8d362268c462a98d7e39f958e2708f618fce3f226a64773c18f3a3c795c9431c25243164733c18f3a3c795ca2f083b23ce8f323c783de4b595ba548943a251a46f2888a0e55a958e43e8baa3f1646b3d48c35816cafa816645304485d2914634f8d38ee5919cc761f764630c7a3211d1c08a1d147e738b87e5503c80a503645f41b900945bcace45b8ad1916c28e2028379915c6ba3b964532988219913cd3e1768549912cc7631c8d59911c84e3b963e72c58afa8f9543f209943d910c10a177821990fcd0e8cd84e213e9e9d218c0ba218553b29982194afc2820a392bd54cc05a0fa552b54a953a54c609b82689a990ec5a216c9205511d44605d920590de15a347643316b81e5503c812503642f2998211294c95629489b1827c30e82760cf0448219425c0b606749c728289c52f3cbce42548bf22ba28d03ae2ae2d4826e8a3831a0c588be01280ea83349372c08bb503cc8ae2d3889203c893590acbd609b83550a9c8b60a9a089505c8122029415909c7ee846cd3e26c529384690711c6ca6a37f47071c187121c69291459ca0e45964232278b2f2cb8bca2a9429b0a688e9907cbda09b8361238c116238549b) (ReplayFast.packedGroup 6 0x872cca2338857e888619b0ea93d156ec40e8b48cc1558ca2285b4b6b3f4904e3f38bee236817e2da89d54ccd5623c78f3256e53274cc932561eca9618b439b0c483994cbc2960e5532b4cc93294c9d3264cb540f3919cdd4ccd3324e58e324e1533338a8e2e4e2530f66081ba61e463330c86311fdd40e1fd93321fe930d1fdc7f6201931185fd08e057615f243a2cd4c9ce264c9608f2fda1997e5c89e559540f1ff940d068c12e0c481a1499d266714563b1389d5d499dc961349981487d2664878fd951dd476570959a38c948102bc92202b88f954ccc6a54c4f473d1966652b8e3258e541350693162089411778c29e0a5884d487ce264875dbf0c787828385d6b0f7991e8978ee15fcd7f2872a15e7a857f37629de21329d69404e08e5fc4fbb3ee90128f65da319e9da1193c64e7e65da776f864219b9da576fddbe1959f95858c9ee06a57430e29741852c056314890e2a888a649acb6233242d30bc82d22c852630c787728384c6331885068af5237236a17d3f6cfda48d50bb3a587be8dd4fdb4988f2e49a437f2fb90b242e8f623f6837d7ebc80622086b687f42c30a2870a0b04ef38588ef1501c6f621a940576ecd363115657221a149472cea61fb4fff36d82351accffe1ac51c325e890a2284f0f194865a71e4f033c3965683d8f323c095b1123ccde12351ab34f89ad468d1aa46891ca3c891c1705dc1676e944e3c8942d76ecf2e3c79435705d45e5148f3a50e517345c8859701d55e28695856ebdbae7eb9c0619e86467055baf6eb9dba77a865a7695dbb192867e76e5baf6eb9bb61939bc5701dfae701865670d5faf1a086761949fad890e26689e850a13799ad70be24201b807670b62436ed8072775623f31683e9888c40e0028489887c2ae58a83a72ec83a587fc17e61bc28e0de504736090628554b472d190450c8c3220e549bb05f88120dd89ba61b41032d4888e0ec80ea04061971aa848159ac8e624f4f1300c803e0694f0f3c3966a3c48f3e597566b5938f1659a60f783d96573c28f363ce96553c3cf0e56a617704c84b53e8cfa20786173119845602a842585ac8460ca98aa4ee8b1e5d283a5853cc5624380e28ac88a1849c99e150610b3848625835d4b63cb9481827cbde2558a4e84640eb0ec80e9817c09a01481ba0364dbb3138c9e2448dba3315feb315a0f2228908a3fe5b330749885643db326435fa746ea1617e6df9a76e9fae1979fa57e6df9a77a863a7fa5f9b18d864677348f327c89fa23c819d70ac1220555c1b02885621035bb36ec865a773439f0c4839d6ccdb3270684e613a9a85706db3268f84fe8a65b33140850613b9a2d643db3264399b2142a299643c4f66435b3376699ce13c9de1651c3e284947071c18701647cd0212a566f2a38a963934aaf28e8aad592ca2e81f8a8958ace763bc437f2db837d0dbca1e237836e57dd0e217e4f4b3a98ee1051c8863fe90064228f4a3dd88a205180d956dc026008876214684b230c862d568c052313898a553c90e22854171b2a0954c8c51e43240bb02c80ba2c882e61ca5163120862600c8c2e109501706d8a365578a3e5694fbb7069c2a19e9bb1341cd0612b4f270c387fe0dd4adf50e8f2650c49171bd888122fc8be3c58f2e59248bf5678efa56845fb0de83762b785f90dbcfd2245904e2b689d10afc2c60af8a1e0db42bf0b182be0dbd58a3cb96250afd3220c390160b181760db91620dd90e22cfa16e0af8f2e3ee436f4c888be40582c61ff95c22f1836e85b8be20af436f1ff88225338e761fc8176438a10642b836e2b8a05e274532303c82c654792973cb954922fd01603c82c64a5932228788bd4c8c2c65628f1658a48bf0b194164c890e285b8b3e22f8f160af52975538f165474be74a58f2e2f9532305d830e82793220dd5417841a09e45893231ff95c50dbc30e0db873e8424cf72eb8cf54b6ca6a8f94aab2ca8aa903ecb5603e48374c888354afcd068ef523f286a21d06bc36606b4b3f2cd8a3a05d8b3d405c1b648f4a832568d0924dca1e237a2d922fd64622f95f50afd59a22f956509dc3de53440f30b180f20af8f2e55840f32a080f20ec82c609d8bde0c78ea624d8bf658992825708176287901623790e285b96420f78a8e8d4a28e22e95062ed8e420a3894a39a988d405c81251742772f7831e2a08ea624d8bf640580f20ec82c62f18f2e0f7924256294ce50d8a1e0a388324588276438a16e5664937360893509dc31e2f78a9e22f95b609d95653eed64222f95f12cfc8da2a94a8364792bd237ca1e458473734f8a5e26c42670c787ea09c40f30b182664bf80f209982c60afd5623cf966503cd2da0f782662a082c60da83b603c8fba2cf828257091ce590945e50588de094873658940f32a082664b683de3ee836a0ed8b3e0a08bde0c78ea62fd82c62a380f22ed941625289562cf8282517962605f837a3f38fd23f0904e0b09f9a08f82bd4b6c2664afc2c62f948df8d08a660c78bde2374fbb)) (q (ReplayFast.packedGroup 6 0x8ac45b33db9ca631787da7138d0e32f85b2111842a72d9cae61d8e8a49a997d15bc07215b4f6f1f69c4e393c4ba4504cbf343a2b11f6c4d6141997d16cc4ba86ea1b6013808e01f85b27358e4e10a84421f69cb26e69d324959d3e8e89c8e0f081262218c9e02780de3da84223d0a2fe088868684c9ced1f6c4e26df9ca672b9c9e71f890e56882ba027909a3de80dd16cd95289e99a2665982610a8442317999e65e998a2438c9e02782ba0378f6e3de908a43488a23458cc5068cc9e56e40cf06880ce32f87da13498761138cbe1f684d212e909e1419cb216c9cb67278e8643f45b35c2970e16c4cbf03381a232f8446393d896138987532fc0ce06884ba31e84463d984426179882432808e62299a6626867262098923a3985e6268aa28e494a11f6c0ce06898721f69c6d232c08284a47db1139c5a3a387da4a092723cb92411f6c14a55f961a3cb960d16ccc72355849330c8c721fb8e4e2f6831e41a40cf06884ba03280ce42788ca13884d271c9c6e3548de671a81d62448492719893a16c44931349c6e1389c7212e8d523779c763248d9a31d8d5630c849244487da44a9c791f6cc523a08cbd124c4d212e84e271c8c763558c323548dde71d8126124912a71e8bda48744931f697065c0906a1fb8ce21cb875a124858671848cb033805206884ba713850672c88ca6df85b672d9cae1a08e8288f8ff24348d523668de6333891272a45b731c85b5232c0ce713850672c80ca06884ba23280627298d523799cae24e9caa243897e0759249232dcb60339c4e72b8e822329c9e43fc66e486814a52448cb06880ce713850672c9cb672b8e8243f8c6a48b9ca631d808a23288fe478910e108a3521ca84361a19c7e4a7cc9e8bf522f48b9cb543fc0ce7139cb61419cb243fa1ae729922f72b80ce0689c4e31a80523a0890e47891123f8908a54c954e2298e320529281478ccca327843671f50ff72d84ba06880ce713850672c9c9e19b8e8654c8ff24349cae43f88fe24388c272950ff3338d9a178509f4279c4e13f9ca1427c4da1349c5d38accca87980dd033c4ba068922e42780ce8189ca672b8c7a0328f661108e2a6df82f67279cb62a882ba3a292f1033c4ba068909e31e922e81880ca66980ce74d9d2e3d984426e382f673f82ba3a290fd033c4ba068909e48ba3ce12ea06203280ce6e784426e28e866e5890e3548de624e9b9225f95d543fd2e605291e1033c88604984da0f0805212e80ce749844274382ba750842a2439c92327809e0378f6a1088f4283c841208885761a19cf23449d29033c88604983c201480ca2a88fda05290fe42684420bd92e2033801a090948d427c1a248b929e4f28c4a321952e110909d54bc05254b842a49a84e274f9d324959c8e327809e3329112447908a3dd88a205280d949adcb272b9ca671f95a22438c9e49a509f03282f642753cb12e80ca3d9844245282f6023909f42784e26df9cb672b9c9e0ae8e8a19c92a5427c2f64279d468e89d326e68aa24bc529f03284ba86e93ca86d844202382f6725929e138a3a27429b9a73b863e4a9529f03282f672c9b7e7279ca672682ba262863e4a7522f565922d725dc961389cae3a39c9d725dd3e3a39d09669cc82580c4ba16d559712ea1ba2f683520d5925b0c7925312e87ed48bd59612e960248b8bda8e499a68f38b4e2ad925249584e22629ca5495dd3e2439d3148bd25a4958f2e48b560312e814a5808bda669e37a8eb8d59580cb4e2d492e603495d5565c1a28e4952f12e952e3d98c7a110909d54bc4e272d9cae1108e8a727509f751a08274f49bf26f9d0e3a39d4126fce863a09d0516cc97e49241a312ea2b20688d6e31e89be3d9808e01f85b21319b7e72998760748e2a72d8aa28e48fd938acc7a16d45b30688d6e8ac8c7a12e85b266a85b78e98d5516cc1a235b89be01f9826023999612ea2b231e8f666548aa238a8fda16c85b6077999a5658dda669999e3248e828524e2b3878c7a3d9a39135bcd6e65f84be65d4d6f13a84c671349bf12e90ca8ac41a38ac84ba72599821349c5206889be02390c926fc4ba1349c5231e8f666e08d568e99cde7328aa22f68fda05296065238e2a58041a366084d271484ba31e8f660d58d523558c323399cda39099821349c5212e90ca73799821349c5212e8c7a3d9a392366831e6e0801e023807e7328aa23f6814a4c390fe54b9ad2421846e068909e26f8d6e73462b3735a2798a6ce1618b5cd773584fa1389c95735dcb21319cd589ed98266884ca65f4d4f1ff830e35361378d888c55a3cc6e229a1360f955035a383552aad5022aa626709b8b520c0607f81f94a9835c3124c254ab52994aa3c8947981fe0d63c794863ce94b5540d0c242b89c539fc6f239f54f71e58a2e81f54cb22086b63494d4f1c38252353518754094ca3cb94f542ed18642e62472f7831281e8355223c0ea223a361888cbde8dc554f315954d005c32a3a988461e6400b005800a1a3860a3038411) (ReplayFast.packedGroup 6 0x8b785e284d924a3438a322bb99960c0842a0d0854528cc3b682382de4da8bb60d28a314dac3b60ce8a3328c8e46493c87651f9c3219ca035492c38a07c83b68dba136530974227b8eda2138d821c98a4217889ea2fc924a700852a28c845e505924e82382de8a9947d493c8765f94a430bb843a665a08d28cca2a21d8a323728e8e5938a3a49e4a3380897ea242a08e0bb98fd28aca2a57895ee0b1936928aca4228c8a2a493524b4e79c91290d24a29095cd4e7c876574a08e0bb939e640a27680e55d35b398025749811724d80e21d939e80b5c377ffa0ee8015bc763ba002805a0ea8025bb72c58ede27c41e305281e1209d38e209953d6a6cf3a3c8961249d94b60529a99209d65a2099271609ce7239a8df1011e36e1de875e1b9804642554e71a7947d525ce4652554df2279641530d5ca3c58f0a3bf96594e0e36e0c0804687b4fbb0b18f3a3e5cf1e4d841e328b8f960784e274e08e263ae8fb9389d5ae38995a93eec88241c90768418cd291694de53e9bb253f4f5f2f789b11a7cfba3d7869e6ed866e70d54b757a889e58c464f1939da67e654b321094ea5308f2253954af55f95763c79581525d70251fd47e52b94b63ca9481521c03200f819d51fd4965218f1a51f54973cd8f2252c464f193982551cd4725258f225244f5f3ee869e19786666f1404700b80420118f5d723c84e8fd88551e0e086213477f1e0877d71fda8a77985068105c771b29161549dcce7329cd2714998225f8906549552f8d79a31499d52e4999d861319d65499c4ea1349e9d35bcd6e4995c0314b85e1511c32a8514b7f51181722df5bb3389a4216e6c90e22954131fd94116e5c05e7fa5b93017a14d441cbda441552701d95256e3c0528c342c32d282c1354c13235448df28688dd5a3c0765a35b7f39d9d696d3c4ea8af436f05d836d665ca9a665597f011997d04ac4ca04a49771aa897533dcb9e33d413f04fa405341c13e3415aef16b85a645e59f733fa3e9669c3ae08451072d49105667c3328df59972c2a35542acbca42a597f010a1414aec1124ae590f2eba42943bc3ae0d450bb11582ea11648270c3879620990b93e5cf963e7a10643b85f9152d90e152597b6f584d2657454b1528a85658c2ba03747df2f78bda1f75953049a17d549cc6e87c83e504ac55604a9525652d96665c864265859477ca9d9a1949bf964cd9321598562652593367d857264c570f194970d642c63a71453834e09392389938d0ddc17e2048375625cb1e62b5067397828a41958772cd89c642b9875624cbb20d751ab2d3a22943dcb56823505329991a9272ca0a25388da43890f642b905227189ca15c8881622c17e8544aa7212a21d0e9c84a09682ae0e94a172368a162a957035c09c0219086566ec58774388ae9617ca868cea241609df9a6099da276958277e6866676951830cf91815c3c66a738570716b88812baca0e2ba4acf2d48acd5c0dc028a0863e1949dcd597cba22e58b21595ccf2024564b66e9a061359a6d3e8cfa22ff55cb5728be659755cb8bd95ca3c795b157ddf423a19f892c3cb0e2c1834a0ce9069565da723a39aad553ce8e7d24df334e990915bcc52243856d354c38a87b4d4b3548ce63528c1a31d8df2364553306f982554bda2a66e84be681548f0ef8ca2442543376c9c254ffc5de37f51af0448b4e46b53fb0eba3454f2e06211652f373e9ce54b9c296866523f48f8f622dba1394b8c84a8e652933a39aed49ace8e3a19b71495ded27d0854e1559e568259b4d48de22e86d522f7959b4e15e9ed1486c6f67eb51e36cb91c30e281a9449ddc22cfc5f6651430b0c287a1237c1762cf88de57d50ff0a086ad427e1661e550432f09649274c05e55341e703488da05e8a1a07991262744f9b20ca1fd3dede366cb857a7a84f6f01e8279254cbd62544f430b982ca2c84e634a48881353cb323534b6717a90412a1ca864fd93fa3c891792a1ca862d99179396c0d28f48b4536ec30e0a092352d9d3fa3ce93fd2bacbc22ff4a873cb9179273c09a24380da8798ccd25dc75218947db3398dde0ac45b350c944a3cb9459089c7da16c84e265d822616c84e23939995222c4ba178422708985b2138999d091cb5235642271f685b21389976089890e09185b117fc68618a422716c84e21f682260179976091c2461388446609424713884ca66042271f685b213284e2089998265d8c9e091422716c84e2132998208985b213882461f685b21389975091c42a65e42270898cbe16c84e213287da091422716c84e233784ca0f087da11c857a15f8576089824760999821119975089cc5e221809e36e910e444911e1088c163d0908a3dda2fe2a191c255388a603780da0a285fe3988d1625d8b3209181e23e58f9e42b82262738b662228ae936ec09e31788863328cc636e8d165539656421909a39684223d08f7a8bf80de036828a17f870a07886a23fd8f9932fcc9e243805e3179fea83c8d168b545b316c9c9e1f69c4e3438442))) (q (q (ReplayFast.packedGroup 6 0x3860218a9771180d77e1a48b061bc8b0a10086ea2e8860220a87fa3b994d5210c502133978d035c05a19a82ba03583e91eccbd626c44c31309a851e0c4ba1328f66656477b1de878267f84de68b478314284e27a8477b68f9eae1369f5d1b7e43e8cd84c67b546db90f9f451b5c6d613a84fa1319d751b5c45e67384be687445f13284ee66b438326297fd07ccc7259b40472609801010c38a07c94865d08bf201090922768046216884e3a98f4a2c18e6a11783820678bb604c834a487445f0e2804621681f201090922138f4a39a8b062c78afa3a987825d089da5218bf202983b60c7846e2ed834a0d18302110862a3919bae117446f2a3a235011c1f20e287820109092011a3f60b7445f52a82c689240470e281f25218046110842a1178afa2bf86e61dea299117c38a07c80425d089de2e8845e215a08e0ed445f1e088420b7d5ca5308f061ec40475d08042277888201186a611786da1b7965d011c8820e281f201097422e287828db8afa2bf83b61c98b562d482de117804642586ca04c846e293949511bc3b684d8a7a175846e1b587ed11bdc163ce8f222a19276584954252d814a11b9a11220c38a07c83b60bb838a07c974201083b60b5829e1138ba22e289de82388561d79381209c69e1d497011e0d74201089de0e281f24248a0605982d21e08ee23d2884e2e883b682390f62d488822098962559482726a944e59688264fd8f2a175964d26ac9ea438a1063c992951e0c2d25d08042276838a07c8a062fc87f20598afa2c78b06395878239d8ed60c78bb60d28bde0d18bda0ed89aa1e785e622089e627b944e49c94fa916828e3f38fd23fd8f9e1a88e7e90c49ef27a90e2841a45a3cb950527acf2e85b964126ac38a07c80420ed9742276859e1fc816635483021bc888226a89e755f959a50d924256a89e653349ab2209c1626a8f2e58696424a09506279cb2641049ab2ee888258b965a53e960e3caa45a5938fca3f18cd228c8e2622ecb2a41e48834d786c34e38f2e4e546a71af86c259742d353082d1010c1f20e283b60e286a601088824d993563be9361220c0421a982d20b195b21eccef656b42d3571925e56a40431a9838a07ca36e5d08bf2059804227a8d8227b8ede28a88821fb88ba1ec923a569947a4058cba602a08e0b494c61bf9ffd22ec7ee56a935e50d924228d88ba2a3a36282380f221348bb2cd959a492a13655f889e41097fe82394cd220cb5222095aa4d79436490959a28da16e438a1068548a8a547884253348831fb87b248e9592569947a4058cba38b8e4681347b30b18f324d640435d080422bd8afa8e189f1010c38a07c86a6468a36e5d087b21fb88826ed89f223c8ee23d288ee0108b8a3e2896222e86d71b582c63e546d7546923a4d5942e56b87961b589e522ec9aa22e9249279e36255d9bb2564496356a935e50d95c2490951e2f1909d220c38a1a981f25d087b21fb91a2521a36e2e78baa2eb89562598962279a08e7238ee28d8a136067a26e39c8e6a00d8e4628f8dea37c917a2208fba2cd957e4d794364909042533488348e9576564814a2899a951fbd55e55982c64d247b31eca0d91a9d74207c838a1a983b61fba0da2d587b31ec896687b47ef0e281f253086a6521a36e5d087ee2c5878239d8ed66ed8e520c78966258a36284d819e89b8e462208a3f17887ea0fd8d4632248830e281f25d094c21fb9bb6259819e00d8782521a3061a9a36e2c58e528d88e46258a26e425a1ee84d894a0c78ed639a8e7639c91a216787f20598dea343a2ca37c8c7a1e787a611786f2220907241da1064298a867059a9a28c8a4228f94b2916937128fca3e2f29029290cfda53c8a8a4e14a3f2898a2249c4a3357c8f2e57947ef0e281f253086a646894865d08ee23d28baa3a793b62139de227c88f223b804204c8f8a28c8dea37c8c7a34d8c721fb8726193947252a921289f8a8528cc5e21c983f61b9843a899a0723918342193947d1a9d74207c838a0ed86a628acb5604587b11a9c38a07c83b65d094c236085e227ba36e1a98a8e8d8826e2d48266823884d1a9c1f25d089ea0e2a36e49294c228c884207c974236085e21fa831e0e283b63618eda36289ea46894868db8bf284d86a60d18e463518a4228a924e51f8dc21bd918528ace467248a2a28f88768114d478b28d46487c62a1e74a435d08bf207c838a46889ea5308d8a3b68d8636085e228c88420eda36e84d86a63918ede27b8b820b4a0961fa8a42111936928fd21e28f8f45290c1f21788546354845d1a9c7ea918831e2ed86a635d83f61e78e468b28c8928cc38a07c83b65d094c236085e23b689ee27aa36e2138726290924a84d8a324e794e6391936b4da9bc5539c1f2178974227a8bf2700852a117941602d83822ed97aa5f29736191947d4e7c34a0d18e464da9bc614a94e54dace4670d8a2a3708f4663c890a7fe524b2f7a09928cd7422fc838a07ca36e27a94c23b68d820ed884e1c99de227b8a42) (ReplayFast.packedGroup 6 0x5de842a11085d25d69776016862e665977203586361a38882482405b003967e002972210a975a027978a01596aa014852a5e385262e98ba22a58a8e2a6879a1e7888218a86865028ffa401908a3dd95a2036978223f8fad015c00e59f800a5c8805a86e96ea015842a110975a5dd978a0278c9e020978224399623da842210486861a3a1325dc408300291425c8405b003800a5c89796016842a110975a5dd978a3148e8a8eb978a327967e0278b022bb978224f805e2438cca443911e1088f7610480de1be9489016c00a5c8805a1109775016c00e59f96ea015800a5c88a8e0ae842a5d6978a0278c9e3148e8a85297823eb88fe38a400f00284465c8400b2a38a9a0029776016800e0b796e901bcc9e706400f003979602283da01b800a5dd844e016406f07c853d003c08a12e806e5e28c5a1a083ee016800a5dd800e5e0815e5d6844e5e2805a0208ff2434808a0f68a8e5db81fa23388fe24a8156374978507ecc7614f415f016800a10f9775055cc5a038cc9e331400f02284ba01b978a31686820fb8fea3ec8fde108805a00297762a58a9a2a8843e5d6825e003822250285fe5dc405b038976e59f805a00297765e28c5a1018fee3fc8f76434815606d815e23f891203497865aa9b8e18296da5e381fa1808c9e0a141fb3668d9e29d89e25e4415f038976e5e2967e01684063fb8f763f78422002977610d975a027940a0378686415415759f805a1018fee3dda12e038976e02284ba002977619797861a297921848de223f96aa057897205581225b681fa861415f23f815e29e468b002977659f805a038976e31684063fb8f763fc90d21979786324868a182978e36786011a2cc9236a8cc5197c912184c0da027828710d9759038d67e0a19786077805a1018fe24088ff24348fee42f8f7602284ba59c8a7e5e28dd224480e23338f3a173428759f859e18482865e2461359f805a1018fee3dd859e02696da5aa81d2036809e5d6978a5db808a12e83da5aa853e8b0979236ba1f90a1c08a0f6860a14f40e3077805a3168dd2244809a3318cce29180da0388a4a3248c9a3258b4a25382863d890b2275460b2a388fe243978226788c1180ca962a38cc608d890e5e5a17a5e0440702284ba182a0550faca8e2a682df0b88f6d022c08a0b4c2de0b4408b0fa800a5dd8ba22c18ee20228406180978a83b8d4a5e34603002977602283ea17784072e88b063b88b022bb85e23778de2113978e5e1978a59f89423ad8e8224495f1100c90e6e543eb5e581f25e38a8614196a9022d76e2a184ea5aa40777068691002c00a5db808a5de84e60f685362a1400b022977a21d800a5d680765e4843a59f8caa0f38a962a48b022bb83ea3398c4631c8c765e297965e0893e3a2890e55943eb022977a210917a5e3977a3af85d620e9789081cdde3398d91057c2065c2407701d800a5d6843a59f978a0168c5a324a23e3fc90d218440d75df885e1bc8b062c297721b887321a294b9026c09a07180d9022c076002975a0f383da2a48a8e2a689625ba806e022967e02a80d65db978a88f8fee84b83ea5e58e8a5288aa25e080825aa804a13a811e4ef815e14f897291943eb035976e0f681f25e384ee07c83bb14f8a85035c08a59f800a10e9759022c9625ba80761bc8b0a2bb80ca0ae830202297965e28e8a4a9408b5aa807607c978e2bb89621bc8b0a03283025ba82ba0f685062a1853e17592a236d978901dc65e19a89aa5de400b1bc8402101800a197863a18099965de87525dc400b18296aa10183ea3f784223638fee022978201d80d60ee800a1e98ba62a38a9a2e083620d7807a0b58279216c07a2a48a8e2a68b82462827a0b580f68d9400b5de970a22183425ba845210086f22c18b0a1b997721a3800a0888ed23d6872e02886935b6838a21344532a58a9a44e40d70fa808a5e080763fb8f7684b840610086f259f809e22080d603696ea5c2834259f890a5e1888201d83da2a3977a13f845208180423f696da2279c29022cff24348fee3dda12e10183da2a396aa019808a216977a13f869259f809e22080da23f88c625c81611a4d78a32789e65e1869223fa2691a4cb9e2a38b821a449e72a3892a231899e1518a85216cfee3dd96aa0228ff24348a8e21689e659f892a45f978a828899e32797963ff978d279c406027888203589ab5ba89630d09709220c1ba220408b1018082022967e5ba809e0ae80d66e3888307496da5c280425db485b5aa97862168082022967e5ba809e07580d5216d7863fc90d22e78a8e2e0978a327a26a23f869382688c50fac60a0fa4407101860b3169789101c4063fe8fe22c186f22c284021ba86020fac3ea01996a9101cb061bc8b0a10086ea180977e1a484063638fde182940a5e2460b000a23e5e2460318e8d765dc4407180977e1a48b061bc8b0a10086ea303885a5dc860a831800e10187fa519485b2c186f22c284021ba8d75180d77e1a48b061bc8b0a10086ea2a58a9a1028412)) (q (ReplayFast.packedGroup 3 0x2c18b0a1bc86361b9808210c967d016d6aa2a58a9a18b97725de800a5c8805a59f8432112975a5dd868e18d8ba62e0885a0d8405b2a58a9a18b97725de800a5c8805a5d6807610b8081022cba62e08361020c00e5db81d2032977a00297222e98b825dd88720d88a8e2a68b0a2bb808609e83060ec920d01dc00a5c8863610b9775016c052003976e074800e032800a5c88a8e2c08aee016a0623eb91428498941016d78a327800e5db809e5e0890e0368f6a5c2842201d4057027800a5c88a8e50290063dd80da23f890e3eb9781003c00a5c88a962a6800e59f805614996aa) (ReplayFast.packedGroup 1 0x9e835e0b680d65dd40572a58a9a18b805a1a180765dd86ba5d696aa003976e0029722112978a59f81d2014805501dd6aa5dc977a0029722))))) (ReplayFast.packedGroup 0 0x570158a962a6862e5de800a5c88ba62a38b820228086))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,28364526629),(3,28366427178),(4,14315832778760),(5,17548748608671),(6,7316170302288301060),(10,14311925769224),(16,25682068111),(17,4258835430657787917),(21,14525091370026),(24,32936921749),(27,20217631886863),(34,55408788),(36,31452124815),(37,64326293),(38,9293628614382084),(43,15833585258121),(46,2272956118991088459399),(51,7189315729775117),(56,12674084652486695),(57,13834129845396),(58,7508384828437137),(60,14112633700895),(62,13834129844359),(63,29043820679),(64,7507624616864913),(67,8493269952574097),(70,3609365743040274564),(74,20493046666767),(79,27702433451),(81,713739135547895835644922884),(85,12674084645129765),(97,31590016667),(99,14321486209675),(100,3501489495608205956),(104,2165675699790695942),(106,27690344591),(107,7507628108890246),(120,896056380995795689998),(121,1984368424414622225),(124,64346835),(129,16455824940209),(135,20493313791503),(137,22859012653),(141,24754744513126),(142,12252776573075),(145,16797136160921),(150,34291150495),(152,7297136859622022),(153,27563743892),(154,8597867883039),(156,27563996308),(157,17548597821494),(164,4258306302629927437),(166,8670639898833543),(169,1163753587530411975191178),(170,3501489495608204420),(172,16868546303148),(175,7262089777528337),(176,19257708261908),(177,21640823327),(180,254),(189,12665898739848),(191,14661992661145),(194,1182763120097559780877466),(200,11016496293518),(201,11016496292491),(203,6838640511356036),(212,49365140),(214,15143559574164),(217,28637741189),(219,3876957338484241),(220,1750392832935080982),(221,10068167992557082),(222,19662099983374),(223,3091958432413905595406),(224,3808369918563359245),(229,11016497343630),(230,34273575071),(231,25543392910),(232,16314218419850),(233,34273574542),(238,16241463478316),(247,66942647),(248,8142874722520726),(249,39209687077),(250,28368513673),(254,3948149370017293),(255,3392347022556472452),(256,3699591022661129),(258,20217230548007),(259,20217228447238),(260,20217230544390),(261,10351222040579590),(264,199463),(265,30917873286),(276,28370107059),(279,5992627891886604),(283,17209721459866),(287,31858448555),(288,25012299410),(289,1894048284620624388),(290,10492233332577802),(291,10492441101620746),(292,4421882509936655020),(294,4261783715721736),(297,25009673866),(298,31455795371),(299,31452124810),(300,16105367230090),(301,31455794826),(304,4258020138482423308),(338,31724757156),(347,11407790846519817),(352,4511425704497862283),(358,28642218644),(364,62971950),(365,32945576108),(366,28641167508),(367,16448427742887),(369,5390250208644323344),(381,4439367835572841607),(382,6351137682297994766),(385,8670639898856598),(387,208749),(391,32677140652),(392,25012299413),(393,32529542323),(394,32528492178),(395,32529540754),(396,16174089332370),(403,8597930794108981),(421,12806297311397),(422,10911423485731878),(423,8597930790430773),(425,8846147426546359),(427,1750638641696484369),(428,3736558744915471),(429,164639),(432,21237891614),(436,8322989976095),(437,16240656540205),(438,4257884090161717293),(439,4257884090161717805),(448,24467533881),(449,24467505721),(454,16593122058385),(455,34291154103),(456,13147069030543),(461,8494579525980845),(463,19662509981206),(464,11052161512006698),(465,32935873173),(474,195359),(478,8316454741499949),(479,4006951489216804523),(480,2105997085067906918412),(483,13081982624938),(484,16105769883291),(485,19661701529105),(492,16246439516874),(493,6552823029590573),(500,22279762250253),(501,211839),(502,16868412056236),(503,30659676804),(504,153381),(505,2182737366376267289),(507,13765545857088),(509,12806291751487),(521,4402246326663850037),(525,58553407),(527,8668230820127903),(536,8670640303840903),(538,10102389892739120),(539,41755271),(546,32258727981),(547,7507624616862340),(548,7085755747341444),(549,7297070828166278),(552,11406618723912196),(553,11406619797654020),(554,11406619798702596),(557,55939717),(558,11970670339856969),(559,34146927188),(561,14595962014340),(562,16313948932745),(563,15696547383940),(564,9434640316897796),(567,3418322745441809),(568,16590439289497),(570,8670639898832007),(572,4294759446736347274),(573,32130567823),(574,15833181032070),(576,17555867409094),(581,5766898775895075376),(583,15833180768905),(588,8354461990884038),(589,3418735867608593),(590,27970078856),(593,1750639123141246489),(596,2226677025043123094682),(603,16108059989642),(605,16655798596275),(616,4511953607518947994),(617,1206513731101948720725518),(619,31730014916),(622,458919543002286356446746),(623,32797442169),(624,1750392831999753745),(625,22967089928777),(626,1667725404525515783565359),(627,1108825956158499721732),(628,22279223282185),(629,11759150042745870),(636,16383207118022),(637,14321487285390),(638,16383207117966),(639,16383207115918),(640,16383071587470),(645,10104592410645006),(652,26875039809),(660,16247378778769),(661,16590439289540),(672,8812479994763946),(673,88108),(674,19661164658193),(681,17555458440846),(682,3876132708717076),(683,4903334301642531342),(687,16247379040907),(688,2021310365301481487),(690,32805067465),(691,15146924716692),(692,16797136956052),(693,16797136160916),(695,32237715502),(697,14178668060298),(698,24202298039885),(707,17005582056097),(715,11971017158466116),(719,2272956331818542517910),(721,9856648229432337),(727,8071335862427821),(728,185157),(729,295535712162958065968365078),(730,1356409523169436475604502),(733,31729223835),(735,14175572082191),(755,23381431069204),(760,24202299085329),(761,66646113),(762,473643229883098932351881456655),(767,24202299093072),(768,12814822678501420),(770,2021521471535063050),(772,9432784883685892),(773,7011619336587609122),(781,4602202831495201954),(792,39220169229),(809,4439367835581750919),(815,1967268544432590345),(819,24755147166280),(820,213845),(827,4006810749037784198),(829,16453804856975),(830,34273574545),(833,53303467),(836,6733227524708517),(838,6561611630827821099),(841,19662509981209),(848,8811239547181722),(851,2995146326294041),(854,16797136956100),(856,9436912354597380),(857,19662509993503),(859,12117487992877),(863,16593392081550),(878,520199608588819305872921),(892,4367980190405057186),(902,17212950832818),(910,16317982816940),(913,125652),(914,32946890917),(915,51726893),(918,739186787666307326478),(920,600638190020214928398),(938,16593127055053),(952,34291182830),(953,34291182782),(954,34291178686),(955,34290130110),(956,4602484093718705294),(960,130288),(963,8596278272615957),(964,27687461007),(976,4439367421650088597),(977,32267889264),(978,34290130107),(979,2198555448270330287631),(980,34289608370),(981,6561611423455139883),(982,7298155903778819076),(983,31730014922),(985,30646815381),(988,203529),(989,207625),(990,1737170469836129591343),(992,201485),(993,150285),(994,8989294401258658),(996,199439),(997,10873943130142),(998,19664387989023),(1000,896327513966534466572),(1001,7281835314229838882),(1002,29577009812),(1003,28506688165),(1005,1749582148462719508),(1007,3718009644050841617),(1008,215833),(1013,6486041414677141),(1014,28491950096),(1016,201509),(1017,4439367835577029255),(1021,215863),(1027,8495816743920270),(1028,812775711681219406856),(1035,17548607307414),(1036,11759150178277902),(1037,204595),(1039,211767),(1040,1750498178957590033),(1041,2356309588417957430434),(1042,25012299419),(1043,217935),(1044,16588959996561),(1046,213819),(1047,16659698002580),(1048,8989020060222626),(1049,3811435706829984263705),(1050,8354875116201114),(1051,208751),(1055,32805065364),(1056,14110350187659),(1058,201541),(1059,166669),(1060,16452047937679),(1062,208709),(1064,31858451115),(1065,213837),(1066,1948551218563944980),(1067,211791),(1069,15212555105970),(1070,12116951122585),(1073,20567091776),(1074,31854774916),(1075,13837357107345),(1076,208745),(1077,16654183782027),(1078,7826077119501962),(1079,1792762621681473227908),(1082,16593392079502),(1083,25274689681),(1084,31854777994),(1086,8989227152667793),(1087,1750638641698058769),(1088,10387094950403088),(1089,7508316913742486),(1090,7335878509758284834),(1093,203625),(1094,144145),(1096,4602518593188234402),(1097,1206513735508808806535335),(1098,64349421),(1101,4241209726855632538),(1103,15695473642133),(1104,51730597),(1105,276136600307031751799606276),(1106,30646815364),(1107,27432946341),(1108,30646815371),(1109,3357086085000224287),(1110,32125832838),(1111,23932512403),(1112,25012299431),(1113,11758256690334734),(1114,11757088459231758),(1115,3970782161138690180),(1116,8949980400266382),(1117,6836922120737924),(1120,8811376984816277),(1123,11757088458445326),(1128,195),(1130,32805065412),(1131,16590035034695),(1133,12527377612857),(1134,2310156276534588028047),(1136,14181890072719),(1138,34291415724),(1140,4512023976665494671),(1144,974572552440638625308686),(1150,207685),(1158,729819441663666314783),(1162,19662099984910),(1163,3320642095519133743),(1165,8635318493599909),(1167,1018473647945519507741355025),(1172,49640493),(1173,2207706981807228481583),(1174,49624621),(1176,4006951487470917803),(1177,6486041952284717),(1178,16786642989582),(1188,11014206943758),(1189,12797954261562),(1191,20217633197577),(1194,12425591528131598),(1198,16590437715089),(1199,53310635),(1206,33215058577),(1208,34288004767),(1209,41759374),(1211,28494066265),(1212,3429221895386463285),(1216,28630398085),(1217,5588619561984085017),(1218,27556656276),(1219,6203462870114831),(1224,31854512772),(1225,14589767248414),(1226,14589766986270),(1227,11016497345166),(1228,62964288),(1247,3716533751274545679),(1254,4169151857939541654),(1256,25543124622),(1257,27295045803),(1258,32528492181),(1259,14311925762056),(1260,32126883466),(1262,34288008379),(1264,27030023335),(1265,199467),(1266,7473132143201416),(1267,31858448015),(1268,21516594318),(1269,49888921),(1270,32529540747),(1271,1885176834432374691853),(1273,25682598059),(1274,203557),(1276,64342195),(1278,14112767423633),(1279,32408445073),(1280,3753197108367465481),(1281,600638189952170999322),(1282,20217633197574),(1283,14592193390640),(1284,12806291750446),(1285,16449637535375),(1289,27971127435),(1292,2180036724131590336565),(1295,8945497771111967),(1296,7254583902216719),(1297,8985096865277087),(1301,34124104238),(1307,16995225774225),(1309,55634496),(1315,7335878853892539431),(1318,28485937760),(1319,14593267132472),(1323,53516352),(1330,600638190227451559449),(1335,7467624224297541),(1341,896327513761860304401),(1344,2032750367912719618694),(1353,3753903143583244332),(1354,3826243864808688186),(1355,4402421487757451276),(1356,5638851964182024),(1358,8493544830476936),(1363,4401999271676662320),(1368,24202297252425),(1374,7568867561991580686),(1381,16792280164364),(1384,11407241090701833),(1389,13012050987653),(1390,1108825958437524884998),(1391,2272360834531140127894),(1399,14183077026321),(1405,8597654827487280),(1408,16868141275181),(1418,17557083487415),(1422,1626381703966952278029),(1423,34291178707),(1426,4257883677039548940),(1429,31854777999),(1434,15903242946696),(1435,64342227),(1443,5782117832741),(1444,13081841052814),(1448,16247776430125),(1452,15349722466349),(1456,27690344069),(1460,34146920512),(1472,8597655107217461),(1473,5766898775895334417),(1475,6486178019953173),(1482,17480431259294),(1490,32123213455),(1532,4258024827678390317),(1545,4602378753078287010),(1550,4367592540483716258),(1553,6203463698489870),(1557,2092913038017704470),(1559,16243074618532),(1560,4401293662086260232),(1563,19662106279438),(1565,7572182309449),(1566,28368791186),(1570,19664389037599),(1571,1206513730503195102030862),(1572,33746417824),(1573,34274623127),(1578,34290105531),(1579,34290103967),(1580,7047339143139972),(1585,32004476087),(1589,151333),(1591,17548210693279),(1594,23381421615641),(1602,3176315377472005680),(1603,14664816476313),(1604,38401764895),(1605,7984500744212),(1606,6677218756628),(1607,33737496747),(1612,8385307062066700),(1617,2179928567371789265456),(1618,4401999412722935820),(1620,11440149525961220),(1630,3176525657860753940),(1631,14112764532358),(1639,4601426638418310795),(1641,14317315236494),(1661,4512023977606608043),(1723,23098318353),(1740,3392345773231579661),(1747,20079521843725),(1759,34273581227),(1764,3699591016882185),(1766,5840366359381545476),(1771,8597929985124405),(1772,11971292707461705),(1773,8989016565060799),(1793,7261737451814929),(1797,46),(1800,3753481068554002485),(1802,4830535838628321796),(1803,6909078241572869),(1821,25684436647),(1823,4295743298371876909),(1827,17211863168158),(1893,12942926991405),(1900,4257884226808998421),(1902,2236405857767107429538),(1903,4006951487739353259),(1904,34291142295),(1912,25684423319),(1981,4258094769580038669),(2021,7045132183702080),(2023,16792295109170),(2025,605631542721451687497252506),(2027,729819441732654226975),(2031,2180469070110274905133),(2069,20079520532996),(2070,16998448837256),(2071,18151609473545),(2072,28507736741),(2073,31586339477),(2074,4348943173467318929),(2075,33204570265),(2077,5588619768545176086),(2078,6836922121267857),(2079,52),(2082,7507624615810182),(2084,2182033468607962120),(2085,32125832847),(2087,32400841389),(2089,1206236493492571726492822),(2090,181077),(2091,27025817753),(2092,13353362459780),(2093,27025814164),(2094,16247379040923),(2095,32537422484),(2096,16995225774216),(2098,28494049876),(2099,14320675143825),(2100,8493750586253966),(2101,27556658836),(2103,4511425704485265035),(2104,4511425704489997978),(2105,8811378329081483),(2107,32242981481),(2108,20217631100425),(2109,34154279536),(2110,17002756412040),(2111,65923812),(2112,16247378249867),(2113,211743),(2114,32932195507),(2115,9439381952926724),(2116,7185872891183117),(2117,125671),(2118,8494579929420973),(2119,185137),(2120,1206513730503194565161998),(2122,16313948932740),(2123,207629),(2124,16860746438821),(2127,9471478259026436),(2132,19661701529102),(2133,4602343361617167522),(2134,187149),(2135,970258182476773200905),(2136,16450705760399),(2138,17548610459295),(2139,47270111824),(2140,15830223511716),(2141,31455794831),(2143,11440149518095364),(2144,32123213450),(2146,3500820990655270020),(2147,7047339142091398),(2148,8493544826543240),(2149,13150433142418),(2151,17549017314994),(2152,34124103726),(2153,32931145365),(2154,10774465837557287),(2156,28494080651),(2157,32928516740),(2158,32928516757),(2159,8596684682844709),(2160,12942928594989),(2161,10492233734966797),(2162,10505161318356519),(2163,8597104266338346),(2164,32399263889),(2165,6627467443128463),(2166,4401717383694146085),(2167,4511848055745124499),(2168,4602378266265078434),(2169,185097),(2170,529875341137305143610372),(2173,185125),(2176,17555867407024),(2177,6836920374334601),(2178,13353362465417),(2179,28630400660),(2180,4602061611485199522),(2181,64346803),(2182,29577279136),(2184,27563743904),(2185,17555867394193),(2188,16593123631247),(2190,8988400770710690),(2193,3699788616700867217),(2195,3212767088511310378),(2196,6274934884555307),(2197,8315766739854381),(2198,12806281805875),(2199,32126884011),(2200,3320915998990948907),(2203,17556679805063),(2204,2180469415755275064845),(2207,7331291516149805),(2209,4602167298820759696),(2210,4401716971380695085),(2211,55937177),(2212,25009673871),(2213,4259644135578884772),(2215,28630398100),(2216,28630398105),(2218,3212766661833941013),(2219,28628824721),(2220,16241463476269),(2221,14389802781321),(2222,8036082504790192),(2223,20079520533005),(2225,3948284123815949),(2226,31856088719),(2227,1804118820294498826),(2228,185127),(2231,32126883471),(2232,39489129999),(2233,16866927020693),(2234,12674015933009969),(2235,10492576929961482),(2236,14177456166025),(2239,20217230544393),(2240,17471555813441),(2241,34290362002),(2242,10312046829900804),(2244,4829407945452687876),(2245,6561189349643294764),(2246,7257884856958479),(2247,4582205921134403103),(2249,34154279024),(2250,32408428655),(2251,3212344186721561108),(2252,29046966420),(2255,31733160643),(2257,27563999386),(2258,4258307129145063480),(2259,4602484304986602658),(2260,64072345),(2262,65880212),(2264,14664681468548),(2266,2273315703342694476946),(2272,64349349),(2274,19661701529113),(2276,16796194261652),(2277,64317093),(2278,34288008375),(2279,2179927578348851841556),(2281,125675),(2282,14937676148402),(2284,8600753133669012),(2285,25279158947),(2286,2309849960700758283930),(2288,8315621627681297),(2289,17548060966970),(2290,32529540757),(2291,31854774933),(2293,8989227832695505),(2295,6605676246559),(2296,65894548),(2300,7754883076814996),(2301,34291178679),(2302,137993),(2306,14584800133173),(2308,8493269549920913),(2309,8597583968921656),(2311,28637738137),(2313,4349224923863546554),(2315,8493544830476942),(2317,4849821353400899628),(2318,9912264712749),(2320,16589353202321),(2321,8989227818249374),(2322,16317309628629),(2323,8493546444507281),(2324,14114515927185),(2325,8989227817987751),(2326,19662508932622),(2327,188199),(2329,16315023723140),(2330,2356363878522562372770)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27835,get4 s27835 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27835 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a3418f06382153d8cf623cf8f2e5854f635828f2a5844f4f34f8a8538ac10a17792ba38aa1d10c8c32208548e32d588e13ccc5066634f271758a85289ca26584480f203891522cc9ae26c88b260e4e3338c965926ec94e28389b93c1cd8243a4efb54188065174ef7306a1713b4cf2e49c41a702981a53a2cf2a5964e7f6cb8f4e7a84e7b21193b9394d8ae2118b1e5a4432b211832a1e84e273899cf5392c6d60ee4e2b4f093c9389c87e7304a1705f8a160dd452f14b8a85386c94e05fa1222b8988d374c61256448bf5b48dd23c288be58d4dd358b8f16591465f197a34d370c1d272f4daf212865e0964da734b9db9367c3de3c04d9385a8015184cd923cb8611364d6423ce959d362cd8a55c4d8f625902d249cea60ca8bfa21198ae24993b9362d5fe3cb9605361cd863629dde14299c9362c5021419a81361daaa78184fe80e49f704f877d085c19a0eb8a5a27d91a2177a2060854d7713898ed356d22e3099b1a7868ac27a74c273099b2a15e9e3130edbee7d2865a7c74c2715385566c349f70eb89f5250c9427b5964a1349dc527dc19a2968d5a2c689f62558c2630ea0d235593fd356c19a4f44d532e3879d352cd4a35484e613a9a8d354e28a7d94d4b77a9d9e13c99d1351c6827cc4cdb894a24d32edab21969a512f2c90e2f24b332b78b31314c562440806d2f2c09e327a1e915bcc523a0856d273def215c9b1d22ec05e27345cb84785c9130c4c22a144f722e8bca68a84f669b4bcb14284f27d148bb7cd9a5e13e9fe11decbca22e44c31de8cba33684c61304cdb32e9eee13c9a1d32ec4f613e84ca6824a7b29e9ba9326c5627874c973108e6e012861a3864c3730b8e7a8da49f729689f5303c22674249630899cb11b5c6d62584c03129a29204e83952fcc4c66fa9bfe1909bed2f1c4fa7a64bbb2ee9bde7b6865a7ad4bbb2ee9be618f9ec52eec6721909bd92d8c6422ca4b336f89bd613e99592cadeb268884fa7c64b271329ab12b7cade13184e26fe4adf65784ca65b46df3d98c228f244b312c95b645246db1b786d92a4d23635649632588a9214196392a4d9b213599fd29fd9d21319d7d29ec4ee1329bc129de39e50c4a632988a766fb86527c74a7719a863a6fa4a63761a2aa6ea4a4b190972d291c4fa5e644b33078c224f684b1290c89e288991928fc6261208c3200f84b128dc4d66fe44ef6f89bd613b9ba528ac59e07781c650049ef71a9d0218e9ce927acbd684047b334f9052299a44e1508fae4af87b1279c3124c049ab3a987a1258c6d67669eae1349a3d207c23e0b0433312b8d0612a83322ed47931d587928ee47f71fd9412258881e20c933d258d1564cd494359284e21419d65249cb067e948c368986426904883211944521ccd9e8c5485f317806a22841a704c81a5210cde2250448b338857e1224487014848520ec83a210942d216c2266689cb21349c71210d44a3ca945120ecade3cb8f3e51647337c29aa61349dfd1b8e0ca4bb8b262cc92f51a4c9262d6468b1a7a3ca193465f3a78ea230da21118ddcbe6429cb9184cf1e566460b2ce8b2659046032c58eed17fc5da2a1456f0288c9e15895b914ecb5241745373c894f914cc57a1629e7514ac536148e1c22a1451b2cd95f1102c53a5fc8a850e0ca9a61e4047011838260342bb15982b9101c5222a143ef3698cda2628d1d0f6cec660642df1468a85011c97e01142bb328840907ed06e35a40d72e8963d016c5322a140573b19689003c55a8bb400b0029722035844a015800a5c882865e5978a5dd8e8a003976e5aa81fa5e08b9e2e08c7a5e389b613e898a0fd93ed015c00a5c8805603582865e5978a5dd8e8a5aa81fa5e0807e2e78b82452853210c978e26d805a262977219094910a1ca962a38e4907eca8e00297223eb80d624aa0620158b9e2e089b214c9141035c056003976e00297222e78a962a38b8259f81fa0ad978a03585325aa978e0748dbe09797828188fae26c8a5e2988e4a49e92163f68e2e5e5425f2629b9107ec00a5c8805659f800e5db978a5aa81d203584ba14c978e3138dbe07e978224395a226291fa44c911e3008cc507ec00a5c88b9e2a38a9a2e0a0623eb808e26c827a2978a625ba91de48582523f640d75e2800a5c8967e2c08aee450978224f890e07e81f28f3979603596e907ed7825aa800e5db8b9e2e0978e26d84fa4f740d759f800a5c880d65dd91425e0890e003976e2a38aa215b93e2421842e108955a5d685a283c415f2d88cc5035d6aa5e2967e002972201586f203596ea0ae8aee2c28302003976e2a38b02074815e8188fae450894214c8a5e298978e36f91dd057c00e5db967e074978a002972201586f203596ea0ae8aee2c283022c0978224f9b92243898a4a6978e19c81f25e540d72a38a9a2c28aee021808309e80770d08305016ca962a68b062c2862e56f8629015c00e00297222e98ba22a58a9a015879a1e7862a1b286aa02284622e98a8e2a68b8201f827a0b5835d) (ReplayFast.packedGroup 6 0x59695c247891767d38efa1fe83de55251e337f871a29995f261d961945ddc16449817a4789cc10bbd5ce5758f1e57642cf0bb82ce2c8440b0f283d210244971259175150cda215053037b9854e79a527b0f7a2dd3a8cea249e52af12e84a93cfcf3e4cc527b49e83ed49fdfaa776865270c4f1b3c695ad49ecdc6373a03949bc2da0ed521f33d826612d520b7469c862b09add476cf2e47651eb1df99f546ae0226d68ac27994fd769e81be6d64f6345d93d13a8c15a3a882d215284c237f8a663d8912e2a14f630f28d824688d7a35c8bf62f791260fd8f622d98f8a0718a9667d8432099a2223948fd60ed512f44985a67054ea305682d21528d824688d7a35c83ca3a8909613080ba01f810a03ba20a23e8dfe080835206b835e2d68b8227883f686c84ad278d1a235c8bf60f290622c8822a0ff40bb4258d723608dfe02e820a0ec89e2118912e46883ca19789f62f691a21ca8e461aaa469278c3ca16f83f644889f62f68b5902ed1a22fd83ca07da2de5d2813227883520f7a21a36383f61188b8206c906202e4ea335c8d8237f84c23d891aa112a2b610c912670585ae3a89b626d999426d09b5a3a3a11146acd8235c84c23d881c6449512f0fd9b7e1ca49f736091a235e8bf627d51274cd932927dcb663e2865e2a589f516fdb7e16f512336091a235e8d722fd8b664188f8a2a5912527dc9f667d4f6346883ca5d2a1e23d1c1aa62ba2dd326cc9a6c7854e6c44ea306f85626794c9b1558c99368c1de0749a7d367c46e3914d6b2f68e4529bc45632aa17116cdd526bf9dde15b9de9056cdee056854a7d69f5e7d88da249ea0ee7d98c824daa38113de2d283c43ef49f89825938f2e59941633288d69056c3ee1528dee16c84f5001c15a001816121cc3128d145b34ab83ca468926e16c80ea3d145b34ab842e130872a3c08d9e8fd85b247a930113dc3ee37b89724ab927e21f84f67f79fe67f888723138c9244b911633089833ce915520ecea63a88f8a884841a21343ef152883a0fb48230a3882120ecdee11292ae49f898221f8f628ada3491a9c05203643ef4e08dee4ab854a0f2927a1a98bf623f91a20fb8c86818808e2a3888e2d3883a1caa39a8fd86be4e68f8920ed27e21f898238984f66399a5e07d921e6d043ef4ab8dee4e086a649f887e468927a06d854a0fb842e20e83f646a483b0f28af6448966a3e2a3f51a9d2ae37b854a453938206d84c249f887e0fb842e1a983f62a185a220e46a7468927a0f28af64488d9e8fd86a63a88a6e48251230f29386021872a2238f470ec8e463d19d251a9e39a8fd91221a953870d4a3e20eca3f61ca4af72bd8afa4dcccb685551ab3208a8646a8f464dc538337b92ae49bd26e49f85ae20e43ef69784f66399fe67f8a34a7f580520588c5e3e3860e0fb53034c09e761589b69150d8360768011071c1c660d81be61444c315084c1260d27e21f8f626979fe22609fd9071c1c607499414dcda8e13ea04549fd332569527b83da32549bd27e49b8f1e49e536b83f8e6a3b8535b4f1a1c94cdced24a08f3a49d4ed33c88ed14cad2464908f1e48e532786894394c3d14224e49cf273855a1559b694c0c56615c9b114bbe2e263583e54accbde436409b24380994abcdc636ca041234c8d23e1a2bd234c06623452a7301a1c54a8c1be2b0440f153840d278ccaa33f89e28b7a0960f78d954a6d3c600352631538c5a327815644391121088fe21038002815409b0178c56026a1e68ba521f014921e8fe8099318c15687d8c6148cc50e04c90d9048c12248c525f1439749493c06a076897e84f816148cc1c248c524b01aa17e22852370ba82e20d45233241897e315a2cd48bcc4e262a15d487c1228c451eb340a17544dd1368c6817205f923144dd1ea4d4817a4c54eb333c92be16084b529ed2be44d4a373408eb113bca7a13b84be28d42270899d1d3ccdd1e3cc9c5d091cb524509236091502b7799a8a1349ef12b4cb5240a8ad139bc5da90b483f6cc998d185ce6e185883d485dd2215f9ca1484cf228f182d1483c3f63bd520b85d820d47ec72681aa0b5477cb16403518f0fd8a852dacb422da4e6316b8e61462cf224e4518763481ba6cb517f226a06d45ecce20278ca215f8d6b103a45e35a4fd70b68fd5455cf363c8965144ec3de0b45103176953943dd2ae22792b143ad48e40243770dd817e3dbcf6e3f450bf05e9b3942ccbc253d509f4c99329425c5de1c648733138871117c4fa117507b3159b990cacea60ca49e70eb89e5217c98a21750773169b4d33dc02e65f4c472e48cf52d9cd7a35c91a231141470148145208c8222d9506f1fa9261419cb4a41950570eaa245414d8464c381c654c502b38485393dbd04e3db437f0df8f6d405ce6a9114e6305c8e612afca662af4a172cd8a153ffcf2e5864df73608a5a3d2982637d4f6f2538f6d3fad0628f54fdb1748a853f1c8ae26b4fbb17482093ecc80a5014f9f299a1193dbca0a4634f6b3c493a1085c5ae)) (q (ReplayFast.packedGroup 6 0x27ddeea1319a8124cd9e61539a09248cbde8fc45e33489a2d0bbcf7a76541a34369941058c1620048f3e02e82d20588012068813215b8d3a43c41a3004816236682ee33c8dfa11685e22998a6a080810606da12a06884ba3be41a32a18d560689d95178c2ee00481620f48cf20b491a21168dfa1788d3a34f90623b889223e245e333c8a8643c813a76585e2068cc720688e8235245e31168dfa3558a5e3c690ba8d1456f4688cf20f490623d293cd150db2e0709f55145d1a233c83d24188f4a42842ef02e85de004816214585e205880128b291a214582d233c83d23798d06705936a27e82ee2be8b16418893227d41a376585423128c72352856e16c9e367d89b2e02881a116cc4ea16c50db68b81ce69f4f7b15b8d493cfc51e3cdcc7a45490f13c6c02e8634efb4829e367629f626cb92ee7d44d6b35a9cc13a8df5213a9dd515bda2e679856e650492332d89224614e8b314994136cdd8a3489b2e7d480660f98f8670a4dab07681be6d74da333c8d55361d73e5e784ea5af49df2778d867d58da263e4d8707581da63449df68b8da260d454315089dd348df5225f9f55277df6236a9f59150cdb2373a03d058c16202e421f6a29a0a087994114cc5426349a2e0759f55058cd9a36180123c68c7a0f282d23b3853227791a237e81ee07d8a660588d3227cd0624cc8ee1058ce8a3488a8635589f21318cd67879ef205898c13a2da8a6799a0a45e9835348ce8a78d49df14c82d236180123c691a237e8d2231e83ca34f8d324188ea23b889de3e288e629c4d233618a8670589f334893821318ef923bc9f26ed88ee8554f1b36185293bede1e1599ef1282d55e28295853b5ca527054ea341893713a2dea27d8917a6344e7f47f92023cb920538fcb0a0c04d873618531364cb8a0d7453314c9c15361d2167054d2b7749ede1349a75348de367a8857e7d84c9b382a38120fc83e73049cf2738e7d22ed8d26cb9f367d49f5a3a388b9301d27a82547df32687dd071cd223018d29056c1c60564d6b06f9add058c09e0584a833b88a824184cf77b9a27269f41a316581a1326cc9a69f81ba6d74c9b07581ca6504a533268f791a9c09e1a94a33621998e0759d15280cb8e82e458b2f78a51004c01202e43ef5d797ca1a397b102ec3ee3cf80ba3a295a902ecf363c6401302e858a10a80ba15180122f78a0237885d62a18d065a882d2035936a4cd92b22be8b1e2c5813a82945932f7836233d8ba6436458b02e858a28c850e0048bde341859226d4a3302e858a0048bde3aa8a323788a66705853247881aa010887128cc9ae164cc8602385d6452458b02e80121518bde28c8de21758a863a89c1671f85921628d868a480428864a331518bde280c9b21758d0527dd12627d8a3a28691765888f2256149f72429556287955d244c7ee242ca323ce8f2257a47df63e983607098510bbcd6a79a422780f821e6d8419f492990503fc7de03f401308980ba10a801103fe02224498f5004c22602e80fe3788d9a111844217585de2a182ee80a801280b9e6a69f9fda0278c4e1388e8e0689ee6497a25e0679b5d0bbc5de1758446378930e0b4912636082ed1f7c90624298fd089c0fe02e854617585de2a1a25e5d28efa705819f0b491263608d9205e817244d932645d40ff1f780ba10a85d608982d21758d0637a85de10a84460f28bf64cd936a4688afa2c78b163b580fe28080c629c893e023a06282c846d03fd36a39a8afa4cd80d62fd80928a4923204c80423078e7a2f6819e8188e3e03f9d1e7469d1227d9d25089ca86705822614c53836a299e615f9a094cccb8a6245217478804248547df02e85d61f782d13bedb6665085066bf4d87774a01a318c50669d458b1628efa14193811f7ca865a88d861518d0637a8d9a0359b7e70585de4da8afa2c58e724cc8a023188a723a8843a109893e007802e12b90da30787dd318c58a2808a7223f8efa318938381085966d9536b3b88f4a64753374ee991e3ba53332a185468a493ba0108f313a8cea279c531f2df931d225c8961098baa32b8ee14c9cf3a4de42274788042089524b630821e614521f4c994565148f1651852174859c85478d21e4789e7615d9ef1487dede807857e79851e31648586787518723b8a713bedde61659afd3a8d9e61419d51162da8a1659941151c546617453314c9e76787858a6c445333a8853215f9b693a8def21659b1d0bbd5de0bb8a3a28695f935ae0321659b5d27dce823ad89f6537961927dce823ad95f1278df560489f51102c98a49240bb3a880ba7d783ee36d9f59056d18668b40bb3a8979e102815a35782d23608dfe1528efa7d98c8235a871a1308a6635e8d8227d80ba2e38bda042807e08080ae2d689e20d44d6b10291a235e854a3578d823be9f663208f8a35c90625e797a235a84c22f7833267da22248798ae391826e0ed4d6b3578d821528efa7d9840a35a84c145dd6265628f2e5874d6b3208d6a27d4efb7d69c167d78e823ad9626) (ReplayFast.packedGroup 6 0x175465f21293d5180cbc20528fa1178e25e3008b1e4da45d736085ce6ed8f49173cd821808901172c72a10e894116cc72a1c18941161d84a610865261340a70298a8915bc7fe532451f3a5851e3b24543897933514cc7ea2a140a71ad891500ec8da2d08bee0a38e5e48f957900dc31200d803a54040370c495023c6801e00d80a63d842cf24782cd147c76a8e2443b46d87010e3c96e11b438b20b882a4c542273c39cf21a09c55087d8823709989069d47652741a3397930500ad3ae61a865200a412f0949c3d041c1d664d40ff60c8d7662f409b204a091004c0fe04b843a004812e02e8dde37981a2026a2ca17785d62a19c16449810689f81d640a8a3268280421618d29068c0fe10a812f03f809a004812e10c81a202e412f02e812e02680fe00481a314a965634e82d2301856d058ce76915412f0048c7a03f809a02d83ce02e812e44982d2468853220f865e376838a058883a30a81a504bc0ba03f801231e809a02d82d2468812e37e8a6607d81a23558c2a33a81a78fd8425068c3ce31e865e34c81a6418838e364a3d504bc2d203f83ce02e801231e91a21978bf602680b6339a0965058d822d98eda91a8dae06c8a9604d812e2ed8e3a34f91d2391415b0b480ab468865d026c0fe056843a056809a03f801202e81a24688dfa4499c160b489ce02a9b7e2a981a502ac01233c80d62fd8dfa4688d9a10f843202a83ce85c88963bd8c8e32c8cae19781624da84ba34f8a7223f892e24a8b22087838635a9a2d087c21e3f58c5633191123f88c520f98225068c0ba02681a2004415b026801205680ba37987de44944ab0c78799056c09a0569125089c1be6bf421f6a081be6d841a734e8d32058c3ce20e8fe9026c09a054c5de02e41073489835026c1a62a180ba04180fe0588dfa29a8a6610b81b6004a1c233c809a31d8d55026c01203f842e2a1a1c233c9d9610f8d9a089809a01a8d5631c8d4a3a0821e4448f8242290f2047815241e98d213a98a1054c06a12a890a227815112adf9652b409b68b994260d809a6a242273a89a79069c0fe058843e08280ba0048d3234e810646883ce0b490623b883ae20e419f2828a222839555058c1622a1810602e80fe004819e10ca1c237e8cf22998d560b49b7e3bd419f00480ba04181622a18d9a06d820e8648a6a119914e31e8da222e89ce27d81a60678e8e21f85ca087cc563338cc22438c9264141a70699a79058c10602e91a203f83ce0048d3a34c816237e820227c82d107acf1e559416302e80120418d3e12e8d9a06d820e29a8466453851e22e816221f819f7f99a5e8b19ec9058cd9a06d852a0838a6a45388ba173902640791163dc93c6087819e05881a6315890e8baa05e6da41a7809a2c67b841630899ee9041c0ba03f8012376810610f820d048c05e41e410700480ba37680fe0b4810629b846604481222a185be05841230f78bf60048dda03f8caa4688d9a0f384ba34e8d3e37c8f8a2328a9606d852a08489fa3ac93b20d1811e70b81a6173887e6d09fda6979fde0489fd5069d02640893ea3e0814e314410700480fe02e8dda0414163870810710c820d03fc0fe0b4816202e8d820048dde07a810614a81a612a41a337681a244944ab058801202e8dde37681a203f9125041c2d20f280ba00481624688c7a197810603f8d824708dde12a8a8644b9cc112ac01205880ba37782d236080fe0f28dda4688c7a197810647081ea1128e2633990623d18d3e4499c1652b8daa0bbca1228b9585041c01205880ba3778dda068810507ac0ba0048162377845a004816202e8dde37689de03f82d24688d8233983ca31e906219781ea3d191c236c8e7d07ac16202e80123768dde277810703f810639f8f3629441071478a5239f40ff0b4816202e8d820048dde0bb80fe116852a03b81ea8b7813236381b103fc2ee00480fe044810607a844a432801205880ba3778e2631e8dda34f851e8ae9c1652b8daa178893225f9d1103fc2d20f280ba004816237691a231e865e0bb8d82377821a0e296c2432801205882d22fd80ba36082ee0f28ce637691a231e906235e8f8a1978dde086838a5b08b662a58d3e1479c1636a80fe874a0622d38ca606c812e47440ff0e2a12a12a80fe24244ab1fb94ae2888a090bbc1b602e82d200481623768dde3668bf6339820e0448e8a14a85422a184aa3618ea60cc8bde2328d5631c82ee16c89e1150c01205880ba3778dda36684ba34f8ac2232854227e91aa705890a2418dc93a2c16202e80123778dda0838106432816202e8012377851e3b54ac37d59b5e80a8ac279a4dd72a58e9e1258ee5372df5a79b85626d84db37219cc21539ca136ad3027d549fb36c9a2d125cbf63b691e90aac3d20aa9172125885108cc232120454336a854227e4dab36a8dd63729f5936adf56373a029348d8c213498a1314d9be0f99a79150cdb217391aa40993ea0f99d527778c526bf41a30688daa15049fb68b99e63a29a81278db2e2789f59))) (q (q (ReplayFast.packedGroup 6 0x10c843a3568c120609e9e68a9f460fe9f3d060c5c240790223e48f820604c136d19b5264f83fa6c6418306080020288c126784f3f8f588512a1cbda14c8a8622b85de1b54dab24c81920eb8bda0c483560c9839217799a52a1e44a34e475f11b81421d78f35062c3120eb886e24c8bfa2998bde4c28a8635d818a257814211b87729094a8729985de37f83120eb930a24c8daa29985de086807a86c8f4e3a88f7a35b418f0eb818d14fcf3e00544bb14f8a8512cc4ba12c4a6f12e8a6d187c4ba1874a5312e8a5122bc4ba22b47371cd8a850fdc3f62a14fbb4838a8527cc9f22a14fab8758a853e7cf9e2a1454312e8541178c4ba1784fa312e9335164c4ba16442ab0aa8a8516fc4ba16f424712e824539bce6e2a14f8b4408a85176c5da2a14f7b12e90f11b7c4ba1b7433312e83311e0c7822a14a3f12e8a3d1e4c4ba1e44f7312e9aed36ccdb22a1449312e849116dc4ba16d47db12e87d93d9c4ba4724f638888a853cfc4ba85a4f3712e991d3cce09e2a14f0f12ea291341c4ba3414efb9138a853bdc4ba86d42b312e82b1099c2662a14ed73ea8a852d7cb5e2a14ecb9148a853ace4122a14eaf12ea0e13a8c4ba4324e9b12ea3cd11fc4ba11f4e8b12ea25d39fc4ba8604e3b12ea1b938cc4ba4f94e2b12e8f65024c4ba0244e274358a85344c4ba3444e1b12ea1311a5c4ba1a54d5712ea0650fcc3f22a145271498a85143c50e2a145131448a85127c49e2a144a712e84a534ccd322a14d3b12e8d5512bc4ba12b45d334e8a8514fcfba174844a14f486b1f08915201c3ae36340a720180a51cfc7fe21a873d37dc55e32f4d233489d6275f8642759466b19a863e3074df31089359064d1a206443674688365172d1a217242a746882a503ed1a203e496f468896d1add1a21ad48ef46888ed0aad1a20aa4a834688a8120ed1a220e4af74688af5372d1a288e45db46885d9370d1a291a4da74688da536bd1a236b4db34688df136ad1a24154da34689045040d1a20404953468895103ad1a203a4d93468a20935dd1a282241af46881ad35ad1a281e4d4b46890612c4d1a23e2432f468a0b1012d1a201243072bb8b0a0c140b34688b122c280b20cba0de012438b0e2943e4d94903352970e2404d4b6e19b8a18e9b79292ca4a5cd97da19597a9292cd4a2929751352c63a19b97c1301cbba3018bf134fcd3e69c86566914d3f18e866e6964cdb3368a62499863a18f8cf1301c6721968c052fccbf26524d233489eda18e9ec5348c66e1959eb533cdba61319955282ca0a3cc4ceb1b68bc613284e22304cb31969d0d117ccb22f1863e1179bd52f1cbc66804cb32b784ca138863e68944872438485329cca61b64caf1b68c9618f8c5130fcc3e32b9fa2196a01532bcc3e19c863e7f44ca732586427e39ab21319f19325df2a69484c67b04c932c19181314cade6f84c3f7119c121909c2530ae40a38c4c1f3079ba529dca7675f4c1f6f084e26554a7778284e2674466b29d865219a9db21359eb529dca761359bde18e9bd9301e2627c74c0378484fa6754b1b0a49a112b0de3e7dd84027e047df1f7a1da7674327468886e0c9a08924ccb1a4698b1a2b08f1e46c429724c8a85039c29609b990e03991052c6cac23ce8f2e4734acb1f08f252b0d19e4718f2246f43cf39d83ce0f5884a0ab86ed2aacde61514aa71c387aa15b45230f483ca8ed85212a8d1a2109802e02d8f6129bd3a66478a6e1294a931fc871e1fd4a7f21e801129edd82767865a6ea458f6b4858e731481b545950a227950d205c8164c4941e2069419205c816204a31d205d346205933d064c3ae064488f09b8bda0c783610d9c3b20d9888d29bc46e86c4a533a9831e2fda19e76f879d224c31e03ca345064c9e606444f713d8cc5181c8b62248605172c86e06b45b316c85c9175ca4e1754a33546a3de4d54a2338695850d6c26e0d64a134d382c655f4a0b282850213f99a1282d9761429c7127ec65671649eb19a9d9d22bd1422a4459b05c9441102d5f63a0954d0cdcc5e10242a72a38e762fd8bde2b288ae16682a60cd895e27a8bb63a7912927cc9f209c49f70b1933927ccd3e28049e358693964a0954a42c945d277d49a5298e3258b49cf29e84b526ec64e188869d24bca5e3f1482f24b8b590fdcc1e0fd882d03ec26e22d80fa82c48233a68e66208403b05d803925bd06262a458f1639c8124cc0f2888491f18a864d240dc5618f9c5922eca6691048b3558a0aa1de489747c8f1e47d483f8ca8aa90c8cafa39a905d0a8cf1e4b5419b2d392b9063ca5a0668b1a0a8818d066c19a0c9832120bcd3a8a5460328b8601178e16a178470712f9261117c4fa11741a31c281a110ec70610e45db1768df520ae33e22c480347e8e291eccbc226e430b3ab83091e0c5da1ec445f1e0845d1fbc4e2654449307c84911facc3e32547df86f8a7d1e6cb1e7788ee50dcc2820dc476b287956d0e2c8020e247036fe9f762a89f8d1adc3d286290dd175c956) (ReplayFast.packedGroup 6 0xab884a1068c351f5c05a81f80ba24c82d21748dc214b9702205883a21a86ba81f82265c0845a1f58df921ac93202a483b21387f61bd481724c80ba1748d320b48d4a3708f491cfca7a1cf9bea1959bfd1cfc65235146f71cf86f50e2c38a20548238c2a055089c2268cb9b9d203d2a68af480b74389fa73847ff38291291f9cf8600147671d990491f5c2ea08083b51ecc932352a0fe3b84797352883a3b8474f7649f221949bf51d2cee20b447437bea2e67c546ef39d86ed1cfc73e77e865a76a473f1a086527ec46f77029bba1959c39168c5a27809dae1969bbd168c5a27f1865271045ff71a9cea1959d39179dcce66681be6ba45a31958682703456f3cb9375146d37a0299585126d36e029957511edab61949ad50ddd1ee02992390a9cad2391429f830872909add5a6e8865a7534263618989d066ded280284e269a410381f9c9a1959c4d029c0a63ce82d2098819a09a830e1ff872e81f89321e99252040945e02e92fe1c38aa63538e621679642449a2265898a161ec95f258682a63b24103098829e09a872e49480a63ce82d2066830e1ff836a24c945e02e810244985ae05c8f260dd962606a88de24d87b26b495f259082a658643773cc88e214689e1040cf3a24c83b204085fe04388ba18495f25868a16290962608fa35a43e419b3cb80a706691560668f22514a07e09a87fe0668f22029874253f87a60c38712398927617f8f0a598847a15b92fa0a08d26353849a3f28fd258c80ca889905a413962205f85a21d3855a0dd96121798f890ddc17e0dd894e24291ae27545e72f689320a98f9e242894a23689d5168ce762fd85fe24c8b723a4a3f66238d5e28189d628a820e236833a47482a6242456f0ec829e1bd8eb21c988ba441949d11ee07e09a819a3c8871224c87a615b873e4be827e0ec86f6040940d066c26a1e985e611e92f615b819a168944d066e07e09a847a4bd8d4e58b8bda3498fd24138fca41685e61e9856e167819a0c387fe59682d202e8e961d3944e155855a16b9126279a226579961e23689c6275960e2528f9d11ec93202994fa0a7847a040819a17986f6391a41511ec5e609a830e1ff87a649c8e62513419b179826a0c387fe1e9944e06683b23989271066d44e0b48bf609a87425968e960ce834a179830e1ff836a81f87a64bd83b6349856e35381b602e8f2a3f28fd2167962e416904e2a3874e11e8c0a155a226587874a2ed894a27588d6236819a242474b09a82d20da83b681f92f61d080ba17987a615b859e513a2265878d4e58b83420d2830e2ea8e9e3e7905e5838b4e0dd95e51d0ca8609a45e702994fa81f870e4bd86f209a830e1ff872e0da87a6513887e49486f659680ba3a58f261d087d60ec92721e581723f2905a1d285e618f8a626af805a88c81a91f5c2fe50347430d0826e50346f7387a352277426302982620298f2e3ce95051a6cf3a552426b1a6826a3cb8f3a552869b029869a3ce8f2e0b483de541469b02982d20f7826314d94fd065d06a31d8d39029c1960988f3a02985324a5419706580a614ca07e0a3880a1a1836a1e985ea0c38d663f28fce4168ff61d2a0763a48e5691142630298532098826b5508f2254f426381f826a81f86d25964197029853281f86f61e981962088f163bf9541065c0a614ca07e065954609a9661065c0a614ca07e1bd828e20287a63cb955217a873e6448fca3f3905a3fd87421a6854e51840a702981963ce8be5029c7a60658f3a81f86f63cb80a670585a27eb9625029c0ba3d980a61e9880a81f8d822968ee22c5900e059a45a8419072245859e37e40a781f82621e991260299c15098c1963cba439065c1963c8a302065925281f8f221bd880a1e980ba51385a2029886a7eb8ed241c961e8418d829168f4a05991dd065c7d681f880a1a189321e9966249494520c78bf63d985a2029927606580ba0988ee602a8a8e2f6a2ae2bea44a41b88ae16c42632778e461779f6d065c80e1f5945216887a681f80a649d925259886f620281967eb9621065d65a260a07e24c8d822968f4a6ed8b162e1896627f81962bf96321f992fa098946d2bfc93235d8321203c7d651485a21e9a07e0299276598880a2fb83b2486886a3ec92fa58890722dba10648a816659689824198d82235900d1f5d452399a07e1bd828e20287a6168880e3ec90722dea10640f87d62faa4590c0c3420c04a871cb925128ac5fe08649e729aa0cd25ac52e37e483f25390aa343883d1d7ce1e8d4909d038cc4e03841bb28a940206e9a3512edf6a78f85767ab430b0c283310c9cc5e3d542ab2ca9f8e1389a41064de9a32584e2689418f3158bc904fc93206483128ab8bda06283ae21b818e2fe836a0d5832635d8afe2c782ae0e48daa04f875e24c81920eb8bda0c483560c9839221b8d760da818e06289e68ab8afe2c782ae36a813e0508bfa11b85fe0aa8406060ceda37b413f24c8d7604781b63668baa04f896a2a1925217f820a3cf84ba0eea2b6)) (q (ReplayFast.packedGroup 6 0x80ba1748f4e1019c160559d5e7528102159856275f9d7a0469af5055c342714854e712411b83f91b9030c6ee0b440bf02d806e02e85d224c86be05640b7016852e115406f032805a14b8456003c72a0b88459000c05a14b800e116811a032806e0b6800e030852e00080b601ed052449400301b811a1c980ca0b982da0b280020b4a07e2fd8cee5c686565c7406f046800202e89321ca841a055400f046843e04680ca0b8807a03080be02e8d9a101a07e076806e19581ca0038c9e0779a566808ce21c186b223f98b264e41df3278c5a41d92a23f78ff210890d21ca8cc61a188fe0ae98b26cf400f7939e1600399dd01bc0be076811a03280c200080ba1748f4e366840624c81ce01b9e2a67e9e96003c126003907501bc2e201e8c5a01b83e68af9aa2688913e23f870501bcc9e3f78ff210890d201b8cc623f872a62c86860ae9b75076c00202f8c5a101852e81f81ca07786567ac9a427e481da79041df3169e2e7cb9a267a681db37c8fde8af40c303081cb00080ba174893207340c30b4852e02f8c5a07280ba3d385d203281da29a913e0308ff24348fee84b800206d8d32366840624c8d4a3b88b123238cc208da1ce6908126019814d076c96a02e41cb04680ca02e85d234c805a14b89320d081ca0868dda11682d202a87962128d6a1ca41cb072800202e85d214b893207b81ce37e41cb0328342072811a02e852e0828212376843e64c9c15072c0be06d800231680ca10180668af8fee84b814e049a07e0d09c9a1959cb5046c00202f8c5a101805a81f8d3e34880668af81263fba12e843800202e89320468c8e055cdb23d482d1046c0ca016852e02f846601e80ba000a07e34f8c5a8af8ff24348d9a3308cc623f811a0b589bd04dcbf63918aba84581f208e872a10982ca17d400300080ba1ff80ca02f85d2055a0fe1d280ba316852e3d380620308ff24348e462ae8a9e1748d9a24c8dda04d968e3338e8e0b49f3e448843e24e413724c8135055e11602e893236c8e0e00087fe0328f4e01885d234c805a81f8e462ae874a37682d27059122368893a044843e44985ae0d094ae0bb89ed003c7e2003413723f91220b44003016852e11580ba1ff80ca01680be14b845a174a0fe2058e460a68f4e01881f20b8872a3f98a9e14b840600080ba36689320d0918235d81360b4a3d60848f1a23f81565a39c89000cc5a44391121088fe20f9a2be81580c267a9a120008c9e10340c30f9a2be68c40bf07280ba366840614ba07e02f80c207786567c59f8a6aba012076a04e376a0528b181d210f9921076c0be81f81de1959aae14b9f8a1019f1602e85d23668932076a2c6073a051077c0be02e85d2101852e24c9fce6939f267af8c6a01981268158fde4f1800e7f281cf37082d1030c63a19b9fcd02fc0ca02e8f4e101852e81f806202f81ce18e9a4e7ed9f267af80c204983e63768fde4a69fc9073df427fc9a6a7b483e604981de3f79ffe4f18dda003a00d030dfba6939fb60779f2502fc1f207280ca02e840624c81ce07e80c202f841e36c8e0a2c8829b2ae8e4507ec1ca02e85d20b481fa08ec9321ae80a907ee11610941cf2fe8bf62e58b9a5ca87a220d97f9072c1ca03280ba3d3840614ba07e0739f2668e9eaa1959f8a0189f7231b897e23441cf07280ca02e8f4e81f81ce79299ee1959e8e01881de79f41cf07280ca02e85d23d38d9a101a07e07381da07781fa15385c2409901e4fa93c620341fb7af86561d041df076897e1f983e5001e12e00141cf1019a1a1539c15072c0ba101852e0739a3a07299ed073c0ba366840614b81ce7df9e3a7aa8dda0499f8615f8ca2338848a487901a3b381f9073c0ba10181ce7a19e223769e8a1569c15073c0ba10181cb705854e1599f063769f11070dbce1949e45041c90604141bb1949a25041cc5649340cb03287d602e85d2016852e845a0fe391a20e0ea810609682d1041c72a85c40fb0ca82d1032c0ba03287d644a8e0a174a0fe8f582d1032c2d202e88161f58e46174a0fe14c8e1e3d3852e34387a603e833a11b810607080ca06e80a607282c628492d254794365708bc214741cb029a07e56a92ce5468a321c58b4a0a0901106ec1ba0728f2e3ce9395072cf964d741c30ed912a382820e3118ee106ed356462938d041c05a02e88161f58e46174a0fe03e833a11b912a382a11607c852e24ca07e8a383b208e81ca22d829a012813625982ce041837622580a60b19241041c10606e802a07381c260b41cb02e80fa1f58e4620585d283f833a11ba1163d38d3224ca3620088da20e841bb07281b9041c58650081de04140fb1f580ba39185d283f85323d389328a7831603e879a4414317016a07e240872a02e87d6391a29e0c6831644a8e0a0168816174a0fe8458f4e34c852e24ca07e02a8da205886be1168606364a2f2232912611e952607385e5205cbf60b4447b11e9ac51f5c0ba24c805a0b48f5236ca07e5c0840608987d60ca915e0ea872a) (ReplayFast.packedGroup 6 0x3eb97b65a097ba262890e4b7455b2a381f23eb855a15f825218f90f65ed457f2a381f23eb96f65be9676262890e536455b2a381f23eb96c65a6825243d45435ae850a5f2452f5ec850a5ad44f75d7850a5a944e73938525133d6d6142982107cc1f22a3a0623938b9e2e0873602e44b3534870a4b5405701596950cdc4b25f883365af44b32c18b0a1b984ce1398ec614784b25ad84f65a9451f5ed976213dc73a1a394bd139d80612c96d5133d6ba5f384b301a898a1fb885d12bd8063b197e1122d6be3b196d507cc48a12b852e01f84b23bd8ea2112a07e07c851e13d969a19c96d512cc4ae23f8a962a68b82150a07e0a180020b7800a3b5862e12c84e60cd84cd150cb822e984ae0d8452f2bb8b0224f451f07c96fe19c982113dcd0e13e81f25bb86725e944e75a696d619696b5133d6fe608865a5ef44b360196f619697b512bcb022bb893e2a68a8e021811609e448b2c08aee12243370498335122c44624f447b1229d6e13f8479119c46636144873018bba2fc84861319f3218f9f49121cc061219a71124c34235b448b34a84da11e4487301994a18f9a5911ecd2a68384ce67040cb0328d3e66e44675ab84e65a7445f105822e116c64e81f445766a99761959985030c0c2202441f6eba07d106c7be48844171a7a07d103c59a4c6817a4de440777d9a9213fa019031c0c62df91f5100dfe21389a5d012cb0a2c08a9a01243f76a984da7c243eb3e885423b98e7e2c1999d0f9cd061df83cd0f8c3e26ab8e8669a43e33a095950f6caaa14a43cf3418f3616084a50e8c3de10e439739a93aa0c8437b0c493f90d6c94e283881205f806e0de85fa2b892a90d5c876004433f43a84150caca9e30a43173c983f50b9cf263ee403b28680390b3cf3a48442cb0eb85c90aec3ce36b42b31248001057ce16057429b12c82dd091cbda0d6423b16d800108dc3b2043422339a8dd5084c8ee37241fb2d58801072c17e3db9229071cb8a35440c706d80c64c741931f287ce52040c72df937d012c0c6012418f3b68df9057c78a28d40fb2e88b9e03e83da5fa41571a289ba186864d013d7be18f96fd007c04e3938e460648e4e38e8e468cc8af22f6a28e320a0fe8e9a3828e5966e057804e1bc8ef601f8022007a07e0f2a3aa1e48cae05585b6494831e185895208da29d057c15e06341938a38439063cd0e013a07e38e8c828e5845d057cef6008a3a612b404f3bd80228e984ae8e08e1201340db83c900a43490063dd8c9e0278c562438402331a3c2036413778f9f822b0814a12140fb60598122ed404f07e842e03e8ef601f804e393818e04d81920a481c61388c02317898a7aa98ba32789d236d890e05741c703e8e4e04d829222183c607e842e3bd807e013a07e38e8c527ab98da78f9f820888126243809e3278c560728f5a05185f283c84763e9418f06384fa13181c607498c9063c212371818d084da1e60f9a9e67c9aaa153890e3158c9e37384f5063c4ca3008b1a686982a32f8f7206341fb03e86da32083ca07e92521d5a3a625b41fb03e8ef600886da3c08e7e37b41f35ae8a465f541df2bb8e3d03ec0fa0778c8208440fb49681fa0d2a3821878e0e07c8d4232093f20558ef601f80220078f7a49480fa08dc3b606ca19107ecc8207e82132f7960107ed25a38e8355077c24639141db1328c022c69a0e6868df660a41c713182927c39e2607198c9072cef601f8e4e04d98da7dd9e3e7e0809e5028c562438145071cdce06341578e982b104dcef601f982e38e995e01380223939a32221a07e68f8c5e8e08c323808e1268983c618f822268a842e68e99da04d809e32784ae67f8cde11c914504dc44a393982e32f9a31046d51e54682c64cf410707180070019131040c10219b863a5f141035d586425cc40cb34f8101030c64e5c0834203280c2032864e5c0834271e40cb19397020d0866e18e9cf1030c64271540b75f786565ce406f84190e23f4904e2ba8ada459400300080ba1748932056403300f803206c83ae3c4405b0ab8231000c0021d4805a24c80ba1748d32352806e25d8e168f586aa21382321d98c2e8658bf63d38da2877834a0e58f12910872901bc0021d49c7602d405b01680021d488521aa852e018c6ca11540030b4805a10180ba00080c201b85d234c8062032410366d864267440cb81f87b23489c161569db6772864278340630b4805a02e800203080ca1748f4e24c8dda37080620d0997671a9c6e0419c6501bc06e0008406016811a0408bfa2fd8b962e6972a1e888365d1411b030806e00080ca02e8d9a101805a24c8a9600283ea59e969e36c81d232aa2c65d3410301b80ca02e85d204089320b480aa3d486ba36c811a1ca410304d81020b4413702e85d283f87fe1d2411b0b282e60f8410301b80ba03285d234c8932352813637040c314b800201680ca0d09c5102fcd4a3d2406f14c80ca01b834202f839a0b440bf02f806e03088562fd80ca0d3833e0d080b6016852e11683ea)))) (q (q (q (ReplayFast.packedGroup 6 0x11e84060f18cb911ecb3212284e21328479122cb2a1968bc5106c41a329413768f81367dd447b6899a42196995d108c4220f0441b33a8052106864213e82a911ddce232c9b890a6c7620a640076fe9bf26579bd6337800511cc66a895422f08b87528c18ee5001cc5e262800634740c35c0834203043c329d83c213485067c6446b2ca82aa0f18b25108c66e10844671d780a651d42a34b482a24b3445f4b380a64a1442319c8c1d104def66a484ca68343072c18309098c26261898e21a0986508ee0e60ee42331b38231040cc3e03784fa038c45e30e40df104994902dc10202d97ad017cc4e36f8c9e027805e24380e2443911244784224228f768bf88a222980de0a2898661541c31b08f3a46240eb2f699f500ac1c203a8029070c46649f85a224c81c208e87da34b8d3602f41c311c80a103adc220f785a2119927e1ca874e03a847213b865277f84ca75c40eb24c823a3919c1603a85a6449402b3b38d9a119927e1689c220c1844e00a847210d846a070447324c875662a80aa2be8082391446b7ae9fbe45e87da7f0430776b8ea6119927e16889321d38dfe12f823a34d83061d59eb9119c466703867676b446719286466ef41c30709d55117c45e19c863e7cc445f6ff86426fa441b1b68ca623084ca2d88bc5104c412696863e69c441319c865a69144077e39bfa1969f2904dd8da12e8135100ce4e007a07e0f184022b784ca32e9a9e6ac875201c86726a486da154844a60f842e67c80da6aa440300783c6393a07e6878b2a656865a19c9a021b68752112842e07643c781f84c613e83c50fbc68265e43bf13a84be1a09959028c7320ef8506028408b2438c9e0228cc90f1df1a0f19be20d089610f1ce4e7bf8c6619c9ed611298ca01a842e1109f0e7899eae2438c9e036808a16a8cc50f0da221359ab10efd9c66a984d668541f707d8721025ce46025a28d089c34a089430b1d587621db83090e7c7f258a87f50cfc47a34a415f0578bb50cdcb6637b432701b8f990c1d3ba3b98ce6352422b09b835102cc0b208a902d02ccea6211902e02c839d0c0c2c64d842d70ed8c0d0a1c866004424b117891e81f41df04687be066d36257082c656b414b27d950503fc14a03f841a491414b1eb87ca48995362879541051c7ae1f2919501de07e1f08075050c406050850a14099c1050cc6277441232c7830281640ff7018a3a3ef40fb3d98ee9028dd7213899c5014c94206686da014844603f405301486da25080a203e84e210a9e1903ec42a67840a301480fa017888631389420ef8c9e0278cbe024929e1a1812268184de337857611c9a5e698a07e34480a2691412301480fa243808a36d80e103ec6da25080fa138850a7b384e67b240fb1b689426999a0613984de100409340290d23fe908a24389d234580e1014c6da2509ed669b83c213681267f8a07e11184e603f9ff624380522218c56024a01638e842a7099e5a02780fa3fe8146422824a04840fb0278c9e0f0929e83c868611d8e1a7e880a317b85f245140931369fe21399ff6315890e81f88860f0842a7968c9e0228cca38b8e2204890861088c1611da0f1022c90e444911e4228f76274814a1a94083308a0bd01dc7ce1ed40573bb8f4a213404f1198d8613c84fe5c9404b47991da475404733f8ded002c1f22a38fae013800a02e8a8e2e78b8226d8d8a0118ba22c18de2012404701196c65b3897a5b2404f02e800a2a38ba22c18dde012cee222f400b2e88b0600280ba3778749002c4420f28a962a38a9a2c18b0a0028076021827a8f2862a01380560b5804a10a87761ba404b2e98ba22e784aa1b28042050804901dc08a00284422a58a9a2c18b0a114862a10a86e9015c4421118305013c4422c28aee1118075002c44201597d65ef800a81f8526013864238e9821002c0565ef8b822e997ee020800a0d8842a5d981de11097d61a3850e0f18a8e07c8fae600888638e84ce3198e0603e872e86a903a40d900244280a233580925b741df3279811028d766028841103ece061a38e8a3c3981e5b78ca216580a20cf8cd64ab40835fb97be11097d62a381f23eb98022e78b8226d8ba62e8846a1ce879e21d8819015c42a1108a8e2a68b0a2bb81de021844602084462e78b822a381f23eb89b62e98ba2123850e002879e0a180565b196be5ad848a1ce9529015cba22e9850e1e7800a2c18b0a11086e62e78b822a381f23eb89b601580fa5f8851e5f340fb2c18b0a1b9806a26283260fb94e9015cba22e9850e1e78a8e07c8fae110800a0cd805612b8b822e9890e03e448f0778b062c284421b98b9e2e08a8e07c8fae26d84f614b854238e868e123850a5f897f6262864251a448f2a381f23eb96c612294ea22794e10c9c1263588f7e3e393c6183848e0c9873a3b197c1077c4462e78b822a381f23eb89b611081de2c18b0a1b98a8e07c8fae81f855a5f396ba5a196f25f4898a24382524b7455b15686fa160857e5ad458318f868e5b9457f2a381f2) (ReplayFast.packedGroup 6 0x35c8d8202083de110842a1398446003805226b843a8d4800a2e18c46249826a02d845649a985a6539b160229b71002c02a00284464608bb60d282f5020c02a13985263bd8e4600889ae0e3402b0b4802a0208f2602e408300a80020038e49018dad211a9acd00acf660258bf6018800e24ca07e49480ba0c783de1ca802a8458e468e98a8e2f68b520368ad20c8a332020a2a28ab89aa3b8819636882ea470912602d8e4a0a7858637881d6028402b01892520f7872a0318846076875202e809681f80c2032844e1778de6449818600a40cb01892520f7872a0318846076800e1f740c701892520f7872a02e800e03e93d63608d7a07680c208187dd030c00e0f040970d08062003a07e3d9925202e83de363822e1ca81da02582e21f783c21778de6104912502dd1360318f2e1038375018c062000800e02e8f260ee409f0e882d1018c062003a07e392926602d8cda885809d02dc00e0188491027c7de11e83be19c8cf1018c062027925200382d20f785b1027c00e018894281f809e0d0834a10882a611c409f0038859018c0ba37780620b4806731c8bf60ac87b1018cdde1779252003893281f82d23d293ba39a8e721d4882636980620d080cd018c0ca81f402f04a8556171400f02d853202e80b60b78002144800e2a38bda0b48bf6027823a06082d202d80020038a8e1448bf62f682de018809e08e8e9e04e815e04c811e2a7893281f80aa00b8c4a70580c20d0853a41783b637f81b608080ea0198162088822606e8ab21cf856a0bf422701a87d2423814d088d94615a9b0506edb0215a9d8d058c6f677d9df26298c7e48b9ded03ac29e06e856a6709a4a1949969030c0b602781321449c160309992660856a64a40c302d80620b4809e047813214482de24c80aa7058c4a030816215a855e6b280ea6b141631639c5203ac43e4148065030dcc66b89c6206f8067019882100bc3124f589ce1ca802e008803e0ab86b5018c00e2a380b6000851237b806220580e9018c0b6144800237b93b204e800e2f68a8e2e5815e0b480b6144800237b800e2f68a8e4af82221258336018905e8ea82e5018c0b614482de0d0a07e18d80b670583424af800214482de37b800e2f68a8e125a2de81f92f215a9ada6b5863a6b1400f02d82de81f8e4601880c201880b639182de000851281f809e00b8132058872a4b98dee20e915a00341630588ba22e280b60b4809e04c849e39180622fd9c160b780021448e760e9826a0c182261ae86c60568eee360872637fa1b232283ee1a483b64258b3d089c2266c585661579b763b69b6d0c1ce4602d82de144a07e1cf8342737422715c856a1589e7a3b69e95058c0b60b4809e04c80627058e464af85120c183a6058826a08997a65b885625da422739180b60b48bf60b78002144a07e460822608e430702781322fd92be02d82de81f872a4b9a4463248839027c0b600085120c2406302d82d22fd80021448382027815e2e280620c1803e0c2d3b237b43078c1a1963b9406302d83820b48bf6027815e2e282de000851237b93b200f84828c180623b9409f04e809d057d2be05789ce2ed8e9e38941bb65781ba66c429f64b9926194993909ad476029909d02dd25202d92521db877234182d22fd8d9d02dc7620a7a07e02d826a11d40b70d380b60b787721d583050a7c0b60b787721d5829e0d383070b48bf60c198a90a7c0b6112826a1d582d20f7829e62a426b02d82de1dc87560b48bf662a8b060d2830902dd13a09a80b614c44bf33f896d056c93205680b909ac5321ca84be1d8875681f82d203e85be705800e09a44bf1dc87621d5a07e113a3524f5846602e82d21778bf603e98aa4498d063788b064608186168426b1bd873e15782690cdc9320cd447f0b4918e24c80aa02e433f11f833d12ecafa83e404701184c10fdccf60fd850a1379a15115c456812426b09a84ba1a0865279444bb6f486566f2441310485fd0a4cbfe43890e642b8cd212b829261d9032508817e4d244af54493524b2894650a44ab563958256b987655a42170858049123c022231448b34d80a90a6c0aa222410346487be46c4093007a07e040829a007a07e1b680922cc447b11e867219b9ba911ec9ea6ff42930a492c50c0c30256b447711d847a6e7863e73c447b19086726e1446b1539ac90fbc0028d6823a12d415f0e0815d02de07e1d880b611a43bf0ef83ed11ae07e1dc876234197022929181115df021389aa1022cc56022441311581d661f987219598990f1c6d62cc807210142ff6ae9afa1969b090bbc2ee55d419726881950a4cd8a63a9581098ce6e3e28bd62afa2f1076ce1e8d48465061c2620759a5a65c865267441371c982fd039d35e3c79355036c3aa0c480e611b409f06184b5024c67211a40731a18e4e11286aa10b8072036809e13882923009eaa02498b9027d9da68e9a3260b8093027809250240db13e81d901cce4e04d83c61049a1e6aa9a9e60f99f2154807203644072cca07e)) (q (ReplayFast.packedGroup 6 0x1400b0008011001c346282400302e82d200a80060008ea201f800a0078c7a3a6800e24ca07e02a92520f787521218dc210b8f4a02f8af61ca8b1e2c382f9001c00a37b8026006802e00d805a01882d2705839a2fd802a366800a003893235e8d72360805206d813e0868a6a21b820a8188a0623e915a31180660568b123528dc21fc84520e491822c884622d686f20ad805e0019eaa7ab98ba67f825e7a94007003800a001a07e01a89de51d86123cb8e361c0952e0958d1a049a15a053406b7de9f8e690806a020405f00aa06201c805e1539e9267e9e827a3825e62d40731e989de51d86122428f2e3ce962658689ca85b405f003a07e7c09f1a78a98ce0179f15019c0264638029014c0260b48d82006802e00d805a018839a14c802a002893244990523c4848201440630c482d22fd802a0028c8283f8c9a391846e3b8813e3118079016c036009801a0b4802e0c49c160e68bf614c802a002800e24c807e37f8dee35e8d822a8805a0188c8283f8e4611291d2036813e10e91263099e9e6c681be681405b01684824f481ee3c4406300a802600289320b4805237b403700982d214c801a00b839a835862200d8e463d480260b4800a00a918e0cd40534638dc100dc02e0629126006a0d62f782d20e6800a24b826e1ca843a00d821d00bc01a00a800a00380662f6802e3aa80524499c1606a8061014c0662f6802600b8eaa006826100bc06600982d2006853200a800a003802e226a28e37f8dee7058a063578d820148a6a4499092018c0b641484320184053014807228c808901cc05252b8bc212b84aa61d81e900bc2d2006800a37f8dee360802e449909202da286414892a6b9402f00982d20028dee3608d5e70580520198bf60068d9a00a81b61c6914e01c9d36320a0fe00b9d31022c51a11793565578dba546402f002800e7299cca00b854e6b99c8a474831a2b9407300a914e01484aa3ad9d31019c02600a918e009815a39182d22fd8532002893237f8dee0cd8d7a3608dc23b78eda2138a9608c86aa71d806600982d20028dee37f801a00a800e24c83f282b846204280f6424a2860cb90821fa4067002846202b882e2c8405302981c1012de5e7d2854e7b6401b0d0802614c800a00aa07e37f8dee2818d5e0b49c16360801a2a78e4601286e201c8052449871a29983ae3eb8912019826a22c889e04b845d014c34206d80520ed40730b4802a24c81f646380a9014ce460b48532002800e81f83a61ca843a01480720389e9e4588c2501cc17a16b81be0f89589014ce460029b2a6d585ae51d404b00a800a00383b20ea912642480b60769b366539b22014854e10c9b15006c00a37b80260b48d8235e8bf67058d5e37f834a0ce834214c802a0128dd22a3832202c8bb6030801a2b3879a031401b009800a37f8dee3579c160b48d82012853200683420d28d7a37480b2096811a0c88a060a880920ed401b00a83420d2800a37f802637b8d5e70582d2360804a374833a2fd8a8e35e80b22ed80c20c88ee60258532366800e81f809e0a8843a49580a20eb932a07d838603185ba01c808a29c824e0908886315897222a909a3e380ca05e816a466816e00640cb64f9b523589b19031ca8e0238ab22648b22246916d030cad6264a39102cc02a24c8e9e2c4a3828ec40a302782d20d283420c8802a0eda4462998e9e8e0a391027c2d20d283420c8802a0ea8ace8d4a446321a0fd025c0260028dfe37b8d5e70582d2360804a14c802a02583aa1c9884e11f40970028dee00982d23608d7a7058d5e37f8a0614c802a24c82a21ca918e39d8b120ae83b604680931c68a6612a94ae2f480e60c38946288404b0b4802a02981c20ea804a1ca918e0ae404b02981c20eb912616b83aa14c800a81f80920128f3a3cb96264bf954a05e870e1fe9b2a07d9f39012c0a607083ae44985ae0ea82d2002802a00387a60258c828e5815a0ae87f207d843a5c1804a6ca9f1e7a7907215e817a896903e06894ed025c5ae02981c20ea8342002840a41f92f658781e624240930028e46184840a58b408b002800e7b39f3e1559b45020c98a3588c5e337a43501cc00a0039bee6f79c1e6599c266b085560fe404b002a07e01282164b092b64a392ea17a817a6c9406781f8d8a1268bbe0a480a615b405307481be6164027002802a003801e009806601483420f18729014c00a0144067009806600a8e4e8a3800a007800e8ac82da10183c61a5840211982a9019c00a00a802637b89320c483aa4f5932e88c80660218e2a355834e3068d9602c9251019c02a002801e0038b3210180723444053003a2b1009c2d2002802a0248f66002802a007800e81f841a00a822e1b7400b054802a1498446003893281f888a10a84420b48f660028e9a3a88c7a37780260a680663b88af6494a306211875a04880de0ed930a033400b0b4802a1498442222844600392520028de239e8f4a2be812202782d5002c2d22fd802a1498f66494831e2228dea) (ReplayFast.packedGroup 6 0x5098f79001c00604940030008a6602e400300a800200b89ad00ac06a3f6802a016820e2f789b228080660ec895e2568b92018858a0238c86061814200c81b209e8ab6218a26e0b4402b00a806b00180b9016c3ca364807e0f28bde0198062080805a4c889ae26c895e04480ee35d8fad016cbde01981fe02f806200bce9a00acf4e02e401b00280ba81f87c23c982d201a802e048816e056802a7ce805a00280ba81f87c624c884670581c2025965a53f801a880962205f8f9a6ca8fce4708fc20ec812a0b092f9006c00a02ea07e1f18932016806a705812205b815a00a9f3a21181c2025965a1ea87c236681b600696120268f4e68a81067d1401b06d87c61f0801a44983b217692fa0729621025c31e1f187c23ce80f2586835a589a202176819501ac00a81f87aa1f1869a550402f0b4800a81f87aa1f1802d00ac00a81f87aa1f182d200a802f0f782ce552402b0b4805a002a07e1f0872a0bc82da0ec83aa449802e82f8bda3b5802900bc0ba016800a81f87c2391806a0328a5e3d3802e3eb80b101ac1c200287c602e806a3ce860a052961a410945d01ac7c658496320ca801a8808175016c09600280ba81f87c2056812201a805a3c99cbd01ac2d2054871d016c09600280ba81f87aa1f187c204886aa0289cba1919c521128046016806a025913a85d40a300280ba2b2a07d01ac2ce01a9549025c00a02ea07e1f08f2604880960569cbe73489321f187aa46397125c5872a112805a01180a23a09cde030c15e39140a302e805e09b82d2352954a3d28f4262b8f6223d81fa858409700280ba81f87c20488f26714867a19d86467379b828699cb901ec0ba0738ded01ac13e030405b0828079013c0063cc4013548988a50e400f3c98dfd001c0120018b9a2808a06393800e0254013009800639383120c780122158181009c026001800a0c780fd009c04e0018bb20168c7634b8d4a009405b01380062ec8b9a2e98b8e2808de23ba83e601a8c862a0404f0018bb22eb8b9a2e98b8e0138d2e35c8d0a0f3804e34b8d720018bb22eb8d0a2e68ba62e387861df8059013c0060138e4e022404f2ec8b9a2e98b8e0cc40073938006035804e37780a1035c0d600282d23a980ff0518101035c0062678c7639380d637785de2658d2e0b48e9e3a98b121458212352809600280fe39088e66318cb610d8169035c0e237e80d60b440073938005035ceda02a400701a8d063d780b20018a5e266874601840a320589a203582d1013c0a202c804e26841872a381f23eb40071778005025c18602541bb7409fee0109b4906dc90a06d95663c7956906dc90a55741af0ec8219068c3de01d8009062c2ee28b8769020c18a1ee951a020950d034d5161ee959d011cd32011409b0da81b6026945205c961255092fa02e82663d882da3cc826e06a8e465269b55026c0d25148172026401b00687c61ea95420c781a1006c9721f181ae1c481ba57a801a4be887a0a08e5a05c945106ec7c63ce81af59692fe57c8bc21c390fd068c0a658c965a57a832a05b82ce1de945253f90c205ca10661b41970da82c60ed95f20298082590417706d962221e817606a9b3504ac23e06587c6017812a0ec81a24a292fa0b192fd068c23e04a805e09496324e282c659041971f08bda3b587c61ea80620c4934201795420b19549062c18a548401739e884612f8015062d2d656b93620c38371054cb8a2ec8065020c8b219f8a41016c0820168ea605440030008921061c0020f64183000833d011c002011416f000828505ac002092404f000804d058c0020fd415f0008229056c0020d541570009235054c0020fa414f0008155050c0020de413f00081c504cc00209c412f000878104ac00243b41270008ef9048c00229f411f0008a5103ec00222340f7000836503ac00222440e30008521037c0020b240db0008245033c0020c540cb00089f1031c0023ea40c3000a21902fc00213040b70008881005c00200540b3000854902bc0022d740a7000a41d028c0025ac409f000a345025c00289f409300081ad022c00214a408300090b501cc0020ff406b0008545019c0020d740630008361017c0020d4405b000878d014d2926b64037000887100bc0022dd827100ace9e40540273778ee1007c00214f401300082860e24007000854600481420018e8a1298f0e3cd813a0b48ef20e740070008012007854634196a2009878a1e182d23b98b060018bb5009c00286782d1004c002007854600984a61dd802e0044027000801e5a88546009802a00d8e32004403704e872629b402b44e8027000803e151802600a800215192ae004801e00bc2d2220926e0008a0900ac002151801e3408cfe12888522138002151813a5a880d617883463ab40271dd86324ab401f0008546107841600787761aa8a3d007c002151854a5a8800e0b4a3e2341846e164841611383d23b98afa2c5829a3e88c8a39f8842123401b28995e9004c002116400f2e38ba60c783cd001c002))) (q (q (ReplayFast.packedGroup 6 0x598601008c0120b480ba36092e20038f3a3c78002177912600d802e2f0802205992e63c193d20a884b206d827e1ab40230038b3a02e80021779126005c59e1808f25004c00e2ce8f3a3c780ba0009c16177912600182d2066809a05c8012360801600b90b24108276548401317781aa01440030069c1600382d202e8022009809a00482c6000912605c802a0f78296533802e4108a8a2cd806e06da202562402b004802602040030269c1600382d200080b9004c01a009809a705800e0b480ba00a80030008032016802e00e817e01ba152022801100ac152038801a009809a008800e0b480ba449803e0f7829600a403f0338a9202a9c8e3578d820db805900ac00e00b912628b809a705817200182d22fd800a81f80963a9831e00a843a19886660579916184402b6b69d0206981aa276846d009c01a70582d202e8026011802a00f8c2230b8c4230c8e9e39a8f523688ee200182d263783122fda07e0248e4654895c2534958e03791d217a86fe42f912500fc0060b4802a63780ba00880460b9801a001a07e0248e4254895c253485ea7e7402b0b480ba0018022011802a21280260069c1681f80924588482188a10a18995c2534803e053a39230c86fe12d9476012402b0f58029011ce7a39480b662b88063608f128c1402700882d202e81423cc804621180b600998ad011c02202e8f4e02c831204c808602f80e22f782d24af80ae26d87360ae88ce2b1862201e40230b4800a008801e01d402300282d20069c1600380ba008800200b8032016807600ec09a05f800e0b483de01983265334023008801a026800e4499c1616981720b4800a06a9ad20b181de0af958a0f7802e01b8a8a5334023006809a003912670585a605c82d202e8d8288081b62cd860200b80170138956293942623c400f003801a02495ad003c01a00382d20f780ba001919e026801e0b98015003c2d202e9c160f78ea60018bf6008806a20c828e00385de00695aa00c8e5e0118f9a0188d5e35e8b6a06d8002044909687492da4338462023a46677088ea109400f00682d20f7802201a9c164498a8a3f290a605c828e0028ec23af836a3a9800656a805606a804600e81b601483b6045800e00b818a253988e45f898d015d5aa0b483de008806a02e9c164498a8a3f38fc23f28cd20028eba0da8d82175805600b8afa01f95920b483de02e8d820158e6a2be809e03e83b5027cbda057905e20782a101fdbb22cb81b62268a55018c2d202e9c1605f836a0f780564b681b62d08062000802d01ac536531404701a9585001c07e001802300695ad001c01a01f82d202e804670583de3a98006449802202795c253481722ce904200b85d6563803a28781b62698a5e12e407f002807e3c78192001912601f8f2e027800a3b082d202e804670583de3c794ce2a2a1064388be206d81723c98296880802e01b958901fc07e006809f0b480ba01180060268e7a02d884662b8d82009cf6a8c1400f0f794c602e85d6561803a06d8a5e24e80263d3800d01fc2d201183de01f8f22531828e1bc9c1620c8e5e00191262a28fce3fd86a20c78fca334800a027a07e1928bce0299591027c2d201183de1ca407f00695a9011c01a01f82d200280ba01d80461ca80ce0ae4047002807602e82d201f80923c991b2001865e0ea92e603080ce02781523b88046352409f3608dc23c4848101fc01a01f951a022952101fc01a00186f201f83b60a8809a0b48152017823e02495ae2a48fb501fc01a01f809b039936101fc01a00191260b4800a02ea07e024809601f95c239d813605490c67058ee2391817236081aa6bc409781f801a02495c24d894d21b49521024c01a81f800a1ee951a022cf1e5474083002a07e006807f04687ba066402b03380a9001c01a02e82d200a800200b800a0f780327058cfa001805a2838bc281f807e3c787ba547407f548936225187264b540070b4802a00283de001402b002802a006800600680ba0b4800a17780e200a8032008807e81f872a0ec81ae22e80f63ac805e281802e03481b608f883e016407f002802a01d407354787be570406b3c8961d00ac01a00a4003299800100ac0ba0b4880600c9c1600a805a01994ce4d78f9a03a817e01b802d019c2d220180ba17780320169c160c78f1e2ce830253493620278e5e0a3883205f802e01881b608d92d601b9229018c8da0df405b5638f1e562402b02e82d2201803256194c6705935620c817e61b9c1605f8fd241380ba17780221ca83b206b88ba0438a0600b916a06d40230b480ba0088032055802900cc5de889402b008811200882d200a8cfa00280ba17780e20f78bf606da07e006807604b80ce11280ee364802e02a808a06787f24af8082034809211b8202063402b00a802100bd4ae00b96123c8960d00bcf3a3ff402b0428729008c2d202e81561ca844e11283de068808a03180460e984b60ed802200f813a01c805d001d5ae54687ba81f40031778002001808a02c8126) (ReplayFast.packedGroup 3 0x1fc802e05c81e1004c00600695c1001c0ba00085de449800e0b48f1e3ce8012008958e287800639d92e20e98f463778de20588f25001c00e3ce800602e8002004802217791263c7958e28782d200982a2705817a24c859e53484b20a2801600b8bde00a81b629781ba1fc80aa1228c1a308882900acb464468aad005c00e3ce80ba000802217791263c7958e705817a2ce8015009cf3a0ea80da184805e08f90c664540230038f1e3ce82d200480ba36092e25348b3a00080220ea82a212c802600b8d7e01085cd009c28a02e80021779126167800e0b48bc21ab81b63c98f06)) (q (ReplayFast.packedGroup 2 0x4809200380123cb801602680ba00085de4498006002958a2879c1605e82d20f794ce20c8a8a270836e01b8612357802e2a38bda3d282960e5811d005c0ba00082d2005801e3c940170248011002c0ba0b48d8200380123cb80060009c161779126167800a3c9807239e93ba175809a) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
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
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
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
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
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
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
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
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  intro h16 h64 h70 h78 h84 h87 h90 h96 h112 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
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
  have good : Claims4 f s27835 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 3 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z936,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z936,Z936⟩,⟨Z1576,(zp false [33,53] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z178,(zb 48 2 (by decide)),Z178,Z178⟩,⟨Z1113,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z1844,(zp false [3,29,53] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z397,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z397,Z397⟩,⟨Z1275,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1275,Z1275⟩,⟨Z2048,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨Z2893,(zp false [17,39,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z615,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z615,Z615⟩,⟨Z1419,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1419,Z1419⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,17,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3269 64),(zp false [20,33,57] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1026 84),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1611,(zp false [3,6,9] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 54 5 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1145 u70 70),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1888 u116 116),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2779,(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u116 116),Z2779,Z2779⟩⟩,⟨⟨Z462,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z462,Z462⟩,⟨Z1311,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1311,Z1311⟩,⟨Z2069,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2069,Z2069⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [18,23,57] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z709 78),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1487,(zp false [17,29] [46] 0 1 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,27,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3317,(R (zp false [23,27,51] [] 0 0 (by decide)) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 11 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1063,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96) u124 124),Z1063,Z1063⟩,⟨(R Z1646 u16 16),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z321,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z321,Z321⟩,⟨Z1162,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1162,Z1162⟩,⟨Z1959,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),Z1959,Z1959⟩,⟨Z2821,(zp false [17,23,24] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1327,(zp false [3,24] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u116 116),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3063 64),(zp false [18,33,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z752,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z752,Z752⟩,⟨Z1507,(zp false [20,33] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3373,(R (zp false [23,51,53] [] 0 0 (by decide)) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1097,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1097,Z1097⟩,⟨Z1778,(zp false [3,20,29] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2650 u20 20),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z357,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),Z357,Z357⟩,⟨(R Z1224 u20 20),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u124 124) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1997,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1997,Z1997⟩,⟨(R u64 Z2854 64),(zp false [17,27,39] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1393,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z1393,Z1393⟩,⟨Z2200,(zp false [6,9,27] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨(R u64 Z3174 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1530,(zp false [24,57] [40] 1 0 (by decide)),Z1530,Z1530⟩,⟨bk45.2.2.1.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3434,(zp false [24,39,54] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 20 1 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u116 116),bk1.1.1.2.1.1⟩,⟨(R Z960 u20 20),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1580,(R (zp false [51,53] [40] 1 0 (by decide)) u116 116),Z1580,Z1580⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z186 84),(zb 51 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1123,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1123,Z1123⟩,⟨Z1856,(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),Z1856,Z1856⟩,⟨Z2748,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z403 u70 70),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1292,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1292,Z1292⟩,⟨Z2053,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1426,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1426,Z1426⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3273 64),(R (zp false [20,51,54] [] 0 0 (by decide)) u116 116),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 27 1 (by decide)),(R (zp false [51,54,57] [] 0 0 (by decide)) u116 116),bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1036 84),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1620 u87 87) u96 96),(zp false [3,6,29] [] 0 0 (by decide)),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 57 2 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1150,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1150,Z1150⟩,⟨bk45.1.2.1.1.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u70 70),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R Z2784 u126 126),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z475,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z475,Z475⟩,⟨Z1315,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1315,Z1315⟩,⟨Z2079,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [18,24,57] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1493,(zp false [17,57] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3322,(zp false [23,29,33] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 33 3 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1068,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1068,Z1068⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u116 116),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z331,Z331⟩,⟨Z1166,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1166,Z1166⟩,⟨Z1970,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),Z1970,Z1970⟩,⟨(R Z2836 u87 87),(zp false [17,23,39] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1365,(zp false [3,39] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3105,(zp false [18,53,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z767,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z767,Z767⟩,⟨Z1514,(zp false [20,54] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3382,(zp false [23,54,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z159,(zb 42 2 (by decide)),Z159,Z159⟩,⟨Z1101,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1101,Z1101⟩,⟨Z1782,(zp false [3,23,29] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R Z2654 u20 20),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u116 116),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z365,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z365,Z365⟩,⟨(R u84 Z1239 84),(zp true [35,37,55] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2021,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨Z2859,(zp false [17,29,30] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z597,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z597,Z597⟩,⟨Z1400,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z1400,Z1400⟩,⟨Z2204,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨Z3237,(R (zp false [20,27,51] [] 0 0 (by decide)) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1540 u14 14),(R (zp false [27,51] [40] 1 0 (by decide)) u116 116),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3464,(zp false [24,53,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),bk65.1.1.1.2.1⟩,⟨Z982,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z982,Z982⟩,⟨Z1584,(zp false [53,57] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,27,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1130,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1130,Z1130⟩,⟨Z1870,(R (zp false [3,51,57] [] 0 0 (by decide)) u116 116),Z1870,Z1870⟩,⟨Z2758,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2758,Z2758⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1301 u90 90),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2060,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨Z2950,(R (zp false [18,20,51] [] 0 0 (by decide)) u116 116),Z2950,Z2950⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1435 u20 20),(zp false [17,20] [40] 1 0 (by decide)),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2241 107),(zp false [6,20,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3277 64),(zp false [23,24,39] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 29 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1627,(zp false [3,9,17] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(m.conC 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1154,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2807,(zp false [17,20,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1319,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z1319,Z1319⟩,⟨Z2088,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨bk43.2.2.1.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1497,(zp false [18,33] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3327,(zp false [23,29,54] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1088,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1088,Z1088⟩,⟨Z1754,(zp false [3,17,29] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z348,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z348,Z348⟩,⟨Z1203,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨Z1986,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),Z1986,Z1986⟩,⟨(R u64 Z2842 64),(zp false [17,24,27] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1383,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1383,Z1383⟩,⟨Z2175,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Z2175,Z2175⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z775,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z775,Z775⟩,⟨Z1518,(zp false [23,29] [46] 0 1 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.1.1,(zp false [9,17,18] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3399,(zp false [24,27,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 47 0 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2032,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨Z2876,(zp false [17,29,53] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z605,(zp true [11,37,41] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1409,(zp false [6,57] [40] 1 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [20,29,33] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(zp true [21,35,41] [] 0 0 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1544 u14 14),(zp false [29,33] [40] 1 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3489,(zp false [27,29,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 2 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1018 84),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1589,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1589,Z1589⟩,⟨bk113.1.2.1.1.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1139,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1139,Z1139⟩,⟨(R Z1884 u116 116),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2764,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2764,Z2764⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1306,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1306,Z1306⟩,⟨Z2065,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2065,Z2065⟩,⟨Z2965,(zp false [18,23,27] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,26,28] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1467,(zp false [17,24] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3281 64),(zp false [23,24,57] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 31 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1045,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1045,Z1045⟩,⟨Z1636,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1636,Z1636⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z308,(zb 62 0 (by decide)),Z308,Z308⟩,⟨Z1158,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨Z1943,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨Z2815,(zp false [17,20,39] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z500,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z500,Z500⟩,⟨Z1323,(zp false [20] [40,46] 1 0 (by decide)),Z1323,Z1323⟩,⟨(R Z2097 u112 112),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1501,(zp false [20,24] [40] 1 0 (by decide)),Z1501,Z1501⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,51,57] [] 0 0 (by decide)) u116 116),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3353,(R (zp false [23,33,51] [] 0 0 (by decide)) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1093,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1093,Z1093⟩,⟨Z1769,(zp false [3,18,39] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),Z1215,Z1215⟩,⟨(R Z1993 u70 70),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u64 Z2849 64),(zp false [17,24,53] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,26,37] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1389,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1389,Z1389⟩,⟨Z2195,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2195,Z2195⟩,⟨(R Z3153 u126 126),(zp false [20,23,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z814 78),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1523,(zp false [24,29] [40] 1 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3417,(zp false [24,30,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,(m.conC 10 (by decide)),Z174,Z174⟩,⟨Z1109,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z387,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z387,Z387⟩,⟨Z1258,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1258,Z1258⟩,⟨Z2043,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨(R Z2889 u116 116),(R (zp false [17,30,51] [] 0 0 (by decide)) u116 116),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z610,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z610,Z610⟩,⟨Z1413,(zp false [9,27] [40] 1 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3263,(zp false [20,29,54] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z921 84),(zp true [21,37,62] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1572,(zp false [29,53] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,23,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3496,(R (zp false [27,33,51] [] 0 0 (by decide)) u116 116),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z957 u20 20),(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1577,(zp false [33,57] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 48 4 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1114,Z1114⟩,⟨Z1849,(zp false [3,29,54] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u116 116),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z399,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z399,Z399⟩,⟨Z1276,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨Z2049,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,51,53] [] 0 0 (by decide)) u116 116),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z616,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z616,Z616⟩,⟨Z1420,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1420,Z1420⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [20,39,51] [] 0 0 (by decide)) u116 116),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 2 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1027 84),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1614,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1614,Z1614⟩,⟨(R u113 Z2521 113),(zp false [9,53,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z251,(m.conC 9 (by decide)),Z251,Z251⟩,⟨(R Z1146 u70 70),(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1889 u116 116),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R Z2781 u126 126),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z463,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z463,Z463⟩,⟨Z1312,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1312,Z1312⟩,⟨Z2074,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2074,Z2074⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [18,24,39] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [14,28,62] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1488,(zp false [17,30] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,27,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3318,(zp false [23,27,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1064,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1064,Z1064⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z326,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z326,Z326⟩,⟨Z1163,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1163,Z1163⟩,⟨Z1960,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u70 70),Z1960,Z1960⟩,⟨Z2827,(zp false [17,23,27] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1360,(zp false [3,27] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u64 Z3065 64),(R (zp false [18,39,51] [] 0 0 (by decide)) u116 116),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z756,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z756,Z756⟩,⟨Z1509,(zp false [20,39] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3375,(R (zp false [23,51,54] [] 0 0 (by decide)) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,(zb 41 1 (by decide)),Z139,Z139⟩,⟨Z1098,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1098,Z1098⟩,⟨Z1779,(zp false [3,20,39] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R Z2651 u20 20),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z359,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z359,Z359⟩,⟨Z1225,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u124 124),Z1225,Z1225⟩,⟨Z2017,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R u64 Z2855 64),(zp false [17,27,53] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1394,Z1394⟩,⟨Z2201,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨Z3176,(zp false [20,24,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,26,37] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1532,(zp false [24,57] [46] 0 1 (by decide)),Z1532,Z1532⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3460,(zp false [24,39,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 2 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z962,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z962,Z962⟩,⟨Z1581,(R (zp false [51,53] [46] 0 1 (by decide)) u116 116),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(zp false [9,24,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z187 84),(zb 51 2 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1125,Z1125⟩,⟨Z1859,(zp false [3,39,53] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2750,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2750,Z2750⟩⟩,⟨⟨Z404,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z404,Z404⟩,⟨Z1293,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1293,Z1293⟩,⟨Z2054,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,20,24] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1429,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1429,Z1429⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,18,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3274 64),(R (zp false [20,51,57] [] 0 0 (by decide)) u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 27 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1622 u87 87) u96 96),(zp false [3,6,39] [] 0 0 (by decide)),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z270,(zb 57 3 (by decide)),Z270,Z270⟩,⟨Z1151,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1151,Z1151⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2785 u126 126),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z479,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z479,Z479⟩,⟨Z1316,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨Z2081,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z2081,Z2081⟩,⟨Z2999,(R (zp false [18,27,51] [] 0 0 (by decide)) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1494,(zp false [17,57] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3324,(zp false [23,29,39] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,(zb 33 4 (by decide)),Z88,Z88⟩,⟨Z1076,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1076,Z1076⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z333,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z333,Z333⟩,⟨Z1167,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1167,Z1167⟩,⟨Z1975,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),Z1975,Z1975⟩,⟨(R Z2839 u87 87),(R (zp false [17,23,51] [] 0 0 (by decide)) u116 116),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1371,(zp false [3,57] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk45.2.2.2.1.1,(zp false [18,54,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z772,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z772,Z772⟩,⟨Z1515,(zp false [20,57] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u116 116),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3392,(zp false [24,27,29] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 42 3 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1102,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨Z1784,(zp false [3,23,39] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2681,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z366,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z366,Z366⟩,⟨(R u84 Z1240 84),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2022,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z2022,Z2022⟩,⟨(R u64 Z2860 64),(zp false [17,29,33] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z602,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z602,Z602⟩,⟨Z1401,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1401,Z1401⟩,⟨Z2206,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,⟨Z3250,(zp false [20,27,53] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1541,(zp false [27,53] [40] 1 0 (by decide)),Z1541,Z1541⟩,⟨bk109.2.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3465,(zp false [27,29,33] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z988 u87 87),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1132,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1132,Z1132⟩,⟨Z1874,(R (zp false [5,6,9] [] 0 0 (by decide)) u70 70),Z1874,Z1874⟩,⟨Z2759,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩,⟨⟨Z429,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z429,Z429⟩,⟨(R Z1302 u90 90),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2062,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨Z2958,(zp false [18,20,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u84 Z1447 84),(zp false [17,23] [40] 1 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,23,24] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3278 64),(R (zp false [23,24,51] [] 0 0 (by decide)) u116 116),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 29 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R u84 Z1041 84) u116 116),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u64 Z1629 64),(zp false [3,9,24] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(m.conC 1 (by decide)),Z300,Z300⟩,⟨Z1155,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),Z1155,Z1155⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2808,(zp false [17,20,27] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1320,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1320,Z1320⟩,⟨Z2091,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2091,Z2091⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1498,(zp false [18,53] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨bk45.2.1.1.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3328,(zp false [23,29,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 37 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1089 u87 87),(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,(zp false [3,17,30] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1204,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1204,Z1204⟩,⟨Z1990,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u70 70),Z1990,Z1990⟩,⟨Z2844,(zp false [17,24,29] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1385,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1385,Z1385⟩,⟨Z2176,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨bk109.2.2.2.2.1,(zp false [20,23,33] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z776,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z776,Z776⟩,⟨Z1519,(zp false [23,57] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3401,(zp false [24,27,57] [] 0 0 (by decide)),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 47 1 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1106,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,27,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1254,Z1254⟩,⟨Z2035,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨Z2882,(zp false [17,29,54] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z607,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z607,Z607⟩,⟨Z1410,(zp false [9,18] [40] 1 0 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3260 u128 128),(zp false [20,29,39] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(zp true [21,37,38] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1545 u14 14),(zp false [29,39] [40] 1 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,20,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3491,(zp false [27,29,54] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 3 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1020 84),(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1592,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1142 u70 70),(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1885,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨Z2772,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z2772,Z2772⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1308,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1308,Z1308⟩,⟨Z2066,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2066,Z2066⟩,⟨Z2966,(zp false [18,23,29] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1468,(zp false [17,27] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3282 64),(zp false [23,27,29] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 31 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1046,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1046,Z1046⟩,⟨(R u64 Z1638 64),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z309,(m.conC 6 (by decide)),Z309,Z309⟩,⟨Z1159,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1159,Z1159⟩,⟨Z1949,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),Z1949,Z1949⟩,⟨Z2816,(zp false [17,20,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1324,(zp false [3,9] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨(R Z2100 u112 112),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(zp false [20,27] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.1.2.1,(zp false [6,54,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3357,(zp false [23,33,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1094 u87 87),(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1772,(zp false [3,18,57] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2626 u116 116),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z353,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),Z353,Z353⟩,⟨Z1217,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u124 124),Z1217,Z1217⟩,⟨(R Z1994 u70 70),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u64 Z2851 64),(zp false [17,24,54] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z565,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z565,Z565⟩,⟨Z1390,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1390,Z1390⟩,⟨Z2196,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z2196,Z2196⟩,⟨(R u64 Z3169 64),(zp false [20,24,27] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1524,(zp false [24,33] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨(R u109 Z2328 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R (zp false [24,33,51] [] 0 0 (by decide)) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 47 5 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1110,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1110,Z1110⟩,⟨bk107.1.2.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z388,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z388,Z388⟩,⟨Z1261,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1261,Z1261⟩,⟨Z2044,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R Z2890 u128 128),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z612,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z612,Z612⟩,⟨Z1414,(zp false [9,33] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3265 64),(zp false [20,30,53] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1573,(zp false [29,57] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,23,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3498,(zp false [27,33,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 5 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u116 116),bk1.1.1.2.1.2.1⟩,⟨(R Z958 u20 20),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1578,(R (zp false [39,51] [40] 1 0 (by decide)) u116 116),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 48 5 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1115,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1115,Z1115⟩,⟨Z1850,(zp false [3,30,39] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2731,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z400 u70 70),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1278,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1278,Z1278⟩,⟨Z2050,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z617,(zp true [14,21,37] [] 0 0 (by decide)),Z617,Z617⟩,⟨Z1423,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1423,Z1423⟩,⟨bk107.1.2.2.1.1,(zp false [6,17,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3271 64),(zp false [20,39,53] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 4 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1617,(zp false [3,6,17] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2522,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z263,(zb 57 0 (by decide)),Z263,Z263⟩,⟨(R Z1147 u70 70),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1890,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,⟨(R Z2782 u126 126),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z469,(zp true [7,35,37] [] 0 0 (by decide)),Z469,Z469⟩,⟨Z1313,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1313,Z1313⟩,⟨Z2075,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z2075,Z2075⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [18,24,51] [] 0 0 (by decide)) u116 116),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z713 78),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1489,(zp false [17,53] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk43.2.2.1.1.1,(zp false [6,27,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3319,(zp false [23,27,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1065,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1065,Z1065⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2574 u116 116),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z328,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z328,Z328⟩,⟨Z1164,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z1164,Z1164⟩,⟨Z1962,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),Z1962,Z1962⟩,⟨Z2830,(zp false [17,23,29] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1361,(zp false [3,29] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3067,(R (zp false [18,51,54] [] 0 0 (by decide)) u116 116),Z3067,Z3067⟩⟩,⟨⟨Z758,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z758,Z758⟩,⟨Z1510,(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),Z1510,Z1510⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3378,(R (zp false [23,51,57] [] 0 0 (by decide)) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,(zb 41 3 (by decide)),Z141,Z141⟩,⟨Z1099,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1099,Z1099⟩,⟨Z1780,(zp false [3,20,53] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R Z2652 u20 20),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z360,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z360,Z360⟩,⟨(R Z1226 u20 20),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2018,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u116 116),Z2018,Z2018⟩,⟨(R u64 Z2857 64),(zp false [17,27,54] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z594,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z594,Z594⟩,⟨Z1397,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z1397,Z1397⟩,⟨Z2202,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,⟨Z3183,(zp false [20,27,29] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1534,(zp false [27,29] [40] 1 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.1.2.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3462,(R (zp false [24,51,54] [] 0 0 (by decide)) u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 5 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u84 Z971 84),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1582,(R (zp false [51,57] [40] 1 0 (by decide)) u116 116),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(zp false [9,27,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 51 3 (by decide)),Z189,Z189⟩,⟨Z1126,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1126,Z1126⟩,⟨Z1864,(zp false [3,39,54] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2756,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),Z2756,Z2756⟩⟩,⟨⟨(R Z405 u70 70),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1296,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1296,Z1296⟩,⟨Z2056,(R (R (zp false [5,20,51] [] 0 0 (by decide)) u70 70) u116 116),Z2056,Z2056⟩,⟨Z2942,(zp false [18,20,27] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,20,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3275 64),(zp false [20,53,57] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 28 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [3,6,57] [] 0 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(m.conC 2 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1152,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1152,Z1152⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2786 u126 126),(zp false [17,18,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1317,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124) u126 126),Z1317,Z1317⟩,⟨Z2085,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2085,Z2085⟩,⟨bk43.2.2.2.2.1.1,(zp false [18,27,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z720 78),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1495,(zp false [18,20] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨(R (R Z2294 u112 112) u124 124),(zp false [6,29,33] [] 0 0 (by decide)),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3325,(R (zp false [23,29,51] [] 0 0 (by decide)) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1077,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z1077,Z1077⟩,⟨Z1731,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z335,(R (zp true [31,38] [16] 0 0 (by decide)) u96 96),Z335,Z335⟩,⟨Z1168,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),Z1168,Z1168⟩,⟨Z1980,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),Z1980,Z1980⟩,⟨Z2840,(zp false [17,23,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1381,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [5,33,51] [] 0 0 (by decide)) u70 70) u116 116),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,23,24] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z773,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z773,Z773⟩,⟨Z1516,(zp false [23,27] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3394,(zp false [24,27,39] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 44 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,(zp true [26,35,37] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z369,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z369,Z369⟩,⟨Z1243,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1243,Z1243⟩,⟨Z2026,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2026,Z2026⟩,⟨Z2869,(zp false [17,29,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z603,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z603,Z603⟩,⟨Z1403,(zp false [6,20] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3252,(zp false [20,27,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z883,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z883,Z883⟩,⟨(R Z1542 u14 14),(zp false [27,57] [40] 1 0 (by decide)),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,20,24] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3467,(zp false [27,29,39] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1016 84),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1587,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1134,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨Z1876,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),Z1876,Z1876⟩,⟨Z2760,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2760,Z2760⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1304 u90 90),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2063,Z2063⟩,⟨Z2959,(zp false [18,20,57] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(zp false [17,23] [46] 0 1 (by decide)),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,23,27] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3279 64),(zp false [23,24,53] [] 0 0 (by decide)),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 30 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1042,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1042,Z1042⟩,⟨Z1630,(zp false [3,9,39] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z303,(zb 61 1 (by decide)),Z303,Z303⟩,⟨Z1156,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1156,Z1156⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2809,(zp false [17,20,29] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1321,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z1321,Z1321⟩,⟨Z2094,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u70 70) u116 116),Z2094,Z2094⟩,⟨bk107.2.2.2.1.1,(zp false [18,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z724,(zp true [14,35,55] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1499,(zp false [18,57] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk45.1.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3351,(zp false [23,30,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1090 u87 87),(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,(zp false [3,17,39] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1205,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112) u124 124),Z1205,Z1205⟩,⟨(R Z1991 u70 70),(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u64 Z2845 64),(zp false [17,24,30] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1387,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1387,Z1387⟩,⟨Z2177,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u70 70) u116 116),Z2177,Z2177⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u116 116),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1520,(zp false [24,27] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk109.1.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3412,(zp false [24,29,39] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z172,(zb 47 2 (by decide)),Z172,Z172⟩,⟨Z1107,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1107,Z1107⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z384,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z384,Z384⟩,⟨Z1255,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1255,Z1255⟩,⟨Z2038,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨(R (R Z2887 u116 116) u128 128),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z608,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z608,Z608⟩,⟨Z1411,(zp false [9,20] [40] 1 0 (by decide)),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u128 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(zp true [21,37,55] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u78 Z1553 78),(R (zp false [29,51] [40] 1 0 (by decide)) u116 116),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,23,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3493,(zp false [27,29,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 24 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),bk65.1.1.2.1.1⟩,⟨(R u84 Z1021 84),(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1594,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1594,Z1594⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1143,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1143,Z1143⟩,⟨(R Z1886 u116 116),(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2773,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2773,Z2773⟩⟩,⟨⟨Z455,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z455,Z455⟩,⟨Z1309,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z1309,Z1309⟩,⟨Z2067,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u116 116),Z2067,Z2067⟩,⟨Z2972,(R (zp false [18,23,51] [] 0 0 (by decide)) u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u78 Z700 78),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1471,(zp false [17,27] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,24,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3283 64),(zp false [23,27,30] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 31 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1056,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1056,Z1056⟩,⟨(R u64 Z1640 64),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z310,(zp true [21,37] [16] 0 0 (by decide)),Z310,Z310⟩,⟨Z1160,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z1955,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),Z1955,Z1955⟩,⟨Z2818,(zp false [17,20,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1325,(zp false [3,17] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨(R Z2101 u112 112),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,30,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1505,(zp false [20,29] [40] 1 0 (by decide)),Z1505,Z1505⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3359,(zp false [23,33,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1095,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨Z1774,(zp false [3,20,23] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2645,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩⟩,⟨⟨Z354,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z354,Z354⟩,⟨(R Z1222 u20 20),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1995 u70 70),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2852,(zp false [17,24,57] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z579,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z579,Z579⟩,⟨Z1391,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1391,Z1391⟩,⟨Z2197,(zp false [6,9,17] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u64 Z3171 64),(zp false [20,24,39] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1526,(R (zp false [24,51] [40] 1 0 (by decide)) u116 116),Z1526,Z1526⟩,⟨Z2329,(zp false [9,17,30] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3432,(R (zp false [24,39,51] [] 0 0 (by decide)) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z176,(zb 48 0 (by decide)),Z176,Z176⟩,⟨Z1111,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1111,Z1111⟩,⟨Z1833,(zp false [3,29,39] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z389,(zp true [7,21,37] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1266,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1266,Z1266⟩,⟨Z2046,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨(R (R Z2891 u116 116) u128 128),(zp false [17,30,57] [] 0 0 (by decide)),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z613,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z613,Z613⟩,⟨Z1416,(R (zp false [9,51] [40] 1 0 (by decide)) u116 116),Z1416,Z1416⟩,⟨bk107.2.1.1.1.1,(zp false [6,17,24] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3267 64),(R (zp false [20,33,51] [] 0 0 (by decide)) u116 116),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1574,(R (zp false [30,51] [46] 0 1 (by decide)) u116 116),Z1574,Z1574⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,23,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3500,(zp false [27,33,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 0 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u116 116),bk1.1.1.2.1.2.2⟩,⟨(R Z959 u20 20),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1579,(zp false [39,53] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z185,(zb 51 0 (by decide)),Z185,Z185⟩,⟨Z1122,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1122,Z1122⟩,⟨Z1853,(zp false [3,33,39] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2734,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z402 u70 70),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1280,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1280,Z1280⟩,⟨Z2051,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,54,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1425,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1425,Z1425⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,18,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3272 64),(R (zp false [20,51,53] [] 0 0 (by decide)) u116 116),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 27 0 (by decide)),(R (zp false [39,51,57] [] 0 0 (by decide)) u116 116),Z35⟩,⟨(R u84 Z1032 84),(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [3,6,24] [] 0 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zb 57 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1149,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,6,57] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2783,(zp false [17,18,24] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z473,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z473,Z473⟩,⟨Z1314,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z1314,Z1314⟩,⟨Z2078,(R (R (zp false [5,24,51] [] 0 0 (by decide)) u70 70) u116 116),Z2078,Z2078⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [18,24,54] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1490,(zp false [17,54] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,27,51] [] 0 0 (by decide)) u116 116),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3320,(zp false [23,29,30] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1067,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2575,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z330,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),Z330,Z330⟩,⟨Z1165,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1165,Z1165⟩,⟨Z1964,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70),Z1964,Z1964⟩,⟨(R Z2835 u87 87),(zp false [17,23,33] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1362,(zp false [3,39] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3070 64),(R (zp false [18,51,57] [] 0 0 (by decide)) u116 116),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z764,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z764,Z764⟩,⟨Z1513,(zp false [20,53] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3380,(zp false [23,53,57] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,(zb 42 0 (by decide)),Z146,Z146⟩,⟨Z1100,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1100,Z1100⟩,⟨Z1781,(zp false [3,20,57] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2653 u20 20),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z363,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z363,Z363⟩,⟨(R Z1227 u20 20),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2020,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨(R u64 Z2858 64),(zp false [17,27,57] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z596,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z596,Z596⟩,⟨Z1398,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1398,Z1398⟩,⟨Z2203,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨Z3211,(zp false [20,27,33] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1537,(zp false [27,33] [40] 1 0 (by decide)),Z1537,Z1537⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,18,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3463,(R (zp false [24,51,57] [] 0 0 (by decide)) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u84 Z972 84),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1583,(zp false [53,54] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,27,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z194,(zb 51 4 (by decide)),Z194,Z194⟩,⟨Z1128,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1128,Z1128⟩,⟨Z1867,(zp false [3,39,57] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2757,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2757,Z2757⟩⟩,⟨⟨Z406,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z406,Z406⟩,⟨Z1299,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1299,Z1299⟩,⟨Z2058,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨Z2946,(zp false [18,20,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1434 u20 20),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3276 64),(zp false [23,24,27] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u124 124) u126 126),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1626,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1626,Z1626⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(m.conC 8 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1153,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1153,Z1153⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2787,(zp false [17,20,23] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1318,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1318,Z1318⟩,⟨Z2087,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2087,Z2087⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,27,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1496,(zp false [18,29] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk45.1.2.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3326,(zp false [23,29,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 34 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1078,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1078,Z1078⟩,⟨Z1742,(zp false [3,17,24] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1201,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1201,Z1201⟩,⟨Z1981,(R (R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70) u116 116),Z1981,Z1981⟩,⟨Z2841,(zp false [17,23,57] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1382,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1382,Z1382⟩,⟨Z2155,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,23,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z774,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z774,Z774⟩,⟨Z1517,(zp false [23,29] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3395,(R (zp false [24,27,51] [] 0 0 (by decide)) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(m.conC 4 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1104,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1104,Z1104⟩,⟨Z1807,(zp false [3,24,39] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z372,(zp true [7,11,55] [] 0 0 (by decide)),Z372,Z372⟩,⟨(R u84 Z1246 84),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2029,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨Z2870,(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),Z2870,Z2870⟩⟩,⟨⟨Z604,(zp true [11,35,37] [] 0 0 (by decide)),Z604,Z604⟩,⟨Z1404,(zp false [6,53] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3255,(zp false [20,29,30] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R Z904 u20 20),(zp true [21,35,37] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1543 u14 14),(zp false [27,57] [46] 0 1 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [9,20,27] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3488,(R (zp false [27,29,51] [] 0 0 (by decide)) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1017 84),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1588,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1136,(zp true [28,37,41] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1881,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z1881,Z1881⟩,⟨Z2763,(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u116 116),Z2763,Z2763⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1305 u90 90),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2064,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨Z2962,(zp false [18,23,24] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1466,(zp false [17,24] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3280 64),(zp false [23,24,54] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1044,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1044,Z1044⟩,⟨(R u64 Z1632 64),(zp false [3,9,57] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z306,(m.conC 7 (by decide)),Z306,Z306⟩,⟨Z1157,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1157,Z1157⟩,⟨Z1939,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨Z2810,(zp false [17,20,30] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1322,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1322,Z1322⟩,⟨(R Z2096 u112 112),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(zp false [20,23] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,30,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3352,(zp false [23,30,57] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1091 u87 87),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,(zp false [3,17,57] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1209,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1209,Z1209⟩,⟨(R Z1992 u70 70),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2847,(zp false [17,24,39] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,26,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1388,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1388,Z1388⟩,⟨Z2178,(R (R (zp false [5,51,57] [] 0 0 (by decide)) u70 70) u116 116),Z2178,Z2178⟩,⟨bk109.2.2.1.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1521,(zp false [24,27] [46] 0 1 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3413,(zp false [24,29,57] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 47 3 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1108,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1108,Z1108⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z386,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z386,Z386⟩,⟨Z1257,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z1257,Z1257⟩,⟨Z2041,(R (R (zp false [5,18,51] [] 0 0 (by decide)) u70 70) u116 116),Z2041,Z2041⟩,⟨(R (R Z2888 u116 116) u128 128),(zp false [17,30,33] [] 0 0 (by decide)),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z609,Z609⟩,⟨Z1412,(zp false [9,23] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u116 116),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3262 u128 128),(zp false [20,29,53] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z908,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z908,Z908⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(zp false [29,53] [40] 1 0 (by decide)),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,23,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3495,(zp false [27,30,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1023 84),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1610,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,33,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1144 u70 70),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1887 u116 116),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2776,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u116 116),Z2776,Z2776⟩⟩,⟨⟨Z459,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨Z1310,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1310,Z1310⟩,⟨Z2068,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2068,Z2068⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [18,23,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1477,(zp false [17,29] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3284 64),(zp false [23,27,33] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1057,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1057,Z1057⟩,⟨(R u64 Z1643 64),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z320,(zp true [21,37] [16] 1 0 (by decide)),Z320,Z320⟩,⟨Z1161,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1161,Z1161⟩,⟨Z1956,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),Z1956,Z1956⟩,⟨Z2819,(zp false [17,20,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z512,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z512,Z512⟩,⟨Z1326,(zp false [3,20] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨Z2102,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2102,Z2102⟩,⟨(R u64 Z3053 64),(R (zp false [18,33,51] [] 0 0 (by decide)) u116 116),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z750,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z750,Z750⟩,⟨Z1506,(zp false [20,30] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,(R (zp false [23,39,51] [] 0 0 (by decide)) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 39 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1096,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1096,Z1096⟩,⟨Z1775,(zp false [3,20,27] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2649,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z2649,Z2649⟩⟩,⟨⟨Z356,(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),Z356,Z356⟩,⟨(R Z1223 u20 20),(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1996,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨Z2853,(zp false [17,27,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1392,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1392,Z1392⟩,⟨Z2198,(zp false [6,9,23] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨(R u64 Z3173 64),(R (zp false [20,24,51] [] 0 0 (by decide)) u116 116),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1528,(zp false [24,53] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3433,(zp false [24,39,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 48 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1112,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1112,Z1112⟩,⟨Z1837,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z396,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z396,Z396⟩,⟨Z1270,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1270,Z1270⟩,⟨Z2047,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨(R (R Z2892 u116 116) u128 128),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z614,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z614,Z614⟩,⟨Z1417,(zp false [9,53] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3268 64),(zp false [20,33,53] [] 0 0 (by decide)),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z934 u90 90),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,(zp false [33,39] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2457 u16 16),(zp false [9,23,57] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3501,(R (zp false [27,39,51] [] 0 0 (by decide)) u116 116),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
