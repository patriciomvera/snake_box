import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s13507 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 134153572876356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638576082975) (lf 13503521126143666995278) (lf 954849988058808350)) (node (lf 927820697673220230) (lf 12249124504285802504266) (lf 17249018097) (lf 123157516910646)) (node (lf 92370051022980) (lf 1098997070630109380) (lf 3539285) (lf 14161412144)) (node (lf 62125695672337) (lf 1925349) (lf 927820693310373904) (lf 801737494051029012))) (node (node (node (lf 1351813) (lf 6789203550022498926628) (lf 1351813) (lf 1351813)) (lf 46734412161093) (lf 132507192074417) (lf 1080956277062369320)) (node (lf 14027202705) (lf 131405666967695) (lf 3440913) (lf 927851479636181056)) (node (lf 97318121824421) (lf 9076798002143725928598) (lf 3342697) (lf 950357389721616432)) (node (lf 1089971177395601554) (lf 15638241477) (lf 123154966773776) (lf 129753378816036))) (node (node (node (lf 79791760605864921497911300) (lf 9003074050948594499626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 13893181639) (lf 16443547861) (lf 475180)) (node (lf 12282159251) (lf 62127843418129) (lf 3178801) (lf 113263120072776)) (node (lf 128104984289417) (lf 15101272265) (lf 3506553) (lf 129751499767816)) (node (lf 101717107957911) (lf 1908841) (lf 1080947480969297944) (lf 127554758180906))) (node (node (lf 11476787339) (lf 128107668906181) (lf 13872496542763149099064) (lf 13690830894)) (node (lf 1302559) (lf 123709085524113) (lf 3293509) (lf 131955623329876)) (node (lf 25841409253391) (lf 778271) (lf 13691805772) (lf 12348489748)) (node (lf 66524816023577) (lf 16846266603) (lf 123155503644696) (lf 134152364916786)))) (node (node (node (node (lf 1138823) (lf 17181769832) (lf 1138823) (lf 1138823)) (lf 1441187619047669808) (lf 132507192090831) (lf 109961766567966)) (node (lf 1187857) (lf 13758980293) (lf 141303889133792) (lf 524346)) (node (lf 88858040197222780681601030) (lf 974937) (lf 3318163) (lf 15839420524)) (node (lf 91882494582086001678942224) (lf 1892515) (lf 100065222246416) (lf 1098976173398310932))) (node (node (node (lf 2617319431) (lf 8707691955289546227748) (lf 2617319431) (lf 2617319431)) (lf 117111747322053) (lf 141303419347177) (lf 8265042157312772997160)) (node (lf 115460667523219) (lf 53331750412365) (lf 3408153) (lf 13422362688)) (node (lf 97318121824393) (lf 8120901717) (lf 3162479) (lf 140751650029648)) (node (lf 7852204083) (lf 15906676901) (lf 86871619387416) (lf 93469628776486))) (node (node (node (lf 92918464454789) (lf 7674701315354766327856) (lf 92918464454789) (lf 92918464454789)) (lf 57729796874309) (lf 8121147495) (lf 13690830892)) (node (lf 1253401) (lf 62128917192721) (lf 3359035) (lf 136352864600136)) (node (lf 32438747504683) (lf 14564270233) (lf 3416479) (lf 9529622542)) (node (lf 1515577) (lf 108807751488355205487820840) (lf 927825091357048856) (lf 97868346441776))) (node (node (lf 1679505) (lf 8560262142083443769480) (lf 141303956185273) (lf 16107044910)) (node (lf 10551960982613777367054) (lf 696403) (lf 3457353) (lf 1728532)) (node (lf 35737416622125) (lf 1843297) (lf 7379382255796850196496) (lf 15838576660)) (node (lf 136351858475176) (lf 16846250155) (lf 86864505962526) (lf 127555697705016)))) (node (node (node (node (lf 7158066364012550996100) (lf 6567806592340562624548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1441187619047669808) (lf 62129856946281) (lf 9150666011339979096094)) (node (lf 1225023082331250702) (lf 1695823) (lf 3178761) (lf 1008918473160097850)) (node (lf 1035927981128999074) (lf 974871) (lf 3490145) (lf 2097363)) (node (lf 131953274978448) (lf 7852597349) (lf 918813493921579024) (lf 93469494558756))) (node (node (node (lf 11208351879) (lf 6567833617236861780010) (lf 11208351879) (lf 11208351879)) (lf 8412670172896167502018) (lf 132506789224625) (lf 116559507521576)) (node (lf 2080579607) (lf 44535523123217) (lf 3522841) (lf 13690830912)) (node (lf 101716705222821) (lf 6510288921) (lf 3482023) (lf 90169080578056)) (node (lf 3825508373) (lf 7449944167) (lf 83567179055128) (lf 104464745218086))) (node (node (node (lf 110512261177481) (lf 9002839868166017318962) (lf 110512261177481) (lf 110512261177481)) (lf 99135754527527676485877828) (lf 16577880247) (lf 16107044908)) (node (lf 10330573028832560988168) (lf 123709085573321) (lf 3440961) (lf 8855446073854818779212)) (node (lf 128654337392778) (lf 778267) (lf 1080971124227833896) (lf 96766553096206)) (node (lf 66524816023607) (lf 9150666052579048063176) (lf 1116976278525181976) (lf 114361021104176))) (node (node (lf 43432789811215) (lf 13893214411) (lf 2105595) (lf 918834384642506806)) (node (lf 122058542669966) (lf 1728707) (lf 3359055) (lf 116010288283668)) (node (lf 35737416622097) (lf 1585320401457315920) (lf 83572547584016) (lf 765702099425329172)) (node (lf 11585104751532957909018) (lf 13429734148749317144652) (lf 1080950779504066590) (lf 17181376568)))) (node (node (node (node (lf 4630683653) (lf 6567833613938326896676) (lf 4630683653) (lf 4630683653)) (lf 1614019) (lf 13577312605488510795824) (lf 954855485616898088)) (node (lf 14026940559) (lf 100948774286038799349235726) (lf 3162383) (lf 15033172026)) (node (lf 57727649128487) (lf 1777863) (lf 3309923) (lf 1004400584444756004)) (node (lf 3959873587) (lf 7315693605) (lf 109960827043856) (lf 104464611000356))) (node (node (node (lf 40133852274697) (lf 8707664936990316838954) (lf 40133852274697) (lf 40133852274697)) (lf 8412670172895966150788) (lf 2007157) (lf 113254932529196)) (node (lf 10671562903) (lf 62127843418185) (lf 3490079) (lf 15033172032)) (node (lf 128105521160357) (lf 15101272277) (lf 3408249) (lf 101164197019656)) (node (lf 1499191) (lf 15638257863) (lf 9150404799263056248856) (lf 96768432144426))) (node (node (node (lf 2885804043) (lf 8560226103384309628990) (lf 2885804043) (lf 2885804043)) (lf 114912455614661) (lf 13872496543863466164312) (lf 123151745286190)) (node (lf 972878684850667656) (lf 123709085556937) (lf 3547567) (lf 116562057658446)) (node (lf 59926672416805) (lf 6510321741) (lf 1597484) (lf 11140382740)) (node (lf 8120705081) (lf 9150666052578913616040) (lf 8265060162915189489688) (lf 134152230699056))) (node (node (lf 87420906365067) (lf 59928551710789) (lf 2105589) (lf 109963377180726)) (node (lf 1351843) (lf 64327135043605) (lf 3539279) (lf 14161330214)) (node (lf 26941055115281) (lf 140752589668560) (lf 86871082516496) (lf 1062939679260966932)) (node (lf 35738356244511) (lf 16175177957) (lf 10603577374) (lf 129755123646526))))) (node (node (node (node (node (lf 1106053) (lf 17181573200) (lf 1106053) (lf 1106053)) (lf 1564854) (lf 13503521126143666995246) (lf 10603724830)) (node (lf 927828394321764490) (lf 12249124504285802504260) (lf 17249018081) (lf 131953610063926)) (node (lf 125355601207458) (lf 118761551708356) (lf 3359063) (lf 14966718512)) (node (lf 35737416572945) (lf 1990885) (lf 1116971880478507024) (lf 1062946276330831892))) (node (node (node (lf 1613957) (lf 8707664933691781955620) (lf 1613957) (lf 1613957)) (lf 97926681079912863791333380) (lf 141303419363537) (lf 11274813480)) (node (lf 936845489248256136) (lf 8781650092566125297862) (lf 3457297) (lf 954873077803057216)) (node (lf 101716168335525) (lf 1777753) (lf 3178861) (lf 1098994319367241776)) (node (lf 133052920774802) (lf 15638241445) (lf 131951059927056) (lf 130852890460196))) (node (node (node (lf 79791760605869319544422404) (lf 8707664940288851722288) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 15503794375) (lf 1117027414004498644) (lf 524332)) (node (lf 10671546503) (lf 62128917192777) (lf 3359031) (lf 116561655005256)) (node (lf 128105521160329) (lf 16711950553) (lf 3539321) (lf 134149546344456)) (node (lf 105015777091751) (lf 66528037642313) (lf 10201022488) (lf 129753781469226))) (node (node (lf 13624500363) (lf 128107668971721) (lf 136905775456441) (lf 13825065006)) (node (lf 10551960965571011592206) (lf 132505178546321) (lf 3342661) (lf 136353669906516)) (node (lf 61026049810471) (lf 1843423) (lf 15033720928) (lf 13153894420)) (node (lf 66524279021593) (lf 15906726091) (lf 9150666008041444212760) (lf 104465953177656)))) (node (node (node (node (lf 1335431) (lf 134156257230956) (lf 1335431) (lf 1335431)) (lf 1441187619047669808) (lf 131957436268750) (lf 112160789856286)) (node (lf 26939175854089) (lf 14027432133) (lf 3162371) (lf 954873077803057210)) (node (lf 88859811120685952419553314) (lf 729111) (lf 3375457) (lf 15839518828)) (node (lf 132503030800529) (lf 1925283) (lf 1080943082922786832) (lf 855785088431357972))) (node (node (node (lf 2617368583) (lf 9002839860469435924516) (lf 2617368583) (lf 2617368583)) (lf 125908377215173) (lf 132507057856689) (lf 109962437656616)) (node (lf 46730922074131) (lf 62127843434573) (lf 3424537) (lf 1008918473160097856)) (node (lf 128104984289447) (lf 5973385241) (lf 3211631) (lf 1099008065611399276)) (node (lf 3422855189) (lf 16443547845) (lf 756688304174596120) (lf 96768163708966))) (node (node (node (lf 92919001325701) (lf 8707718983484380266544) (lf 92919001325701) (lf 92919001325701)) (lf 44535120437257) (lf 8121147447) (lf 13825065004)) (node (lf 31337759285257) (lf 101553901283135817486237712) (lf 3350935) (lf 113263388508236)) (node (lf 25841543503883) (lf 16711884953) (lf 3383707) (lf 90169483231246)) (node (lf 4362543159) (lf 108807456308923179341512744) (lf 954846689523925016) (lf 101166881374256))) (node (node (lf 112159850840196) (lf 8560262142083443753096) (lf 136904835801273) (lf 16643981358)) (node (lf 86441664369572064459407374) (lf 942163) (lf 3391821) (lf 1826836)) (node (lf 26941189365777) (lf 12986944728738600517712) (lf 7526956208386795044880) (lf 15972810772)) (node (lf 136351858475160) (lf 15772246187) (lf 819741997224263710) (lf 129754720993336)))) (node (node (node (node (lf 1409359877) (lf 6789167521225479897124) (lf 1409359877) (lf 1409359877)) (lf 175926222979120) (lf 62129856946257) (lf 131951999451166)) (node (lf 10035389090457605750792) (lf 61028331806735) (lf 3227913) (lf 1080976068271767610)) (node (lf 1035920284480454790) (lf 103367511432038938879508502) (lf 3514795) (lf 2097247)) (node (lf 16107577488) (lf 7047258181) (lf 1080943082922835984) (lf 96768029491236))) (node (node (node (lf 11208417415) (lf 6789194546121779052586) (lf 11208417415) (lf 11208417415)) (lf 7822338331541218279556) (lf 141303419117745) (lf 8855446054063609479208)) (node (lf 3691192343) (lf 53331750412305) (lf 3359007) (lf 13825065024)) (node (lf 97318121808009) (lf 8120901705) (lf 3506545) (lf 91268592222216)) (node (lf 7852204069) (lf 7047274535) (lf 954846689523777560) (lf 129753513033766))) (node (node (node (lf 110512261243017) (lf 1153025970157371442) (lf 110512261243017) (lf 110512261243017)) (lf 99135164195684672269221896) (lf 16577781943) (lf 16643981356)) (node (lf 101165338640520) (lf 132505178595529) (lf 3473729) (lf 123158993305676)) (node (lf 26941055131685) (lf 614427) (lf 136350381572140) (lf 104463134605326)) (node (lf 66524279136281) (lf 9150666052579048063144) (lf 10201071640) (lf 127555160834096))) (node (node (lf 43433863553039) (lf 15772278987) (lf 2056437) (lf 1080963973643763766)) (node (lf 999903581552427150) (lf 1990867) (lf 3440975) (lf 129756532932628)) (node (lf 62126769446959) (lf 1153045214564909264) (lf 711647910256951312) (lf 792723697592205332)) (node (lf 1564735) (lf 13429734148749317144620) (lf 1116979577059901470) (lf 107764890763326)))) (node (node (node (node (lf 1122437) (lf 6789194542823244169252) (lf 1122437) (lf 1122437)) (lf 1630403) (lf 13577312605488242360368) (lf 1008898681950650408)) (node (lf 114908697059465) (lf 100949364644900102929465358) (lf 3244303) (lf 1117024657037197370)) (node (lf 31338833174537) (lf 1777815) (lf 3178857) (lf 1062972118612672548)) (node (lf 63225610002451) (lf 7852564549) (lf 112159850332176) (lf 107763145932836))) (node (node (node (lf 40134926082057) (lf 8707691958588081111082) (lf 40134926082057) (lf 40134926082057)) (lf 1630279) (lf 8121131093) (lf 376876)) (node (lf 10268893319) (lf 44535388905489) (lf 3162407) (lf 16107044928)) (node (lf 128104447385737) (lf 14564368585) (lf 3424633) (lf 104462731952136)) (node (lf 93696104730989123407855638) (lf 15638257831) (lf 100065759117336) (lf 97867943788586))) (node (node (node (lf 1171595) (lf 9003074061943710777406) (lf 1171595) (lf 1171595)) (lf 128106595147973) (lf 13872496543863466164280) (lf 524334)) (node (lf 972878684850667656) (lf 132506252353741) (lf 3178821) (lf 131955220676686)) (node (lf 26941189316623) (lf 6241820749) (lf 100066497396790) (lf 11408850964)) (node (lf 8120639529) (lf 7449976939) (lf 112160387203096) (lf 17181311024))) (node (node (lf 87420906365063) (lf 59928820162629) (lf 2105581) (lf 112162400469046)) (node (lf 1368227) (lf 102762974726248130400632900) (lf 3244369) (lf 14966636582)) (node (lf 62125695672361) (lf 1153045214564909264) (lf 756683906530738192) (lf 1098968476816801812)) (node (lf 35738356211743) (lf 16175177933) (lf 100066161770526) (lf 130854635290686))))) (node (node (node (node (node (lf 1138821) (lf 129757942218856) (lf 1138821) (lf 1138821)) (lf 12819284126) (lf 110620845065368920025317422) (lf 7822320294045380313118)) (node (lf 927828394321764486) (lf 130306155323595) (lf 17248952545) (lf 136351656640566)) (node (lf 1026913085091496068) (lf 134154915848402) (lf 3473751) (lf 14161428530)) (node (lf 62126769446953) (lf 1876131) (lf 9664036880) (lf 1098975073886666772))) (node (node (node (lf 13221798021) (lf 9002812838871671652388) (lf 13221798021) (lf 13221798021)) (lf 97926681115941660810297348) (lf 141303419363505) (lf 7527172394363048755240)) (node (lf 82814444134824463330082835) (lf 1712209) (lf 3358995) (lf 1080973869248479296)) (node (lf 92919941079177) (lf 6510288981) (lf 3195245) (lf 1062965522482430002)) (node (lf 3825623077) (lf 16443613413) (lf 136349106503696) (lf 134151425392676))) (node (node (node (lf 110511187370119) (lf 9002812845468741419056) (lf 110511187370119) (lf 110511187370119)) (lf 13490512007) (lf 2023543) (lf 13422362668)) (node (lf 12282224791) (lf 53331750363153) (lf 3424567) (lf 123158724870216)) (node (lf 8560081976655523119240) (lf 15101272217) (lf 3187075) (lf 17180983304)) (node (lf 101717107859607) (lf 66528037642281) (lf 900803493190172696) (lf 134151828045866))) (node (node (lf 1187979) (lf 7969930299079227113608) (lf 141303956283625) (lf 14227767342)) (node (lf 10551960982613777399830) (lf 132506252353681) (lf 3293511) (lf 131956428636256)) (node (lf 34637770743823) (lf 1827023) (lf 5829855753602429288464) (lf 13959299092)) (node (lf 101717107875993) (lf 16846282987) (lf 131951596797976) (lf 107764488110136)))) (node (node (node (node (lf 1597575) (lf 17181802604) (lf 1597575) (lf 1597575)) (lf 175926223028280) (lf 131957436235982) (lf 9150512888952648220702)) (node (lf 44531361898505) (lf 15906480325) (lf 3514795) (lf 1117002666804314170)) (node (lf 88859811084653856798556166) (lf 974919) (lf 3408225) (lf 16376389748)) (node (lf 11879645328) (lf 8929278100447367282850) (lf 1116971880478621712) (lf 1098979471933243412))) (node (node (node (lf 9597689991) (lf 8707718976887310499876) (lf 9597689991) (lf 9597689991)) (lf 117111478853765) (lf 141303419314385) (lf 112161460944936)) (node (lf 5704458261) (lf 53331750412361) (lf 3473689) (lf 1080976068271767616)) (node (lf 101716168335497) (lf 6510288969) (lf 3342703) (lf 1099008066416705644)) (node (lf 7852154917) (lf 16443547813) (lf 92369177608216) (lf 97867675353126))) (node (node (node (lf 92919001391241) (lf 9003074054247129382960) (lf 92919001391241) (lf 92919001391241)) (lf 57729259970569) (lf 7986896951) (lf 14227767340)) (node (lf 10330573011789929414664) (lf 114912858317001) (lf 3375425) (lf 8855392030659290234956)) (node (lf 11476942986) (lf 1007709) (lf 89620801224734) (lf 91268994875406)) (node (lf 3825655833) (lf 108807751456828358694338600) (lf 1008889885857677336) (lf 104465416306736))) (node (node (lf 1171471) (lf 1663051) (lf 2056435) (lf 1080963973643714614)) (node (lf 122056462221454) (lf 679955) (lf 3457357) (lf 116009482878996)) (node (lf 62125695688749) (lf 1585320401457348696) (lf 8855121781696298680336) (lf 16375513108)) (node (lf 1116994424628641944) (lf 1941613) (lf 900806791724892190) (lf 130854232637496)))) (node (node (node (node (lf 2483101701) (lf 7010528450110397169700) (lf 2483101701) (lf 2483101701)) (lf 565315) (lf 62129722695761) (lf 136350046027806)) (node (lf 9731956873) (lf 61028197523471) (lf 3293449) (lf 13690830906)) (node (lf 8486322021408760414342) (lf 1777875) (lf 3539297) (lf 2097375)) (node (lf 131953274978448) (lf 7852630117) (lf 1116971880478670864) (lf 97867541135396))) (node (node (node (lf 13356032135) (lf 7010555475006696325162) (lf 13356032135) (lf 13356032135)) (lf 8412634141899923931268) (lf 16443662515) (lf 123156577386536)) (node (lf 3691241495) (lf 62127843434513) (lf 3440927) (lf 1117009263874179136)) (node (lf 128104984289445) (lf 5973286937) (lf 3252619) (lf 93467615510536)) (node (lf 7852204053) (lf 7449927719) (lf 10200924184) (lf 134151559610406))) (node (node (node (lf 6198790635083801870468) (lf 7674701319752812838968) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99135754527527676485877768) (lf 2039929) (lf 123151745237038)) (node (lf 118757524684936) (lf 132506252353743) (lf 3506497) (lf 131955086458956)) (node (lf 59926672416811) (lf 137453853360330) (lf 136352529055788) (lf 17181032462)) (node (lf 4362543145) (lf 9150634525732254580904) (lf 9150485864056349065240) (lf 129754184122416))) (node (node (lf 43433863667727) (lf 8634004080183119200394) (lf 2056429) (lf 1116992771199598646)) (node (lf 319523) (lf 1728659) (lf 3457359) (lf 14161313828)) (node (lf 62125695688721) (lf 123709958062288) (lf 8855148803294062952464) (lf 801730896981164052)) (node (lf 35738356244535) (lf 13429734148749316948012) (lf 10603560990) (lf 114361960628286)))) (node (node (node (node (lf 11074084997) (lf 7010555471708161441828) (lf 11074084997) (lf 11074084997)) (lf 1663171) (lf 13577312604388730732592) (lf 1080956277062320168)) (node (lf 11879456905) (lf 100949364644900102929432590) (lf 3326223) (lf 16107044922)) (node (lf 57727112241161) (lf 1728663) (lf 3211625) (lf 1098994318561935396)) (node (lf 100067571941522) (lf 15906709733) (lf 113259361976336) (lf 114360215797796))) (node (node (node (lf 79790579942186610048679940) (lf 8707718980185845383210) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 5302198343) (lf 16443662549) (lf 1116992771199516716)) (node (lf 12282175639) (lf 62128917192781) (lf 3211559) (lf 16643981376)) (node (lf 101716705222793) (lf 16711885013) (lf 3449251) (lf 114358336749576)) (node (lf 105015777091763) (lf 16040911015) (lf 918817891968040984) (lf 101166478721066))) (node (node (lf 1400971) (lf 128107132035271) (lf 13872496543863466033208) (lf 918844280247222318)) (node (lf 118759605084296) (lf 123709085556881) (lf 3195205) (lf 136353267253326)) (node (lf 61026184060967) (lf 794719) (lf 112161125400640) (lf 11811553300)) (node (lf 8120639513) (lf 7315742763) (lf 113259898847256) (lf 101167015591986))) (node (node (lf 113810124972175) (lf 100344827939109294114947140) (lf 2007277) (lf 113261912113206)) (node (lf 1400995) (lf 102762089264516544363790356) (lf 3391829) (lf 14161362986)) (node (lf 35737416605713) (lf 106994141370981130044981282) (lf 92368640737296) (lf 792726996127137812)) (node (lf 35738356146207) (lf 1080994218402152652) (lf 10603675678) (lf 17181425726))))) (node (node (node (node (node (lf 1204357) (lf 134155988795496) (lf 1204357) (lf 1204357)) (lf 1564830) (lf 13503521126143666798638) (lf 9150485867354883948574)) (node (lf 927828394254614662) (lf 14027432139) (lf 141303956250849) (lf 123151745286202)) (node (lf 125355399856260) (lf 134154714497220) (lf 3539287) (lf 14161477688)) (node (lf 62126769446929) (lf 1925351) (lf 9664053264) (lf 828760191729549332))) (node (node (node (lf 1006706695) (lf 7010591500505180471332) (lf 1006706695) (lf 1006706695)) (lf 97926681115943859833552900) (lf 132507191877809) (lf 7822320299542938452008)) (node (lf 12013723795) (lf 44535523156041) (lf 3375385) (lf 1117002666804314176)) (node (lf 101716705222823) (lf 5973385289) (lf 3244397) (lf 1062972119552196658)) (node (lf 3825623061) (lf 15906676933) (lf 711652308303462424) (lf 17181212708))) (node (node (node (lf 84122371432581) (lf 8707691961886615994416) (lf 84122371432581) (lf 84122371432581)) (lf 1646665) (lf 8121147507) (lf 1080976068271767596)) (node (lf 12282159239) (lf 62127843385361) (lf 3506487) (lf 131954818023496)) (node (lf 8560118009301034107016) (lf 16711885001) (lf 3219847) (lf 1153018270757289992)) (node (lf 135802102669479) (lf 66527500509225) (lf 918817891968090136) (lf 17181261866))) (node (node (lf 1187973) (lf 8560226109437932765320) (lf 136905641238713) (lf 15033172014)) (node (lf 10551960982613777399822) (lf 8855378520966094717072) (lf 3424585) (lf 136355548954736)) (node (lf 61026049810447) (lf 1826975) (lf 684626312090026000) (lf 15570108436)) (node (lf 136901614182553) (lf 16040943819) (lf 136349643374616) (lf 114361557975096)))) (node (node (node (node (lf 1204363) (lf 17181868148) (lf 1204363) (lf 1204363)) (lf 175926223028272) (lf 1974385) (lf 116558836432926)) (node (lf 44533509398537) (lf 1062963875027697860) (lf 3547567) (lf 13422362682)) (node (lf 88859811120682653817520134) (lf 581655) (lf 3440993) (lf 2097235)) (node (lf 16107577512) (lf 7315726437) (lf 9664151568) (lf 91270471270436))) (node (node (node (lf 11208302727) (lf 9003074047650059616292) (lf 11208302727) (lf 11208302727)) (lf 125908377247941) (lf 141303419314353) (lf 8855392010868080934952)) (node (lf 1237015) (lf 62127843434569) (lf 3490073) (lf 1117004865827602496)) (node (lf 128105521160359) (lf 8120967257) (lf 3457393) (lf 9126969352)) (node (lf 7852154901) (lf 15369543845) (lf 10200907800) (lf 101166210285606))) (node (node (node (lf 110511187435657) (lf 8707691962986127622194) (lf 110511187435657) (lf 110511187435657)) (lf 57729796874249) (lf 16712130743) (lf 15033172012)) (node (lf 10330573028832560988180) (lf 123709085573325) (lf 3408193) (lf 116561923440716)) (node (lf 128654337392778) (lf 761883) (lf 1080956280485314600) (lf 93468018163726)) (node (lf 8120639543) (lf 132506789159081) (lf 1080947480969347096) (lf 107763951239216))) (node (node (lf 25840603766799) (lf 5302231115) (lf 2056427) (lf 12214288438)) (node (lf 122058542669974) (lf 1745107) (lf 3539277) (lf 122606552645652)) (node (lf 35737416622121) (lf 1585320401457348688) (lf 9150269686876188377104) (lf 2097172)) (node (lf 136351858360472) (lf 62129722466349) (lf 927828389891768350) (lf 134152767569976)))) (node (node (node (node (lf 4630585349) (lf 9002776810074652622884) (lf 4630585349) (lf 4630585349)) (lf 581699) (lf 62129722695729) (lf 11274649640)) (node (lf 11879456911) (lf 100949364644900102929465414) (lf 3326217) (lf 14227767354)) (node (lf 1384489) (lf 1827033) (lf 3162467) (lf 950357388916310052)) (node (lf 131953274978448) (lf 7315693637) (lf 9664200720) (lf 101166076067876))) (node (node (node (lf 1122313) (lf 9002803834970951778346) (lf 1122313) (lf 1122313)) (lf 8412670170696942895236) (lf 16846315699) (lf 131952670539816)) (node (lf 10268893331) (lf 53331750395977) (lf 3473695) (lf 14227767360)) (node (lf 101716168319113) (lf 8120901657) (lf 3375481) (lf 96766150443016)) (node (lf 7852040213) (lf 16577798375) (lf 819738699360550936) (lf 17181229094))) (node (node (node (lf 7379382255801213173892) (lf 9002866893062316474424) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 99135754527527676485861384) (lf 66528306077753) (lf 475182)) (node (lf 118759605084310) (lf 123709085573265) (lf 3522881) (lf 136353133035596)) (node (lf 59926403964965) (lf 6510321749) (lf 1335340) (lf 11006148628)) (node (lf 4362543129) (lf 9150666052579047833768) (lf 109961363914776) (lf 130853695766576))) (node (node (lf 81605370723237347941498886) (lf 1679437) (lf 17248985325) (lf 12214337590)) (node (lf 352291) (lf 1744981) (lf 3490127) (lf 14966620196)) (node (lf 35737416605737) (lf 140752589668568) (lf 9150296708473952649232) (lf 828752495148040212)) (node (lf 35738356244527) (lf 16175177963) (lf 1116979577059917854) (lf 127556100358206)))) (node (node (node (node (lf 13221568645) (lf 9002803831672416895012) (lf 13221568645) (lf 13221568645)) (lf 1613893) (lf 141303419363561) (lf 11274764328)) (node (lf 14026940553) (lf 114912858300559) (lf 3375377) (lf 16643981370)) (node (lf 57728185999369) (lf 1630359) (lf 3309929) (lf 1099000915631702052)) (node (lf 133053122240674) (lf 16443580645) (lf 116557896908816) (lf 127554355527716))) (node (node (node (lf 79791760533807327459983364) (lf 9002893906963499352106) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 98531217785703672605851654) (lf 16712114389) (lf 12214255660)) (node (lf 10671546515) (lf 53331750395921) (lf 3326247) (lf 112163608428616)) (node (lf 128105521225897) (lf 14564368537) (lf 3473785) (lf 127552476479496)) (node (lf 101717107957927) (lf 15503777959) (lf 927825091356999704) (lf 107763548586026))) (node (node (lf 1663115) (lf 114912455598217) (lf 13872496543862660726840) (lf 13422362670)) (node (lf 3959676955) (lf 132506252353737) (lf 3227973) (lf 123159530176596)) (node (lf 34637770743847) (lf 778319) (lf 13691543628) (lf 11945787412)) (node (lf 66524816023593) (lf 7449960491) (lf 116558433779736) (lf 129754318340146))) (node (node (lf 113810124955787) (lf 12249052440094493458500) (lf 140754267570412) (lf 116560447045686)) (node (lf 1466531) (lf 102762974726248130400632852) (lf 3473749) (lf 14966669354)) (node (lf 62126769446957) (lf 1892581) (lf 79167924568080) (lf 1062942977795899412)) (node (lf 34638576148511) (lf 62129856700463) (lf 900806791725056030) (lf 129755526299716))))))
set_option maxRecDepth 524288 in
private def p13507 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13cc1af426584ca0bea066c32b01992266187845701a1225e21c88a4911f074c466487d8166074c0684869847a0a62063c3c31151030606380c08a1b143417d454b88ea0d52299c22105fa09f4276c4ed09fd103620685328a9302fc0084547863603b22a2c3ab046914f645d82fa86a70d4c14c453b818a225a298c53108b114a628485290a5a087c21c83068a6b02c446d4531861a0942296c3c308c114a6273850907860944186845e852f09bc14b443f887e2282288c01f06050306060801086bf0d7c46c435d86ba1442292c34911a91486198888e87cf00841f34519823a21a2073c36101cd042607a810886e30d741b8410d81ea0432085c0f50215088e10a8222844b0854112429986be0a6217fc2e905fd0bee17482fa86df0d741b740eb86c203aa071c36101c503a61b080e8853b0d7c14e429786be0a5a14dc35f0535124e29a849289bb151c26e45178a8e1492276c53109d9128e29884a28a1314f429d44eb8a9213aa052c54b014913262a584c88997132c296450789961482271c4cb09c508fe284823e892b142424a437d8a8a0df2000c545000114162a285288933151424c437d8a2e0df2272c51906f90c4e2828312894b141c189423f89ca08fa052c4a50149043e07a810e86d702d4072c36101c907061ae836a814f10d405381c10341217e05c80ee87af112c42f437b86c622621bcc2ef10f9089e00c822684d70d9c1eb40fd81fa09aa118c219046108de10c823681530bd4054411581f604520a6c0fd02990dd61b1837886cb0d8c1ba411381f6044a088c0fb02210c1e177830686070bbc1814275843a09d2119c219046508d610c823485470d8c1bd414f81fa053a0d1c365054503fe07f81a2834303fc0d0419d81fe06720cfc0ff033d03b61b380ec81e30d9c07844df8682137a25dc0fb0975018e07e806288170d0420548e18022237e05b80d491bb0d8c172848506f103ce1b380f281df0d9c07748db815a033a121c243064123660718353053108ae17784410455232e05688ca91af019400848a786ca0904190489786ce225a132c21f04c9137e1b182d906e912c625884de81b30d8c453407b817a036203cc07900f600421b6c35d06d92356171804f01aa0c7c13448d3866e078c01d83c701a212bc22f48d186c202c4072446f861612ca236c46f08da0e32273c53d09cd233e29780d08bd307e40fb85e886ef0d8c2428376915f0d8c45748cd8896117a17ec2e905f9232e21d84a8917f0d8445f44b386c2084426684d10a9614f4259853b01ca0c4422f48c989e2127a182c33d0609231e05880ce918b034c461c0d5017a07a2256c3e9095911fe23f853e89e3152c2784373890a0dca297c4ab09a10c16177830488ff106c1fbc5310a5d0c061aa847f07ee0fec13a422b84560c02182c43f0609144e1b0851290ff07e4058820d10fe13f2451c36102e201bc451820e918322ec22e48a99152116245fc0e5117b21fc10848bb89ee14e245cc36701da026c06a487185de21c245bc01b00d5130e2a584c28a07152c2818312916b0bbc19f830489b310e422e437386c60b7c1a0837289af136426b48b38876117227ac53109e922c601c80d090c3112c0e78860915f0b941bc48ad86660f0c22f40cd815a0332455c36306860dda454c30d04a9229e16d837287ef0fdc237847e91330b741ba44c58a7a1312440c0cf0a1e12ae29e84aa8a2722040724511899a13542a5851309661444072834f06d9223e1ae80df06d6142c2a580b10402226225cc4b9111e083a452c2ef0609228e26a888501cd22861778300913f144c288489d81ba033a44dc0b109f9226625980e487af030c1eb489780f203b2254c32b05d212a244ac67511270834448c511111f144c26a488d86c60dda441c3631105222e120826889fb0d840fc80df01c912a617f80cf09fa152425448838686220a444c0b901ad221e0388092910b144c25c488389060dda440c20d10ff12cc2a584cc90df0d8c437487d86760c0a293c1e1066e03421dfc0fb077e149a257c5410857144c257425b8742096c1ea439d88560e741dd812b07a512ee1dd812b0975138628484e090f70a241aa4879848a004243bc21505f2089243ac33b0641149e01a811489170e8c083400189160002258c5350a4d0e6e23a805e844f08541cd82f9044d123e24784b0820b03e40824239843208e2080c0f90042040225dc0310225040e07c810287c7151425d43e187c20f8c1aa44c189761514260410781f2041a012c219004a0ebc11a487381f20e8c081487186760c121f5c53509bd054607c810080c70fac031815090df0ce41ba486d81ee00ac0b0810c90d7127c042c54b0965020e0418009010921a601483b30219175635381d70ba9219e10884e98a7614f426843e98a6213a21ecc36306820b841ba43d780f603b21bfc42d06330f641bf83d684b7098412d832084d70fa40a7426784d60c6413343e781f20ebc08343e587ce0f941aa48658692036a286c50d09ef152427e427f84de09fa246c79b02621f3a206c48d09ed102e1b182d906e50e1e206838708150376259854b094d034e06e831b01a50f7e1d883df0809218e0ec820c90c306640dd485f866e074c22e467586ba0c941ab836c8b7316e40eb81cd0ce916e62e881cb0b7121761ae82c906620dc202fc05f06a9) (ReplayFast.packedGroup 6 0xf0c06884af061122f616b886e8d0f112c0e8845c8cb305c445e4655831607ba067c44b066e133426884c30a1212ac0dd83d7035e033a118c2310d3117861e182b9083508c611886b88b9b0aac03a88d8846308c42a2c87f0bc113d627a84fe846708cc0fe81f90ca908ce34382010cb108c60ec81dd0b99051e0ee88f0803f08cc1188025003e0e840a3441d80721d121c5c3ef08390e161c2838b07f90c0e19c88a50a8a0c0a499c06306a915262a4868088ef11dc1d389328c4f0f1431349358bbe08842eb48bb8fd61da4065874088a302c445d4317862e0d521d3c3a5074e0c1a060c06501810e363968451071924961548924926721c411a830681c70aec11e80e29077077441d4217878e0d6c110853c828b085c0a2493186b20db2286c32f06b21432131c0ad0876098a286c43b0a1924be03e80ec919b0cbc1b6850f0a1212ac466468388961a0a496c903118123ce22588f28a1b0adc110850d038119ce0ee867291af0d6446b4837906e144628880d4924705cc0fb83ff0416106c1fb84d2922b1a5c34788f188762282471c1fb03f219ba0c4c1890bf901be03782c102e607f446fc21109a6128c048467390760c4433948d987fe2452445c34105a2222a45ec06f03fa22f4074446f81be07e423788be81c709bc03880e311b20a62465c18502fe185a45fc0df03f222fa339c35b1195116606f81f90f19106643e8419039e0f0c339441986660d6c110843b08b10e062258676829f053c1c0810687a30fbc20c4389870a0e241e880f890830cfc46f453d865214f241bc2f1067e15144524817902e20dc0ac8153108120de4268157106d230e05b80a891830d2402788c311e106260fc818891670cfc22048a38692035406b805303d1116e19488b284bf0d24178825f01a90c7e48a840d08350996194843b08ba14e406a84f7063e0992184c45b06121182450c35b0652228223fc43b065206141e2847f03b522861e182210a7b14f4230404785e222940238544911f1b1c34186e1089621f205dc0bd009a079406d40458176011406a444185e2229422088da90fb0ccc1ad82210876230243ac17f0415211e1a082d106c920ee19b80ad11c5028e17180a290470b5c2a3c54706c90bf61ad82fc831307d42fd411982320622296c337111d0cb6196852c85db07f4451423f866e21f2052c2ed0149085e10b823e8f1300743c4406180c20532181c339060508ae19d822a8f1b12e4073472d85de21d2393c26f10451c6e393871b035a1cb23bdc339114106963ba878d034a1dea31cc58110760564419458182a6055c42342f1867e0c0a10ec21d05e20d5209ac13510e515fe0f089228a33146431c806f0b01146603a80710afd03d607a8518925702740c647038e061bda494c05d02991c0e38181530dfd23f60fc85c291a30eec088413b81be2342082c3a30276007408248e1877a0442428c0270081213e014810e8847108c1c34843864a23f2312c27b0c4920e61e588318a0e12fa260c3451119062601583b302b60624260810c905f0d141bd4823847a0ab414c443f887e06c40d38822887f20a40d5884e867b0cf421f4283864e0a0a412c32d06e1011e19f804701a9208619f8303114a0eac033806900ca08d402788e101a918a61e283c30c51205e40b882f02aa207a408c1570ed11e2609981508f0f1e1c3c4884302a6208a3c4c15502ae20623c3c8391062056440847758f0e1e2441281b50ee91e260d981b10f111e1e4288787036e2082493c33911190b4e1e782d2924b0d640e0489786b20af40e041458a3e0f2a07cc0fb01f20512256c509112d095e19b83c300720344256825692470cdc06748fb866e23ea44bc89707ad09a617183cf04d1247e011830280f3247c03c80f0875300841d4492180b6020246bc33106d9028e02880a2902b056440a488580ce235a263c1ff016a218406f84c7110a03aa48fc0bf01dd24761e58041092a147a48ac26f05351526430891506d5030e061854892370b5c1ba491987fe199222fc50908bd245e16e83749183230417d4861816a218248ac885098d0a0e1ad82210505244e1d68106913b10ec36f42ff81622274468426386b60bfa12ec26304ba0c821dcc3b9076e0c821d4c3a9020d2446225858891c710ec1ad88e285fb088417e490f889619fa486c44b0d01242e19b85090956117c18880ce92130b541ba490785b60dd2482c34111190b4e12082d304d1240e02981e5017a2192116c22d06f1240600280568a670c9c29948ff8586191247ec357038123ee01c83c3111d23e6010810689cb13942708222917701c407144ed80e221a2141c2fb09da0a0a13fc35b04fe13b417d445985f622ec22c48f7913e0db247ac71506410fe61fd83f9046923ce0e7845c83b70f140ed48f1809e034a477c023046523b611e829691d7013406948e9817203b20edc1db08c10dae0ff80df06d5238605d88e090c307fc43048b9817222e2473c21f08722282472c4791149238e46082fe91b7008c11a435f89560d7a44cc05b00d513662738254896f0cd421c8307043e095c44c8252896b02c419b826f00e2038c25a84b70a1213d414c830d09b2229246cc4f5096d12a605684a891ab11b41aa48cd83ba033c454c31108b9102602f806a84e70ce415141a384e610240d1488f90fa12bc447435f896a)) (q (ReplayFast.packedGroup 6 0xf6c1ca840307e6145c295420184e608041ec882f06d2007c35f40f9809e0f3c07c8349009e028c134805b04350e2e1a4891e84e70804139845501c20e2c244837f078b081447187fc8717115405b437f88aa24b21aec4d5069e23da139c2010d1e09cc25a843b0d85011e19f8069008d08061ae820086c307e449c435d87b20da400f80690d7d0806100835d0402078400f8069063d0d7600f80690bb10c7e43f869084030804034835d03b20c7a1aec32f09aa227c1b683590bb50c7e47e820c8147062c051420183c221fc0f080b1065e24e432b835d0402190203ac2af047a01d4188c3ff042d091600f86ac810f0914043418582ee061432342fb840e1ff2117c22f060d0bde16185288077078401d83c7095d0bc6297821285d301c422c40e589720392172c2a711d90b8611482f085bf219c18442b9859e0d92140c43b096908c621d8308842f106c206829c83b704fc18c4195861622a20c1c31108bd035e15c836080df07e4431401f8462007c1a284c111ca01bc0ed86b680df076c118801f068a09dc28180d703b201bc220890f0dc219fc34b88610986129c361406f8462007c1a284c111ca007c0ed850307b21b840ed859f03b60764037866481af08c400f8345017a060c0f280d6830708c400f8277068a02f40c188370a06076c1b284c108aa0dfc3708217032a0d141b288cb04bf02843e94195842e06542cf81870fa5085e1e18626830708c405e8503003e0d141b283d9108e240c12f8231003e076c1a28365054a18c42cf86d90dc2060c1e2807112320c7a0edc21703b6140c140838108321aa214ac1cf0ced0a0600f884707b2085c0ed86770b2e1acc03884c70d11076e118801f068a02f40ed81c901ad076e10b8231003e0d141b2843b03b6165c17080bb05ca1aa4478845283b710ec10b835b065208c400f834506ca0a9414a86bb06c21aa442389030d66188c13781db0a7213ac1408642852b0b7c16a86a90d66088423084f505f5085e0ec8231003e0d141b2838b05ca0b5c170821705ee223c478832905ee0ba43608679089607ec05a8645052a24521c5c43b042e08c400f834506ca0a941e8837709fa0d841c5867889fb0bdc44743d189fa085c19483d10b12244422e8537098621842c743d1830e0e2c1e8866e89fb1154118801f06e6085c194868308ba14dc4518085015e0e2c27e866c842f10ec118801f068a0d9429282e505c202ec16b82a5042e0d84360862b08fe0ffc32f42178d8e085c31b4525887614c42928231003e0d141b282a506c2166429885250462007c1a28365054a240c423859d0afa11fc1ff85868a6310ec2928231003e0d141b282a506c201bc32f8231003e211c4818525030e01bc28180e1032a020c33180710ea11496281843b096a1a72281c231003e121426044538d4a085c310436186b608841e18360871707ec0e8838a85f70ca41ad82fa8717112c194838b08b90f461e8830b117d0f460fc8502803f1ae411883d103b2007a1e8c439116a227200fc4530d8a007c35c823104ee0f4445986de87a30ccc1ad822105f613dc29c83d108b9114e118834908a61ae425a86988a0722fc18885cc88a710e4452889c8487114c12143d186221964333438b8a86135c1064361866614c214ac0df05560d8443a817f099a134c042850307ee03ac14a83d084cb0bc410c8820833b0ae41c5401f8d72007c2d040b791820f3c292401f803e08c422a82650912013c1a480e1125a035411986990d02081405b8199033a214a132c2310a7a1b7c1ad801f009e0d240ec845505c60994496890c803f08c429e801e89db0794475401f83b209dc36f86c50876088443e88a109da243437281e50316007c3f2453d85e208642b1882089db0d6c1108635078e14f2139c33f114a10e425a423184622154139884901c6170c06f84b505da10ec2d944b583b2037c0fc84b50616144a139c0e304e6175c1b980e30b6a2122139c0e304e6212225ac1f901be07644318513096a1342139c2730b8607e443184cd09da1772139c2730b6b17940ec806f0b6909ce24282d504e52156118885501c621bc2b883d901c6175c07181d910b20ae41e185c30bba248c2da486f81c621bc2b8487989ae218a437c1d901c621641ec85d7117a23c42ef485991ba179242ac2311093038c2e9453185f613fc27b83e90a7214c22e6c86708b913ce0c3821289db13c423044b58a1222a2230c2bb04de13b2181c3391149086e10d8878858305f431d425782fe084a100c1fd02d208420a3c6730d6d04ee19c891f0605038e071813b028e0f641004147828e11840f080b10b1e0b043478257122911862308146894f14dc456446183c209dc48a80670605051e0a3820183c202c449b858e828f237434e413b9276038e34481dd01be02c422a81470b2e19cc35b833901c61aec16082570d5212d435982d10276196c070820102ea081c42a884910b2094609f81ee82770cdc1e080b1111600dc06884a7010a04ea071c373090a1aa415180e305aa1aca0a3c33707b2237435d8147067221bc15282d70d661aa411e83c304a213cc2e6865a828f1aa40a386b684a31424273846111ce094249dc1e110fd12be23084af0a4d24e60fe8656926f196432b428185820fbc140413b82761dee100865a84af095c49b821f08721dea49bc3370072) (q (ReplayFast.packedGroup 6 0x9160d587a6846f0a4c16542338862097418c41c586360714019422f88d611a41dd81110226071401a822e846306ac0d787a4845f1c4447a421d825e0872116c4690f6d087643981ab0f1d07b6234876e822b04bc43981ed08d21f6a019c3bf022a00cc19041ed8eba1e4c3d5812f03da06fc0d587c883db1d741dd811503da01141ea839f036e1f620e3c12f076e08740e38110843b04bc3ac87ab040a0edc23183d307460e7c3c7821b836e1ed2102c42f0f6d04be09f812f0f5507fe19a88b081d712144844055817a0cfc444885f01da06f406a80eb005a0152075c33f0a2102d606f80b503fe03aa100c38f0766093c20a83ca81030e4c07a822309ba12f2002c02d00ae001404041fb86160c3c12a4055812a016c02a88c3002107a61b3821c82b70cdc0f0845c821b0d0c151402b8056056c08641e38eee06bc41541df8f4a1d5c17c879a83830d6415f836e833f24d42ed407d80fa208a0c4c24d044502ee05d8616830b031407740cf8166033c106418383ae21fa0bbc2ab11b105be471818882bb0c9c17e4045869201120a7c21d0601051e114833c825b0dac3424107858a2092074c913045e041a073c4f1010a01c407480e7061e0d4a084c1dd039e16da07cc89106e103860e881fb0421035e05881e1117d031e1648370818310ec47940b789ba1472051c039018d021e01c86c6808f01a4023404f8876035a023c03b0d62007c01d86b106d2011c01d804f0a1a1ada027c369008e091c4598050808f00ec023803b010e1ac41ac845500a2013c05180b700760cbc35d82bd0382143c28483810d6e0a5422d406f817a0352027c051007601bc01d80a300a2013c1ac832f0d760af40e0850f0a12099445a855b087223ca027c0510716013c42080c1031603e2060c05108aa2302051c37f00a1021e01d86a880df1574132405180a201a401d85d3007601bc07186b080df00ec0238455081e122438a83370d620af408488030a1e051c0ee80c105ee1aa2028c06900de00ec09686bb0ba600ec070814f028e014403280a3067609a41698086828f051c358414f8076011c35886a906b20adc34485210cb504b601d812c82870d5c056843b1199030619782a506e2143c2558509045608b419d840f0076115425688c710e20de43218107087210f410c825908ba11143968143018215741c283ef08f220320a1c1eb0ce2067c3f883ef08ee10fa096c36911ba0912037c03b08aa07bc2e9806f0fe211e43f78761035e06dc3ee879702a2040c003838301fd01be0f18622808f007c355403b83b2053c00f803b00de011c100845501c204b40a1882f091208cc3f887fd03ca08120a1c3c3066605dc34a412d803e050c417812c829f00ec037804708aa03841b484890fe207941e24143803e01a4368412d8d2612d421c843b116a1b3208cc43b02fe0b7a084c8d7003d01be0ec804704020ccc03788fd0bca0f0c2e180df030501be01d820100de007c43f810880df04641e1833308aa0da403784890a1e1fc44048509121604e418481b70f4d046643f869c80df0b0c1b8404783b2011a024c3af046d011e01d804711ba01bc02485490d3101be01d804704020384096820511c6013439d806f049e0462037c33300dd04b6023803b0093079407083610435011e023845501c2238c10281eb0fc5011e46e80470a8a1a62023c04701c20d8410d82010076038410380490233224c412404983161f3420782470112092412787f30e760124096813707f21ec43cc87f902b2046404a8752808f2374023801f00d20c7c2ec40478402038402387f10fd210b43f382b7043607e4084c0690d29011e0dc803b0316038402388090fa6042410387f6821307e423d8641100a05540ac87c10f3e0174010814e808f00ec0708143025e011c1b082fa808f00ec207811704020ccc070842d083e10a41b083cf040e011a037c20d06ba060a023c7b10e761fd43fc87fb076a05740148109055a0f6c20084cb097d00ee0ec816f008e00ec1008333048e01bc0c2882f003e18b20c2c6330c3618a40bbc0df03f2060a037c177104a143c28a850909ae01bc1968185087207e445a843b0c3101be037861c830b145426b88cb042105de161854f0aa2187441082810c5d05be023820111ba18d40b788250a2a135c037861e82df01a415b862c808f08041238455008e0c641e3803b10121224417834506ca0da400f818504bd011e10088dd008e05dc0ef845503d205ba0bbc01f00d21b4a023c8dd03be08041e3803b0462011c0bb846f0d3105de46e81770c9d011e0ef83c70666011c1e7c4b306ba0842139c8f709a9011e05e824702ee011a0c1c8630a26060c2684047808e1904140864c846300ec05e88dd03be08041e3824703f208cc02386970cea08c42874217847a0abc10b42318a1208c201dc3cf0b5a115410082470076237418c81df04e50f3e1e7803b01c601a431643cf83c2080412384550076237418c8273878e07bc3f4403b8402091c22a803b09120c6440483c3078e18da01dc1d9007505be3f8840f078e1fa4216842f083e10a43f387cb0fda1fac15682b702de05dc1ed83f50a461414203403b88aa00ec0f780e111fa086e10387e28077080422a81ef007621fc30f403b8fe202c42078333078e234c01d87e9089210bc20f84290f961fb43f5817702de) (ReplayFast.packedGroup 6 0x763c9801d026e022e48987cb0fb206d43ae4057822e0e5c00783dd02aa03dc06d814b02c2058c0af802b008a015c1e5851d09ba088c13b827b009200d404f87d080af103c20a805702661e743d3809d038d015e3a887d704621f42024c1330e96006c04e8898808b1cc439b813100421ce44898743036a1cba015c397042a00a4015851b0a3a147c1f1837d0002137424a884f05d600cc0c4822500860104059819b089a0fbc13c832b0156024424f84a309e2029414d8351028a0c4a015c029072e08541e683cb04020fbc0c4804509b6138c22383e30002125c4278043008202cc0cd81d3012206ec26284a0804b0ecc1268017072e020407a83ef1071003e04587bd004a1efc00780db0f220654024813702621cd4015875a80931f141cb824702a2040c003801d07060e8c3ad87350f82015c26d83e30091022e06d8791032a1f140da875a80af006443b402581b60f9c3c8400f81b61e4400780570262065401287c480af036c0808790809306bc3dd81a1037206fc3d4802907660474087402581161d6a007c0db0f2200840a880db0f22008400787350eb600ac3df802501d20122015c0db0f2200843dc89130f8a0e5401584e10a3e015c0454227874623e202bc117024604e43d487c10766093420b83ca8057004c06d87910042244c3e2839510ee093424587c0801f036c3c883ed003a04143e0838f04561ee420b89130f8a08bc08b8125026e1ea43de83b308ae0f2428d851d07c61374015874f012a00b40078057116a09dc024875b044e1efa117c01d02a108ae06d87890f21084609e818c83f709dc11141ed89620fc20efc0a10325036e0ab80db03be1f120f2c13f08ce07ba0efc4790f8d036e1f681b701b5068e3cb81570f7906561d688f8829f138c24b804282871374283822307de0f2a06dc8110eb5023e011823510e208e2045c1b50f7900d600781430e0606540d180db07c20ff423d839b08ea11f4035814f06aa00d400d80230fb6054c0ef87310b3e022c047874b053e1e7206dc0db03471c040a986f481b7068c1d28383073601ac00380ff03ca054c06d41e58f4a06bc3ca41a38eba054c3ab41958286003c3c8875b08fa06dc3e241438752003e0a181950e161c243e181530f4200843b4840900d6244c007880b034606bc3ef419582b205543c886ff0dfa00840358409001e244c0d181950f75068e21b80fe832b1d6c0d787c482871ee43ea81570f260084035800f0eba008447c891307061f6407f81ec81e706d43e540db8f9206bc3ec404d809a036a02ac0790b360154305869501be097203cc055008e182a02ac0f30da601e42cd866102e201542ed81e10d2a07dc0a186bf0072056c36a848501d60dd436582a500e6024c25184d30411056e01c81e1058e0f0c10884d109ce12ac0a6c1fb03fd050e33083730682211c48286d5070e0d9436583ff038e1f5a079c66100aa176c03c859b066e07841b385610abe03cc1b8885d020e19d415282b30daa1afc36786cb067608ac177824103461a540fb80cf0cf60314121838c80f301542ed81e10cc201e4369807d07b2237436586bf0daa0abc1e189230d2901e62af856100aa11541b4806700f2080c29d814c80ab056c369885f03b201542cd8203028613b4316405590be07cc2b0855f0cc205c410884d5113e19d408386cf0d7e03e4481805482b70d141b282a506ee1b5405c885f04aa01fc36782d10cc21b2c1ff847f0c5a08bc0f282028287045c2b0855f00aa096436740f38a1e12ac27385090d6207840a186cf01e61afc01c82c503fe12dc0ca40f38a1e142428580850d620784438837908720eac1eb815b0cf6111418680f30c16226c34a40f386760bbc28a84d70a1613c42b0855f06ce031412d8243114e03cc365806d05660a6413688d484b707cc12d821084bb0bb4330425b82e219820a6c6950bb61ac436b81e10cc219240a6816902921f1c3dc87bd0caa122211bc1f901be08da0f3c01b00ad036e1a581e701b5096642f81f311290956260834511c901fe088834511720ddc17380b901da01fc03e8345116e0352122c1e1032a15fa11bc1d7015a0bfa119c1f3041508c6150838683130e4c0c4422984520a3a117c05310c908b606f878c843b0bcc07f421b863204fc0a080d282f701cc188417982f218840c0857a82f305e40bd8592841f15cc00f8590840b138c24b803e83db06bc3e441c78866064a0e2c485120d04be04b80ec816f004c1c8824d05f2089405b83cc822b09cc1074111868a0d9207cc20310bd029e0eb833101f20832022c21509c900d61d38307114a0a3419d88da806709ec1258222802b04bc0e3811510e6005401a80a7077607140198111022606fc3ca81b70fc207bc1cf804507a900ce1dd846708d607b40db87e10e1a00ca0f6c6f703d900ce0df8032814f00d43d6822d040a21cc3c786f90df6086c18c839f014e10d41e983b90676110a0f6c033037e1e520e2c3bb0e0a06fc08840358ebe1d640df88d0802b04bc0e3811510e608743ab8759002a1da40f6839c802b12ec3a486e90dd60eec0e28399022600bc01a872f06420054235823304b61d943b1824b011a09ec11183eb09f608bc3b5842107a60e7c0d6876c845f104c11b421d825e071c08a8873043a08c411783bb073e0f4c217824482cb1d2c3cc81650f21)))) (q (q (ReplayFast.packedGroup 6 0x16bc47d8650800b190c01f863b006617d4062818501da00c40f9806d048e19040138005068a044403f8377054a0b3c32881d90c960f0c49140058c7616140b88031048e16bc01c815b0ca2121407580050e89009e01888dd00fa194432581730786009c10b40338c7600cc2d781e1009201442c2403386d2007c324863b00760444260858505b60b3c0b880330c9501260588658808b00e41e182c7115a14fc2a083e908560532021c23d054e05cc1ff85e1081a0a5a01fc8830ca500f60fb864080631914018834107b2241442383650c96190c2c28187081e00ce31d84230326009c3eb403186e61942013c3ff0ca100960eb8534804701c4158823d01620d7c0ff401d8be217cc1e185ec803323fc3284015807208f403982b10126232414e4013865608da007c23d0949001e05683050c99000606d800f002a00043cd8007034605543c986f70dea004c3ce80a10045004e0aa87930dee1bd4012873100261d2c04b802280271d5c00980cb043205543c986f70dea0164013808d003a047c08d80190f3e1e3c3d183a1077603ec0b3829308da01dc1aa849b0512124c46d8247007d009637b86f5013a008e0228030803b1d5c01b8027011a032c00980d3007a124424c804500b205543c986f70dea017c1aa8031051200740a4807705220a4c13a83e50f4500762d585bd03160fbc2e04019822e047c0c784210f3d0056003800107ce1f940108913100206d43b140078002003c0aa80db000e23e408083af0919001e00386f50dee1e4c3cd8023003a00543ce828b00d6011402f4015803a00541088730802b105400e838f049e00543a58033004a1e3c02187a30032064a021c3b10796146c1f1816301e9009609380248067045c0124015806e01b402c8027011a005200ec38f0112027404b80a10e621d2c3ce8059004e105400ac0150f46059c14983df003a01da00ac7310e96093c00a878f024e063c00cc4250f4d00561d9811d079620c443640078032001c3cf80150f350076265849c802b1e4c09f83dd002a00740cb4031804621ec20440158f2604fc024879d006e022404b874b00b2009c018840f08421e8c0b3829300ee12742658405076a0052018c033027e00c4233821b04c22312018c3a1006100ce1d081e5006301a4047400780660f9c3e74001801e055406d8001000e00c401982270fa500ce098810080631e4c3cf813f003a063a003c0310002003c0aa80db00861e4c0d1879f0eae032c003878f025612ec3a580330f3a012621880a1032d00ce0138017072e092c019808d0409001e3ab80cb02aa1e4c00b83970052046c003879d0496053c01940078eae1bdc37a80a1034e1e54003802f836a1e92003c435005e001c07f404588e21e9a021c001044e008448988070fd206d43b340318002003c0aa803100861cdc09a873e808704143c487d28063036c39880db00021e7c00781550f26050404e81970002036c3cf800f02aa1e4c00ec42f0f4d006601887930e6204f44954001801e055406d8001049a092400e80190063040409881370e6d00663c987310032084200ec001049a003c0aa80db003a1d5c39787890eb9007606d800f003a0004124824d0f3a05543c98019038e1e9a017c473005710241438354803b0004126800f02aa065400e80f3003a1e240da8738803b1f643c4874280330274050873c8003003c0aa80db0002006408087928033000408080010782087c00780db003a1e3c012874b005600640b381650f4623840c681c3013a02840d187310f3a099c08f862480330f040178113077a0062017c21f00060024017806b01421e74133827b0cb9006600c87a3006209ec3ce80a1032210cc3d34031872e088c20883dd03d900ae00080690319009604b818c803b003c1ee815501ee036c1d9801d00621cc408e8057004a21b40a5816302be00aa018c0011255007606d801980321d5a000c00f01b6000400b80190eae00740aa8133008900760aa801d0e6d0006007815501b600041d9804900020ecc05580db001e05541ee800100620ecc05280270762045c1cb878f0f46049c0d1804300661e7421381de8087138c24b804301961d5a018c3b107660e5c04580a5016e1d2c3c787a3012e00c449082a10f3a105413d81ed006502de1d980ab826204843d7802112261ed40da875881170ecc024c7930f560084091808a8003045c007815501b6000402480ab0f2600743d58021008a048c48987cb0fb2115c05b875c815700040248117072e02ac09080e90e9a0f34010805b012e147403584dd03f502ae06d80010092045c1cb800f07ba1d2c3c7809700622484055822309c2147c1e5840f032502ae148874b072e09ec1f7879d07960a8428d87a30a0a1002000c11700ae0e5c10a800f02aa03dc06d805910da040c28d851d0a3e137424a8225044609dc08580a5004e010c00080ab0eb204843ab410b822e003c0aa80db0f261eac01a81250112214439b4103822e0e5c1e683cb07de105411184e3092e040c3c987ab0042048c48987cb08ae1f62081c117014a009c020808901d21e9c0e3879c81d304c409087af08ae008448987b4814b029439981210e61029609481330f1d015e1cb84bd028612fa024c11700ae00941cb800f02aa036c022801d026604f402481a304ee088c26d84e107c6147c08581cf0799) (ReplayFast.packedGroup 6 0xf64135806700ca02dc0f581ef030a03140de812f0712004205cc005016e165c0c0811e80fb003c1b4848300fa01a404340b586d220bc043c1050d7901f6242800f08f611c40028597032606041b1803b0e0224ca03bc36308f611c4087800480df172405d85b080bf163406a8576808707dc2fc403585d2177200fc5a3010e1792007c035090a11e42388483000a02dc45a804302fe003c41783d900b20fbc00f804f809e185200fc82f00b2044416b83d9054a011c371869f0d921b741ad81f9044209bc13e84ef09ae033c069400f916a010c0bf8345001e18543078329087601bc0b780e30bf5003e45a834500de010c0bf8111054a05bc06981c90416133426880850a12003c096869e801f02140b78369003e015426f8113001e017c22580b5115a01da02fc58901ce19f2007c66f001e1a5a021c6e70c261a7414086e0806b00d4242804308f611c4241800502661b9c0bf813b03ae1a7c02f820b03e607d40c2868480bf0f64364807d0dba0abc26684f100be1b5c05c82e480bf0dec16e805f0a8e09b40368868811b0d8c08781eb03de031404680f7026200ea09dc1d702fe047e1b1811e8267121424180a5025305fc24180fa82270ae4138805e81f7185406a869e814b03ec3084043806a120c2f340358226121423c847b08e2001409480a5026600d41ec805502760fbc03e83d903c205fc22a813d030a07cc10584cf09ee050436c866500861b0a0a0c33704c504f60f588ba806b00d4099c0a500aa0fbc09983d90276032a099c17f02660c0c095413383262132095c43b0bbd02962f280a507b204ec36a83d911de04ac046869d0dc21b1c334843b0442052441f412b8d0620ec37040a58bca00d60f0845506c6043c0f580c5014a064c01a4129890a049a027c60f009e1822093c47b08f20da40938055003e0fbc181880b0876183a093c3690daa007c07041258ce6183a090c43b015a0912089c48500920012065c1d90bca177c2e185d702fe10ec1e182df03e603640fa81850b75012622a81d9024211c423d847906c604940348049021e07ac06281930196044a024c3370242137c009817d0426134428484e70956049c49d80e10c1e182421d8048802715e42c780130b3d049e2fe80250d2d035605880d4824b17942ef817f087601a40c987d8824311e4181411f821e07ac062811b8326044e052803a821f1fac38389330001042e0ee8022820b180c00f86b081f303e42d3410381de0c6c1b24079866e0784058807881ff165435382bb0d5d025e04b85648013002448040c3818603b207ec1d90ba9015e00f805681f7060c34d40d581be035207cc5c7003e174204bc56f003e15aa046c0c50149020e04b808302a6023207bc12f014d00fe1f7803e81eb09c411440f38c2605fc2fa403d807a18ea074c17d02fe168a065c0cb01cb168c0b8866881c70744433868681770ad41e180ba81c312143094049858e012206dc0c901c503662e181f90b5103560fc80e48197061c06540d181a205c416040d18b0a05a42c340cf83920822065c1730b0d03061f180f4817708f405d40bf861a136205dc17502f502e61ff866a816f0d1405c80d4816706dc42240ab8dda1c5c0d7871c81531c6437781af0e3d028e40781b70edd028601483b31239025e05087728117028c045881a811f023c04b40a7800202a405387d4815300043e140a782a61e82052c06101d9025e04b881c814718e440981551051028604181550ef1027607e8354812f212c0ab88348127215c3c581b7104d023e047882d02a620f2047c155102902360ab87828117160441940838efe1df40ac8770807f09bc01f4081859e0dd203cc2f101a101de2cc86c100e21822039c2f504390146126805080bf0c5418b40118152004202cc6b100af015436b4051802e0202024c333014500fe1ad8532807700043ea403383ea218a018c0df08a1007600e8775035206b40f140278686121c06c401d8eea06940d381ab105500660ee84a8801f0ca40604007800a001c32786410c86003c31f80c50c7603b449781f700da192c00c80690c9100660b9817709f213c426b850b0416225c0eb81d5064602ec2d7400f8c82190c20781b903ea072c07c85af019e225405386530c9a0af400c81470c91001e034800f000a00740dc80270c9e194c324864b01f216bc0e6800701660cc44408924804f24bc05f826b0aae1564442401d8c7e0d9c06280ed125e01b4002864f0ca61944324864b089e0c1424082a904de1934421850b09e21c9c14c864504760d1c17187290641003e002800f0c9e18fc324832f018a24c407786430a2a07cc43c400f8372190407c85af03a6190c0fa80ce800b003c00288dd0ca201a4441803100fa190c329863b00f2010c3254005800a003c00e803b1106009c32184850062091c019834506ca0a942c286530ca207440c383c3115a01fc29f82cf07ee192c20d83ff0c7500ee002800f111a0c6c10180ee804f112c329401d800a18fa007c00f0bea011c01f400f800a003c2c2863f0bea0d141bb8643110600c43298651089607440c388ad09d20382007c0050b5e1614018824711060cd401c80270be617ac059823f0a5a112c247801d090a03ac389870f001e17ba013c033004e03ac04185190ea9009e0188883004d00ce4418031090a009e329863f0b0a)) (q (ReplayFast.packedGroup 6 0x3c00280150036006400f8895041a193426688b5010a10e4008836b096a18f2008c01b002a190400280110be5007e0fa81f90bd5006e00a86410bd2003c00a80050036007c0ec8047112a15342ac88210c99007e007801b000a154c2aa88210c9a22540ea84ed0c2d006e00a8641003617cc2c180df05da18ea00dc641001e00140ec88950c9a22d421c84b50be90056007885f03e6001c329858510c6224400a401983b2072c31e4011802217aa007c019000a16bc198836d06b219d432683710c86190432481830bea001c2c280c7001d006632185af03ae145426b803d0419004619781f50066066426684d50992227c008836c802b001433a81c1020e193432482e10c89003e08382b30ca21914007864a8027034408a400f87f6003a002c0050c9d00461a7834d03e100360068760801f0b3407a400d83661d5a005c11d01410026000880c8007220c004800b001a130400183d9115e246c4938375054a001402c85e70dc61b7436486e7015a00fa001c0030b4a0036001800b0012003400783d9115e249c0238059009e184a007c4c106d2025c1078927002500360048375111a0c6c07680990012223418d80ef03e6002c19c84c10006167c02c85710b2e07640a0850109ae03441054003801213040048927001a000c2e88009120a1a9c01c8089001603fc35786b506560884056815d09fe14041f4848f04a60c3c0664003801a002400189050b8a003c49385ca801f002c2e382bb06520884321843b04fe0a0c2e483ef01d6173a001c00d0012003c49380db0ce60224300888d0682000c20e86a2801f002c02c400d801e179c0078009000a05f407d81d70019003e0058009001e001402a8375111a0a941918339068204ac2ef80cb033e09fc16a85dc801b05f4446800d0636128c07784d30465003e002817d03c2002c004836900ae084c26984a3001a249c005812500a900361ba888d054a0c6c076806d0121002e00484c10012245c0058597001222ac0058009001a15bc0028567001e009c2cf843b096a1592007c1d9081615a41ba888d05b60c6c19c80ef0ada167c0f983c302310036005800d000a0714007817f00be15e406b858e801f016c2ba893b0b150036005800906c60dd444682db062a0c6c07685a3003601840c9800502fe00ea005c00911560024205800b001a17142e8800f06ea0b3c037400d801e002c0068005003216a400a80110b7d0066002800f030e103c004836306ea223418a831b0036046a00ac18700e2036411685c2801f002c004800e802305f401a400f86ea0b6c2f2400b801222ac00480810016003c0088603005a1af2008c00908161a9c19b80270031003e00480110016007c0078039081e190c0c98014801f0024005840b0d51002e00488ab004a008c00f800b001a00ac306800f0bed00ae05881d700720cd446784f2801700e419a81e100150096011801f030e002420580fd09e6134428484ab004e00ac06a868d0d160cdc012402b8c0e048430240278012249a011c0090022007c20e8009111a0c6c07781f301da01b41a18375054a061c20580fd11bd00662ff86a70d421a8c058843b00320774056834f118e0374228401f8012007c08682cf004e00ac20586130d761b1c01186da803f00ac0e2800908161b9c30986bb003e039403c402d82161aca015c00906ea223418d80ed062a0d8c00280610002203400dc2850a9500560c08746801f05d41ff8014801b0024040400b858e13cc02283c3017e1342004c4830016003c00480310ba600b405a400b89060034005800906d2006c03f8086803700243218485001a003c029817900350036241800b006200241b4800d01f1002e0188009005620bc1bd834300160192015c483090a00c4004802b0ba60d1408882b905b21af435d86430b2e1aa43598181078601d432d402b80121214321847108f200c40078363006e0d140888603003623a40bc8061009600ac44480730dfa04dc0a980aa806f00442d34031806200dc004848306d2002c04340378012120c01880c906d20034043403180d212140648009001e00dc00884710c86044c35d86030b2e060434486b3006221ac033401189be000a004c483001e01dc00480110092027c08840498bce011c2d44011801601da004c4830022002403586148023120c004800f090a01dc00880c908f611c40eb865302fe0232004c00f090a01dc00881e10012011c22a80c907b218241e185f501e6095c02484d300b20fdc0ce40118022120c3734011808e0384004c1e1006e00440f9820d09a212ac29380af001101de03b807d00f6061c00d407b80ee121403d865080fb01dc242858500f703a400d407789060034242800500f601dc024812680f71794373869d1276184a03bc1290bcd00360078471001901ae0c1869e8047075c011405b814a178a016c111013623a200dc485032611c40888479001e0d8c00d802b00e61bc439081af0e4500361b1800309be006c035840900b60c74076400b801e004410180c5001302540764003800600340f3400383ce0024001800b005a030a033c2b5110d0046078809b0205003e241807b0022003c0e4806700ee07742e940678392034c033407b801e1af203bc34500f5019e08485b880cb174402385a68023003c24286bb090601f403b800f090a11ec23881e90172) (q (ReplayFast.packedGroup 4 0x142005c029049a005c005804102da03042484007901606d43b44003800a11e41138003003a11a40068007027e008c4608024801b089c0018011001e0fb40ac80ab01520032007c227000611ec38d800f001b004c006801b010500360098816800f10bc09f819680070054001842f026a1224234800d08f611e410380070002024c42d81b310590056494800d08f6081c0038015000a0064047401588f224a423d801500090036013846908ca089c006402786ce11ec001848908f20014238842f00e60d540318027002b089c00a402786ce01cc1aa80630032029a00ac08b002a020a012c46904a1008e217846903b5006609c8872801f1bcc39581af0e49002e00b800a800f003c0038018802300440118781035a1e12011c1ab0165007e05187a680030014494800080170e4c126800a803706bc3c340198ef6180a006c00d003206c401740198fde06dc3cb400d801a1db200ac1b5102d004e031805d0139004640c881f035e1dca007c6570bfa07f4344400783f2010a002c6430c82004400385e90022005400780bd000a0c14326832506ae225408a81d50c2e01340684007800a003c182864d064a0d5c42f81f3000e004a00ac005001e0044182864d0032217c0f980148033190400883050c9a001400f8015912a072c31f40118c82) (ReplayFast.packedGroup 2 0x289290002001c0018001101d001e23e80088007001421c8001003e24a400083a9001100060028001000611ec23c880b0f4206dc3b4400388f611c423c800307ce040408b88050e161c243ff80070fd604c409b81230faa1d043d98021001602240b5840904ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13507 : (runProg 6 (evenMask 217) (s13507,get4 s13507 0) p13507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s13507 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7381 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1586,(R Z2808 u63 63),(R Z5271 u96 96)⟩,⟨(R Z349 u87 87),(R Z1967 u6 6),(R u126 Z3301 126),(R (R Z5701 u63 63) u127 127)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z2202 u110 110),Z3715,(R (R Z6246 u16 16) u80 80)⟩,⟨Z1217,(R u113 Z2507 113),(R Z4806 u86 86),(R Z7227 u74 74)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z7434,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1742,Z2873,(R Z5378 u96 96)⟩,⟨(R u70 Z395 70),Z2032,Z3394,(R Z5754 u96 96)⟩,⟨Z1016,(R u107 Z2241 107),Z3800,Z6450⟩,⟨(R Z1304 u90 90),(R u113 Z2551 113),(R (R Z4897 u63 63) u127 127),(R (R Z7303 u16 16) u80 80)⟩⟩,⟨⟨⟨Z164,Z7628,Z164,Z164⟩,(R u107 Z1815 107),(R u126 Z2989 126),(R (R (R (R Z5463 u63 63) u86 86) u93 93) u127 127)⟩,⟨(R u107 Z554 107),Z2065,Z3545,(R (R Z5801 u63 63) u127 127)⟩,⟨Z1034,(R u107 Z2273 107),Z3863,(R (R Z6775 u16 16) u80 80)⟩,⟨Z1389,Z2628,(R Z5008 u93 93),(R (R Z7327 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z1877,(R Z3078 u64 64),(R (R (R Z5565 u63 63) u87 87) u127 127)⟩,⟨Z724,Z2093,Z3639,(R (R Z5859 u63 63) u127 127)⟩,⟨Z1160,(R u45 (R u43 Z2395 43) 45),(R (R Z4648 u63 63) u127 127),(R (R (R Z7178 u16 16) u74 74) u80 80)⟩,⟨Z1432,(R u113 Z2712 113),(R (R Z5050 u63 63) u127 127),(R (R Z7351 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1646 u16 16) u30 30),Z2816,(R (R Z5284 u63 63) u127 127)⟩,⟨Z353,(R u70 Z1976 70),(R (R Z3315 u96 96) u127 127),(R (R (R (R Z5716 u63 63) u93 93) u96 96) u127 127)⟩,⟨Z957,(R u43 Z2213 43),Z3756,(R (R Z6278 u16 16) u80 80)⟩,⟨Z1224,(R u113 Z2514 113),(R (R Z4848 u63 63) u127 127),(R Z7246 u74 74)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7449,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1768,Z2877,Z5385⟩,⟨(R (R Z455 u74 74) u77 77),Z2051,Z3433,(R (R (R Z5760 u63 63) u96 96) u127 127)⟩,⟨Z1021,(R u43 Z2245 43),Z3818,(R Z6670 u64 64)⟩,⟨(R u26 Z1311 26),(R u113 Z2555 113),(R (R Z4936 u63 63) u127 127),(R (R Z7307 u16 16) u80 80)⟩⟩,⟨⟨⟨Z179,Z7661,Z179,Z179⟩,Z1849,(R u43 Z3007 43),(R (R (R Z5487 u63 63) u86 86) u127 127)⟩,⟨Z565,Z2069,Z3589,(R (R Z5815 u63 63) u127 127)⟩,⟨Z1044,(R u107 Z2277 107),Z3875,(R (R (R Z7037 u16 16) u74 74) u80 80)⟩,⟨Z1413,Z2650,(R Z5014 u96 96),(R (R Z7332 u16 16) u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z1888,Z3096,(R (R (R Z5583 u63 63) u87 87) u127 127)⟩,⟨(R Z749 u16 16),(R u45 (R u43 Z2103 43) 45),Z3656,(R (R (R Z6170 u16 16) u74 74) u80 80)⟩,⟨Z1203,Z2435,Z4742,(R (R (R Z7184 u16 16) u74 74) u80 80)⟩,⟨(R (R Z1461 u90 90) u96 96),(R u113 Z2725 113),(R (R Z5208 u86 86) u87 87),(R (R Z7357 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7412,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1650 u16 16) u64 64),Z2841,Z5307⟩,⟨(R (R Z377 u6 6) u16 16),Z1996,Z3351,(R Z5727 u93 93)⟩,⟨(R Z984 u87 87),(R u43 Z2224 43),Z3762,(R (R (R Z6290 u16 16) u64 64) u80 80)⟩,⟨(R (R Z1250 u86 86) u87 87),(R u49 Z2524 49),(R Z4860 u96 96),(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7567,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1778,Z2885,(R (R Z5407 u63 63) u127 127)⟩,⟨(R u43 Z519 43),Z2056,Z3439,(R (R (R Z5767 u63 63) u96 96) u127 127)⟩,⟨Z1026,(R u43 Z2249 43),Z3830,(R (R Z6764 u16 16) u80 80)⟩,⟨(R u26 Z1321 26),(R u49 Z2576 49),(R (R Z4969 u87 87) u96 96),(R (R Z7312 u16 16) u80 80)⟩⟩,⟨⟨⟨Z186,Z7695,Z186,Z186⟩,Z1858,(R u107 Z3041 107),(R (R (R Z5505 u63 63) u86 86) u127 127)⟩,⟨(R Z590 u16 16),Z2080,Z3616,Z5828⟩,⟨(R (R Z1093 u86 86) u93 93),(R u45 Z2305 45),Z4300,(R (R Z7056 u16 16) u80 80)⟩,⟨Z1420,Z2675,(R Z5018 u96 96),(R (R Z7337 u16 16) u80 80)⟩⟩,⟨⟨Z309,(R u109 Z1918 109),(R u126 (R u94 Z3188 94) 126),(R Z5664 u96 96)⟩,⟨(R (R Z774 u77 77) u80 80),(R u109 (R u107 Z2139 107) 109),Z3680,(R Z6186 u74 74)⟩,⟨Z1209,(R (R Z2460 u16 16) u64 64),(R (R Z4750 u63 63) u127 127),(R Z7189 u74 74)⟩,⟨(R Z1489 u30 30),(R Z2755 u62 62),(R Z5218 u86 86),(R (R (R Z7361 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7423,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u113 (R u65 Z1714 65) 113),(R Z2864 u64 64),(R Z5367 u93 93)⟩,⟨(R u70 Z383 70),Z2018,Z3382,(R (R (R Z5746 u63 63) u93 93) u127 127)⟩,⟨Z996,(R u107 Z2228 107),Z3773,Z6308⟩,⟨(R u26 Z1255 26),(R u49 Z2529 49),(R (R Z4875 u63 63) u127 127),(R (R Z7299 u16 16) u80 80)⟩⟩,⟨⟨⟨Z159,Z7584,Z159,Z159⟩,Z1782,Z2946,(R (R Z5424 u86 86) u87 87)⟩,⟨(R u107 Z545 107),Z2061,Z3465,(R (R (R Z5782 u63 63) u96 96) u127 127)⟩,⟨Z1030,(R u107 Z2269 107),Z3859,(R (R Z6769 u16 16) u80 80)⟩,⟨Z1360,(R u113 Z2604 113),Z4999,(R (R Z7320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7803,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1864,(R Z3073 u64 64),(R (R Z5546 u87 87) u96 96)⟩,⟨(R Z615 u74 74),Z2086,Z3620,(R (R Z5842 u63 63) u127 127)⟩,⟨Z1108,(R u45 Z2331 45),(R (R (R Z4368 u63 63) u86 86) u127 127),(R (R (R Z7174 u16 16) u74 74) u80 80)⟩,⟨(R u26 Z1426 26),Z2680,Z5031,(R (R Z7341 u16 16) u80 80)⟩⟩,⟨⟨Z328,Z1949,(R u126 (R u94 Z3197 94) 126),(R (R Z5679 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2175,Z3688,(R (R Z6238 u16 16) u80 80)⟩,⟨Z1213,(R (R Z2485 u80 80) u110 110),(R (R Z4783 u63 63) u127 127),(R Z7198 u74 74)⟩,⟨Z1575,(R u126 Z2771 126),(R (R (R Z5234 u63 63) u87 87) u127 127),(R (R Z7373 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R Z2809 u63 63),(R (R (R Z5276 u63 63) u96 96) u127 127)⟩,⟨(R Z350 u87 87),(R Z1969 u6 6),(R u126 Z3302 126),(R (R Z5704 u63 63) u127 127)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R Z2203 u74 74) u110 110),Z3716,(R (R Z6248 u16 16) u80 80)⟩,⟨Z1218,(R u113 Z2508 113),(R Z4810 u86 86),(R Z7234 u74 74)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z7440,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1754,Z2874,(R (R (R Z5381 u63 63) u96 96) u127 127)⟩,⟨(R Z404 u80 80),Z2043,Z3395,(R Z5755 u96 96)⟩,⟨Z1017,Z2242,Z3810,Z6486⟩,⟨(R (R Z1305 u90 90) u93 93),(R u113 Z2552 113),(R (R Z4900 u63 63) u127 127),(R (R Z7304 u16 16) u80 80)⟩⟩,⟨⟨⟨Z165,Z7639,Z165,Z165⟩,(R u107 Z1818 107),(R Z2996 u90 90),(R (R (R (R Z5472 u63 63) u86 86) u96 96) u127 127)⟩,⟨(R u107 Z556 107),Z2066,Z3572,(R (R Z5806 u63 63) u127 127)⟩,⟨Z1035,(R u107 Z2274 107),Z3864,(R (R Z6777 u16 16) u80 80)⟩,⟨Z1391,Z2645,(R (R (R Z5011 u63 63) u93 93) u127 127),(R (R Z7328 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z1880,Z3087,(R (R (R Z5571 u63 63) u87 87) u127 127)⟩,⟨(R Z746 u16 16),Z2094,Z3641,(R (R Z5861 u63 63) u127 127)⟩,⟨Z1161,(R u109 (R u107 Z2409 107) 109),(R (R Z4706 u63 63) u127 127),(R (R (R Z7181 u16 16) u74 74) u80 80)⟩,⟨Z1433,(R u113 Z2713 113),Z5051,(R (R Z7354 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7393 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1647 u30 30) u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z5291 u63 63) u127 127)⟩,⟨Z359,(R u70 Z1982 70),Z3317,(R Z5719 u93 93)⟩,⟨Z958,(R u43 Z2214 43),Z3758,(R (R Z6280 u16 16) u80 80)⟩,⟨Z1246,(R u113 Z2517 113),(R Z4855 u93 93),(R Z7249 u74 74)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7451,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1771,Z2879,(R (R Z5389 u63 63) u127 127)⟩,⟨Z463,Z2052,Z3434,(R Z5763 u96 96)⟩,⟨Z1022,(R u43 Z2246 43),Z3820,Z6694⟩,⟨(R u26 Z1315 26),(R u113 Z2556 113),(R Z4941 u93 93),(R (R Z7308 u16 16) u80 80)⟩⟩,⟨⟨⟨Z181,Z7663,Z181,Z181⟩,Z1850,(R u43 Z3009 43),(R (R (R Z5493 u63 63) u86 86) u127 127)⟩,⟨Z579,Z2072,Z3613,(R (R Z5822 u63 63) u127 127)⟩,⟨Z1045,(R u107 Z2278 107),Z3881,(R (R Z7053 u16 16) u80 80)⟩,⟨(R u26 Z1414 26),Z2651,(R Z5015 u96 96),(R (R Z7333 u16 16) u80 80)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z1889,Z3098,(R (R (R Z5585 u63 63) u87 87) u127 127)⟩,⟨Z750,(R u45 (R u43 Z2114 43) 45),Z3672,(R (R (R Z6172 u16 16) u74 74) u80 80)⟩,⟨Z1204,(R Z2457 u16 16),Z4743,(R (R (R Z7185 u16 16) u74 74) u80 80)⟩,⟨(R (R Z1462 u90 90) u96 96),(R u113 Z2726 113),(R Z5210 u86 86),(R (R Z7358 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7413,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2843,(R (R Z5309 u63 63) u127 127)⟩,⟨(R Z378 u16 16),Z2006,Z3353,(R Z5728 u93 93)⟩,⟨(R Z985 u87 87),(R u43 Z2225 43),Z3763,(R (R (R Z6291 u16 16) u64 64) u80 80)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R u49 Z2525 49),(R Z4864 u96 96),(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7568,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1779,Z2886,Z5408⟩,⟨(R u43 Z522 43),Z2058,Z3460,(R (R (R Z5773 u63 63) u96 96) u127 127)⟩,⟨Z1027,(R u43 Z2250 43),Z3831,(R (R Z6765 u16 16) u80 80)⟩,⟨(R u26 Z1322 26),(R u49 Z2579 49),(R Z4973 u87 87),(R (R Z7316 u16 16) u80 80)⟩⟩,⟨⟨⟨Z187,(R Z7711 u64 64),Z187,Z187⟩,Z1859,(R u107 Z3045 107),(R (R (R Z5507 u63 63) u86 86) u127 127)⟩,⟨(R (R Z612 u74 74) u80 80),Z2081,Z3617,(R (R Z5831 u63 63) u127 127)⟩,⟨Z1096,(R u45 Z2310 45),(R Z4358 u86 86),(R (R Z7060 u16 16) u80 80)⟩,⟨Z1423,Z2676,(R (R (R Z5020 u63 63) u96 96) u127 127),(R (R Z7338 u16 16) u80 80)⟩⟩,⟨⟨Z310,(R u109 Z1930 109),(R u126 (R u94 Z3191 94) 126),(R Z5668 u96 96)⟩,⟨(R Z776 u77 77),(R u109 (R u107 Z2140 107) 109),Z3683,(R Z6218 u74 74)⟩,⟨Z1210,(R Z2482 u110 110),(R Z4774 u96 96),(R Z7190 u74 74)⟩,⟨Z1572,(R Z2756 u62 62),(R Z5219 u86 86),(R (R Z7370 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z7424,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2865 u64 64),(R Z5368 u93 93)⟩,⟨Z386,Z2020,Z3385,(R Z5747 u93 93)⟩,⟨Z997,(R u107 Z2230 107),Z3793,Z6336⟩,⟨Z1270,(R u49 Z2530 49),(R (R Z4882 u63 63) u127 127),(R (R Z7300 u16 16) u80 80)⟩⟩,⟨⟨⟨Z161,Z7593,Z161,Z161⟩,Z1784,(R u26 Z2962 26),(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127)⟩,⟨(R u107 Z547 107),Z2062,Z3498,(R (R (R Z5785 u63 63) u96 96) u127 127)⟩,⟨Z1031,(R u107 Z2270 107),Z3860,(R (R Z6771 u16 16) u80 80)⟩,⟨Z1383,(R u113 Z2605 113),(R (R Z5001 u63 63) u127 127),(R (R Z7321 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z7813,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1866,(R Z3074 u64 64),(R (R (R (R Z5550 u63 63) u87 87) u96 96) u127 127)⟩,⟨(R Z616 u80 80),Z2089,Z3632,(R (R Z5849 u63 63) u127 127)⟩,⟨Z1154,(R u45 Z2334 45),(R Z4474 u96 96),(R (R (R Z7175 u16 16) u74 74) u80 80)⟩,⟨(R u26 Z1428 26),(R u49 Z2682 49),(R (R Z5035 u63 63) u127 127),(R (R (R Z7342 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z331,Z1955,(R u126 (R u94 Z3199 94) 126),(R (R Z5686 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2176,Z3691,(R (R Z6240 u16 16) u80 80)⟩,⟨Z1214,(R Z2486 u80 80),(R Z4789 u96 96),(R Z7200 u74 74)⟩,⟨Z1578,(R u126 Z2774 126),(R (R Z5257 u63 63) u127 127),(R (R Z7374 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7388 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1621 u93 93) u96 96) u127 127),Z2810,Z5279⟩,⟨(R Z351 u87 87),Z1972,(R u126 Z3304 126),(R (R Z5706 u63 63) u127 127)⟩,⟨(R Z933 u90 90),(R (R Z2204 u74 74) u110 110),Z3721,(R (R Z6250 u16 16) u80 80)⟩,⟨Z1219,(R u113 Z2510 113),(R (R (R Z4812 u63 63) u86 86) u127 127),(R Z7236 u74 74)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7442,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1755,Z2875,Z5382⟩,⟨Z429,Z2049,Z3401,(R Z5757 u96 96)⟩,⟨Z1018,(R u43 Z2243 43),Z3811,Z6518⟩,⟨(R u26 Z1309 26),(R u113 Z2553 113),(R (R Z4902 u63 63) u127 127),(R (R Z7305 u16 16) u80 80)⟩⟩,⟨⟨⟨Z176,Z7641,Z176,Z176⟩,(R u107 Z1819 107),Z2999,(R (R (R Z5480 u63 63) u86 86) u127 127)⟩,⟨(R u107 Z557 107),Z2067,Z3575,(R (R Z5810 u63 63) u127 127)⟩,⟨Z1038,(R u107 Z2275 107),Z3866,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨Z1394,Z2646,(R Z5012 u96 96),(R (R Z7330 u16 16) u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z1885,Z3089,(R (R (R Z5576 u63 63) u87 87) u127 127)⟩,⟨(R Z747 u16 16),Z2095,Z3649,(R (R Z5865 u63 63) u127 127)⟩,⟨Z1162,(R u109 (R u107 Z2419 107) 109),Z4734,(R (R (R Z7182 u16 16) u74 74) u80 80)⟩,⟨Z1447,(R u113 Z2718 113),(R (R Z5053 u63 63) u127 127),(R (R Z7355 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z2838 u87 87) u127 127),Z5295⟩,⟨Z360,(R u70 Z1988 70),Z3337,(R Z5722 u93 93)⟩,⟨Z959,(R u43 Z2222 43),Z3759,(R (R Z6288 u16 16) u80 80)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R u113 Z2521 113),(R Z4856 u93 93),(R Z7255 u74 74)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7464,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1772,Z2883,(R (R Z5396 u63 63) u127 127)⟩,⟨(R u26 Z475 26),Z2054,Z3436,(R Z5764 u96 96)⟩,⟨Z1023,(R u43 Z2247 43),Z3825,Z6696⟩,⟨(R u26 Z1316 26),(R u113 Z2557 113),(R (R Z4951 u63 63) u127 127),(R (R Z7309 u16 16) u80 80)⟩⟩,⟨⟨⟨Z184,Z7683,Z184,Z184⟩,Z1853,(R u43 Z3015 43),(R (R (R Z5498 u63 63) u86 86) u127 127)⟩,⟨(R Z587 u16 16),Z2076,Z3614,Z5824⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R u45 Z2300 45),(R Z4194 u86 86),(R (R Z7054 u16 16) u80 80)⟩,⟨(R u26 Z1416 26),Z2652,(R Z5016 u96 96),(R (R Z7335 u16 16) u80 80)⟩⟩,⟨⟨Z300,Z1890,(R u126 (R u109 Z3137 109) 126),(R Z5659 u93 93)⟩,⟨(R (R Z772 u77 77) u80 80),(R u45 (R u43 Z2115 43) 45),Z3675,(R Z6174 u74 74)⟩,⟨Z1205,(R (R Z2458 u16 16) u64 64),Z4747,(R (R (R Z7186 u16 16) u74 74) u80 80)⟩,⟨(R Z1463 u90 90),Z2734,(R Z5213 u86 86),(R (R Z7359 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7415,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u49 (R u1 Z1688 1) 49),Z2852,(R (R Z5311 u63 63) u127 127)⟩,⟨(R u70 Z380 70),Z2015,Z3357,(R (R (R Z5731 u63 63) u93 93) u127 127)⟩,⟨Z986,(R u107 Z2226 107),Z3764,(R (R (R Z6292 u16 16) u64 64) u80 80)⟩,⟨(R (R Z1252 u87 87) u96 96),(R u49 Z2527 49),(R Z4865 u96 96),(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7570,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1780,(R u113 Z2928 113),(R (R Z5411 u63 63) u127 127)⟩,⟨(R u43 Z531 43),Z2059,Z3463,(R Z5776 u96 96)⟩,⟨Z1028,(R u43 Z2251 43),Z3854,(R (R Z6766 u16 16) u80 80)⟩,⟨(R u26 Z1323 26),(R u49 Z2588 49),(R (R (R Z4978 u63 63) u87 87) u127 127),(R (R Z7318 u16 16) u80 80)⟩⟩,⟨⟨⟨Z188,Z7742,Z188,Z188⟩,Z1862,Z3052,(R (R Z5537 u87 87) u93 93)⟩,⟨(R (R Z613 u74 74) u80 80),Z2083,Z3618,(R (R Z5834 u63 63) u127 127)⟩,⟨Z1099,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z4360 u86 86),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩,⟨(R u26 Z1424 26),Z2678,Z5026,(R (R Z7339 u16 16) u80 80)⟩⟩,⟨⟨Z320,Z1939,(R u126 (R u94 Z3193 94) 126),(R Z5669 u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 (R u107 Z2141 107) 109),Z3684,(R (R Z6234 u16 16) u80 80)⟩,⟨Z1211,(R (R Z2483 u80 80) u110 110),Z4780,(R Z7191 u74 74)⟩,⟨Z1573,(R Z2758 u62 62),(R (R (R Z5221 u63 63) u86 86) u127 127),(R (R Z7371 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7426,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u113 (R u65 Z1723 65) 113),(R Z2866 u64 64),(R Z5369 u93 93)⟩,⟨(R u70 Z391 70),Z2021,Z3390,(R (R (R Z5749 u63 63) u93 93) u127 127)⟩,⟨Z999,(R u107 Z2234 107),Z3794,Z6342⟩,⟨(R (R Z1301 u90 90) u93 93),(R u113 Z2549 113),(R (R Z4888 u63 63) u127 127),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨⟨Z162,Z7608,Z162,Z162⟩,(R u43 Z1789 43),(R u126 Z2978 126),(R Z5451 u86 86)⟩,⟨(R u107 Z548 107),Z2063,Z3500,(R (R (R Z5787 u63 63) u96 96) u127 127)⟩,⟨Z1032,(R u107 Z2271 107),Z3861,(R (R Z6773 u16 16) u80 80)⟩,⟨Z1387,(R u113 Z2614 113),(R Z5004 u93 93),(R (R Z7322 u16 16) u80 80)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z1869,(R Z3075 u64 64),(R Z5551 u87 87)⟩,⟨(R (R Z617 u74 74) u80 80),Z2090,Z3633,(R (R Z5851 u63 63) u127 127)⟩,⟨Z1155,(R u45 (R u43 Z2383 43) 45),(R Z4558 u96 96),(R (R (R Z7176 u16 16) u74 74) u80 80)⟩,⟨(R u26 Z1429 26),(R u49 Z2688 49),(R (R Z5041 u63 63) u127 127),(R (R Z7343 u16 16) u80 80)⟩⟩,⟨⟨Z335,Z1964,(R u126 (R u94 Z3202 94) 126),(R (R Z5692 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2177,Z3708,(R (R Z6242 u16 16) u80 80)⟩,⟨Z1215,(R u49 Z2505 49),(R (R Z4798 u63 63) u127 127),(R Z7215 u74 74)⟩,⟨Z1580,(R Z2783 u86 86),(R (R (R Z5267 u63 63) u93 93) u127 127),(R (R (R Z7376 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7390 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R Z2811 u63 63),Z5282⟩,⟨(R Z352 u87 87),(R u70 Z1973 70),Z3307,(R (R Z5712 u93 93) u96 96)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z2206 u74 74) u110 110),Z3724,(R (R Z6254 u16 16) u80 80)⟩,⟨Z1221,(R u113 Z2511 113),(R (R (R Z4825 u63 63) u87 87) u127 127),(R Z7238 u74 74)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7445,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1756,Z2876,Z5384⟩,⟨(R u65 Z446 65),Z2050,Z3432,(R Z5758 u96 96)⟩,⟨Z1020,(R u43 Z2244 43),Z3813,Z6520⟩,⟨(R u26 Z1310 26),(R u113 Z2554 113),(R Z4927 u96 96),(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z178,Z7648,Z178,Z178⟩,Z1837,(R u43 Z3002 43),(R Z5484 u86 86)⟩,⟨(R u107 Z558 107),Z2068,Z3578,(R (R Z5813 u63 63) u127 127)⟩,⟨Z1041,(R u107 Z2276 107),Z3868,(R Z6828 u64 64)⟩,⟨Z1395,Z2648,(R Z5013 u96 96),(R (R (R Z7331 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z1886,Z3093,(R (R (R Z5580 u63 63) u87 87) u127 127)⟩,⟨(R Z748 u16 16),Z2098,Z3654,(R (R Z5870 u63 63) u127 127)⟩,⟨Z1164,(R u109 (R u107 Z2421 107) 109),(R Z4740 u93 93),(R (R (R Z7183 u16 16) u74 74) u80 80)⟩,⟨Z1459,(R u113 Z2719 113),(R (R Z5055 u63 63) u127 127),(R (R Z7356 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2840,(R (R Z5302 u63 63) u127 127)⟩,⟨Z372,(R Z1990 u110 110),Z3339,(R (R (R Z5724 u63 63) u93 93) u127 127)⟩,⟨Z960,(R u43 Z2223 43),Z3760,(R (R (R Z6289 u16 16) u64 64) u80 80)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R u49 Z2523 49),(R (R (R Z4858 u63 63) u93 93) u127 127),(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7484,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1774,Z2884,Z5404⟩,⟨Z512,Z2055,Z3437,(R Z5765 u96 96)⟩,⟨Z1024,(R u43 Z2248 43),Z3829,(R (R (R Z6748 u16 16) u74 74) u80 80)⟩,⟨(R u26 Z1317 26),(R u113 Z2558 113),(R (R (R Z4965 u63 63) u86 86) u127 127),(R (R Z7310 u16 16) u80 80)⟩⟩,⟨⟨⟨Z185,Z7693,Z185,Z185⟩,Z1856,(R u107 Z3035 107),(R (R (R Z5502 u63 63) u86 86) u127 127)⟩,⟨(R Z588 u16 16),Z2077,Z3615,(R (R Z5827 u63 63) u127 127)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u45 Z2301 45),Z4298,(R (R Z7055 u16 16) u80 80)⟩,⟨(R u26 Z1417 26),Z2673,(R Z5017 u96 96),(R (R Z7336 u16 16) u80 80)⟩⟩,⟨⟨Z308,(R u45 Z1892 45),(R u126 (R u109 Z3139 109) 126),(R (R (R Z5662 u63 63) u93 93) u127 127)⟩,⟨(R (R Z773 u77 77) u80 80),(R u109 (R u107 Z2129 107) 109),Z3679,(R Z6176 u74 74)⟩,⟨Z1206,(R (R Z2459 u16 16) u64 64),Z4748,(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80)⟩,⟨(R (R Z1465 u90 90) u96 96),Z2750,(R Z5215 u86 86),(R (R Z7360 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7421,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u49 (R u1 Z1694 1) 49),Z2853,(R (R (R Z5326 u63 63) u86 86) u127 127)⟩,⟨(R u70 Z382 70),Z2017,Z3359,(R (R (R Z5742 u63 63) u93 93) u127 127)⟩,⟨Z989,(R u107 Z2227 107),Z3765,Z6306⟩,⟨(R (R Z1253 u86 86) u96 96),(R u49 Z2528 49),(R (R (R Z4867 u63 63) u96 96) u127 127),(R (R Z7297 u16 16) u80 80)⟩⟩,⟨⟨⟨Z141,Z7576,Z141,Z141⟩,Z1781,(R u113 Z2937 113),(R (R Z5414 u63 63) u127 127)⟩,⟨(R u107 Z542 107),Z2060,Z3464,(R (R (R Z5778 u63 63) u96 96) u127 127)⟩,⟨Z1029,(R u43 Z2252 43),Z3858,(R (R Z6767 u16 16) u80 80)⟩,⟨(R u26 Z1327 26),(R u113 Z2603 113),(R Z4992 u96 96),(R (R (R Z7319 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z189,Z7746,Z189,Z189⟩,Z1863,Z3067,(R (R (R (R Z5541 u63 63) u87 87) u93 93) u127 127)⟩,⟨(R (R Z614 u74 74) u80 80),Z2084,Z3619,(R (R Z5836 u63 63) u127 127)⟩,⟨Z1102,(R u45 Z2330 45),(R (R (R Z4366 u63 63) u86 86) u127 127),(R (R (R Z7173 u16 16) u74 74) u80 80)⟩,⟨(R u26 Z1425 26),Z2679,(R (R Z5028 u63 63) u127 127),(R (R Z7340 u16 16) u80 80)⟩⟩,⟨⟨Z323,Z1943,(R u126 Z3195 126),(R (R (R Z5671 u63 63) u96 96) u127 127)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2155,Z3686,(R (R Z6236 u16 16) u80 80)⟩,⟨Z1212,(R (R Z2484 u80 80) u110 110),Z4781,(R Z7192 u74 74)⟩,⟨Z1574,(R u126 Z2762 126),(R Z5232 u87 87),(R (R Z7372 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7432,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1731,Z2871,(R (R (R Z5372 u63 63) u93 93) u127 127)⟩,⟨(R u70 Z392 70),Z2026,Z3392,(R (R (R Z5751 u63 63) u93 93) u127 127)⟩,⟨Z1009,(R u107 Z2239 107),Z3799,Z6344⟩,⟨(R (R Z1302 u90 90) u93 93),(R u113 Z2550 113),(R (R Z4893 u63 63) u127 127),(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨⟨Z163,Z7616,Z163,Z163⟩,Z1807,(R u126 Z2984 126),(R (R (R Z5453 u63 63) u86 86) u127 127)⟩,⟨(R u107 Z551 107),Z2064,Z3506,(R (R Z5795 u63 63) u127 127)⟩,⟨Z1033,(R u107 Z2272 107),Z3862,(R (R Z6774 u16 16) u80 80)⟩,⟨Z1388,(R u113 Z2617 113),(R Z5005 u93 93),(R (R Z7325 u16 16) u80 80)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z1876,(R Z3077 u64 64),(R (R (R Z5558 u63 63) u87 87) u127 127)⟩,⟨(R u45 Z634 45),Z2092,Z3635,(R (R Z5856 u63 63) u127 127)⟩,⟨Z1159,(R u45 (R u43 Z2393 43) 45),(R (R Z4646 u63 63) u127 127),(R (R (R Z7177 u16 16) u74 74) u80 80)⟩,⟨Z1431,(R u49 Z2694 49),(R (R Z5046 u63 63) u127 127),(R (R Z7349 u16 16) u80 80)⟩⟩,⟨⟨Z341,(R Z1965 u6 6),(R u126 (R Z3205 u110 110) 126),(R (R Z5697 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2178,Z3712,(R (R Z6244 u16 16) u80 80)⟩,⟨Z1216,(R u113 Z2506 113),(R (R Z4799 u86 86) u87 87),(R Z7223 u74 74)⟩,⟨Z1584,Z2797,(R Z5268 u96 96),(R (R Z7379 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13507 ok13507)
