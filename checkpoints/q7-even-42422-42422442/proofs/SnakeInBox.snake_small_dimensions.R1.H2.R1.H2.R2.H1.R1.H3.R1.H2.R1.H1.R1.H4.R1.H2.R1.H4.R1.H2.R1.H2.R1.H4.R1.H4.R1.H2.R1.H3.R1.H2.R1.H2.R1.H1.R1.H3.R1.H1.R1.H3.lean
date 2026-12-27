import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134705544077493) (lf 87970862989332) (lf 57349)) (node (lf 1946378251) (lf 89620398735384) (lf 1946378251) (lf 1946378251)) (node (lf 16443154597) (lf 954857684640038940) (lf 16443154597) (lf 16443154597)) (node (lf 680007) (lf 13690830912) (lf 680007) (lf 680007))) (node (node (lf 1122313) (lf 3252619) (lf 1062946279820984368) (lf 1122313)) (node (lf 10847144912193109418018) (lf 13087719478) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 103916332548268) (lf 9150359766565317345310) (lf 103916332548268) (lf 103916332548268)) (node (lf 9224371956932425629850) (lf 122606285127700) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891648401546) (lf 3309873) (lf 103365233737766) (lf 918828891648401546)) (node (lf 59926403915789) (lf 900799095143366672) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 11543248940) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 3391835) (lf 1098982775300456510) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 711652308303462424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 9150503893848021368884) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429720636300764741676) (lf 8560036924712169029644) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1204359) (lf 16712130743) (lf 846773496901402644) (lf 1204359)) (node (lf 10551960965571011592206) (lf 116559171977244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12282388647) (lf 837768490630152220) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 112163608428616) (lf 1777753) (lf 1777753))) (node (node (lf 110510650499205) (lf 3440913) (lf 107762877595716) (lf 110510650499205)) (node (lf 1450151) (lf 548928) (lf 1450151) (lf 1450151)) (node (lf 34638576148527) (lf 9150404802561591132190) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 950352991003951142) (lf 1843423) (lf 1843423))) (node (node (lf 113810124972175) (lf 3506491) (lf 855787294702420010) (lf 113810124972175)) (node (lf 130303739076749) (lf 6641611572038928285712) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503843527) (lf 810743594733699118) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 792708306576998408) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840616371454885892) (lf 3178857) (lf 9003056050843736145988) (lf 83418980840616371454885892)) (node (lf 97318524526737) (lf 810731500105793560) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929432590) (lf 7822257256844736544822) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 8560090967907697573900) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4630618117) (lf 8255266875) (lf 1044916484390387732) (lf 4630618117)) (node (lf 88521357598865) (lf 810742501865848876) (lf 88521357598865) (lf 88521357598865)) (node (lf 2039989) (lf 12482723868) (lf 2039989) (lf 2039989)) (node (lf 16711950553) (lf 139651667968076) (lf 16711950553) (lf 16711950553))) (node (node (lf 13624254603) (lf 3490077) (lf 792723699739787300) (lf 13624254603)) (node (lf 1400875) (lf 14227767331) (lf 1400875) (lf 1400875)) (node (lf 140200551866543) (lf 8265042151815214858270) (lf 140200551866543) (lf 140200551866543)) (node (lf 876647) (lf 1098975073887051824) (lf 876647) (lf 876647))) (node (node (lf 26939175854093) (lf 3342663) (lf 855787295105073200) (lf 26939175854093)) (node (lf 34637904994319) (lf 900799095143661584) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668906181) (lf 927837185984954414) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908967) (lf 1071931485487497224) (lf 1908967) (lf 1908967))) (node (node (lf 3691192343) (lf 3482023) (lf 3691192343) (lf 3691192343)) (node (lf 92487031319406406267060242) (lf 1143997876692058136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750395977) (lf 116560447045686) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960177) (lf 6051198666989325418510) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 1006706695) (lf 1148555360443547838) (lf 855775199403425830) (lf 1006706695)) (node (lf 1400995) (lf 11678277678) (lf 1400995) (lf 1400995)) (node (lf 103916399648939) (lf 1117004865827602460) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 116009886015530) (lf 614427) (lf 614427))) (node (node (lf 80999653353768227677749252) (lf 3227943) (lf 9002866882067200196644) (lf 80999653353768227677749252)) (node (lf 129205167022219) (lf 1144050655733727352) (lf 129205167022219) (lf 129205167022219)) (node (lf 614467) (lf 6641611587432091074604) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 639585919246123016) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015053) (lf 3539279) (lf 855787295239290930) (lf 97316511015053)) (node (lf 97318524477583) (lf 123154966773776) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772278987) (lf 136351119769646) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 765699906978791436) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573011789929414664) (lf 3244417) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64324987412501) (lf 139648178307096) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 9150512904345811009594) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 792711605111881742) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 155655) (lf 9150688575524852891828) (lf 6125057704176870785044) (lf 155655)) (node (lf 10671579275) (lf 954870333587488792) (lf 10671579275) (lf 10671579275)) (node (lf 134702859460757) (lf 810743593928343580) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 1117005965339246656) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9739988966106397196292) (lf 3350935) (lf 1098976176351641650) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 900827140340645946) (lf 12282355879) (lf 12282355879)) (node (lf 12685050028) (lf 6862972508620426952734) (lf 12685050028) (lf 12685050028)) (node (lf 6510321693) (lf 122607493185586) (lf 6510321693) (lf 6510321693))) (node (node (lf 43431850270731) (lf 3277107) (lf 1098981674312433702) (lf 43431850270731)) (node (lf 130304007577771) (lf 9663905808) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 109962706092076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 738665111048454152) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3375457) (lf 1098986073835339844) (lf 12013723795)) (node (lf 1450033) (lf 86871619387416) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 113261777895476) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906676941) (lf 8560054939110678544396) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335435) (lf 17114783927) (lf 846774596413046804) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 1597468) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292311) (lf 927840484519739420) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 9371900862525073948744) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187435657) (lf 3358995) (lf 6567788577942053109796) (lf 110511187435657)) (node (lf 1908903) (lf 927851487487967304) (lf 1908903) (lf 1908903)) (node (lf 69823216705583) (lf 7822257243650597011486) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 950357389318963242) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3408193) (lf 1062952877561839658) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 9371729694952907980816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 6863008546213539004462) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 9002812823478508863496) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450157) (lf 98966247473176) (lf 1450157) (lf 1450157)) (node (lf 131405532684431) (lf 918834384642506806) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1044938477039058956) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 9463472261) (lf 16846315707) (lf 765702107344224292) (lf 9463472261)) (node (lf 88521290481808) (lf 878304193461829676) (lf 88521290481808) (lf 88521290481808)) (node (lf 1531963) (lf 113254932676636) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 136353267253326) (lf 16711884953) (lf 16711884953))) (node (node (lf 11476885643) (lf 3440927) (lf 9002803831672416895012) (lf 11476885643)) (node (lf 90067113590792198824411146) (lf 1144030866671910996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833759) (lf 9150503881753393463326) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 1044957721847988286) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398543) (lf 3457353) (lf 1062952877964492848) (lf 44533509398543)) (node (lf 25841409253391) (lf 1116971880478670864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 1144009971319963694) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 102816619585683) (lf 9150503878454858579992) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396644407632502259728) (lf 136351656640566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723297968) (lf 792721504877281294) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 2617434119) (lf 8523817057) (lf 103365502828586) (lf 2617434119)) (node (lf 10773348927599370608674) (lf 12080930868) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 138001394393259) (lf 1117005965339246620) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810643) (lf 116011094310920) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017453136196747268) (lf 3162411) (lf 9003074047650059616292) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 6641512492847125954576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 846758102933078024) (lf 1876069) (lf 1876069))) (node (node (lf 88520417976457) (lf 3391829) (lf 1098981675117740082) (lf 88520417976457)) (node (lf 131403519221903) (lf 783709901133414424) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 837768491032854580) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 882793497290637324) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520954929301) (lf 107212047613968) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058227) (lf 819741997224149020) (lf 12685058227) (lf 12685058227)) (node (lf 134705007206597) (lf 136351925076026) (lf 134705007206597) (lf 134705007206597)) (node (lf 64329148440629) (lf 103363623125006) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 548883) (lf 8523817079) (lf 738671708118220820) (lf 548883)) (node (lf 837756402512576650) (lf 1144021517937393688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 900815587817930780) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 1117009263874179136) (lf 1777815) (lf 1777815))) (node (node (lf 9740205143287027277828) (lf 3227913) (lf 127555966599272) (lf 9740205143287027277828)) (node (lf 15503646887) (lf 13087752250) (lf 15503646887) (lf 15503646887)) (node (lf 35738356244511) (lf 9371729702649489375262) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 950352990869733412) (lf 15101305045) (lf 15101305045))) (node (node (lf 43433863667727) (lf 3522869) (lf 9003083055948826001446) (lf 43433863667727)) (node (lf 103915460059277) (lf 86871082516496) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302198343) (lf 9150539918246993887276) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 747672310303211528) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 3490145) (lf 134153036005456) (lf 15944596496403)) (node (lf 35737416605713) (lf 94568200896536) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 123157382692916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 7010555458514021908492) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 7158066364012550996100) (lf 8121131097) (lf 882808890990297108) (lf 7158066364012550996100)) (node (lf 105014166282391) (lf 878304192522305566) (lf 105014166282391) (lf 105014166282391)) (node (lf 9076653868811560468630) (lf 837769590141796380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 9372062992111659581512) (lf 8120901705) (lf 8120901705))) (node (node (lf 1138699) (lf 3424537) (lf 846770199440212004) (lf 1138699)) (node (lf 15637815461) (lf 927853686511222860) (lf 15637815461) (lf 15637815461)) (node (lf 69823216672799) (lf 900806791725056030) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 116009885892650) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 6420178585566483398790) (lf 3522881) (lf 1044928579018293290) (lf 6420178585566483398790)) (node (lf 1433647) (lf 98965710602256) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1044938476770623496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087250813074) (lf 3244397) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439284441139) (lf 100065759117336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 12214337590) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 855760900383555596) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 10000375941) (lf 8523833455) (lf 855774099891798052) (lf 10000375941)) (node (lf 1008894837821472912) (lf 11544059948) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11585104751532957909018) (lf 139646432968732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007709) (lf 123159530176596) (lf 1007709) (lf 1007709))) (node (node (lf 15944059559947) (lf 3178789) (lf 855787294299766820) (lf 15944059559947)) (node (lf 90068884532267569981440010) (lf 15033720928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1144019321196298398) (lf 113260301500446) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876163) (lf 6567671468958578475016) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 3391821) (lf 8560145030894435418160) (lf 44533509398537)) (node (lf 61027123585063) (lf 9150485859658302554128) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 112161863598126) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 9002650696090946486284) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671546515) (lf 3506553) (lf 10671546515) (lf 10671546515)) (node (lf 6863008549520194945170) (lf 8265096191712208519192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942163) (lf 12482773050) (lf 942163) (lf 942163)) (node (lf 15839592624) (lf 1071944681774759950) (lf 15839592624) (lf 15839592624)))) (node (node (node (lf 11208302727) (lf 211114689232992) (lf 1062942981286101034) (lf 11208302727)) (node (lf 12148121765) (lf 107214598045750) (lf 12148121765) (lf 12148121765)) (node (lf 7010609527555859234970) (lf 14227767324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 87970326142988) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 3309867) (lf 846773498109362214) (lf 112711552835723)) (node (lf 26941055131661) (lf 9150269686876188377104) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 747685508200841224) (lf 7047258149) (lf 7047258149))) (node (node (lf 6493974569610265067656) (lf 3539285) (lf 8781695112063214223410) (lf 6493974569610265067656)) (node (lf 105015105904783) (lf 900803493189877784) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551661581) (lf 927840484519837748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 6493992581253686394892) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805780629) (lf 900827137522073616) (lf 10805780629) (lf 10805780629)) (node (lf 103915996995749) (lf 927828389891653660) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 927851479636181056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724918087124272316468) (lf 1098981672701820942) (lf 13724918087124272316468) (lf 13724918087124272316468))))) (node (node (node (node (lf 1204357) (lf 8523800631) (lf 9002758786880050085908) (lf 1204357)) (node (lf 1279072873654468620) (lf 107214866432028) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11437512784544503578646) (lf 1116988373152940060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 1144050653250650176) (lf 2023623) (lf 2023623))) (node (node (lf 10268778631) (lf 3293453) (lf 882809991307231294) (lf 10268778631)) (node (lf 11879637157) (lf 116553870237760) (lf 11879637157) (lf 11879637157)) (node (lf 69823350956087) (lf 98966650126366) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 122608164306980) (lf 794719) (lf 794719))) (node (node (lf 113809185431691) (lf 3506487) (lf 9002803834970951778346) (lf 113809185431691)) (node (lf 130304812916909) (lf 7600833256674315042832) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217785703672605851654) (lf 123156845821996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 765686708812726280) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004497941) (lf 3228003) (lf 882809985938522174) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 7600842268271616311320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 61028331806791) (lf 139650057355316) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 8707655913298387664908) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 2483101701) (lf 1121531563521933528) (lf 855765298430066708) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1499289) (lf 12214255644) (lf 1499289) (lf 1499289)) (node (lf 14564368585) (lf 116561923440716) (lf 14564368585) (lf 14564368585))) (node (node (lf 5033517067) (lf 3375389) (lf 8707628904894762926116) (lf 5033517067)) (node (lf 1450121) (lf 1144026468625399884) (lf 1450121) (lf 1450121)) (node (lf 105015911309487) (lf 1008893184392560670) (lf 105015911309487) (lf 105015911309487)) (node (lf 843877) (lf 1098994318964588586) (lf 843877) (lf 843877))) (node (node (lf 7600842271574581174406) (lf 3227973) (lf 7010564485504485965872) (lf 7600842271574581174406)) (node (lf 61026184060971) (lf 100065222246416) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 102266258800686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361843598311496) (lf 8781505937789120135176) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (node (lf 92484965266054652776169490) (lf 927825091357048856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523155985) (lf 9150503894947532996662) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452463) (lf 1044912086343876620) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221666949) (lf 140204578889967) (lf 1098968479770247204) (lf 13221666949)) (node (lf 352291) (lf 878304193596047406) (lf 352291) (lf 352291)) (node (lf 105016045559987) (lf 1117002666804314140) (lf 105016045559987) (lf 105016045559987)) (node (lf 680011) (lf 136354475212896) (lf 680011) (lf 680011))) (node (node (lf 42333143965709) (lf 3309861) (lf 1062952877159186468) (lf 42333143965709)) (node (lf 102815948431499) (lf 16643981347) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362592305) (lf 123155906297886) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 9002641686692668473352) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605750792) (lf 3408207) (lf 1044931877553176624) (lf 10035389090457605750792)) (node (lf 105015240155307) (lf 112159850332176) (lf 105015240155307) (lf 105015240155307)) (node (lf 99740291179273090748661770) (lf 8265096203806836424750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7231790286609372577804) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 8929061901273685835922) (lf 9150593950447406153752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 109963645616186) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 9002749776382260445198) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 855780696961564720) (lf 13355835527)) (node (lf 125906229502117) (lf 1008906383028650038) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224218816401005428890) (lf 17046683676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 950352989393338382) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 3178801) (lf 8560090982201348735014) (lf 112711552835717)) (node (lf 59926403964941) (lf 810727101253779472) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 100067101294636) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 855771899257929736) (lf 7852564549) (lf 7852564549))) (node (node (lf 792721505079378056) (lf 3473751) (lf 104466221760574) (lf 792721505079378056)) (node (lf 131404458746023) (lf 10200776728) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 12080119860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613))) (node (node (lf 14563942553) (lf 107212584484888) (lf 14563942553) (lf 14563942553)) (node (lf 12685058213) (lf 10603446300) (lf 12685058213) (lf 12685058213)) (node (lf 729171) (lf 13422362688) (lf 729171) (lf 729171)) (node (lf 134706483601589) (lf 792721505279934484) (lf 134706483601589) (lf 134706483601589)))))) (node (node (node (node (node (lf 90117) (lf 1117027414004498644) (lf 1044923084413141012) (lf 90117)) (node (lf 3959660571) (lf 107212584779800) (lf 3959660571) (lf 3959660571)) (node (lf 16443154581) (lf 1116987273641295900) (lf 16443154581) (lf 16443154581)) (node (lf 679959) (lf 1144026463994478656) (lf 679959) (lf 679959))) (node (node (lf 13745036271623) (lf 3285391) (lf 1071953479075741744) (lf 13745036271623)) (node (lf 10847144907794593103878) (lf 1144021519950659638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12685099188) (lf 94568603549726) (lf 12685099188) (lf 12685099188)) (node (lf 1810525) (lf 950352989795991572) (lf 1810525) (lf 1810525))) (node (node (lf 918828891447050372) (lf 3162419) (lf 1044938478783889446) (lf 918828891447050372)) (node (lf 97318390292645) (lf 927820693310242832) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840311429) (lf 7527172396562072010796) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 6567779555349635563528) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3440987) (lf 107764756643908) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 7379409281792660979736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 112162266251316) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 6494019602851450667020) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1335431) (lf 17114783987) (lf 7010555462912068419604) (lf 1335431)) (node (lf 10551960982613777399830) (lf 116561319460892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12282388631) (lf 98960341893148) (lf 12282388631) (lf 12282388631)) (node (lf 6510288981) (lf 8265069196502723313736) (lf 6510288981) (lf 6510288981))) (node (node (lf 10268778629) (lf 3457297) (lf 127554087092304) (lf 10268778629)) (node (lf 11879637129) (lf 1597504) (lf 11879637129) (lf 11879637129)) (node (lf 34638576148511) (lf 100066161770526) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 116011094556710) (lf 1827023) (lf 1827023))) (node (node (lf 113811198713999) (lf 3162431) (lf 882808892466692138) (lf 113811198713999)) (node (lf 130304812884109) (lf 783705504295010320) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165191) (lf 7822230230848925761582) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 8781442887394336833544) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235091) (lf 3211625) (lf 1099005860212703312) (lf 117108257235091)) (node (lf 11879702701) (lf 7379508360984463310872) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644899552838074382) (lf 9150422830154240180278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 855787292689154060) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483200005) (lf 17114816755) (lf 1098959680724140052) (lf 2483200005)) (node (lf 123705863954585) (lf 878300894926897196) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711590041) (lf 1144016568389681180) (lf 16711590041) (lf 16711590041)) (node (lf 15101272217) (lf 116562057658446) (lf 15101272217) (lf 15101272217))) (node (node (lf 10403045515) (lf 3522845) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 32438747504683) (lf 14228414548) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551866527) (lf 9150485867354883948574) (lf 140200551866527) (lf 140200551866527)) (node (lf 942183) (lf 127557510332520) (lf 942183) (lf 942183))) (node (node (lf 44531361898509) (lf 3375433) (lf 882808892869345328) (lf 44531361898509)) (node (lf 61027123601455) (lf 918813493921579024) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595131529) (lf 1008901980485582894) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1098953083654373384) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080563207) (lf 3178869) (lf 2080563207) (lf 2080563207)) (node (lf 102816619602099) (lf 7822320290746845429784) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535388905489) (lf 9371900852629469298742) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927409) (lf 846758103335731214) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 1543577607) (lf 1148555359906676926) (lf 1071947981517602854) (lf 1543577607)) (node (lf 1466531) (lf 13087653934) (lf 1466531) (lf 1466531)) (node (lf 103916399648923) (lf 13690830876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 630578720192692232) (lf 1007643) (lf 1007643))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 882795692287361060) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 17046986878) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 720657313366704136) (lf 1990851) (lf 1990851))) (node (node (lf 88520417992841) (lf 3211601) (lf 103366039044146) (lf 88520417992841)) (node (lf 131403519221927) (lf 136349106503696) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893197963) (lf 9372062977818008420398) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 792721504743063564) (lf 7181262891) (lf 7181262891))) (node (node (lf 1261056275853262868) (lf 3277185) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 64324987297813) (lf 774706000279355420) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 113262180548666) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 846774596010393614) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 548871) (lf 1103514964915290292) (lf 6493992585651732906004) (lf 548871)) (node (lf 12550660251) (lf 1008913529116033048) (lf 12550660251) (lf 12550660251)) (node (lf 134702322458773) (lf 819750793317302300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 13825065024) (lf 1777875) (lf 1777875))) (node (node (lf 9740205138888510980100) (lf 3514795) (lf 104466222415934) (lf 9740205138888510980100)) (node (lf 11745419399) (lf 918841538850160698) (lf 11745419399) (lf 11745419399)) (node (lf 1564735) (lf 783713200876404766) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 12617777235) (lf 6241820749) (lf 6241820749))) (node (node (lf 25840603766799) (lf 3375413) (lf 8560172046994641551398) (lf 25840603766799)) (node (lf 103915460059301) (lf 1143993478645252112) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670170696942895236) (lf 9150503889449974857772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013756563) (lf 3408225) (lf 127555966140496) (lf 12013756563)) (node (lf 35737416622125) (lf 6641602569237720039448) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 116560312827956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676909) (lf 8707628891700623392780) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597579) (lf 9372063017957968363702) (lf 7010564470111323176980) (lf 1597579)) (node (lf 88521357615247) (lf 139651063988252) (lf 88521357615247) (lf 88521357615247)) (node (lf 16577454263) (lf 954862082686615580) (lf 16577454263) (lf 16577454263)) (node (lf 6510288969) (lf 9150593976835685220424) (lf 6510288969) (lf 6510288969))) (node (node (lf 13490069641) (lf 3178773) (lf 846768000416923684) (lf 13490069641)) (node (lf 15637733513) (lf 954873085252239432) (lf 15637733513) (lf 15637733513)) (node (lf 69823216705567) (lf 9150422816960100646942) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 116011094589482) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124955783) (lf 3440961) (lf 1071960076816597034) (lf 113810124955783)) (node (lf 8707709976289488486540) (lf 6862999522521609830416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 819750793988456494) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 855787292420718600) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283269) (lf 3342697) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 9371756720948718764056) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770998051014) (lf 927841584031465526) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 1062952875548573708) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000343173) (lf 16846250171) (lf 792723705108496420) (lf 10000343173)) (node (lf 1008894837821472912) (lf 918828887084204067) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576115755) (lf 116553870213148) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187708924056) (lf 9372062995410194464846) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 13624500363) (lf 3473695) (lf 846774597486788644) (lf 13624500363)) (node (lf 90068884532267570048622626) (lf 1117015863829921888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551768223) (lf 112160789856286) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892581) (lf 5239505895649074839560) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3539273) (lf 1071960077219250224) (lf 26939175837705)) (node (lf 61026049810471) (lf 9664200720) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 8265042160611307880494) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 6567680478356856487948) (lf 1908965) (lf 1908965))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 133603213631667) (lf 112160387203096) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396644407632368042000) (lf 9372062982216054931510) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723297968) (lf 801728704132038670) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 4765048839) (lf 8523817025) (lf 882798996190953514) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 13087703092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015911276715) (lf 13825064988) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 122608164077576) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017453136398098436) (lf 3195179) (lf 6567806593440074252326) (lf 81000834017453136398098436)) (node (lf 8633913991695749628042) (lf 6715299469142098378768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734412161093) (lf 6862999537914772619308) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 666607517010395144) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316510998665) (lf 3424597) (lf 9002866889763781591090) (lf 97316510998665)) (node (lf 105015105904807) (lf 810731499300290584) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928820162629) (lf 102266661453876) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 87970326118412) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893333) (lf 878288798419763216) (lf 10268893333) (lf 10268893333)) (node (lf 12148170917) (lf 86865713807388) (lf 12148170917) (lf 12148170917)) (node (lf 121510330671253) (lf 9372062984415078187066) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306045013) (lf 1044938477173276686) (lf 66528306045013) (lf 66528306045013))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121147447) (lf 8707601874500905631764) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 107212987154460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638307680279) (lf 918829986595848220) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728711) (lf 14227767360) (lf 1728711) (lf 1728711))) (node (node (lf 84122371432583) (lf 3293449) (lf 129754989854828) (lf 84122371432583)) (node (lf 15503515783) (lf 109964249595968) (lf 15503515783) (lf 15503515783)) (node (lf 69823350956091) (lf 6715425577628246376478) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 950356289404665892) (lf 15101305037) (lf 15101305037))) (node (node (lf 81605370723237347941498886) (lf 3359031) (lf 846773498377797674) (lf 81605370723237347941498886)) (node (lf 130304812884139) (lf 6420241635954756255760) (lf 130304812884139) (lf 130304812884139)) (node (lf 6912860231) (lf 116559775957036) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 6494019600652427411464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46730922074131) (lf 3514795) (lf 1062977068025610344) (lf 46730922074131)) (node (lf 11215908654132681342992) (lf 9371720692151699734552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472097415308) (lf 9371954894725486215220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 7231916387398939181068) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1089541) (lf 13872496543863466164312) (lf 103364025778196) (lf 1089541)) (node (lf 105014166282383) (lf 89620801388574) (lf 105014166282383) (lf 105014166282383)) (node (lf 1499317) (lf 100059853537308) (lf 1499317) (lf 1499317)) (node (lf 5973286937) (lf 139651399532616) (lf 5973286937) (lf 5973286937))) (node (node (lf 1006739467) (lf 3473689) (lf 7231889378995314442276) (lf 1006739467)) (node (lf 1351817) (lf 954875282128011340) (lf 1351817) (lf 1351817)) (node (lf 69823216607263) (lf 918821190502973470) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714764448) (lf 1044951123436044330) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7600770206283894702214) (lf 3547567) (lf 9003056036550084984874) (lf 7600770206283894702214)) (node (lf 26941189349415) (lf 6863008529720864587792) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 9371765740242601426990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1062952875280138248) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 63225610018867) (lf 837753097870065688) (lf 63225610018867) (lf 63225610018867)) (node (lf 8781650092016033906830) (lf 1144014369366474806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 9002866868873060663308) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 11074117765) (lf 8523800639) (lf 882795697656070180) (lf 11074117765)) (node (lf 123156108083344) (lf 13087637548) (lf 123156108083344) (lf 123156108083344)) (node (lf 11585104751532957843482) (lf 918844280247222300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761883) (lf 9371954912317672259668) (lf 761883) (lf 761883))) (node (node (lf 42333143932939) (lf 3195173) (lf 882808892064038948) (lf 42333143932939)) (node (lf 102816082665643) (lf 15033172035) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196232862) (lf 9371873817837565493278) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876131) (lf 846753704886501384) (lf 1876131) (lf 1876131))) (node (node (lf 10035244958226898321416) (lf 3440973) (lf 9002866888664269963312) (lf 10035244958226898321416)) (node (lf 61026049777679) (lf 109960827043856) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 9150512897748741242926) (lf 5302231115) (lf 5302231115)) (node (lf 2040041) (lf 720657313635139596) (lf 2040041) (lf 2040041))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 8929061901273753084066) (lf 9150539907251877609496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 679955) (lf 1144016568389730362) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 6493992582353198022670) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355786375) (lf 1729451534196670528) (lf 1071950180540858410) (lf 13355786375)) (node (lf 11611185285) (lf 900827140072210486) (lf 11611185285) (lf 11611185285)) (node (lf 9224227824150620029098) (lf 1144030862041055260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 950349690724188172) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 3326251) (lf 7010555472807673069606) (lf 95117487743109)) (node (lf 59926672416811) (lf 83572547584016) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115943859833552900) (lf 98967589650476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 765699906710355976) (lf 7852630117) (lf 7852630117))) (node (node (lf 720655664502898824) (lf 3359063) (lf 9003056040948131495986) (lf 720655664502898824)) (node (lf 131404458746027) (lf 918817891967795224) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947140) (lf 954862082686713908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 846766899294666764) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876937) (lf 918841536031588368) (lf 10268876937) (lf 10268876937)) (node (lf 103915996995733) (lf 954849988058529820) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 954873077803057216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724904574675183108148) (lf 855761999895183374) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1335429) (lf 16712130803) (lf 846770198366470164) (lf 1335429)) (node (lf 10478164980977407000588) (lf 13086752796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11437512780695877238806) (lf 11677319196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 17046683712) (lf 1630359) (lf 1630359))) (node (node (lf 110511187370119) (lf 3293455) (lf 104464342712382) (lf 110511187370119)) (node (lf 1368229) (lf 123158389325888) (lf 1368229) (lf 1368229)) (node (lf 35738356146207) (lf 6863008537417445982238) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 1004407181514620964) (lf 778319) (lf 778319))) (node (node (lf 87420906365063) (lf 3359035) (lf 846774597889441834) (lf 87420906365063)) (node (lf 130304007577741) (lf 9150359758868735950864) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893181639) (lf 136350985551916) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 8781415865796572561416) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190542357) (lf 3260771) (lf 9002893917958615629886) (lf 46731190542357)) (node (lf 1369129474381430800) (lf 7822203197156533583896) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100949364644900102929465414) (lf 837769590544482358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538450182190) (lf 9002803818478277361676) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 4630585349) (lf 2056315) (lf 8560145015501272629268) (lf 4630585349)) (node (lf 8191210140627843104910) (lf 1008913529518686238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2039991) (lf 1144014369366392860) (lf 2039991) (lf 2039991)) (node (lf 16711885013) (lf 9150593979034708475980) (lf 16711885013) (lf 16711885013))) (node (node (lf 9597722763) (lf 3391773) (lf 6567833613938326896676) (lf 9597722763)) (node (lf 1908913) (lf 13825761358) (lf 1908913) (lf 1908913)) (node (lf 105015911309471) (lf 1116979577060065310) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 116011094638640) (lf 876645) (lf 876645))) (node (node (lf 7600842271574514024582) (lf 3293509) (lf 801737496064311344) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 837748699823554576) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 9371783754641110941742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598295112) (lf 882780299124572168) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1677910035) (lf 3244399) (lf 1677910035) (lf 1677910035)) (node (lf 92487031319406406334308386) (lf 954846689523925016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412361) (lf 112162400469046) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773255855) (lf 1098955282677628940) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 13221798021) (lf 140204578824383) (lf 765703206855852070) (lf 13221798021)) (node (lf 417827) (lf 95668450885678) (lf 417827) (lf 417827)) (node (lf 105016045559979) (lf 13422362652) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007699) (lf 9372063005305799114848) (lf 1007699) (lf 1007699))) (node (node (lf 42334217707533) (lf 3326245) (lf 1071960076413943844) (lf 42334217707533)) (node (lf 129205167038635) (lf 16644333688) (lf 129205167038635) (lf 129205167038635)) (node (lf 175926223028272) (lf 136350046027806) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 720654014831771656) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605734408) (lf 3440975) (lf 1098975073886928944) (lf 10035389090457605734408)) (node (lf 97318524510351) (lf 113259361976336) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 116559910174766) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 666609716033650700) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 3359103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 123155503644696) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9150503897146556252218) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 846767998940528654) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 882802294725836848) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 12214255651) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9224227823600260169882) (lf 6641602572536254922782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 116011094360078) (lf 2056395) (lf 2056395))) (node (node (lf 774698310208405636) (lf 3211569) (lf 9002812839971183280166) (lf 774698310208405636)) (node (lf 26941055082509) (lf 819734300642738192) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 7822257251347178405932) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 87970057682952) (lf 7852564517) (lf 7852564517))) (node (node (lf 792721505079361672) (lf 3490135) (lf 1044939579771912254) (lf 792721505079361672)) (node (lf 131403384938639) (lf 1143997876691763224) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 1144013269854847028) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564993069) (lf 8707601870102859120652) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7969714099905612644488) (lf 878288798956634136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058197) (lf 1144001175226662940) (lf 12685058197) (lf 12685058197)) (node (lf 729159) (lf 927853678659469376) (lf 729159) (lf 729159)) (node (lf 136905641205973) (lf 801728704534691860) (lf 136905641205973) (lf 136905641205973)))))) (node (node (node (node (node (lf 155653) (lf 1117027414004498612) (lf 1062937482922655764) (lf 155653)) (node (lf 3959676955) (lf 900827138058944536) (lf 3959676955) (lf 3959676955)) (node (lf 103915996881045) (lf 11543085084) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 954876376337989696) (lf 581655) (lf 581655))) (node (node (lf 13745036271621) (lf 3293443) (lf 1098975076840013872) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 102265520652346) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685099180) (lf 9371720695450234617886) (lf 12685099180) (lf 12685099180)) (node (lf 6510321749) (lf 122606553661476) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891648401540) (lf 3195187) (lf 1062952877293404198) (lf 918828891648401540)) (node (lf 103915728511147) (lf 1008885487810871312) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 846766899026231304) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403094675) (lf 3539291) (lf 1044942878306795588) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 7526983234382605828120) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 7822347327737772490804) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 846770197829599244) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1597575) (lf 16577880247) (lf 792714903646765076) (lf 1597575)) (node (lf 10551960982613777399822) (lf 136352529055772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16577388723) (lf 900818886352863260) (lf 16577388723) (lf 16577388723)) (node (lf 5973385289) (lf 113263120072776) (lf 5973385289) (lf 5973385289))) (node (node (lf 13490004101) (lf 3490065) (lf 134151156957264) (lf 13490004101)) (node (lf 15637815463) (lf 139651063988288) (lf 15637815463) (lf 15637815463)) (node (lf 69823216705591) (lf 9371765731446508404766) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 122608164323366) (lf 2089183) (lf 2089183))) (node (node (lf 96217938911371) (lf 3350935) (lf 103365502173226) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 8264925050528321617936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486430125394151096454) (lf 9150395804158429397038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 846774595607740424) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 3228009) (lf 9003083092232709718120) (lf 117110136283283)) (node (lf 1450159) (lf 7527082313574408159256) (lf 1450159) (lf 1450159)) (node (lf 113813078204559) (lf 102266795671606) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 882808890453426188) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630683653) (lf 17114816747) (lf 9003074038853966594068) (lf 4630683653)) (node (lf 123705863954577) (lf 819749701120606252) (lf 123705863954577) (lf 123705863954577)) (node (lf 2039961) (lf 109955995140124) (lf 2039961) (lf 2039961)) (node (lf 16711885001) (lf 9150593980134220103758) (lf 16711885001) (lf 16711885001))) (node (node (lf 11476787339) (lf 3359007) (lf 8707655926492527198244) (lf 11476787339)) (node (lf 25841543503883) (lf 14227767363) (lf 25841543503883) (lf 25841543503883)) (node (lf 105015642808479) (lf 109961766567966) (lf 105015642808479) (lf 105015642808479)) (node (lf 942187) (lf 127558315638888) (lf 942187) (lf 942187))) (node (node (lf 26939175854089) (lf 3408201) (lf 103365904826416) (lf 26939175854089)) (node (lf 61026184060943) (lf 927820693310537744) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296258756) (lf 1116988373153087534) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016103) (lf 5460875833932270125068) (lf 16712016103) (lf 16712016103))) (node (node (lf 3691241495) (lf 3277173) (lf 3691241495) (lf 3691241495)) (node (lf 102816485367955) (lf 9150485864056349065240) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 9150593966940080570422) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709681) (lf 738678309348737038) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 2617319431) (lf 1148553160883421374) (lf 792727003643379754) (lf 2617319431)) (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 138001394393267) (lf 1144026463994478620) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608356753915930) (lf 950349690455752712) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 8781532974780047196196) (lf 81000834017446539126980612)) (node (lf 8633913991695816810658) (lf 17047249022) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1630403) (lf 7600842279266732589100) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 6051198663690790535176) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015049) (lf 3293521) (lf 1044938479589195826) (lf 97316511015049)) (node (lf 105015240155279) (lf 9372062961325334003728) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634004080183119200394) (lf 139649654702126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 103364831576076) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261056275853262856) (lf 878285499884830736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1387172460461703188) (lf 783713199668314140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632852) (lf 116560715481146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 855787292823371790) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 155659) (lf 1117027413064843444) (lf 846766899831537684) (lf 155659)) (node (lf 12550627475) (lf 10939990040) (lf 12550627475) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 837765192095219740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777863) (lf 1144027563506122816) (lf 1777863) (lf 1777863))) (node (node (lf 9740205143286557491204) (lf 3547567) (lf 107764757299268) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 954870335869190202) (lf 15503581351) (lf 15503581351)) (node (lf 35738356244535) (lf 9150368773764572102686) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820701) (lf 14161510560) (lf 6241820701) (lf 6241820701))) (node (node (lf 43432789811215) (lf 3424565) (lf 1044926379995037734) (lf 43432789811215)) (node (lf 95119232770189) (lf 711647910256951312) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 9002749773083725561864) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 129754989428816) (lf 7748434236364146507923)) (node (lf 26941189365777) (lf 6862963498122637312024) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062962225558880396) (lf 9371900851529957670964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 6567833600744187363340) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1335443) (lf 2039929) (lf 8707664924895688933396) (lf 1335443)) (node (lf 105014166282395) (lf 819744752982736926) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015642841255) (lf 12080021532) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 123158724870216) (lf 8120967257) (lf 8120967257))) (node (node (lf 13490135177) (lf 3375385) (lf 9002758795676143108132) (lf 13490135177)) (node (lf 1450149) (lf 13423370312) (lf 1450149) (lf 1450149)) (node (lf 34638307647519) (lf 102265185058846) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961569) (lf 122608164356138) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 113811198697607) (lf 3473729) (lf 1098981674580869162) (lf 113811198697607)) (node (lf 8707709974640019669132) (lf 810727102059282448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 8264961095818015064110) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 882808890184990728) (lf 16577781927) (lf 16577781927))) (node (node (lf 810731505810817156) (lf 3178861) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1450129) (lf 819738699360550936) (lf 1450129) (lf 1450129)) (node (lf 999912930287337614) (lf 954863182198341686) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114718415) (lf 1071960074803331084) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 11074084997) (lf 1144052310303654074) (lf 801730904363253796) (lf 11074084997)) (node (lf 123156108132504) (lf 918828892922937388) (lf 123156108132504) (lf 123156108132504)) (node (lf 11584834533905444192282) (lf 136347495432220) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761939) (lf 139651802185806) (lf 761939) (lf 761939))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7010564478907416199204) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 860289795624386718) (lf 8265069173412979130398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925349) (lf 720652915320127496) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3342667) (lf 1098981674983522352) (lf 44531361882121)) (node (lf 61027123585067) (lf 1143993478645547024) (lf 61027123585067) (lf 61027123585067)) (node (lf 1044953874296258696) (lf 109962840309806) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835899593) (lf 846754804666581004) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893319) (lf 3424633) (lf 10268893319) (lf 10268893319)) (node (lf 133602945163411) (lf 7822347312344609701912) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 139650191573046) (lf 1728595) (lf 1728595)) (node (lf 15973843120) (lf 103364831592462) (lf 15973843120) (lf 15973843120)))) (node (node (node (lf 9597689991) (lf 8523620417) (lf 93469226434602) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 1144021519816441908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 105015911211163) (lf 1144027563506122780) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 116007604191240) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743115) (lf 3244331) (lf 846770199574429734) (lf 95117487743115)) (node (lf 1417261) (lf 6862873421732043227152) (lf 1417261) (lf 1417261)) (node (lf 46734412128261) (lf 810742495222071340) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 9002677715489687502856) (lf 7852597349) (lf 7852597349))) (node (node (lf 97317584773261) (lf 3473749) (lf 8560172053591711318066) (lf 97317584773261)) (node (lf 96218744414351) (lf 819738698689249304) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 900818886352961588) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 1062937482385784844) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805780631) (lf 878301992559493136) (lf 10805780631) (lf 10805780631)) (node (lf 12148170901) (lf 900806791724777500) (lf 12148170901) (lf 12148170901)) (node (lf 134705007206549) (lf 139650460008506) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305913909) (lf 1062952875682791438) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 1106053) (lf 7986896951) (lf 6567788569145960087572) (lf 1106053)) (node (lf 10478164980977407000588) (lf 100066497314844) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11437260579116744491030) (lf 927837185984806940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 15033172032) (lf 2023635) (lf 2023635))) (node (node (lf 9731907719) (lf 3178765) (lf 130854501482606) (lf 9731907719)) (node (lf 127005875364007) (lf 112163272884288) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211759) (lf 810734798640676894) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 1004399484933111844) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3408183) (lf 8560081977201117233194) (lf 87420906365067)) (node (lf 130303739125901) (lf 6641602564839673528336) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302181895) (lf 9371900847131911159852) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 846770197561163784) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 3162467) (lf 1071986466303623276) (lf 46731190509587)) (node (lf 1369129474381430828) (lf 6641611576436974796824) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1695823) (lf 136351522422836) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 792710505600253964) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 872488965) (lf 16712114409) (lf 1044938477575929876) (lf 872488965)) (node (lf 105014031999119) (lf 900827138461597726) (lf 105014031999119) (lf 105014031999119)) (node (lf 12282405017) (lf 954863182198259740) (lf 12282405017) (lf 12282405017)) (node (lf 8120901657) (lf 8265069198701746569292) (lf 8120901657) (lf 8120901657))) (node (node (lf 2885787659) (lf 3490073) (lf 765702101975515172) (lf 2885787659)) (node (lf 1908901) (lf 954875284275494988) (lf 1908901) (lf 1908901)) (node (lf 96114251527134608856891438) (lf 927828389891932190) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 123709958095008) (lf 1062965521945559082) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 7600842263877932630150) (lf 3178821) (lf 9003083058147849257002) (lf 7600842263877932630150)) (node (lf 34637904994347) (lf 819734301314039824) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259970569) (lf 837765192497971246) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598311524) (lf 1071960074534895624) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 954862087049461892) (lf 3342701) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439150206995) (lf 102264782405656) (lf 32439150206995) (lf 32439150206995)) (node (lf 44535523156041) (lf 9150485880549023481910) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485231) (lf 882782498147827724) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 13221601413) (lf 8523735103) (lf 90170691551268) (lf 13221601413)) (node (lf 303139) (lf 878300895061114926) (lf 303139) (lf 303139)) (node (lf 11585104749883086422042) (lf 927851479636181020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007711) (lf 136353669906516) (lf 1007711) (lf 1007711))) (node (node (lf 15944059559941) (lf 3227941) (lf 103365099520036) (lf 15944059559941)) (node (lf 96218878664843) (lf 15033983072) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019320927797406) (lf 116558836432926) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925351) (lf 7231754255613330292744) (lf 1925351) (lf 1925351))) (node (node (lf 10035389073414974177288) (lf 3457357) (lf 8560172052492199690288) (lf 10035389073414974177288)) (node (lf 91277957943850287122169870) (lf 7600977371862391160848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181295691) (lf 113261375242286) (lf 7181295691) (lf 7181295691)) (node (lf 1908937) (lf 6493920523659648335884) (lf 1908937) (lf 1908937))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 8929043885775664726162) (lf 116558433779736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 7822320309438543102010) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 6567779558648170446862) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 211114286383168) (lf 1098971778305130538) (lf 10134610055)) (node (lf 15369347237) (lf 918841538581725238) (lf 15369347237) (lf 15369347237)) (node (lf 9224227824150620029082) (lf 15033171996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 950352989259120652) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 3457327) (lf 9002803832771928522790) (lf 112709673787525)) (node (lf 24741897609229) (lf 711647907975233552) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747322053) (lf 9371756731943835041836) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 792721504474628104) (lf 7315693637) (lf 7315693637))) (node (node (lf 792713258540826760) (lf 3408215) (lf 9003074055346641010738) (lf 792713258540826760)) (node (lf 131403384971407) (lf 927825091356753944) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 1008905279020466228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 7231862344203410636812) (lf 15772246187) (lf 15772246187))) (node (node (lf 14563877013) (lf 10939924496) (lf 14563877013) (lf 14563877013)) (node (lf 134702322573477) (lf 1008893184392282140) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 1008916274136809536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 738678309751390228) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1597573) (lf 17114800375) (lf 765693305882492948) (lf 1597573)) (node (lf 1279072873654419468) (lf 109964249595932) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11437512784544503480342) (lf 1144009971319816220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 7600977402648716738632) (lf 2023575) (lf 2023575))) (node (node (lf 84122371432581) (lf 3375377) (lf 1044939577892864062) (lf 84122371432581)) (node (lf 11208532105) (lf 524323) (lf 11208532105) (lf 11208532105)) (node (lf 69823350956079) (lf 819741997895434270) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 1044925280483434532) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431687) (lf 3391803) (lf 801734197529428010) (lf 113809185431687)) (node (lf 103915460010125) (lf 94567664025616) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503794375) (lf 139649520484396) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 846773496096096264) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 3309923) (lf 1098982770468323390) (lf 46732801155093)) (node (lf 1369129474381414416) (lf 95667712540696) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100948774286038799349235726) (lf 7527109351664846848054) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503516619794991923246) (lf 846774595876175884) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1409392645) (lf 8523833451) (lf 9002866873271107174420) (lf 1409392645)) (node (lf 8191210140627843072142) (lf 10940039198) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711606425) (lf 102258876825628) (lf 16711606425) (lf 16711606425)) (node (lf 14564368537) (lf 123158993305676) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403029131) (lf 3440925) (lf 846773497975144484) (lf 10403029131)) (node (lf 1908873) (lf 13826023502) (lf 1908873) (lf 1908873)) (node (lf 140200551866551) (lf 10603724830) (lf 140200551866551) (lf 140200551866551)) (node (lf 942181) (lf 122608164405296) (lf 942181) (lf 942181))) (node (node (lf 1187857) (lf 3342661) (lf 8560090987698906873904) (lf 1187857)) (node (lf 26941189316623) (lf 9150422809263519252496) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 900815587818078254) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016103) (lf 1044909887320621064) (lf 16712016103) (lf 16712016103))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 92487031301390908245950482) (lf 1116976278525181976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523123217) (lf 9150512902146787754038) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372022478413690945710) (lf 9003056020057410568204) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 7231862348606289805445) (lf 140204310388927) (lf 792724804620124198) (lf 7231862348606289805445)) (node (lf 1351843) (lf 107214061174830) (lf 1351843) (lf 1351843)) (node (lf 105016045559963) (lf 927853678659469340) (lf 105016045559963) (lf 105016045559963)) (node (lf 679963) (lf 139653010145376) (lf 679963) (lf 679963))) (node (node (lf 42333143932933) (lf 3162407) (lf 1098981674178215972) (lf 42333143932933)) (node (lf 102816082649227) (lf 16643981379) (lf 102816082649227) (lf 102816082649227)) (node (lf 565315) (lf 9372062969021915398174) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 6493893499862860808200) (lf 1990891) (lf 1990891))) (node (node (lf 79724190736521) (lf 3457359) (lf 9003056039848619868208) (lf 79724190736521)) (node (lf 131403519221931) (lf 116557896908816) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 9150593962542034059310) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 738678309214519308) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 136349643374616) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 112162668904506) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 846770197963816974) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 96767761317936) (lf 13356032135)) (node (lf 1368103) (lf 12215148598) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 6862963501421172195358) (lf 103916399665325) (lf 103916399665325)) (node (lf 1663131) (lf 122608164126734) (lf 1663131) (lf 1663131))) (node (node (lf 918813498284261508) (lf 3244337) (lf 855787294433984550) (lf 918813498284261508)) (node (lf 59926672416805) (lf 837748699420655632) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 102266124582956) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1098966279136378888) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422724115) (lf 3539287) (lf 1062953978281427006) (lf 3422724115)) (node (lf 131404458745999) (lf 6420178589958019465240) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 7822320306140008218676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194860933196) (lf 846767998806310924) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 2080612379) (lf 878301993096364056) (lf 2080612379) (lf 2080612379)) (node (lf 16443220149) (lf 810742494416699420) (lf 16443220149) (lf 16443220149)) (node (lf 974937) (lf 1008918473160097856) (lf 974937) (lf 974937)) (node (lf 136905641205941) (lf 103364831641620) (lf 136905641205941) (lf 136905641205941)))))) (node (node (node (node (node (lf 90119) (lf 1117027414004367540) (lf 1098966279941685268) (lf 90119)) (node (lf 10671579283) (lf 918841536568459288) (lf 10671579283) (lf 10671579283)) (node (lf 134702859460773) (lf 1144008871808172060) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 1008919572671742016) (lf 974871) (lf 974871))) (node (node (lf 40133852274697) (lf 3326211) (lf 103366039699506) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 107214866481210) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103916332548268) (lf 6715398556030482104350) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321741) (lf 116009886548010) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3227955) (lf 1071960076548161574) (lf 1171471)) (node (lf 97318390292621) (lf 1116971880478375952) (lf 97318390292621) (lf 97318390292621)) (node (lf 7822338331541218279556) (lf 9150485875051465343020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3318163) (lf 1062957276816310340) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 7600770210677578252312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 9150512901047276126260) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 7231889365801174908940) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1204363) (lf 17114783975) (lf 9002803822876323872788) (lf 1204363)) (node (lf 10551960982613777367054) (lf 1335324) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292327) (lf 918833285130780700) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 116561655005256) (lf 8120901717) (lf 8120901717))) (node (node (lf 10268844169) (lf 3522833) (lf 1099008062188847212) (lf 10268844169)) (node (lf 1368201) (lf 918844288233209928) (lf 1368201) (lf 1368201)) (node (lf 34638576082975) (lf 837756396404949022) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 950356289807319082) (lf 1826975) (lf 1826975))) (node (node (lf 113810124955787) (lf 3375425) (lf 1044938479052324906) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 95667175669776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 801715505831755784) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235077) (lf 3260777) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702673) (lf 7600869289869380583448) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 9371783759039157452854) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 103363488907276) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630814725) (lf 17114816699) (lf 747687708834709540) (lf 4630814725)) (node (lf 123705863905425) (lf 837764099630121004) (lf 123705863905425) (lf 123705863905425)) (node (lf 136351657132184) (lf 112155286831132) (lf 136351657132184) (lf 136351657132184)) (node (lf 14564270233) (lf 123159127523406) (lf 14564270233) (lf 14564270233))) (node (node (lf 13624270987) (lf 3408159) (lf 8781442902787499622436) (lf 13624270987)) (node (lf 32438747488267) (lf 14228676692) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200551833775) (lf 8265060166213724373022) (lf 140200551833775) (lf 140200551833775)) (node (lf 876611) (lf 129756533588076) (lf 876611) (lf 876611))) (node (node (lf 44531361898505) (lf 3424585) (lf 1044938479454978096) (lf 44531361898505)) (node (lf 34637770743847) (lf 1008885487811166224) (lf 34637770743847) (lf 34637770743847)) (node (lf 972888033719779464) (lf 11677466670) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016101) (lf 720654015100207116) (lf 16712016101) (lf 16712016101))) (node (node (lf 3691175943) (lf 3342709) (lf 3691175943) (lf 3691175943)) (node (lf 133603213615283) (lf 109961363914776) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 123157516910646) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843176) (lf 747685508603494414) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 2617368583) (lf 9408965512754617893054) (lf 801734202898137130) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 1116999922052169780) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 103916399583387) (lf 954876376337989660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827037) (lf 950352988990685192) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017453136398098442) (lf 3326247) (lf 8781695104366632828964) (lf 81000834017453136398098442)) (node (lf 8633859947400709554314) (lf 684626310076760080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 95669054717996) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 6567707497755597504520) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97317584773263) (lf 3375445) (lf 1071960077353467954) (lf 97317584773263)) (node (lf 131404458762415) (lf 139647641436176) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 100067638165556) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 855771899526365196) (lf 16846266603) (lf 16846266603))) (node (node (lf 1261056275853246472) (lf 89619861569552) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1387172460461588500) (lf 810734797835190300) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134704738771093) (lf 123157785346106) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306159701) (lf 882808890587643918) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 548875) (lf 2023543) (lf 7010501419716539875348) (lf 548875)) (node (lf 12550627467) (lf 13087473688) (lf 12550627467) (lf 12550627467)) (node (lf 1499191) (lf 95661806960668) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 1008922871206674496) (lf 2023641) (lf 2023641))) (node (node (lf 9740205143287027277830) (lf 3178761) (lf 12617777232) (lf 9740205143287027277830)) (node (lf 12282290311) (lf 12483584058) (lf 12282290311) (lf 12282290311)) (node (lf 35738356244527) (lf 95668115193886) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241755165) (lf 10738098256) (lf 6241755165) (lf 6241755165))) (node (node (lf 43433863553039) (lf 3506485) (lf 9003056034351061729318) (lf 43433863553039)) (node (lf 130303739125925) (lf 9150296708473952649232) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 113261241024556) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 846767998537875464) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3473761) (lf 130854501072976) (lf 1220629)) (node (lf 35737416622097) (lf 9150359763266782461976) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464460) (lf 9150593965840568942644) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 846773496364531724) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1597587) (lf 8121131113) (lf 855787293226024980) (lf 1597587)) (node (lf 88521357582479) (lf 878301993499017246) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015642742935) (lf 1144013269854748700) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 136352864600136) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379382255801213173892) (lf 3408153) (lf 6494019616045590200356) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 1144024269602144328) (lf 11879620745) (lf 11879620745)) (node (lf 69823216672815) (lf 9371783745845017919518) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958095064) (lf 950367284923760682) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 113811198828687) (lf 3506497) (lf 8560172049193664806954) (lf 113811198828687)) (node (lf 8707709976289488437388) (lf 9150395787665754980368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 9150404811357684154414) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 103363220471816) (lf 15503777959) (lf 15503777959))) (node (node (lf 954846693886673028) (lf 3195245) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 7822239225953552613400) (lf 1466419) (lf 1466419)) (node (lf 1071978770998050958) (lf 1008906378532094006) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718383) (lf 1098981672567603212) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 103365100175396) (lf 13221568645)) (node (lf 123156108132496) (lf 918828887084392492) (lf 123156108132496) (lf 123156108132496)) (node (lf 11585104751532957909034) (lf 524316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761931) (lf 9150593983432754987092) (lf 761931) (lf 761931))) (node (node (lf 1155085) (lf 3522847) (lf 8707664933691781955620) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 15033172003) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1144019321196298414) (lf 9150512888952648220702) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1990885) (lf 6493884492663606050824) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398541) (lf 3375437) (lf 855780691592855600) (lf 44533509398541)) (node (lf 61026049810447) (lf 7527172381168909221904) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044953874296242312) (lf 8265060175009817395246) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016101) (lf 639588118269378572) (lf 16712016101) (lf 16712016101))) (node (node (lf 12282175639) (lf 3449251) (lf 12282175639) (lf 12282175639)) (node (lf 133603213598867) (lf 113259898847256) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 1116994970222854202) (lf 696403) (lf 696403)) (node (lf 15973810352) (lf 87970460336142) (lf 15973810352) (lf 15973810352)))) (node (node (node (lf 10134560903) (lf 8120967233) (lf 1044928582776586282) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 878304194132918326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138001528610987) (lf 1117009263874179100) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 122604673957896) (lf 1810587) (lf 1810587))) (node (node (lf 112709673787531) (lf 3260715) (lf 9002776811174164250662) (lf 112709673787531)) (node (lf 26941055131685) (lf 684626312492679184) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 738678308946083848) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773257) (lf 3490133) (lf 1044932977064804402) (lf 97317584773257)) (node (lf 131403384971431) (lf 83567178907672) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 918833285130879028) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6272631652368769122316) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520954912905) (lf 878304191582781456) (lf 88520954912905) (lf 88520954912905)) (node (lf 16443154611) (lf 918821190502694940) (lf 16443154611) (lf 16443154611)) (node (lf 134704470204565) (lf 918844280247222336) (lf 134704470204565) (lf 134704470204565)) (node (lf 64328208916533) (lf 1071960074937548814) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1138821) (lf 8523800679) (lf 846767999343181844) (lf 1138821)) (node (lf 1279072873654468628) (lf 107214597963804) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11437512784544503578662) (lf 954858784151683100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 16643981376) (lf 1728663) (lf 1728663))) (node (node (lf 110510650499207) (lf 3244301) (lf 134153036365940) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 116559171977280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 9150395795362336374814) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160135106764) (lf 116011094540324) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 96216999387275) (lf 3424567) (lf 8707655929791062081578) (lf 96216999387275)) (node (lf 103915728511117) (lf 7527046280379342618640) (lf 103915728511117) (lf 103915728511117)) (node (lf 6912794631) (lf 9150593961442522431532) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 7010528434717234380808) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496389) (lf 3195235) (lf 1099008064067895404) (lf 15944596496389)) (node (lf 1369121227842879504) (lf 783709902341521432) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535523139599) (lf 9372062981116543303732) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438291535) (lf 8560081960708442816524) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1409359877) (lf 16712114393) (lf 1098981673104474132) (lf 1409359877)) (node (lf 8191075032088930599054) (lf 918841536971112478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711606453) (lf 1008906378532012060) (lf 16711606453) (lf 16711606453)) (node (lf 15101272277) (lf 113263388508236) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885804043) (lf 3522841) (lf 8560054952304818077732) (lf 2885804043)) (node (lf 15637717129) (lf 13691805772) (lf 15637717129) (lf 15637717129)) (node (lf 96114251527134608856825886) (lf 954849988058808350) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709958062240) (lf 1071972721200316458) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7600842271574581174410) (lf 3195205) (lf 846774598292095024) (lf 7600842271574581174410)) (node (lf 26941189349391) (lf 9150404794865009737744) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 9150422825756193669166) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 855758701360300040) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 954862087250813060) (lf 3162479) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 63225610002451) (lf 918817891968090136) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750412365) (lf 109963377180726) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 8781532961585907662860) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11074183301) (lf 115457101795695841518534718) (lf 1044925284241702948) (lf 11074183301)) (node (lf 319523) (lf 878301994572759086) (lf 319523) (lf 319523)) (node (lf 94905178124557991190806554) (lf 954873077803057180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778267) (lf 139652204838996) (lf 778267) (lf 778267))) (node (node (lf 24740957921293) (lf 3260709) (lf 1044938478649671716) (lf 24740957921293)) (node (lf 129204361732267) (lf 1144037463741677664) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371806279240076607646) (lf 9150593953745941037086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990887) (lf 630578719991365640) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750796) (lf 3359055) (lf 9002893910262034235440) (lf 10035389090457605750796)) (node (lf 97318524510375) (lf 8265060158517142978576) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302214667) (lf 9371873826633658515502) (lf 5302214667) (lf 5302214667)) (node (lf 16712016073) (lf 846758103201513484) (lf 16712016073) (lf 16712016073))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 8929061900174174208146) (lf 9371900836136794882072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 9150485882748046737466) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 846766899428884494) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 103365905481776) (lf 11208351879)) (node (lf 15369281669) (lf 954870335600754742) (lf 15369281669) (lf 15369281669)) (node (lf 9224227824150619963546) (lf 16643981340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 116011094343692) (lf 1728715) (lf 1728715))) (node (node (lf 112711552868493) (lf 3506479) (lf 846774597621006374) (lf 112711552868493)) (node (lf 59926403964965) (lf 783705503086903312) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 9150404810258172526636) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 103364831543304) (lf 7315693605) (lf 7315693605))) (node (node (lf 792721505079378060) (lf 3424599) (lf 882809993186279486) (lf 792721505079378060)) (node (lf 105015105872015) (lf 954846689523630104) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1116991671687970868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 738667310071709708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10805780617) (lf 13087408144) (lf 10805780617) (lf 10805780617)) (node (lf 134702322573461) (lf 1116979577059786780) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 1117002666804314176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 765699907515662356) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1138823) (lf 16712130791) (lf 6567833605142233874452) (lf 1138823)) (node (lf 1302559) (lf 112163272884252) (lf 1302559) (lf 1302559)) (node (lf 12819292339) (lf 819754091852234780) (lf 12819292339) (lf 12819292339)) (node (lf 9076798002143725928598) (lf 8265060189303468556360) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9731907717) (lf 3408145) (lf 1098982773421408318) (lf 9731907717)) (node (lf 15637733541) (lf 1335360) (lf 15637733541) (lf 15637733541)) (node (lf 69823350956063) (lf 7822239229252087496734) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 1071972720797663268) (lf 778271) (lf 778271))) (node (node (lf 96217938927759) (lf 3440955) (lf 8560090984400371990570) (lf 96217938927759)) (node (lf 130304812884133) (lf 9371720687753653223440) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512007) (lf 6862999539014284247086) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 7010555456314998652936) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 3342691) (lf 1098986069003206724) (lf 46732801187861)) (node (lf 11879702701) (lf 6715425574329711493144) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 7600896327959819272246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538181550126) (lf 801717704855011340) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 2483134469) (lf 8523833403) (lf 882786896194338836) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1482905) (lf 1008908577555300380) (lf 1482905) (lf 1482905)) (node (lf 15101272265) (lf 136353133035596) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476770955) (lf 3473693) (lf 7010555471708161441828) (lf 11476770955)) (node (lf 1044931881714614408) (lf 1117009268907638868) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 105015911243935) (lf 1144001175226941470) (lf 105015911243935) (lf 105015911243935)) (node (lf 827459) (lf 1098975073886953520) (lf 827459) (lf 827459))) (node (node (lf 9346855575561) (lf 3293511) (lf 9002812845468741419056) (lf 9346855575561)) (node (lf 61026184060967) (lf 102264245534736) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 918829986595995694) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1062924286098538504) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910023) (lf 3342703) (lf 1677910023) (lf 1677910023)) (node (lf 92487031319405306755432466) (lf 10201071640) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 113261912113206) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960233) (lf 720657313769357326) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1105927) (lf 1148555360443678942) (lf 103365234393126) (lf 1105927)) (node (lf 1368227) (lf 918841538044854318) (lf 1368227) (lf 1368227)) (node (lf 138001528627387) (lf 1008918473160097820) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007691) (lf 139654620758136) (lf 1007691) (lf 1007691))) (node (node (lf 42334217805837) (lf 3211559) (lf 855774094523088932) (lf 42334217805837)) (node (lf 129205167055019) (lf 16644595832) (lf 129205167055019) (lf 129205167055019)) (node (lf 581699) (lf 139648580960286) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 846754804398145544) (lf 1925315) (lf 1925315))) (node (node (lf 88520417992845) (lf 3490127) (lf 9003083061446384140336) (lf 88520417992845)) (node (lf 105015240155303) (lf 9150593946049359642640) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980235) (lf 123156980039726) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 747685508469276684) (lf 7449960523) (lf 7449960523))) (node (node (lf 1261021641035644936) (lf 3473791) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 64324987412517) (lf 9372062965723380514840) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 7822347331036307374138) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 846773496498749454) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 1044931881311469616) (lf 7305658333200028598407)) (node (lf 10846928735012479320070) (lf 12214362166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 103916332548268) (lf 7822194193255813709854) (lf 103916332548268) (lf 103916332548268)) (node (lf 2056347) (lf 116009215361044) (lf 2056347) (lf 2056347))) (node (node (lf 7527046280383705464964) (lf 3260721) (lf 882808892198256678) (lf 7527046280383705464964)) (node (lf 59926672416781) (lf 79169132396560) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 9371783753541599313964) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 6272631650169745866760) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422773267) (lf 3359067) (lf 1071961177536184382) (lf 3422773267)) (node (lf 7010555477762724118670) (lf 6641539518842936737816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 109963242962996) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639370194860933164) (lf 7231871351402665394188) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1946378259) (lf 878304192119652376) (lf 1946378259) (lf 1946378259)) (node (lf 12148056213) (lf 837764092583575580) (lf 12148056213) (lf 12148056213)) (node (lf 729111) (lf 1117004865827602496) (lf 729111) (lf 729111)) (node (lf 136905641074869) (lf 855771900063236116) (lf 136905641074869) (lf 136905641074869)))))))
set_option maxRecDepth 524288 in
private def p38394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc47685670ae2220479f89990d921d643c8480982fa3cec37784dd0e3a292c3b582e90f22116c2b38f3708220a0446e88df10f221f449a89a1120a13cc39a83c10bba20b43e9880894973cec76b8f3f0b1a15c452552618ef60ad479e829b1e221c7492d92131e4e0f6c1568f2104ba09ec36686e90e161c443878f3f1e763d0c26e87d51e5e48f478c8a4f017e0ba407d845b027a3cdc1cb841111fa0a0458bc88111c1293e12e827b0e223cec3858f3f055a3c8476b858d0ae2293c58b523da4aa1d74479899f8d9222244cf477b87b60ab4790825d05da1dec91e8f188ef71dec92fc2b5055a1f3a3bdc3db24be0bb414d8f1124b6484c793825d0ee20b9c1ba83731dc23cdc033841104fe237446f887910fa24d44d0887b120a265c3bd827b0066014c02d80571dae3cec77580b309ba05f4009477b856a3cf414d8f110e3a484c79386e90e161c443878f3f1e763d0c26e87d50e6a1b241e087ed0ef60014279525f85da0ab4790825d002e02fc13d8ed70e160bfc79f525b855a496c14d9202a4bb1e042b3857123e23cea92dc331055a3c8412e829b056a3c4419f833d1e823b843b880c524a70b9c18787d0a493139403c85a90e521492909c3db04ba484c775805724a609ec36792491ee94966179925799c63c62924c18707b6492292ac75d0595494e9098eeb07b60ab412e924b1e320a6c15a92411e22480c79e840f247e1c747ba88e90fb621e47a189a10dda494639a882d1df607c4223524f8ece1da4340523f85da0ab491f8f20a4833c6417682ad24823c82926c8dd13aa23e2924c4390359484e9098f192492492e1858f2ea4930f6c12e92490d9a1b3c797846107ae009c174524987b6097413d80170032338c1eb86dd05d1491e0298ed7002e0ab4790825d05fe3cbc79f922988c248a2909c3db055a3c8412e9247242648f617882f31dae3cfc029870b04f5484e1ed923d081e491c15a8f3d05820ab414d92031e223c8412e92490d9e1c2c388827724260f5479f8f3b0ace009c3ae857105963b5c47480ff10f204f447c8396a4930f6c9248f430dda1c7412e827b003200cc029805b07aa3b5c79d86dd09ba22542b385710f223cfa924c25d0e1e1f6c13d801907a9491e16082ad05da0a6c15a92031e7a490c79f875d0dd60b2c922c8e910f226b43bf5243863e3cba91ec2c1055a3c8491e82ed24830a6c15a8f1124063cf438e828111be21f4475923fa4720b2c76b875d06423cfa91ec3db24770b041568f2104ba0a6c15a8f1124063cf438e828111be21f447592391dae014c13d870b1e7e1d7417982caa47302d417882c8a46f237c91ac9d711d548ce0be83b8a46302d416887610eba3d04917c7c11e7d483e441890887e309741f8920ea45b138c02d87110a1148ae271805b0e22142a914c76b05d1489e4ea88e8a44b0a041dd922391be275c4824593803e0b9a2c6c5930cd6163244cc9871131488644b8939939224e290fc7db07ad121e2438f2e99df26c4526c9c911a9292e6778a4d07ba3c24156827b1e420ad414d8a4b1e7948763ba80cb05d1338e2308f2e949f03141c48733149a09ec366870b05ce0dd43e54a4b99c63c443998389243633bc38e83311496293452780190066014c02d80571dae2c5c79d8eeb0dde225478c83750f9d225605a889510f2237447482810592103c1d8844907a23c9a44ac895126a03a40cf84f2a4370fe47975219910226643644ce39e2229341c48ce32406485e19e833f1dc23d0406292158ee20b9a909c6e90e163cfc3ae82cb24231e0447489d51359483e22c83d107a60064367827a962f3b5c1c48ee102ea050458b520d8d2218dc3584f3984b2019c1a482829e47227478dc9dd118904e630488c9139e25da09bc137003e04e278bc3ef083e111a789c0650e3a0a0a1a1c3431e263c7c1a68f229e270ce419a8f3886873c4c78d83431e2d482e3ed870110054826062876b05d5481e39587650f794816350885f0cf616aa4a4c9c11291480e7888f2106663c62900c6a10c7e1ac2786c6a10baa18dc30f4eed8d4219043594ee59dca3bb41ee8f0c9dcb0f841ef8ee4a3b31a848ec51ff8d4647528fec0bf060e03ea8fdc77305cd1f7630f86810fba1b9c422882aa3f311e4425c84b10921b9a8fbd1bf047e47d61048030a3e7147428f82968a9f1c7414245498a9e18342a451f189c617bc386850ca3df0cc408591ee8edb1dbc3b68680a3df2df40878b868e7727644b447398e761ae439c51ed841203328f5c68d0bc647a610a91e792d647964e788bca3c722ec4ec898aa3c3154c2ba51df8ac616ca8eed053055a41ea4afcf5d055a3d8a445c88b12bd476e31f86a123a619ac35751d98ab616b28ebc2d3073e0e128eac51b0b61474e28d86a10b5947464238862a39f1a8434986aea39b156c2c451cb9e3a3c3c19d8f2aa393211c3f083d6a38f1dc417551c583ca470e46289dd1159470641484d292c7080c228446788ce032417444738a6613bc2e5893713ae258a238c4730cfe11c23bfc75d0efd46fe0e88207047d46f61bd8296a3771a7c0fe91aea373082c11c51b7891a46d61d88418a36702b42a551b187620f928d7c497235546b605381faa357071411151a9817a03043404f75830e0f52783c25504d53b56783803f00723b52783cf75006a3c1a8d3c05101f9) (ReplayFast.packedGroup 6 0x9dc79083b319c2220479b84d919d90ece215923f1e31002e78882b51e7a1c7421582ad24063c6412c8f27076623ac43e88df05023ce42088ee11e6e002c3b08f4106fa3cbc90b8a5480173c9c920842b055a480c52a8f1108563c6412c82ad24060ad479e871d076623ac43e88df0502104479b8f391dc20a0c02f89b911d221e447c800b03423c841be8f41072e1e7409e8595101204ca1d9cf11056a3cf438e842b055a480c78c81a104ee0ecc52784491e5e0fe4240488188563c6412e875d0ec23cfc7a0870b1101293e12c82cb05921b14003800d0506488c1df43b388563c6492580b50765220613d837d00a6293a1ffc25911ba23a414180070599002e44083ff1e4e002c013801708560ab49018f111e32096412e82b507d63cf413d871d0d9e0a0420783d491030ffc793800b0162005c21582ad24063c6412c81a104ba237c43e88eb059a1d7479f870b07d609ea1ffc00b0162005c21582ad24063c6412c81a104ba0ffc46f887d11d60b343ae8f2f1e7e1c2c92343ff8162486c0058b15002e10ac15692031e223c6412c81a104ee097414082831e72103c20880091dc23cdc092837d1e821d8416688eb11da21f444089b9120e1e6c42784d108920efc1ff87d504f61c3c7a1400b9e222cac21582ad240602c40058f27249623b4440890711d621f44dc88df11d221e44d088f9162a3c4478c8259034209dc790828105063ce4207841100123b8479b8125056a0df479e8f410ec21e6c1ca884f09a211241df86bd10d61cd2925c42b1e3209640d082cd247f1d74797831f1e7d48f64768b171e71002e0058f2ea4372cac788400b8162009c21582ad24063c6412c81a1063e3cfc3ae82cd11d621f446f800b081e48fa005c31f1e7e09c421582ad24063c4478c81a104ba0f441ea84490fa61f6c7a186f316560964141800b24792c569208b14a42f0ad41569211863e1f4268fc7611e812cae38e82b51e792c5621582ad2406295243bc877002529560d0827724363382527ced7034209dc1568f211dc205d40a08b148ef7083423a442ba4961dec3b8921b0856112415a8f3d034209741748017017e293a3bdd21b056a0ab4215844904ba1dec3e5870b0ed609ec00b82e88ef70c3c590442b856a0ab43e7842b1e4e0fac14d8f11034209dc68f877b14aa338c6754a559dc209dc1568f21061a0b4c76b817502822caa3bdc77b061a295268fc771056a0ab412e80c506ea494a590c2ad056a1f2a52aced704ee0ab47908ee102ea050419e8b20901308cc77d477b834209dc1568f2104ba485c670442b88560ffc14d8f110ef6104479b924b10110ffe14d8f1104ae09dc20083ff1e863bac3ea817d077d20260d0827719d6116c797477b88560ad479e829b1e221c7412b81a104ee09741dd923307721af436287d51dd600247a1805708160a14387827b11ba0c3c18688791e7e3b5c4d6925c88570ad479e829b1e221c7412b82ad1e42241443e88df08563cdc19d8411050110ae14d8f11056a3cf438e890510fa237c9128257055a3c8412e8e6d1cde1dec2078439085210ac140854f24220cf419f805f08de11b425d8ee11e8203143b8813102760b9c2d385a9061a1a0430f817b0d5a09323bdc29b1e220ad479e871d120a21f446f9225055a3c8412e877b067a0cfc7708f41018a1dc440482e691070774223477b85363c4415a8f3d0e3a241443e88df244a240c43c88f9075e095c0d08277055a3c8412e8e6d0506017c0338ee1018a220c7a184011a3e2954670846d04e60c3c0188f3f0dd61dec1cb818d027a08d4098488385363c44482887d11be095c15a8f3d0e3a0a0c0338ee1018a002c91289091106266c12e86ed0faa1b243ac924b05cd489612b833105020a0c20880671e6e0dc477041a184ee0ab4790825d05da068436687050e161c3c79e8f3f1e860bfc1798ed71e323cbc05f82e705d20cc4224925908b63c9c79b825b0faa0a6c788871d082248920d0c1a11e5d499e38b873483430bb412e81a10066491a0d0c2ed055a3c8412e81a11e7e0bfc93341a185da09740d092679dae014c923439ba49a0e6a932c4e324c7161428641a185da498c77581a11e86101c244526384ba015c202827a83430bb41568f2105e23c6412e876b0342491e1fc827a915716042bd868083430ab479082f11e320bb413b825d002e016c92382e91e763c9c22484dd0df2177c12d87d502fa0efc4818879115624d40d080df09e522de4ea8902911b223445b52618e161f4292dc4e30a19494603e861e935f49144d748958eba096405a8571112949164eb88faa4230cc41568f2104ba0cfc19e8f411dc203148e34895a4220b3213bcf2f07b6490444a82772487112423f5241912a0ab4176924b1e320a6c15a92031e7a3cbc18e831f1dae3cfc05a875d0dd64914166523f9e320ab414d82b51e22480c79e871d050248dc1665213911226d2525c9d511b9225612b829b1e210ece76b831d1e5d09de13b83b310130c3c15a82ad0fa11dee4d09250876709dc3bd82b51e7a0a6c788871d24b6484c7938f19248248fc1d988eb10fa237c141800b10123cfc375923c9013490c13bc77b056a3cf414d8f110e3a496c9098f2707b60ab4790825d24c2005c00c803300a6016c13b80571dae3cec77584dd0dde0f847978f4310123c6491d9239112a)) (q (ReplayFast.packedGroup 6 0x3c441a3925511da272446a803f04d522260c587d307860b3e176848883171f4c0058f0924063cfc0c582f724ad062e9018f3f00163c240c583ef1e861bec3e9844904aa222476b803f1e5e118478c875d016a27141674889801e222418b8f2e9113002c784888900863bac79783ed09112226444922987b61224797488980163c240c583ef1e861bec3e9825504de495c46889d511d2480c79f800b1e121f4c224800f04aa49544448f3708b23cba90dd22711a1485e00a813087df098c1f787db07a9480e0078f2f07d2269249dc987127533b61ad82e699c7292c4684c938d9e1b743c8418b8fa6002c7848e6d1cde009c00c818b19260bb4797846108ca3c6417a82f71dae3cfc0818ce18afe161c3404c939e5e002c78481871dd6010c3e983c50892003c12a880908c2116478c8f371112269479f9255138b23b44e488d504d5269618c848891130d1c1508f108fa722242418f2e8bd721543cd448785da121a286c51f006103a605a80e888c713742ef84f0801f3c84131800b1e12095423184210a1a11244e2833119c63c6417789a51e5e0aa41f4880908ca3cf464986e30fa60f3c3ed8f430bd623444ea88e9132a225400780b71e820dec77045eb80163c2412a8e6d1cde09a413583e30066011c01f8eeb00623cec76b91a90bd606d2649c00b1e120bbc198826304aa3dd46708eeb1e82010c1bd826b1dc2234405b89d511d20b224d2c4491cda39bc00a802100fa01ec03b8c931dc21f7c3ed83c70c3e26947a14ce399c614324e2c4490842098c0058f09138a324c14b82a90e563cf47a086f124ae3386131800b1e12095417783390ec20b2c47689c911aa09a413583db00863dd47754c938842098c010888907a92cae19b8a4f816e22524e2c4490842098c7368e6f0dae0f3c3ef87db078e0a5c7a1801500fa01ec03b861f1dc2495c4d2c00b1e121bec12a833705de02dc16488ed1392235413483e31dd607d40d6450d88c61084131850d138a1b5c4d28296938b098c21089c4938f098c36a86dd052e00841ec49a5804226924e2c88907a51436790846308421434131800b1e12095473782a91e7a1bc44e28f1905de3cbc1f483d307a21f4c3ed818b0312061c7a18eeb00860f8c13388d111a627544eb88e9132a23ec0078f4106f20dec79b823f1dc202dc44a839509221234649400f8ec21c5c00749c588c62714210836f1e5e098c1f483d30dba0ba418987ca938b10841318027134b22241e8450d84c60cc428688d7803e009c14b86d707b1143619882630a1a0a5c010807707b23b8436e83371349143619886d50e560bac7a083391e31118e79082631e22118c198833d24060cfc19d8ee11e823cdc062877108d60baa231cf111e42098c0058f0904aa39b4737850d13aa234479783e911ae202413580330002000c0238043007e3cec7758ed709c6061c0d681b503ea07ac0f885eb138a1b3c3f087df2352187c018851f00f214242be868108c608441e8841f047927160c3826300163c2412a8f7507ae103c224846104fe3c6446f9235059120261f4800b1e121bec7a187db1011235e131800b1e120bb417d82ef05fa3b5c78c8f3f017e48a2404c00b1e121ba437888091e792206383800b1e1200cc0238043007e3cec7758ed709c617bc931450d9e223c84440850d11130fa4797488191d22374131800b1e120954207888104fe1b04390800700ce3d047708889059a3c643b88375018a338c175488984c6002c78482ed05f60bbc76b8f2f1e3202fc230837505c514367888f2104c6002c784850d07a2293c0058f090892095492b877f91d2237416582c90d82001c141450d91d23c44790826300163c2412a8027003200bc0c38eeb008622244e383d30d9e1b743e987db1e861bec1f1826d11aa235c4e489bd1362271452a877f05d23cbc1898f3f0fe6002c78486fb0bba177c79d850d162b159c3c0477f80163c2412a83e311d2237478c83ff05960b343908007016a02dc7a0827f1dae3b8458a8f2f00163c24021825507c61bec13688d5139226c4191877f1e7d2c56670837d1e6e12346764a5580163c2417682ef05d23c624e3c00b1e12271c527c2ef24ad271e224800b1e12095416592569113002c78488e911ba3c4479082550d820a04141800700ce3b84444844924ae225612a82ef0591222600581871dd6009c790826307a61f843ef87db1e86222479f8895057d22263ac875d111226961758f18912b002c78483e30eb222541758f190ec21efc7a0489580163c2412a87591cde225478c876105de3d04164837d1e6e123425288611af5225617483131e5d22263ae875b1e320dd47a0488180163c2412a840f08420a04788487d8f8a3cf243cc6390c3d202641a88048f3b1e1437345958bde2032215cf3b07e3002c78483dd07be3bac7a183b380b247c2005c29b001509de44489c6801f0b3400786c8841b27244d241a1841e0834018400b9e5e06842158f191e220ab490182b51e7a1c741d983ff10f223e4790827700160e5213bc1a108563c6478882ad24060ad479e871d07660ffc43c89ad13420c7c18e8f3f1dae1bac44a87370f023cec29385672459002e0058277083e0fc213bc00b07d610ac1569203034209dc6708f1904b23cdc1c08595248648ea2cac4990f5e33d21d9c00b07d610ac15692030342) (q (ReplayFast.packedGroup 6 0x3c641b78f4110aa12d425b840f043e3bec0f88447049a20b43548872854b062c0038f2106be3cdc198800f1e4e002c78482a51e820dbc78c80b7112a23ac4eb88fb050d0a9612a8855073223f447c89c913aa235448389b7054a09bc00283bf0d8a1b0c3cd42a58d721aec3cd4287800e3c8419883988317001c790818b050e3b5c0058f09007e0bec12a82a504d61bc41548f3c854b001c790835f1e6e003c793844b1e32062c1b68ee1050e3b5c0a0800b1e120bec19888d313ae23ec1cb428786be3cdc0078f2708963c647978449062212120c5c35f1e6e003c793844b1e3209847978449000e3c84198800b1e120954788841103163b841ba8f410e420a0446e89d5135a23441528ed7248a0a1c79f87590dee0bf41ff42a580163c240078f2704aa0bec01f924704d60f6c1ee83df0dd21bf43788eeb08563d0a0c5c0071e42002c7848f11001e3c9c1af8f3708223cbc2258f1908920cc412a810700ce0e1c13f877111ba237c4ea89d711a221ec0c59247076a0a1c76b803f016609ac35f8012850f098405f831105d1062e130800b1e120bec52a80bf1dad001e1af8f370662003c793800b1e1209541528f4307be1bec3ea80070892112c78c8f2f06b60d5c1ae8ee11e223d0403384110e420a1c46e88df13aa275c4688905077a00140be826f1dd60fec2434007801e3c9c1528f430faa002c78486fb07be0cc412a854f1e32001c788836306c20ddc7a08ee1016e0b4447689c911aa241c4cc83bf000a004413786c905ee1c5c2c140078a9e3c640078f27054a3d0c3ea800b1e120f7c1af8f370662095420883bb121226f447188ef03163b841b48f410ec21c84003418b816e019c0c582d08a9f003c79382a51e861f540058f0907be0d7c79b833104aa0d6c1ab835d1dc23c447a0841100ce1c841dd9223050d0a960058f090a9e0a9437b86f10b0721f479f457d8d72095447082808a9f1b042a78f410afa48ba2a7c00f1e4e0d7c79b83771e22104436086c70eb20cc40058f0904aa1d843ad8f191e7e09841ad830911023b84033828711be275c43d854f08920ba479780b1002605f477584092495153e198800b1e1209541bb8f110d82003c793835f1e6e10443b08f1906b63b84033828711be275c482875b1e7e0c24362922907750dde1ab83631a3e3c62152c377054a3d041b18f110e3a1f0c79e42a58e421c5c78882a51e790dde1bb8f3f0afa153c7a0457d86be3cdc198800f1e4e002c784825506ba0d8c1b48f191e223b842be841100ce23b458b82868a9f0ddc79f835f1e6e0cc40078f2700163c2412a854f13ae23ac2be8f1906b60d5c7708f1100ce10441b382868afb095422582f724a9153e1af8f37066215f21bbc35f1e6e0cc40078f2700163c2412a87c51e7a0ddc78c844b0a9e3c441b183611e823b8405b82d111d6275c2bec9b90bd5153e1af8f37001e3c9c3e28f3d11023cbc18c83771e32112c198800b1e120954208828111ba237c4ea89d711a223ac136923105a20f7476b80b1016e3bac77080510a7f058407d437786be3cdc198800f1e4e002c784825506b60d5c1ae8ee11e223d0403384110a9e0d9e4708855139226ec3cd4007850e001c168435f801e3c9c0058f0904aa0d9c788835f06d60de41bb8f211e323d0477082ef0ec2481447688f31392249446a89b5248e0f6c1ee83df1dd63d0c1ff86e90dfa1bc4215cf3b1e7a17bc41a880c87ff003c793800b1e12491c1ef8f4307ba3bac12a826b0066011c4408f3b1e7e2c548f843678662003c793800b1e1209542158f1906ce3cfc37b875d05ee0ffc1ed83dd07be3bac7a1853f076215044e488ed059a000c003826b19c609fa2a0c25511aa2384135800104fd14fe0058f0905ee1bdc12a8e6d1cde49543bf88ed13aa272446888e104d600cc0008047007e0a0c13f8f3b1dae1c5438e840f09c61c342f791f10b063cf428581b70afa06d441a85410a7e07ac01681850fb90d9e797842b1e320cc40058f0904aa4894224923f05de3c841b283671dc23d0405b87610e4248f4168523f9e5e489422f845d089210ac78c8331001e3c9c0058f0904aa0ffc3bf83dd07be27547758f4311a248fc440826aa44b48941ff83db09050ffe2158f1900163c24923920311a23b844ea837d07fe3d02912c2ed090910ae0078f2700163c24130835906e63c847a08721244a23744ea89ad11a210ac17d82fd1dae3cbc79f845b248910ae7a0800f1e4e002c7848255248e0f6c797845b24963cfc37b875b0f0209ac2b380470855492e1898480a48f002c784825504ce09a40198047008600fc37b86fb1e763bac76b8f3f1e8616148f852458ed602fc18a82e8a487491446952418e0e1e4291fc00b1e1239b4737923e91af0324340410584c6235a080c101002e041291fc6fd0dee3cec79f8059115647c22c9c72b0ee2164c14b523b8fbe187a90dc70d10090ffe3b083fea40b1d841a780b70599480e033834904aa480c14186b90d8209a490d89a4a407095446e88df13aa275c46888eb04d21aec4d24ced826201d430f49c58c1a183c90249a5816e0d2416643ff86961c841ff48898d2217d2404c0c519d9003e0078f2e8fa71b043c0418b8d820a1a007c18b0842107c3e983c30892003c40484611e3222244d28f3f138a3b5c18b8488938b002c78482551e6e) (ReplayFast.packedGroup 6 0x3d401851d5825e4752945c5cf0bc54a2606c8218924718cc4915287837a066434692858fda15f2357c6a10d5d4a0e0cd857ca503119c494453d8a2214f293fc87d113948f6347923c8a83067c2a0527d833e085a442c013130e221293dc1bd03c546ae34f84b1235500463528010a4f31a7c25691aa99c7146c671527788ce227a92ec68f24b925be4c9896e914f24cc45349579cde228243ec9dd12ad079e130887c83bf079c2ff81de8d671a8412186b2a4eb20e452784b4a4c71a9493152738cc6194410b52719cde24aa937c5bf0d121a642a9926b113a228c4ee89c112ae263c2ce85fb0d5549b62e78627033e1fb434685e48be317542f8526b81b216e40ab435f8baa0d7a934c49509b5498e3d78862a4bb036410e5259903e1cf441c52578c3e20e43a88524a4ab1a9440e8860a4a7047c1294f3d8c523cf247ac9c111e9492e0cd8216a48f04fc10c51e5920a078a458c68f01b222c48f28214a47f1a9c0eb820b047d3c461018f10a47b036410a52338ab61a02918c1a3006148be45c8218a453067c34687ed0a814896346819b037a15f2911c66d0cde11d2397c6a70e5d199e35086b2841319bc3338208a42b1064906c451240b245448ec9d91239244e4ee89128d67190c35947b58f6a47c24b9c9dd12e618228f8c823104e1b9a7a0c6a10c7e1aba498c9331261277e4ef895d9382257279fc08703c93cf60cd81e29e77204c8da4f278762258a790c6a7098646e23bfc84b0efd3c662ec86808eff12e423a847707961dfa788c199042d3c2604381e09dd718ac2e386aa9113175444448cf9266233a770c8c90832245e4e789169daf2634737c9cf116139b640f881b0dcd398e06c8633010e144473181e51a3f182445689dd12e5338e3d685aa916b22d44624b15908a210c3734a5580a206b40138102949f176442187e293b70d3c8a549bb8d4a211c26188668beb175434a85f4937317542fa45f189ea17c24dad08320ca0d2c82e49998baa17c24c8c993132125ae0c383d0928b080c10b492383c6242610b890588ce22ba481c1fd037a0fc411148ffa386078a362c1bd0d8923ce35284cb0f5e2192477c1d511d7147c30f44b58e8e12d2474c8c513ba1ff649384da8f731ed43dc86e68fef1fdc3fe86e691c7066c2a0c5cf0a812386380880a919b0ec446689631326248246ec3b122c123563d088bb8f4e1b9a45ac9dd131108260eb8238822b082408a82368afb18a42e7857c912b26444c9892e9103173c31481bd033a078c45688af13ba276446289690446194c2f2487d8ed60b9a43dc9dd13b51f763a887d08eff0b7c373472f8976075c8dc472d8ea21f3a008c4bd00211b1e28d854c8d8b1a7c248820504451b0e4b486bf93b225122f5c3b108a116564e7896a8b070ff4244457d8bca078c2a7c96913b222ba2a0c5e5096f25ac4e788bd042d12d640e86a50e7a1b9c42287a110bd121e2ea87fb0eda1b9a234c9931199119e4ec88ba885723144ee892687ff07f48dd83f1842e0eee46289dd11710ee60e591b8876b1a8490643638c5e1aaa135c04704d50d7e34a84f50be50b2e31a81e4850f02fc1b7921483171cbc396861e8023211c007c82910c10036376882f0e69001e1f787db005e1b9a002c00f1e4e002c78482551cda39bc0038f210316001417682ef05fa0bec78c8f3f1dae3cbc130876b248a02fc233846919c20024775804307ba05f4006826d11a2275448183bf0faa49047a1400d9cde39b40038f2100163c2400282fd1e7e0bbc78c8f2f05da09843b5846705f63b5c922846919c21ba43c8400980a2040a002c18b000e3c84198800f1e4e002c7848255050e04f400280091e220d8c79e86f1248e23444ea88e91206265416583bf002200340be88951dd63c641b7836d1e823b8438b81410d923b5c3ad80bf00a23cfc797831301f50b2e00280071e42002c784924711aa27244d888d313ae23ec46889d5136e240c47480091e22062c1af8f370662003c79382550d8a1b0c1658f1906de3d043cd8395093248cc775800500123c44143813d0316001c790833100163c2412a82cb1e320db477081411dae014405f80fb01fa0c542b38f3f0dee1e021c9c2d70dcd0dde4c988b486c7001400482a91e2100160028f110552002c7848f2f050e04f40c580071e420d7c79b833104aa3cf437882a511fa23e44e489d511aa23a41358033000600fc44a8ed71e320c441b0c0bf01f50a9626c8394800b003c793800b1e120f7c7a1818b06be3cdc198825508220a9479e86f10e3a150414089c911ba237c4d889d513ae2344482826b000a011c44083c11e763cfc3628b1507e10a961af8f37000e3c8426c800f1e4e002c78483df1e8620d420883dd1dd60f6c19882a51e761bf42a089c911fa0e52143c0071e420d7c79b84d9050d00260058f09001e3c9c1af8f370822062c1988255248e23444ea88dd120609fc00483b885a322dc46842878316001c790835f1e6e0cc40078f2700163c2412a82871dc20b44788837b06da3d0478c8761059623ac4eb88fb07310b46208839311fa27242be8540850f001c790835f1e6e0cc40078f2700163c2412a82871e2210440338393249a09fa152c70d0b290a1e0c580071e420d7c79b8331001e3c9c0058f09054a0f6c1ee8eeb050e23e447f89d5137a23a449189e3149e)))) (q (q (ReplayFast.packedGroup 6 0x132411c534989d215d29a3c4ab25454d1602a8508a68706f408681e1268339bc988533f817603fa99ec61d04714cee274818f0be54c3e987853aa67319ec2c85337809e02ba27dc6390ff613ec4cc4901910a240299ac57712aa22fa999c06d015d4cc6261932aa65f02bc996c02103594cae4238860a653218442f848b0f26089c2cf88eb92ba232a03ac07511d54c9e0ce857ca64b013c024858ca647162402a850aa643014407d531f85ba11da98ec6e7263715843d185aaa633082c11f5317809602ba98ac02703594c4e024858a8d871b0c2f053119192256c4d5530f8c0a0792986d1f110bd4c2e274858c8b4f1db42d38564a613157c2c5530783820792982c5110b3925ee4bd89a2a607013c28353018aba1a020e9c1d903a54bfe32086aea5fb183435752fb837a07f411052f9815619143ab86c6a5ef277c2cd457389d64a2c2b992f592aa25b2956c68b09d64ab494546bf8a721afc2b952f383a200c2978c67d0b654bbe11b820b099d4bb63868508901b156c2d54807901a1b3c40352eb8c824ac2921cf0724860e72974c5530b394b9e330859ca5cb1bc478352e383a20632970c6c30a754b7e4b98966a5bb293478352d9898a4b628dec68f033646f24bec88512f94b6e3aa8548a5b30a241c352d78d224b5631b86aea5a7016c388827aa5a31d0415f52c18aa6166a948c689259948e602c8508a3ef156c2d651eb8a9e4a2a8dec4eb251625c44468f3c9dd719048e749e383823cf24eec68d259a26344ecce6f1e79275e3bc87c893ab1c0c28249cf8ea2273628d8544936f18ec4db49c98096013c2f949c180e6187a4dfc4ff133126f63838709107218642a249b78d221aba0e9c1d30061121e3fa848693571a6c960447389ba11ca4d2d28f25211506346854092071a7c48148e38d1a238a4cec6a723ed266e2e791ea91031a7c440400784c6001a4cbc6991dd509ae37e826a91df1a9c477499584ae26922c9c2610b25264e12c9238844b1a7c112427f84ae09fa499c25f23790f0612d83c0877b096c1de43bf84b60efa141c25705050a0612b8280859b096416642c984b20b22277c4dd09dd13c626e84f089e71374279426984aa09a2137c25504dd167634d859c8bcb173c2f245e18b9e1782114c69f0451088634f8220844f1a7c11348578d3a215a2d1c69b0b45168634d85a08b371a6c2cd459f8d36167a136c25504d9099e12a8266922324cc488493f932624fa452c993114923064c988c090ff272443f4891939222424bdc9d712f524de4eb893691a7275c469495593822552451c9c1114525064e7894092ef273c4e6490d939e24324bac9d912e925464ec8950924b27744bb418193ba060248dc9dd123515664928558910f24944434987924a26fa4c2c925135524f6492893c8a33261c28c4965930e259244dc9871135224e4c38892930726f44f1497f93aa25fa43bc9d510ed26064ea89b68d93266c364497f932a1b224bec99d0d9125ee4cb86c88ccb26143324979930619924bbc97f0cc925d64c086648c1325e4304494d92fa18224a0c9770c1124fe4bd8608915325d43044559929a156228cc93f0a31221e4a08518830322a40c04013910e004a43fc87f00250a1612b8284a59f0714111c69f04454b3631786ab8d321aaa965c46b05ca1b7417192c9804e0f5a2f8c6390d2a17c2963c1cb047146be34f91aea537191c94d496b84c625aa404c26110110a1e1308286a4130984904521f84c6487a8f9c25f23e547ee13091faa3a31a948e851df8d46477a8e4c2632391471e13091c684f7097413d450589c61412285c4e30a151f8e2ec87e2831b176c0c6429784be0a5a171c26105c51ad635086b48d631a8435845f38baa17ca2fbc5d50bed159627385648a0f138c283450989c614222d6c6a30b591496272852485d7098417542e584c20b92174c26105d10b9e13082e68b5f1a8c2d745ab8d4616aa2d8c6a30b6116ce35185b290cf1a94433485f8d4a217a431c6a510c50f5e13183d687b3098c1ec43d584c60f521e8c26307a10f4e13183d29eeb098c7ba423d8d4e08f211bc6a7046d46e635391b884731a9c11c423b8d4e08ea430c6a510c121963528864a47f12ec91f4a4f9046293a922c26124894876130921ca58b18fc8e751bf8d4e46fa0e4c1c903f54b0e0eb84c5047f1a9c11f52c1844219842ce52bf8fca20e20d9c02103650d8e317869903ca3b5c1b152bd8ab6163a95dc751107108262648208a573070420e5285833a4a1295bc6911e814ad6351851b0c3d4ace48e88c6a45f207447941158d4e0452462c8c513ba48ba35bc6a10c8a1ada4b4c96913b222bc0ef52b18d421ada957c51123c214ec35fc6bf12a14ab63618538a557072c79052a99212077a953c2df0f214a96121872e87731a8412183b8a5471a7c0de8222a5431a340cd8944928f273c4a345e38b9e066c4a291e70bc54a7e44a84daa5034a0426d48c39266230a94ec68d0336077c4828944a537072c12080a903f547563d891d4a4c7132c93149079392241a94ccf1103324a5e45e8e6f03bd4a5641f84a51e4d024e12081cb0d4e0e9c08f8179046e024c04e820723e94a4e35082450d694a4635287ad10be218c30c8829099a048c2d8400f8d4e1324007528f8d4e1eb4090885f0c3216c2946c87d1285475635391d481eb) (q (ReplayFast.packedGroup 6 0x16222a1c5430e06013c28553a78b724e9a2bcc6250af14106176903320820c7c19190111eb600fc97254e18dfe1c1c41c54df80ee5262a6ec5fb0c0a1aac45a8222813b18f404e81a703f5536e7c790bd06024522a6cc2e505d602fc19754d7861a014c08154d582d2162aa69c35d05cd534600d802901f5533e05f9217a42e03f2a66c01901f9532e89390d705de451aa64c77127a1531e86b8fa905f6451aa62d0d505ea3e9aa61d4c529863e1417b8f72a9870be4a6154c59f56436417a9128a6b708ac0618130948b188c9ad4a41948a29020dbc623036d291652283b1148d24463f68910a9870c0485854c1915e119c109535988ce4d62488d26d033e25c448883e6a97f1dc4172500585ee4012a5ec1c1287318bca1c54bb804e06d2a5cc68903324aa2a5bd1a928d603eaa5ac627245124ce02881b484371a3c06f821a843b1cac49942138426194c10e54b38a8a0af42a354b18b3e193e32786aaa95f3ebc4178fa8a95b218c4328827162952ae3aa86c6a95319644a054a78256049c01854a580aa528e05d80fca94302fc07e549f93521cdaa4ec25f04ba0afaa4dc05700b617caa4cc297104e1cac433549789ea4b6a20dc25704b6106aa4ac74129271eac3e7549191962574464869f021a14444a0948f8cb216729a6d34d118d523631a81e2a9171f6ca44c707100952164cc94851371521e1e987e10fbe2182a42c0590359520e336866f08ed52063d7886510c6183c413866d0be626e43868b14a8ff005407e547d83160a5aa3dd1bf28f208fc4ce867d0a4616b2a3cc61b03aa16b4a3bc563006151d62d885af0c3619f411f435f8c720d7aa39c33308a51da63b48564a8e318e42a6546f85ce1dc43b587cca8db0cf4831546b80a201542f952f78f3214442a992f710ad51a61619112a8cf257430454658dfe0afa8fad449047a08ec0ea91f4a8c747c44325461813e0254018540380a6500aa2fc0bb026951763d6855b0f9e16ac3a0874b0c324eca3dac8610f6a218aa03c5c7280d516e3d687cea8b302ac0bc54578e6e51564c288daa8a71d543e754518cf61622a27c70d0dcd5136105823aa897148c08e85aca5b702ac96d5449840e074411c5447927a13ba971c20725c5511619f8856a8871bc492154198fda49b40cf9418a8832ec41d88bb4a87f1cdc045943d912626a2a1dc39d0dee4b7447e543983321a248f2d1e51e2150de05f9435809203f2a19c5530b3d507e06c84eb1eb14d0e9a1941f26a54e1e31f9386a7f707049fd52f383aa4bca106c20d13c150c606c8f5291ff066c31481fd11fd48361d884a3241a4d0aa17c6270c622f0aa16c11f047950ae1979209064950a64a3882f0a71509e34986b4a5071a340e09282a84b07f495154238c6a021c9835343838a4d0aa10c5650d01507e2348918a83b04449ebd3d7045115e634584eb0af14d0e2518f3a91ff071447f92ce92df14449a143e58bca25bc1f2541b949a225aa0cc96f2361504ea09941b2832444aa0dc2ef05f63e12a0cc2f51f1d504e85e94132161505e17782fd2251505617b9148a8270bc47b954118306076a0d9c0150365503e02b940d8e1e09ea5e8c62d17a1502e0de88ff2545502602c925aa80f021c1b15343810e4d0a5e8c6270c6a2f42a02c6850bc92f4e5e9862f1c9d500e385832104f5135e35386a509ad50060e081e2a7ff13ac94553fd8fda2cc29fdc1bd19414fe605b833705914fde18a81e6a7eb0b4c23b53f385b61b9a4b7c96f121d4a560e092058762129440c9295240a106291ad23511f54fc67a38edb02963f229e4d3c90a894fbe3d78864a7db06640f153eb8f5a20329f3c1bd27ce4d1a9f4c8c1124106de45a93be836306dc00c81b0a7cf276446453e58c8a1d442a253e389ee1e242c453e187960f0c40553df924a22e22b9c6250ae54f764f191c327354f6e02980fa933f04bc2d94083933e020c00953d98f621f3a9ebc8eb0b414f5633586aea7a71d543e853d1817e0b9a9e7c91311594f363d885aea797235442f53c9809e496a9e3c7af23a14f164c28012a787033c9e0c4e90b154efe34286aaa77b1eb42d553bb8c1a16aa9dcc4eb23054ede30e823ea76b12b40858226a7672c5442f53b1840a46ae25382248afb06f40ce81e30afa22b43298f1b23554ebe029827aa75b1c1c9d5c7650dcd4ea64238474a6a304349a8859ea74f04340aa53a5821a08829a3c205268d24f649e88da8f6f1edc3d986e6a7471c2428453a1902620ca9cfc4eb033e266a9cec643239d4e4e42f88610f26122c9c985a0a73707f48d5539983fa088a9cbc5250c3d4e5608693048af3178497a8578a72725844678224a72322e478d887d26af4d5c110538f928614e27dac4eb1f694e3678d8224a7171b5c40253898e1a14129c3c7550a994e163ec8804a70702ec07d5381908e219a9bfc51b0b55026604c81cd03f54df632f8576a6f707f410b53798aa624929bbc81b0fc54dd633e858ea6e70154386850aa6e31444960536f823a00c29b6c50b0e12163a9b5c23f26d304940948030926701dc499536782be16b29b2c8b50d554d8e40e885ea6c30f2c3f1474f8e9e1b9a9afc71124b54d761d687d0931f25744c7535b8bca1cec9acc98b0d554d5e302859ca6ab13a42a553538946081496753518cc208829a7c63f25614d362338214a697) (ReplayFast.packedGroup 6 0x18fc28d85468a1b139428655ef8b86056aaf6c18f0e9d4f2628d863f2792563aaf5c7090dfe1512af4c4eb1bc9579e41484c710cd579641484c727dd578e1d287b10f9557867918156abbf42844ea90a2938b1eb44e286aeabbb20a442f55db92ea231aaecc3a32baf1d543e555d58aa62882aa4c4792a9211da696c49b092e34b203fc52300fd574e055854caba325744b652c18aa621f449286012581573e3d685aeab9b1b4c372880483b3008414781d9243e10c29c5c6cb2715572e36886e31009572614b85210e5616ca415c6d90dc620acac4556f8dc61b7c273956eab8f02ecae2c06d02614d7e02d935eab87255c0ac445784b2096c22b55c186e24822adfc0572b5156f605d8130ab77061c1eb55b98022379aadbc0cb05d521e628f8878ab6b1dac17455b384ba098419255b1830e0fb41ea55af8d9a1b7440155ad90522192ad5c799021e50caad4c70b04f54dbe05f80fe823304649b755a78b724ca2ad2cf1b26f5568e3838802a61b1eb498655a18f62048c2d7559f8d46146c43c549f85a60e02a2dc711275d146628c949ea61b09aca2d867b0ac21d24986559d894e54f2acdcdb7010e2ce295ac8250dca4ad2accc5e109d24b6aa04c70928114ad628d92b519ca074aacbc10b044956561618452aa37125c2488da6945f546c5178caeab27288cac8c015002e04c2ac7c63f0d8d56362a9810d04424df6475859ca38719449be42cb892206f4a9e91c30595562e3a0874b16290e7e6bc87ed1c250b561cf828903a60b541bf558989ca175c30f558781da03cc01841c98c7a068c0e45585a28645342ef9020a30340bc8bb85df230132968be91770ad645e2517c4911949288e2a685470e06496a510c5cf0d1625d250aca21144600c2361ca17142a00c2048c6c30a71023e0478001012128b65168a2f0061560e51e8a3f0061560625f944ca37312fc8dc557f9052208c1ea4c3b8926123461d55758c1a1ac2a8fc6b10c1a18442d695198cfa08da9ffc68b27fd32962468493194933be1808ceea41b081490652898d1e4a229f6c1c127d9169e33585a6a55b189495649bd8dfe26f29d0c635274153ae24c9518a82b12cca8f4a4585e253aa342c68514894ed6177941497a72f445e9537b838a4ed2983c635260d221e344937a8303174c0c0455989c2156226fc4df110d146626f8518a9af1a94aba442f80f610baa69c77129a550be05f94d6a69718d4a174ce383ae4d2a135c6a519c5095612a826a8b270dbc2c9474f8c6e1d3aa07c40b281d51de2d885af0a4651daabec82710462c5446a886290f3175443c557b8d02169e06385a6aaf3082c11b54e98aa653a2abbcaa310de2b7aabac5d709ca192440e861eaae718dc3488998aae3138c37186d10c7a17cc4cc81a9100955be4268680957f18943188abea98b5314892556d88da1a022bcc5c30af146ce32384e309ca1d548d94f5981b23d620e7c829039d2ac68a18fe7066e448a554cab10b6e17045544ab1956216ec553556b89c6139405486470a8d55a62da93b8a77b139c27293bca7cb138c27293e4aacf080c47155658c7617caab1c6490bae139441081cf839e187aab0d29123c63c42aafc19d0332288a0dbc1b7044555760cf868d07fd3fee7fd83df1fe9551694092a0a9db2ae455784eb1591339608c85630b592c663c987330f911d3e34885f2889f1304995444d889e198c22647458e8a1d3a471c62911c52c4e5898ce502162c62589c111021a2c4a75ec0c50ee253b2756cebd2a8a3ab2aadc015003e03fa932c0550e124992aacc5c31be9555e3d587a50dcd555600a80170275554e5308a630dcd554670c87991c11553e0878cd0a7ef02fc9fb554d84c6098423c554b8fc61b9a3bbc7770dcd1f4e03387d29e27095c789554987861352aa3c3e908f555161778e98aa87059c1b28136aa831f541df427784ee236aa9fcd1910da3472a9ec205254554ee053824c811323644498088aa73022ca9bc89311b153ce17894f29a0715c4681553590d231e2a99c1f1049954c665b84eb19615456a8a8cbeaa5f12ac6cd552d87d210c2a95c75d059954a64a3853caa4f21a46b0552587d611d26e9c4b31ba5548e6a0810d164554863ad8780aa3f127c2588d2aaa3b0184045551b893e12642498c9aaa3312c42528ca6aa2f0194a7e55158946374a142c0650509544e4378e5caa2314dc39b4b2ba44e2caaa87c43309a9543621384d4aa171d8416655098e2e1cdaa83c5ef28115416033835329f9540e643849f1a5553fe35294ff2a06541469d849b1ba55416a8194ff093e12cc69a5503a9fe1a943538caf1912540624e8ca6a9ff1a9435394ff2a0212a42498c8aaa031a94a7f86a71922123c65f54ff895612446a4c4a71a9153f639082828f0f1e1c37354fb818a471a9dfc623277d53e644888fca4431cdc20bc98511cd105620b86070829038e062836d05cd010602084ef2442038aa7bc0391e0d53d63b58309101133be37b94f119de1e02a79c0b529dd53c601f8f06a9df1d8419c8397246a0b32926c067249953b61ba82e6a49b1c743e9c33d072e493414146b98d721f4aa75c0b506660b32a74c5110b761672559cab5156600c2a73c12f247d10be30e885f10c21cac1bc842f052d53963ed83d4a94701240ae94a2a9c71ea429085aa89ff1a542ad878909fe))) (q (ReplayFast.packedGroup 6 0x44424d822529ba4df20e6c1cd0482046c11b40a98152191c34a84f506be58742a381a30a1a03bc9845705883e0f42b81c51d0a953dd6014801b01fd0fde1fb8f74ae030084013813483130f444b5818903f553e6a7c808eaa6f54dc12a56ff8d1e38f2b7ec0c505d55bee316868926b2221a91bc4c304164cac8e8861d1d7a08fa140c2c9246e0a02b32c5132cc9299ea6b8a66adf3031417156f78bb617540da56f58fb60f4aa88c6eb0e3a544246fc6ef1e2613bc49b88deade749b40cf89712de3230c10956a780da02bc00b8134a9b7536cb5354df848a4d3aa4cd49929be075411f56ef8ee60ba2b76c11f247d5bae2d585af0a4604c2b74c0b301c95b9e033833d0505536eb7394db05f63eaab73c30105fa3e3ab53d0d92d4e536a9cbc18b272d5b9640c841cadc71dcc17256e18332240ab6fc5530b72043c2cf96dda4fe49aab6dc18503595b662ea85d910150e8608f83a1047e05d48df81d52b0d5b5e4148866a7ff04849ff82450cd619bc2d696d58c3608da4efc65d0451198e11382250c0a181c33086630b46277c42b56d3908e217ab68c0350dd615c4b67c53509dd5b3623591c6ad970c3cad456c987a20f4c01095b78dae0a5aa8fc2030a811dd63ba82e6aa37066c481474d840a124411247438e9a1d0c58a54b19c2621b472b535190fa3c6c9a85405919652c44ae85fb0b4126fe3fd863b137d28bea8d8a2ea7ff0914a8f45a78cfa169a4dec64513794d863119404938f20949b0442d8c4a4ffa1b5c7752b6d0416216836b08d604144e382eaa4af496492b54b78baa52daa48c5bd29214bde2da92f6a8f30744a3c51bd8c5246f22bec6290af94e7e312939ea55f16d49574473807611ca1fac3f52d8f1f6c4054d53821a042c6a956c5892e126c6974dc3892e127c6e156c388ea11e41b884d4ac970434b25859ead83211c9b156bf8a1e168ab5ec861091604342df86530bfe17ec994866127ad5aee3a1851d0a895ae60888652ad6f19143a8964310715ad610e82bead6721b457156b19bf221b471956af9c2e21b472f56ad8f121f42b55c35f1c5d193e2df810d0c56265c28889890c9e21f44d5538189824e02b54c7af26c55a9e17f8f72ad4b015c13d56a38e0e202ab50cf4f02963f82b4fc5db0bb20f52b16d62d0fe15a7640e875310715a56088969485bb0b74066569b8c7617d2b4cc7510a914b9e43e8f1b021a089c112860525cd5a5e0de8226abf7042cafd56938e925a4a9b7c05326dd5a5624d82269b37129c6cd56938e7e1b9ab48c49b1a715a3e3d69684ad1b1e342c7568b8722055ab44cb410b7e37c28cbd197225a0bcc8a656878b8e16ec5a2548d837a523214ac29507015a162ad85ae89ff1754351855b29c613fa919c6a32465140628085f2ad07041c9e656818d46156ca7191cd0f121e0c78c567f8ab64f32b3ec11116b559ee39b84ef2cf324dc4d15351821a4d4430285a0a35708148d556778ab64dfa327c8cb1e3625744c4864f0b3957e635194e31e31194e42f88610f26122ca5882250ca61984355898f0b3d13fe27f95f889ef156ca7186a30a364c6c78c878909ee473278cc6e710963c629abc553021a4d5aa58c8cb1e3625744c494b0aceb1d242a251ab821646aa135c55b04d559ce0b687d0ace314842d8566f87920632b36c0590a8d59ae52788d4a63f068498f80308bcb066c2f25669803600b40d65667aafa2182b32c51512f934f62e08d3cacc71c2492d566185ee41a2134c6f704d1597e3f68880ac4b125cb1249878c1a16b2473c98711cd59762f992ed1371596e0e28497044d587632381a72c395966131825f0861546e24f951aacaf07f40cc940aa8b30eb4a2c5655985e0674639447184c60984238565382461ec42d856518f1a0eac197564fa896068229dc5110b6a14eab26c7090e0e266229cc5390bed592e4b088cf04415926482927aac7f58fc0f256478cda5916430885f0f5e1332b21c6190c1e574e3aa95d2ac83033cb1fc08102f54d262a99348ac7b029c1d6817aa38b06f48e28220a5674acc229563b80da00c2b1cc1bd038a2ec2b1bc0d909d6266ab1ac03904d958ce29191d8ac6331c462d84eb18c557a66ec95e91bb958be5ae8b5309d62d629b6d36d0b1558b64bf89c2ac571a3c06f8218ac5335540868b26abc357841125627871e0562b06c47d2c19589624d8d28ac47035c10c5621a352159262bcc570b6a319a605c49b092e302ab0fc07702610e1e275838726e151aea3580fcac3b13f44e4946b29360172b0dc9c50f5a19ac33685ab0c32217a9b8c5b526e14c5e0d99316ac3313d42a455758d2655d440656178936125c69855e78f5e579a9c6d38d124d486e2f9921b137157b627495eca72304342a9939104314d562879354ac2b492430f561391862582b08c88b125d583e31387ed2ba158361699482aba307f42a052e98b6e4ba2a97c4b12a5d0e1eae88386ac1713ac1c355f58aa657d21c3c6270d161782144c4b905120e941c35609815a52aab01d6031b214dbe186936eac0f1c2428256058a36288ab01c7ed1ca12e660868b98ac030a2415f55ff8eea1592afec5b923c157ee1c78156abf3212c340453989d214e235fc5110d7d57de27480812be157d62dc859ca72b170c2a99394abe7185442f44238846187a9e3c4c1278d222631b8888abe3) (q (ReplayFast.packedGroup 6 0x4e0a162c2ed20963d8c7e4804d2fa9060637a800905f21d741798259200a0bb41628349069606041428737134624dc27785670ad641f41578f5d1f8a01240b5933e850b0bb47778ef51d9a3b6c0c9c0530a7d060637a84dd00ca3d844d089a31352292c4bf8877126e224c14285d128da5b3c278808d011607041db88150ad218a40c98157113a228c43e81810b3e195c28c86089ec31bd439b4ef380120bcc80286f3a09e0ab483b44638e3a14d437a92211e250026834907520d61bd480290490ef20bb41fc82b3055a0ad47798f6d20de1bcc7b097db13463fdc0298008808b01142315075a00a412402d82ed0e2241d413d4009926e002283ac3f920d1002601d853509e25b3c2ee8567036a009c00446f385da401482487791eda3d840299069080e41d437997d9127626a4bed57dd8e0a4ebabedc29b056a416c837871d0a6a1cdabecc03705da401482487791eda3d840299069080e41d437984630a6a0ad483757d582ba4e0aaa0c0af214f007c07d5067a35203ea802c2ed0ef2598417b97d5200a160c85383e32e1a234445b954107d2419c0be97d788921212aa0c779059e59820bec17d2a815f5617687792cc20fec244453f817614fa853d07505ee429a802d0051fed5986b309092afa71c74bb457d1809e4e8abe7c61910715f362b6814d169d5f2e41c882110360f52be4d06905ea413abe3c6dd10155f16be28b5901be2c22be2c0d701b6318a840c2f120d1419683890651ec60bd4825907705da0fe4244507185da0402203c40728193db67b682ff05f241927b6d07105e242027b0cf631eda0bcc7b057c3a6d22672be0c2450e5d5efe0d48888af7b49c426d577b89220814bbd57bb8c7e4f549bf493d8dfa13c4042c93d04a9020e0428082af4b5e9421657b999c619fc00757b784a6093c0e5931891ff125c47f57b58d1a066c2488902af67021c2de8154af634bcc30f57af892223a49a957ad8a2216f42d05275903a49d26c7c86d10d6363abd5c8691aed5ea625f83b8af4f0e2c26d528b83364a2abd2c9672f4721f49b857a1903a4caabcfc1bd23795e761058680af371d1441c45e58d1a1792bccc199252f4a5c10953a781b24d5c44e93a6ad371ffcb4d5797897e4c62bcac049015e5e4e00f80fc842b1a340cd8214af231d5cbb6578f8b7a4c12bc6c68f01b257f2bc5c81d26614f7e34e868d0b9e080c950883f27bd5e2678d9398af0f091c82c578589660892afdd28104313c8eacb8f232bf54e460fe80d90b724e42bc1d35711715e061619068aeff46ac2e29364aefb1fd43fd87b8ab2f126cacb442b89b610ac362577b833a502abbcc76f0ac95dde08f9580914b229449757758e0620e2bb9c6cb0e4a202c41c57718fb21a024ecc9d911795dbe30c8546aedb19142a656cf8dde5b3a4cac20b108e130c23b46c19496489c79c86c113295dae893910306923faabb4c283082e1cd2b6ec5532dba167276ac03b1da95d9e34a84f50b115d96265812f10ce19ec33f85b30c3608fabb1c5c1277d52a6465895d11921a7c28881112952168abb0d21d0ed6235c174575f89164fbc9958c86817b02f407e575d892e12446d1575b84c6098423d5759839608dababc813038a128c318810d040a52441145625818e04d264dcf63027e3bd21ecc6dd07b1321eb1297571936123c6435757891a125464441cf8d4a073ab12c4912c495886b108680aeab0be485753fd96c64ff45ae439f873e385ab1ac6fb2c695d4e12f8261070534ae69a8c8b094634aaba8c7ad26c55d3e34186aeae9b1ccc41c574b83824fb40cc88ad115e25cc233865d0c9a085aba4c5cf2542230c4a6574780225b8ca5f885ea82f1364845498fa6e218ac343898ea76b5d1ca0b93b522255d1e85e90d905e642c2ba2c62903fa067ca055743877649f2ba0c7a326fd49f6346927cae7f16a409b573d84824aaab9dc649103a072c35382430cce19a4336866f0c3e4d8c9248236ae73090c82c57378d120ffaaa1c2332a855cd60fc81ed0c3d5cce2888635129a22342865731809606d2a0ec51128395cbe4ef859cae5b080caca572b922e46da4c7c98f0d55277e34f895b12c2250446789dea79f3cec9e793eca6034c0437357298cda1abab93c49509b610ac113572587121f3a9dbd3b710cd185e30b85db0cee08fc2c4858f00aa4da28f2c19923c95c8e320881d10715c8647492ceae3f1e24373565d93925972b8ec19d12d15c6e0eb92538472494c11f5719908e1202b8bc81d10c91dde2eb85d90cee19e43bb55598e06142aa36c56b0a6613ba82cc6432561365e1ee83e120b1364e3c6858c9af7365c6bd886f1b251df6299856b09de24ec4d9877ca5df55dc56a50839ac2357c4378d469fa34bbc26a4fc79f8e420ca368fd09f8f3f1c1a2835320b93f1e7e4833f1f8d2d1eaac8b46a19745a480690dd07c2432a8b4d16920520f7c81b516987c60f748b4571582863d8ab89d7130086011c8185713a01a011486957118fae1f7c206570f8faa0ef2b86c6fb07c6010c1365537807654dc04554a5a94a528c2a3570b83ae5b5cb84c67f047d5c1e26587bb025e51d2113c111038a089a9d9c7ad23e24eca79fc2470ccd14363198f3e8137191c28680310136151ab0ec6870b8a4b32a6ec7b10f994df6036945e92d325a4216535790fa3c6c0fe9356a613) (ReplayFast.packedGroup 6 0x300612292ea97ff43c47ef834922252ff630f9249047d2e4e33692fe9723121c41c4b8f89d64aba5c6c0590a0d2e2e12392ea9627229426d4a5583821432529c1992861294631793ec89ff1a5427f446988d24d4a524c91f122e1052520c68f01b22312329d38d09b5120625984ba858b1a2494c42a38546194c1628433087210ec6808481190629040eb800f2b5a20a400895e50cda19fcb8c88430f5a4a4c11f92d72e02201c0d883d708620a6c8658cf289030b14680843b090229065208d1c89030a8c32982c5086610e421d8d012b5a20a400895e50f261eb4430848119ce19b424d8f411492126c5c88cfd14a629446878d09037a0814165958b283a14dc8bd4a49971e4b5c6018d11082f1a34a8d42c5858a11146808417148321ac68d4417858a194c1518417077233e46418d1d0546474421f865309120ee432193c70f5a290412392b09483340424b82a3026e2c4c7f2456f8ade33ba23fc68f2721105e15182c5087e340423f8c0119f10b1667c82c508820a8c3298d011492295423f841717fa2ffc58e8c06882f0b1422082a30ca634045248a5508fe19045c99717103a521c4308843148206c420b902f171a2e2c0cd8cf0882f34043298495082e339a5c6d02f22c206641d88b8c972733d467f848d076245844b58b93033240ba600cd1d19fa33cc58ed48711bb123446e4a55af423472524ccf319f2340424c8c050c82473c2448b911a1a0664347908b120640bc6418a55048a3e8c06c8b1c948f18a4bbd4a43810e5c72520cd01148e1204246916114820ec45218c00948f29245238c01ad3a1fec46a42c59a360b1468e886b1a010b1632982a31a02111c67c8b91180a0b1458e83ad25ae31f463f8245090a505c83b42c583820b144f1850d18010b1645688af1e36119c8dd8c8318fe33f495082c498ff211c10592372a8e26523aec90528011bce4f189052541194e329875d1a01194e2208cf30882194c151843b103a4caca4384811a025c5c3d78ce719f233f424a88dc8ca754fc68044bb83fa502a151c6530546340477784bb087e10cc379886b180a31fc1628b9119f234744f184c3115e33f423392a098ff340496b8c7d972233e464188ff1a2531ee34d97329637021cae1850c8de734042458cf7171e300c0e086f3071e2c6c96b8d1118f623fc6404c7ba5ae344412294df284e341c8de8d0a8de71bcc96b8d108de70704bde8f3c89773bbc32984bb088e1bcc1514be38c625242379cd01091633cc67c86f32e72320a379cc052aba07f46899721076a0e3c1238b1c897b0e3cb9044bb9dde340432984391a3621ac5c892d70c6a122c25d8cf11a2a12f42648cfb18fe0814379940a8977340425d8cf5097a13246758c7b2f6a2ff225dc63509161fb4b2f8be3190a12ec67f951f180d2f8e25e84c918fa547c5f14ef18f325e92777cd010ca61d7276bc4db112a4efa68cd27d1172119c489891b12521054226833309b51d7668c886f1a35194e15183310916110421d84451a022e443ae953f103a33cc67c8d190c5e3b5c2668c83108e5b4c3c987ad1a1e044411396bd0ca6232458e85b70b7639bc6868d0924f6525c3794ed7887633e40e0844119e6130c67e9439180925fe2fe92148ebb2e44680848b12fe33cc67c8d1d180a06643ae86330c52300668492b71a2527161c7810f0a225b724bfc641172233e4b4e87e5180a4a0c162495f8fea235243bd61109b520561c7810f2db91df64e287ad0cda4d8a3aec81903824fb4388c8ad115e39bc489887b08ce24acb729273288a136a379c19d033230022b4ced7280114fe34386aa8a3307f4a0e44f1871e1e64b6f446383325cda151cce7054610fc22284391a02346c6798cf910d634749e384cb19fa4d0c64142a38546110421d8d01172233cc67c81c108c634742788c83097e33f49028c0489e321b468c92d71a2623fc602446399f233cc24584cb098220746418cfd26a608141d888c7123a114441d9644882f20743208753074a473c3d793630f921d9ca708790876f149cb03956885472e4468d8d0110de21ac68c8d1d278e132c67e8c8305460b1696b8d1285475ed4602429d80c214d4045943d0e710a6622c83e907a50a16b758136830316b43de41618e064d12004c18100120be4179900505da1bcc0b0895f07f24ebc38891dc82c30a148258f5d20a64154162816100aa1bac14c829c82c31bac0b5816120aa3bbc7e282998a6e0a6438e8737082e3ce2142c28520960aec82b428587f20ab483d945b1ec5060600482f905e640141768ef303020a1415183f9055a3d8cbee907e854700ec37a875d0efa4152142c00905e64014142418180120bcc80281810a6a0a1615182ad05090a8e162904a853b4e0c7e24181801240140c0803b053a0a8c162c2b91ddd0a8e156829d85e6412c142c2b31de9060600482f3200a060438e82a3055a40140c0871d0531060600482f3200a0a140c0829d0547412c14d905c853b0ab4802828503020a661509046850b0a1437a800905f240141768f391ec2268c4d48937112613bc2b3829d05460184045813d058a0a640808f5c858b04047af429d80120bcc802904b20ba419414e813d2a3a3bd2151c2a31de20a6477742a385460abc82342858dea48820c0c18108c6002417c82f3200a0bb414282c5055e3d747e2804902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x444bc2541d8d2a55928d9c2d30982211c35284e70dc6175c01786812c1a46ca9a8d35115ca4e4640e844ea6a32b949c893510d52175c27286a5103a5cd4126539180564d44012813b157a546c51f8fcf0222298a9a8d78b15cb2a8c4368ae4945b06645168a6c84431a240fe85bf021a50149a88220a3670f5423d4abf8d12492a505d431054506deaa38abf154606dc55e886f14525074ab78a0b283a55bc8d9868d003a00bc015802528b655ac559973913ee2adc9c89582a8b755bc50751b3941646cc95b8a08a367516c5634a0ba366282aab7d56f158e4adc56a556f99ea0704540541daade21bc27184e5145255c4352882915aa18fc7a09589283a151c34881b90102283c67a82cb147155c65648ad790d62b5aab7c5d709ca191c0e7951ca85b09040e5942caac3191c0e75547836e2b7aa93c10d0ca550b6265942ca9370904a164abf954606dc55e949b155a2afc5144a25944a21ac5154abf957e549a9dfc11f2eb12afe96b9787157e283c56397b5156e4efc51f4abfa5ae2afcbc38a0f25ae2b1c347953f89d6178aa93d52725ae080c4fb9289117e255456384eb2f19549e5598ab6a553021c954551d90d62b9299ac5530b6a1a3cb1580df2669535e2479594a98703dc6c9549b836e4bbaa43c3ab0545503e3c69766a77f1a4c9495365848a0ed28d7c74f281e55ca7b4c6a9049939c6264970a9593138c272863f29652ace271801d09ce00ac34991cf258a18dc9b685890f1a03ea533c4c9001e075cb844a5fad72297a51dca0f010e2ab2516c4e3031e066ca438ac89443262429f49fba9860a8a486d36527311b0e00e802f00560094ac1421195aa1a2451441e9848628b20dbcaa30d86283c0f481b70d42558c54041e9957a1b0c10881e9036e283c4868eeb156d24362078205089246bc4fd883b121a2074b2249fb97164f942a982050d36231c4658a21155a257451493950d1e2d74271874f0d22063c79f83ff13d106de0db8ad4842306dc3618abd04222b545148949048624344fd8c0113ed27ee101801d005627ec55b8a2d8d26199a4fdc13d0d36159c2a9868f2512036407e88b91ce224924f5c0d91ed1243641f8ae48423282c6008eeb27ca320c4fc89e5140e28145048203251213ac45f89552f1907a655e81b714761b0c4fd802f003a009401586a12ac628b4416844909c6175c77593e5171628dc51a89eb0422284c34780d90406086445e88bf121a2554bc684eb14721d3cab983b50d22063c0d487e503d255bc8d88a66836f2acc51f8ab3277e1244102886d2a3606dca4d8ae4836f06dc0dc81c529ae10f4541549ba9ae06e427285d70c92073c40e84910892138cb228ac70cda5594514818f1a154efe3618a0e956721b457286c3141e25260e594d68d872af4a4d86c315aa526c4a48a29037221b455992a108ce262c9df951b957a16eca89d3e515592ace3538ae5103a562431d8ac6929328a455e949b0d862b54317868923ca252250fc4672c5525262208a6a8d87077464186412852300477593e50a761b0c55586f314e51b0e4a481c10d85252653b89ed268229d2361c203003a00bc015802519ea2d745599289120a143229dc01d005e00ac01286c3142a27a450f8a1d038218a4286808709d622cc4a4853a990b138c00e802f0c761a54642899893e73bac4f9549b83ba28fca4d8c8314525ed4563549b8d8a3c6c4c48491037a2af456a862f0a7e2adc51497b50d12342c56396e1031e5a6c535453f8b6e14faa46c1dd291a320c5149005158d52364368ad49907138c00e802f0e9e320cab9527b83fa242493d54878c761ffc2fb547f871e136aa2dc6912ae1511635086412b1150c6b30904ea8532084a0ec6a703ae5622a0bc6790ce6187a071c76b01c5355e0868d56a7af1a24ab053ada75a5abc72d53adaa26386a3cec78b0f390116376853500890fd638783f49d9b050476653a7817651fca2f53979822304c2758c16a51b144427585530a764a342ce538d92aa15d29a0c2030c6613ac06c932f8336266a98ecd5f2a4e359297bc3ad25c31d4c3e8529992ba4dc291ec12f2cfd48862f2928b0df258b2902c4c903ae494c33f95e6a3bb4d7c15f51b981024e1a8dac1c1236946de0e58241237141fe3ff8888a0f716e49d35075839646e2837c68d0c664b84945506b903212bc97b5065a922250432e93a4a0bb067493d49758d1e07f434e85530b7256349d2964b0c02231c4288974a0a707f4bc1923c9e1318cc7845005893e105a7b6c49b082d3d8e26495ac9ec3036494b4f5f92e6259cb054f39821a16f428881bd26821432779c1c527ad3bbea4d940c9a2b204c68a965a9a3b085c482948c9a371a3492548c58d1e03640fe88c5235d34560e294909a27008c01481332ea534467ef8d0f846604da686c61910364c72217c42f24a24e5a048c62509d616d428880908d0b067c3424d0b83fa221c1dd822287ef1f6c1fb4d098fa24eb43e74d07920a078267fc913236d33f6025932e99f702ec8d34cf98d1207f49b2927899ef50a44ad4cf593b24a82679c82307a533c601d96ce99df0364af04ceb8e661f949d04ce78e925ab2642c5f319071ffc0d64c81804a00bc0ed958898fb021c288810f0b7a056493f85a0844f12b41134221844226242ff86aa980f5c9426d4c05874e1f3a601d6470d5d) (ReplayFast.packedGroup 6 0x9251bc38f071a340251ac02524ad28c62ec92b4945b18d4a054a2b8d364b02510c5b92b1915ce3458572943303dcb284405893e54ba02bc40500ae06b250bc04709e528560fb82be9423135c14b807b24a12436344890c941301249c14a079756066c61749c79092271a502d4db14070cbc15149ff8de2010ca2b826693fb1bf4a23825493f30154932858528e24e8a4f9c6f71e0d02de19b80b72a55140634a850093e30bf415149ef8ed649024f6c6cd2f8d00ae1308017005603148fa49e58dee53da4ddc37529f526ae4d590630672416a4d5c33f066641ca4c7cf210c3a26ea4bfc7bb0396132c0979765047e186497841b78762128c10281c52dc212ec328897e804b06dc41695770049100e088849b044900960db8025145207f44c78ad5141e06f42018ac709c71a340cd89091e79100e41684e30805263e56a8abd036e009451489ef0c8607f42eb84e52f0e2a8ca8e89f7278e073c8e7810d2c2e298c55b896f871e16e467746d98c4e173c34d85111ebd15a62de896e8773190c1244211838a154c08885110c6216d4b97402593de084456a8a3f077206dc41684e3004a1cbc12286d9080718dc3a79573080615a236ccabd15662b2450789f714522b1c55b8aad147616e428884eb20dd00960db8a3f004a1b6430892b08dbf187499846d98c3a08c4551932b2a39009651f820b0056009436c84c3108e3c8498c8245026a47448d98375132a11ec1f484888db32a8ca8e81b6877328fc35381b7105a072c4f783b90db2190c952882a8db30ee410881b715ae2a6a1dcca3f13de084426183b915a9193e40981c112e5102e4cc840b0be515a6271801d005e06b4ae585f68a33072ca4d4289af6e5132125c4c30416113c30e925282ab02040aa4211836e20b4abb41b784221b0c5518adf08762b7c1448211036e2af41258a6f1dd64f9453a8a730b6a15a4541881d2ebe5b4c9e394450f26295c0dc8519142d15a67758a7527ca29cc327856913d9193e5c5948d13f915a624f810d272a25844678a170a7707f4112424b85122b7c55e8a292376232c4ae824b13ee2e2c6418a0f11fe2b1a125d3e51dd62adc9ca8aac8423084456a856915be06dc55e801d005e1904a14824b0486320c0d786df0c9e263c3209429036e2af400e802b004a3bac9f280fd0a7626acbc5922f151a1b6409a8a590336043c7a249ab89c62ae4a768a2d1eb1263e508978b13fd193e320942904861b7c641864f13f2282477593e50d1a281c50280d909d6189451d92ae8c9f320c3209429131e3bac327498f8c8250a436f801d005e320c0d784e30056263c53b8eeb27ca066c07e8a75283e29ca4c7c64128521b7c0e0881919061a6c00e802b004a3bac9f280fd015e263c55a8e631555263e0e088190d36173c3148f3d115a25cc2888aac8dbf320c4f68b5d13ca27a44f981c127ca46f44f8424b8ad2092c56f46d994320364545424b836e2a443209429157a092c5408a0f1dd64f9477681c1076a2adc55686d9237a2b1a36cc6930d2227e4327d3e50a7515a656f8c010513084456a42218d260914776421195be2af4271801d0dbe00bc36c821104420a24353864f0d0e16dc4d589ef27ca5e2c557862b14061ef42b49429086e558c31d8a6d035a2844a76955f207d15a634385b72f164f94557862b14061b640128a83052e263c12086ab142215a4515498faf161a1c2db93e5155e18ac5018a650dbe00ac4c786ab131221f4a748107069e0d4c7e3905b07560b9a501d1b72dda28445418a2b259a15a651685689357213c572464f836e2a2c51c978b15710a2651f8abd036e2b7c10893e51552285434d8a912d820a243278a93152a2a9453885110c56071425888190a7e262478d89730cba4b3a327c21115be4f94554886d15722abc54186870c561aac4c48f1b237628aa144d6c127ca280c31781bd0c9e21b455c8aaf0a7e14444c48f1b10fa5a544d5828914c9193e0de862f15262a5455285110a7e193c4c48a5d1e3621f44d58289820e0a22501ca21087a280a510d6c110da10f45084a15a7ca2aa40db8abd0f26288450a8a37131e28d250ad3e514622a9c3158aa9036e2af450a8a3990da2a5250acab9142a20744238a5e94634f945548abd0f26263ca894a2195162a2450ec62b26e2284e43e8a2084432b7c0db89f7142628743c98abd044228fa50eca912d822b9250aca8b27222ae2509cadf15ca5e2c4f7c1b7152125261c796de8497072c01580250495193e088879909665014331421195be25244fb8adf088a0842110c2211451092e83a81352af108465078adf0c9e25244f7824b0d520844129872e84232af464289ef04962a0431785bf0d520844355898d1cde262434d801d005e00ac01281c11426285450e85cf0a225e2c4b988191455284e317940103362b1a327d3e515bd092e4a486a9157a084464293e50c5e16fc35589891e36007401781af0d52092c01280af142606f49d2864f03fa2872509ca35142628e40438a3093df25240db93e5151228644f786a9003a00bc0128527088a27fc64280af04a6021c0d78a8d1463066c7714949a6a206dc4a489ff157a00740178a19190a06bc546819b09c64f94a618a89090a16ec8194949a6a21aa40db8abd2ad62a2431585bb1432084454386ab13123c6c21e8a6f237628c44a48ae4a8b7)) (q (ReplayFast.packedGroup 6 0xf4c61c848d0762458442d916713522fe42658c1b210e321624683b122c208cc7f18345069e136c22689b39236249a4d4c84718820ec4246883b040a1144234c46912411ff642384830cda579460d89b318ee321497f88471882123c3fe885b211610f412647fd9076211c620848f17f208143fe8107044a231c48e8453087a093484a83390ca51ff65fc88471882123c4d4885b087a2de4126959d1f9a425478d83450ff926a64238c41091e19fc33d89a92b9e31aa642c8471882579460d848f0992120c422867f03ae08fcb7e912105860a8c67189b318ee289c51488432b5a321425a88d5087a1e2c129967302ce0caa642c24325ae2de40d88c7113e3067481749b3908e3104af28c1b091e120c33f866d10de31d47a0961b18b631ac4d989f10992338c121929316f22c24b5380871e5527c65fc81371e7e2de496b965f18e126ce4238c41091e19fc41d89a90992216c5fc820502223fbc2138fdb27620d2c95949a99fca04445fc81d7047d25961a5845286d30da4ad6493b83ae047c11f48e190524fba449c55b26464af239bc4bf26d51c6618982a28cef0c3c15145cd86160a8a2e4c141249916463958379052d15c6119824c880f1e74194431d8cf257ca133c2790545023e18f82a2808b0ce4a85400d801a3a44159800d1d220ad40068e911d56399c759831d1cea0114176831f1d6a1bac0478eaf0a6a5b442b8893b136626a435c8736811f003474886770baa19a404740459d660c740068e911d560fe473386130c164b4c757854b0a6a099c55495bf1d72011474142679d5e39d41338ea70cee19a475a859105fe340a022ce67001a3a4475583f925a63abc29a82671d4e17542ef80451a0a24d414d8a4b1be63a841c58f12863b399c0068e911d560fe4029831d1daa33bc13d840725a60a6c74186e91d723abc75080450e3a160eb3c8736863709c41514267801a0ab4748408f8b1e4d7a006c00d06363a0a006c08f0572023c0068e79008617247598ea704ce2344525889304cb1c74b73400d801a3ae402185c91d66023c2c182650e323a1c0fb88e104ce236c4c285cd00923214999825f0a4e172c75048e18572023a449c2a71d411c660b2815d0b9b0c94554832884df013cb31400d8b060bb402185c91d661bc41f1826f11b626142e68ea10b923acc38e800c8b9b0a9c04745cb8de2172a2e4c2bd011d0c6e04787771d55023e0478ea705763acc75885cd1cce00e413388db130a023c7538583029a39d418d8eb52a2217222e6ce670072099c46c8893011e3a9c7588537011601942e4c2a11d41023e733803904ce234446d8a4b130a3ac40478eb70b923a841548eb30de214dca84408f9cce3ac40a8803904ce234c47d88db130a23644b288930b060bb473085cd0e323acc29b808f0e7221bc1ce47199cce3ac40a8803904ce236444985d50e4a1c647ac825f00363a84032808b0a4e14ccaac8eae8e33399c758803904ce2364449893b07123aa42c182650baa184c3058eb506522994757870300aa34ac2858a2303ba03dc1298e868b971c7439b45c9867e545a047c15100721bc429b8e630e6e1ce42e4808b011e172c38b871b0e3218d42a981bf1282256c2d142678b060bb478382670df61bc41ed8eb911c23aca3bbc5d50bb60fecb9845838b0627c47548f5f0fca182c30a86a3107249643e287470f861ddc434ca9f2d662b42351c8690d453d7e4f885830cf2185442f87e50c26182c3e182b91d623acc41c8e670a9a20bc29b8e2e91bf14d446f4ee38f82217a754c6690c161aba554c3fd1551160e75c85831d5523862ec85d511c127c67538eab1d523ae41fe8aa913e23ad2754cea705460bec17e8e751d6a3aa41ed83e319de3a0a754cee30df63aac13688d1116e12241f483fb1d523a0cbeb817c9eb317642eb86ff27553b8e2ea8047007e3abc9328e749dab14dc7584e6380c205140454ddb86520a8a695c5d500aa55642938eb102a2023a677c0512ded321602485d70bb602ecb1d48e58d2a163a44dc24102ed044e472889b02250be68a48f8f05f2444a641cc8305f60bfc17890b89907320c7bd82ef1f15320e17982fd1edd30be403919727fa0e441cf4aa98e0e5b62434c82d275a2af44348e1490bb063c21646a3957a385a1b2c167046609241b2823302ce550c351824f1552190c357866b0cda217442f85a92e6922d645a91aa9757170c7da4b139486376a42ec61910ba16aa56fc82710461e7256bc66b0b552b2629997cc8b4b1a8c30985a50d012af69d68ab990da21ac72c4ab7956e36521b2c23306ca10e426a4ab790d6366255acdf909d6384a557cb132c4d2ab663b886b18f12aae010802702612aa6334816704662a9e124824f154b190c3574a9b899a57742694a95a3821332549c25513e6461a546c46f2ad92a2e7d690db06024652544c44108760f4a543c20b27512a0eb14810b2cf929de28293892ee929d66438d2a91bf00ec46f49fd808e27f2539c635280129c610f8f6881231a2c04845698c6615a249ec047127929be314928a94db20a4ba34a658dea51b252fc2fb29e1285e37e8a16816f0bcc05b417d87c205f214cc41f053129760408ed494b30574ae345e58c52179252bc5612e8128fe1b996cc94771a24b7f45a78cee169a065c0cb2bfd1dd60658774937f1a544df4a39a77a) (q (ReplayFast.packedGroup 6 0x155c6568cdb1712080c437863519b248a44b2d2d719a9155e423802f0822133421d8439084e216c24587fd090620ec0fe8557212a417c4b28b9d067e0d4c329496583fa509449088c71ac237a448e89648aaf211c0178411099a10ec21c841f10b6120c12685570c6e06c4403925f2195155eb94824c882300bc3fe88470906210c41d866d0aae152c4dc843b15121114208916103fa510484581992816093431086ae9373211c017866d1076210c24187fd0aae152c4dc8cad1bd207f4b078921211637945408bb49373211c017866d1076210c24187fd0aae152c4dc83d311ba111c6518dc92c1e422c6e08a8183f229fe0f8921a937310e43fe8203108e00bc336883b1086120c2ab854b211609344dc8cdb17ba0664a058a7b8c663d0471749b9805e10e4423866d1076210c24187fd0aae152c845824d13722e240cc902f25aa06c24dcc8470a96422c126866d2c1e248449dd2d517a9155e6478d3903fa124484585571ac2583c9068d5b1a62018c5ce8921833228b22abcd3908762a2446e8d308a97126c2478cac88970d241a79106882332b41e98ca3099a2372031c1f903e210f490d402f8ffa211c24188450cfe152c03181d7099208fc01786a90aae5bf4225825302be059c48f882908220a6c218491f864a2306a0982a2882310ec42188472b761044437902f03322f72208c86f08211ede3859464889710e403144119bd2123c6b043698c5638ba162c327276a0a8a017c063099219fc0eb823f0a96211c241802f058a112c1b484c903ae10421b4c67f108e120c2a58063005e0b1422584c903ae0da421c925286d3018c26488290842211c33f9707004a075c11f81251276596421d83690f6e26ecad647b7a392006442388432b76120c33683810f72230415180fb0f6e504c31b8eef1371230613a8325064e1e3c07e47b785da03eca09870b185e0be2225c4c90cfe075c11f8845108e5bf469c8d5f048a112c8e4961b2e01112e414843105421edc22584d922251ede26c9136858b00bc03184c90cfe075c11f88290a961ff4423848310862114198848f2dfa379c1218245176a2cfc0cc838f058a10c415090210be74b5c0d842c5ab76406c1a38421202d00be03184c90cfe075c11f88292cb2152c3fe88470906210c422866d0aae10e416291c92b7600bc8178199033e2f6c5ea82450c6e3c342f989b92e021484a2742c5908e120c2a580630aae0b1421c8845099219fc0eb823f2dfa20a421880770f6e0914150829b22820e2cb0d82a328be0c923dbc4832242379c12982c302be059c151829b0649155e03184c911c11046414843106f656b2162c0630992075c414854b0ffa211c24188430cda357c1218245173a2c9c0cc902f2b7610c41538f2b010e3d046a640638a961ff44238483108620ec1e980630916216c2658411058a155c69c8d5f1e4e090c48f8b9d1cde245c9f685fd2369155e3db8de7048609145da8b3f038206641c784db125224ac2338e6f0426143406c8dd9258a3772162c8470ffa152c031848b10b6132c208884307a6120c4378557048223043db8a91151e37a45da8a511cde24ac16248c19a7252f45ce45578ffa1a2435488470a96018c245885b09961044119884307a6120c41d82530aae34e4593820307623c9c7f1892103ee23049238f248aaf211c2ab8b3f0f6f0ec464291668aaf21bc423883b071e136c493891b1e4e340a208c8470cf620ec6d28d3108222ec412182411b8e2ce41c786890406136c4938929125e246c23389912e5a49f49448997054637046dd940f1b6d10464238da5040610446e3824516720e3c26d892908ce49f496b8dc088232a0453e88471b4a210c344886f1e2237242338929058b12d46034063908e210c1e9854b0ffa120c422867f1076104410188dd14f629f453f8a811cc22ec4223882d0e8a1edc1298dc70d321a241628d0527ae50e47338f11047e180c03181bb1a6222e4090815f091e24946df8fa322f6155c2dd8035278a1ce23dbc81d150229f41018843048a5c8c59c97170fca238c6e087fb2efa2e443db8d311e1a36fc247810f045e3f92733c6a91a0a494a730c243108e210c1e988dd1b8e211c42183d311ba21bc2228dc88823211c2a584110486379c4378d03888a37a2208c8470ffa2ed40cc8411108e2a3c548884307a6211433f8447103a1d14681818d036218eca0b8865172318ec40e867f0cda1a943948b909a07111c40e88471b4a2a3c5488483108a19b46818d39092a40bc0d8863b290a1feca0b8b150e52518a681c67f0cda4bfc92944118ffa211c5da81991b4a210c1e98483088e340c0d88de5205e40a494184110fca405c14d90ca9a07074430e86110cda52144238a8f1522210c3fd88d510c9152e3fe88470906210c422867f0cda338c6818a91151e398411c94490c22186c0e58bb503323ff422381b1035a1d144e4805921223bdc846854b0a6a3762730c845108e216c2658d391a5742547308fcd068a0d4c6954e61adfa41a41a583391a57417c15090769a07211c421867f19c60f4c3fe8483108a340c84383b11a0a08dc11c885b0996425469896fd20d20b0c19c82a3075241da682c1b9039650e45d84d03908e210c33f8ce307a6120c33690870762371c7768667088d26a61a9834b1fc65bf488d47fd908e120c4218c410ffa) (ReplayFast.packedGroup 6 0x20ec7b183d31b620ec48b381b70916132c4b1879f1a8d06de263802f108e13ec0348843036e072c33f866d04725c5c45d4069836e13ec263802f197a01a44238dd110765c5c21e848b08d236c2034c069005e131c0db8e150cda199c4238843117501a601780691979165e3818701133101a60fe86890d3206dc27d84c7005e210c423867b107619b46e886851b6217bc245843d1c2e18b49148e1300d2063c44396fb1a1622e43018f1b124a14ec2cb81070b5e382a2f7c02f1076131c4238dd10d0a36c427d95ac836f13ec263802f108e1d0c42c81b70d12374465e94bd2dc217bc6d841b790b2131c3a184fb005e385465e866d036e4bfc70b41b7908e37440cc81b71b6218d42f784ba90b31d0c27d84c7005e211c42c84831c2a3d8c49b88471ba2210c42286790d4a0f4c6d883b122ce111c40e97170c82132c1188d471352237487b49378cfe19b47768ce3088d2166423868910b2119c7888dd090b322bc5288f631b611d0e0178bbe8d0b128c234c4691e4d155e3d68e4289f726e42ab885910b61e4c263802f1086211c33f86790cda1a946e88e15177e080c34489a7197a072c963823f0482041c5a584fb1c2e18b49148e130c7a01a449b861f031e382c28782170b7e584c2d044fb95462a7c42c8843108a19e433686a50c92187c39492490b521b9c3a184fb1c1620e470985bf0fca1a124d3c4c7005e211c2ab8bbf0906211c421885b0872269a4dcc55710b6131c0178843108e19b42418bbf0d66199c65e89a7087a22ee0f880691c26067c45d49a79ba20f4c6d883b1094645824c1c5111c5924de33f86792b3e2ff22abc4c70aae06640ee802f108e19b470a92ff25ae06c445dc80709060e7c81b4557805e131c2ab885b0cfe22ec0dc81bd047e32f22abc557037222eea1c88471ba1155e42387ad0aae4f5c6e84557804a155c421867b0cda22ec4fa8b5b11aa16ec2db8b5327c62d6245dc8471ba252f46d886891e2222e478d87af004a216442d88430cfe596446a8d471c1656742dd85b7197a37e4700823902ce339a2abc1070f5a1e4c421867b0cda00942ab85c70b7e17147128abb1c6e4f8c46a45578c5e0664423929127ae26244c68de310fa39bc2d0860503c5131e0178d78890f1a244cb402f908e120c0178c2d098e2cc42ab8d91090e22ec42d88471ad63264248820314d229ac421883b10de365425a8937087a57945d48d272546231c48e87cf2b2a521a49bcc05099922ee01788471ad6120c61684c71662155c6c8848719321244845824d10de11146ca448790de36545348a6b108612d4243885b1175121e4238d6b245e349c2478a6b108629a425a8203108a19fc33686a521165c5c12087a711aa2ea449b823f237e18440eb83d124ea1f9424388e31b1524de0b3815f2dfa1f44385891e8aaf00bc2638b310cda4a4c01784c71662211c6b58c9909223264616978717524b5c20b8d8a898f00bc4238d6b185a080c33d866d126e155c26384cb1ace32648dd88c71192119c73792891b06269c6c892c5130635fc6ca9423273a2ea24d3d2891b061a24b1182190546033cb464983805e30b44238d6b040624dc2ab84cb1932131c6b391bb118e119c9448eeb1b05155e017813d108e35ac241866d0aae32642488aa7211524ee55282488aaf24dc017922f1b2a155c4378d908aaf19b47a0802f108e30b449b922f0cda1acc5d48d6b108635fc043929d1b1617cc2ab4937805e04f44238d6b0906211433f8d27091e0e3c49b893b21164504129824f039608fcb7e9121058626061d482a29277216c0178d27108e120c4228d2b005e24dc6c8886f1b2a04f42228252926f00bc693838f108e35ac247813d185a080c241866d2c363d046c48d7f021e16f428896dd1b06473ca13864322f2092426482431ace2ea40e084db125224ac2338e6f251214346c192c51afd23861c489d691bb062c50848cd8c7606c245dc3ad0f9d21c6033871d067a5da23fec8bb28c51e7e4d48a488bdf122cad645578c6e486a208c7290a4901a631e921a80c7072c1218238805f00bc4668069049a2e4c03140698822579446687fd005e018c40e8411108e120c42186a507a6421ca2081991ffa59a40d8863b190201a42ab908b09e7124424b8da480d321144218745212218ec2ee881d105a0cc4427885b107242542f787fb0e2e423437386ef051a1cd482f89a11346269cbb48981126e260c000806900ca1e7c27988710d1e16dc1b148cd888a018a2abc02f108e32b424188430aae0f4c46e8ca28aaf57942084063805e211c20880630aae32b42468ca31052122c9f745578916211c248849711c23692031c411005e1ff442384831076155c49d8de900c6131c6e488cd2375018e423893b1bd21ff4241802f0822155c421866d211626e403183d311ba3722031c8430cda07c4031902f033e39524dccbdd049a066453d84ba92771ff44238483005e10442ab81fd0cda21bcb078921137224ec5ed49b9ac1e21bc4218847107619b44dc8de71ca2483431e921b1b8e131c0f8908a9373583c423883b1372379490695e51b8126e64dc8643108619b453f4a8988fe36fa4dcc66d0ccd155e66d886f19b2155c5c486431086211c33695e519b632b41e98ca3076250648438a7f19a9155e0ee95e5088d104601787fd108e104426684390876)))) (q (q (ReplayFast.packedGroup 6 0x1ff40074d7b9f1652c421b8d7a9ceb29b4bc04d7b97aa112435481b1005e362c0078199049a2b1e2418ffc841f118c71c8f8b1b8252c45ea8d5b041e2d7425081c10c5e1a24709838f280e136c713892f04d6264472185bf0d55083ea5e8d8b1ab62b1c2248e75090a0a8c2248e750942083c48e89292f4e384a107c2c30892083c41d8ac326c61e9c3d094bf0aae1fdc6bd91249ceb1e34a6180f707561f743e8922b0a860b7673a8328841f1284b964117805e4d8a077c0ef0abe083c08b82dca2371e0cb8f51178cbe168a231c46321b711147c550c58ee21ca43de50b98f26527a2d9c5b30049118e2318de49aeb1e34992446388c635d40088e56a12306f424d93989fa3047c0ba80f581de03d27e3c2bf07f254927dac47d05a62652231c6a908c60934a588de52f163e2a7ccd2371329118e23194b10dbe3792790c0d70425118e2318bd51bca3c847c5ce5510de384a790cac729625b04bd0848b0f421e9c66a8ac318e2155c5fe87f71af716ec5488e2688c72f547098cd51b8231c42318d8a9aeb213ca5846df8dbe3c8250bc4c9086e2f4a402d5f526aa4782369d19321ae0c047d4440ba45a102a2d2c6430486072c0fd44fb8d2648ca147c0790c261a042d29624810b021450b41738d4e0f541e8969f0fc25e7203fc13d02423a4403f8fb502e61b4c1d68f8b1aea201427d946102ea3e643d687b10f7e4fdc15f8d7b05da561c079805f051e512c291947b099e19ec33e89f9089211e41f78fc71fa241cc11e902107c642f2839cfd707c63f0a7e8d12321623c5483991249f8f4534896823d1fe135ee0908e9128c20eb415f8175126e4ffc6bd829708761a8a7ccc3ad024205d4748968528ea16bca3b856101e61e4436787b70e0e109c505c3d5219513ee1d6826109f6282c1d6949d0ea65732402c3ad1f6a201422387530f9e4ffc3d68d7920c63642402cfb527fe10ec4024d7584ba500ca308174900b20146ba4f8b835a34140288174941705a448f49378f5259c2402c12110091b4e090935d0ea63ed436988058f5a39c422346d3a6ba1d4c9ff86a289f7098c12e90ca847b0cdc49b93f880d313ec0348b6e82e701fc0908f99047a42e41d587c129a6282c85c82af00a605ca11ec12100fe08f430d85ad0cf63a447c5867d2a9a075c7cc87b10f5a133c11d423d82423a447c58f990f621eb47da807f047a06b4369843b1fa11b4e372825d0da6098c4028fc69f6b04849ff824103963e647da823c9f8f432c5344fb58f621eb47e8843d0f5a1a8a03fc12100fe3f1c7da9090a17305e40248176a1233a441d6946102f101fe1d6807ea0e714cca9b407f891204847e38fb51d2251840ba807f06460aa4b39407f824205d4079958728f201fa831c86d1b31363e5df905b1b1e36c282dd4b11c1d363e9418c4e9af7512c2ad8f689aeb35ec6c797ab1ae93f1e09087ad28ea130c2414fb5a7fe21a27ccc1210b5e16c433e96d49f17048401894792a32512a499ce6712653e0e33784789ef743748a682fb1f5d3bb677690d49ee30f8c89f439b867a0e6c1324f6f80723d7a7b4c015003e040a7afc0650e3a50fa438c6ed105e21c27accfd7217a0cdc8584345a2560d147ee4f3f834211e2788c03b05393a462738e909e1b1eac3d4813a9deb0bc48934eef9d0e0e02776d12505de451276dd04f20d20bbc83b4ed589ca139c2d5802485f30be41514eb9878e111a3bdc3c50ef53ade3a087ce9d6b1eac39f87ce9ad702fc6b54eb39d5e16aa758c60d2f9d3abe75e87b10eea16b2755c26f0a893aa63a086e69d4f3a1c3e64ea18f9a1c943e84e9189ca16b40124e878f620094aab49d983fa06f44ec82149d071a6caea4e79a29a3ebc178912c9ceb05d44dd87cc85f30be473a8e7905e23eaa73cd1291ceb0bfc1798f849ccf009c00c81029cc30cf487643cd8dca209401883cd0fc506d601080150369366e9b491f49aff292ca8b4d6b8092040a691c1210b5d320e6918c0903362e5255fcc83157d359e17196f9019208da55fcabf1ace0c04baa4d679ee20bdc7c14d2b804e006407d4d0b802e52ea682c1ef009606b2681c6cd0d9e4b241744c87840a4acc9a946dd87a60f4436e802705d1321602a9558985f0e240a881452d41301e26396db2841301616982a297fb06f4317890c97b3009ca664bd3903a00bc4304bd1878e1f8a4ccc6950c762662520ca4127352e4e336885e9723211cb3348e58f1a530c07b8a19065648ac1b588e49163066c4588f3c957f320c862911705ea3e6255dc0d90d1e57ea553d2812c452a96bae8ca1091a32aa53acc8714ea2a9425084ad194d2a966cd8c9c9523191440e92ba950f55cc91c888894ff067c93e8a7ba3ce10b2535c633128e39bc9874a4989862a1a508c0c50269275e4eb814902a23b6a4ebcef5028e3f224dcd07d1df6052c7b549a98f8615324d3c261147e552a4b1c63b0c3d02de1798145066e02dc49bd235072d22ee5e98bd10c4618a45ec48b5908621143dc946290b3097c13083808ffb210c42287fc8f3f4e0c00a945e8e8722e42ff97888d0b00549964603916a121a1f8c20307e246aa2f7c5312069165e4ec8abe89f7067c0cc8bba898f005c98a44698c76165c3fd883880d30674625402f805e01a462741b7ac9a165c3e44069898e00bc4238dd1090601a427d8843108a) (q (ReplayFast.packedGroup 6 0x1ebc3c98bd309165a743f28541174e2e545d28b9f044e044423f85531586232c5748aeb92ba1eeeb5f95d28bfb2b1c2fe8a17171117f62208ac70f7600bc9b187af0f262f4c2ee81b11dd61df4320881d2d3a300c3f28c010bfa120c57585dd033e320c5d3894917492bae7fe82331f8640cc0a4814720420ae477445fd8d1a2ba457585fd15d91eee01793630f5e1e4c775877d0c8220742ee933100221eec599c6b70ea209241d695d325b602ac8f991dc8f772dfc5c18b870f762e12563c43b158d28d63be80250c8220743528a35004649d2563cac7088200bc9b187af0f263bac3be8641103a5a7460187e518021794941897111864a846cf8d29166625246ce4ac788822f4c24584170c82207499880112d3a1f949418ca2853b0ff4aa687f6803f177400f813d04a611040d8802f17a64d8c24587ad0f5e0a7410f8417026e2ea40cf8fbf23de2e6214ec02f26c61ebc3d685dd036204f4129829d00225ee409b8b7d03362b1a14ec02f26c61ebc3d685dd036204f4129881d1cfe0a74998813716fb2dfc5be819f23de3efa73fc13d0bba06c41298e7f033617740d8813d04a62b1a73fc19b005e4d8c3d7881d26623ff40cd848907523fe41c78c8e847b28e426687fc803f177422081b117a6122c00f821f049a105c11e80111752067c563423d843e00bc40e9645049a17740d88e7f033e08f273fcbd30916105c5d4401f88822f4c2ee81b1003e0044264824d1cfe2b1a00fc4411fee007c14e4b2b840629fa14ec29d2dea120c2ee81b11752067ca209028853b00bc9b187ad2d3a2a44310868d1752067c5ed8bb5179e2f1c4a285bb26b1007e220802f103a59143a993630f421ebc5e9819b0c5217740d8868d09064a047fe90350fca094c11983ad1f864084438901705360a9cb64859121964034774801f007258d414e82eb11a2178c595901a9fef17740d8881d2662093411e8e7f833e066c5bf423d9ffa20749988449005e4d8c3d787ad17a61a9422d845d1fee39fc24482ed07523fe411e8fbf026e4244963c78d25ed17f60cf85fc8473218433f8238a5034a0c47182031b4947d68fa8bda97472e8c5c447bb833e5e922a0c1fd0a811d0ea6c82c48a8349f43a1854086330c6415147b98f7600943dc51b1805e003a67fc48f2501242e1aa88f5125917fe20a8333089917f61d891b107ca242c2ff85fd19fd49a6337823699eb066c31481c1280233d47378d39125649a2959cb3f0de62ce2952cde31bb25e946ee51f78c8a20e28facde70de6371a8e2c12123ed424634b957a89c706f40fe84e299d7154c08893930c0a4ca2561d1bb2aba2b0a654d2811289327e2018e83118d2e8e65686f319452b0e4658ba725322e8a4abc4cb00c71acc3378062924302ac9c342099caa2f549528e130412255c959961b1ab62b0c0088c9f0c6a33547218dc103fa42440de8a2d1242044440988c91e36063c6c591c512ee245c493808108321074bd383af04fa33ac1514ac39ab632a48fa961b004a2b0c66a8e43124204446c5865307120e2c1518e4f256b1ff421984cc9c9f1e2c3a587d0993f125424d8c9e9953123c24d8ca8841339541048e1312ae4a9495988470986586c43086df23a2183c1228793239e2d7471c8d5b071e5b7c7214209841239526efcf8b1c9d08265ea8e131bbe4a94959820916ba37941c7961b0406123c26d8929125a119c45192891c724b147218e27021e3a3e04385bd02b10826b0d8635048a4a4ca1394df256219b41048e390c1e217c3c98e431b82389c34d81c1102614442da93711d1e519a6efc9571ab533ae23e83a904e20afc675840c9bab1a6c31a94230b7a1444456887d291e193a4abce55254a4ad4af293c70f5e384c4ab8bd523ea586c66a8de51b825ebc1c487cf0f9a1de439981bd004a1b1424888c91586390c6e08977122e204c9d084190fca0ebc52787550e82389c88d879d1c724cd41514957abca4f1cb0d84cb24c623cc336867f0c1e18747a09293047e473c5ae81071c721a3c06c8bd512ae497c45e8e6f1b82508c71349579bbe36844ab8dd4a56b4ad472a5277a4ee4a22960c83f0926080c40c81c103ca22b44578e6f1226246c43d846712565b9422988572512136c13e82c10f2638e41c48383070208cca1352b59c264ace4358e5692af508c4ab97b2a54b3e2c7284e0f9f16383a94dc10f2f594a2e0e59796a4bf080c10c525789860a22923c2452eed4906a508326a46b1e743e652298a3a1ef290dc78b0e921f42906c0152f253bce28885b502223bca515c5b9145547d60fe820319514786b0d847f1c85472633d867d08e947065ea8dc1297a362a8dbc2032c5546d608685110b7a4e4a642c7d10b1232142c747fd8ffa599a8d9c21321b749dc0ad49b3adc64d8a420c9b32b29150e1d580f7048205ec0f985428a2b196c420897d038e14544b9420fa1b6083a2a1c78d0756530c120929b0a8546ae1c88aa68a87150c8d548e58f1a0eac07b88e50656029caeb89bb02e9150e0bd81770a8626ec3e551aba4560ca28cbc78d2986150c3e84c8792363c9a231c2032c45083e10784631c72080c34484490d5252c4af287af1b823e2cb8b922f26c6122c1268cd50cda20ec33d9353190e231c2338219019e163c3c6848505460bc41d290769af720fc72b420f841e35ec231513f8992) (ReplayFast.packedGroup 6 0x84c1d488b9117e1f443e7921b10f625543bc87932792215c5e785b9238517fe7758bcb15e62f1c5d480d9033e17be53d82128a57106c00f8be0883710ec0cd851718023bac20d87e5250617944b888c3167249746dd441b8a2e3bac00f85dd09da153c22081b11dd63004276819b0c821d4c41c880f083636ec26ecdb72b3625a220dc69d0c52066c22481c1093201ac0bf8b871c421c44ba5852b1aa212fc81d417f8d3a18a42e792830382278c40c8499170e22b44578e6f12e6137437c891310f61cecb72841b02fe10622a7c5ff1b9913b60cd86410d1a1d4441c86192eda151404084e90a9e077a26fc971019e5bc2035c62903361a7434685cf250607044f1881909320fc45c388ad115e22344a684dd0df213b4489887b08ce1064b72841b042e49cc3ea806b0e4608040ff8857002625f43ca84de8a2f007c2f785170c4610ec67f462397c23974311868d1bda366410193d70bc652e427480810a665a64b584517803e17bc28b843719fd145e66784371b99071e43f9219038e145c4a04ccf881e333c67fc86d23e9333e6f686f317c117be00f85ef140f10ec66445ef8bba11040d8801f0bde206424c886d17b6066c0e089e30e2222b44578e6f1abe244c43d8467125612fcb72927309b640bc13e8857071242e424445ef8bba06c43468be1140e18a494181c113c61f945c388af1cde13a4233898d1cba1aac10980cf0ada39042c6878d09122e9c5b396b70ea617bcb5849cd8c8a2732664cdcd198721b46e34ca190da2f6a388c19b093a20644f181c10e21325e24c9502991b0a8c5d3839108ce24a4601417f8e4605fa601c49909b525e686d8462920b066c4f18905174d224e67f92a0907b1a4c449475f825a58ca1dfd529114105fe3ea86290d3a1a342e792210fe220f44e18857116e1d7c1df817f12f12e9e79082a2966f082c25f93f4965f04bc9454a07833e281a4b7c4c52e3512de25b842c914b206434e939b038a04e22ffce4117c238cc1f8c1c12379078e10584bf24a5007e1f881e32f0e25bc00f8c03005e17742ff8cdb03fa229493e88292bce22e44308b2f1e36122c59b45ff980600bc00785fe966f565c9fe8540965f007c6b048a5aaba007c6e445ff914a007c4b78c0309060fc40f18de9165e23fc6e485ff1ac12cbe12184cb211637a4587c48d1b9125be00f8c031b2922964b78ba703c60fc46718643003e586c9e391cf00222294aae8b36914b2c3c6508ccf191a332424a838f021e136c452926a92df2e9c0f183f119c6190c601801f192e2cbc0fe961b278e473c0088d871aa63494b62896f1b012e9e0f1978707e117fe1d882031a31150e4a288b91226246c2ff43f1980600bc00f868d0a86359c5d395e7198636540cf8cdb210600441f88de89987300c017800f174f300c00f8cc30a86359c601802f003e498c841838f174e09ac5bf8ed68a87300c017801f0a86579c6cf8cdb1b2a420c00881fd24fa269445c8f1b1a5d367e60191b08a87300c00f85431987336c6ca955d1b91150e0f1942d003e420cb9e8de91806120c0e582410bba1a345cf85430756365472c8e3f033e25148f18cc2973f0a8c1618b9e9b3b154c2db93089acf007c5b14d2f88063922694c1fd23760eecb1148e9a376125c474478f8c4a58da3c3c78f0f0d338e12192aa966f36f459b847f1b71330e56d92ef0c465d8c29f8c839c5e4c34724426b8b7e171c2e2826b1c91300e21f81e2974f007c72c426b9c5e09ac71f4b9f9ace41a25ccc2a3071635825bfcdc9092a35825bec7af07461ff43c587cc93bb14442da92ac91ff2df46d184951a6d078e00f81e317b9192e3148d9519b607f482e890524f9078e325801f002223fc32581e32bca0044b0d801f0992075cbdc800f1ec60914336867f0f263d0411f810713ba4a8445c887d1c922d8cbd68e2e93bb34dc59e8dd71bc20e3cbd6927f1d1d252612297b88c97007c5ee801f0c96007c5d2801f03c6586c9e386df048a2b0c3c993310c1e473c6b08b631c92252471f48bb8d264af2294c3a91c9d078e00f8bdd03c614a445d48ff99b65ed46f448bb803e192e66d88ff1b91078e0f1801f0e92192c5ee4749905213240eb88610cfe338c5bf823e8c97007c0f18aed1749078e00f8bdd0c96078c294d5e5003e336c7b6908283c7192c00f81e3154a14a20f1c64b003e211c0f1848b0a53105c66d41e3803e1d2434c93fb0336177445d85cf10c2183c30c880f03c62e1c4ee88ad09d225cca598529198623fc6da474997323712325c01f17ba192c26184c9174d192e00f86a50bba2e7c41481d71ec6003cbdc965925de1e9c33c867f162a094c11f864b02c61d243e887090a912e7e5cf8ba7803e2e966e486f31bd12e7e00f86a5108e082c9988ac30dbe2afcbad86151046209c3d6825302be00942ee8dc92122070488d930b170d2e6647f8cd6972b094cbdc464b8c9658525c3c68d1e7a153e2a78a6e970b01b45084b83801e111a5bfc16704a52df6247848d1a5d2bb636f825302ce2afa11cc60f0c2208e2574c2530dbd2b1e23e899493b73f7c4ed91129587130c8e8486590ca218c30e9708957f4cc4261861d26311df6261820b08f5007e222801e8bfb2afc6ed401f803e19043be8eeb08822f4c2458ac70bfa1abc3348ac30852107c51a87e50a822ea2561c02f26c6))) (q (ReplayFast.packedGroup 6 0x300405c801f002628ec22b84df1cba39046f684e10482110c24183f120c513865f0862f0882418c9eb94bd23ca16dc2e08cc903723934b5888212b3d0fc621e8cc907e20ec49df9087040e0f4226fc4451cba390431d85d50d4e2f8431784df1042075c91f861f020e04842878e4d14264ba226fce5d17c218bc22090631c8233245288e6f131a4a4429f85c11c9a4be4b5844b7823e12fc1d381e30c3a18ec3a988390fea1fecaab91d7070a4a9c3e44457a962394a05cc81d003e4cc450b8a39017211041108445083718ecb4e87fb096d088651c863b2d3a1fec20d411b9aaa354450e8d4c8173004c50b881d266238e4220802f09064d8c7288de50aae47042db8241211d024e0098e50803f004c2b382210172007c110811b0882120c22b8ae520c637b457184df17c2072c120809311ca2e7c6b244dfa97a281a08dc63b0442082c077844108ae2b948318ae309fe046c2228d65199212545f08a511cde24ac267d2f72f4e05fa22bc2211cb9046e31d85d50d4e20840eb872f247e187c0b1811b02ce075492485250e7a1f3a05cd78b142e28e405c89bf0882115c22284b7805e4d8c31d969d0fea23545348a8f141a52f453e4457844211044df8a39083700bc9b1863b2d3a1fd456888d4817308842b380b887e3133c4b4908a83ab1d44b0c40ef8d2a047c07784bf074e3a4498c91bf03aa0fc401889c91fa10fc612f826106fd02e61078e50803f083c7294013963e02e432191cf08365e1c00f80130bba34bc5b18cdb1ac238fc0fe838f021613c406c95971c923c8c46585c3114638bc0a991db0a360204ac941bf8d1a12da05cc01f083601ae3f88cda803f2c7c05c806b003e5ce420d80131a321a345b18de90df235840cf838f1951007e58f97390172106c00f8b650026358c1c7806b1bd6123caa28bde80d72c7cb9c8d2f037e02e40098b1f08362d8c71f8bdd1ac213c4035838f1c92372491f81070336036434682130bde22f445f8e2f0b2a228c53795f702a506fe05c820b163e1a4c3598ab30026106c5b18bdd1ac20e3c0cd92c51c5e2b6c8e7860d0c161a4c34681bb1c922034b4084fb0ab61ea42748849223629bc26f858e8377021c0cd85110b7a41bc8d984e9019e035c2c6817f8f1a0a8a05ccb1f0836537c122942701725e1c958862102fe1be46f48e3f165638ba0bfc41b003e1a346f58bdf1c8254fc71840b9963e0914a1394df043e004c20d97c12f0e02e45ee8d610e2233fa05cc41b003e2f7c7208e3107e2372a009c41b017205fc0dd8c970d3a323458f80130c86473cbc3868d0b9e336c5b18de91c7e20fc23f92891c9222e478d8925044a1544b4141bb883605fc05c8c8d163e004c32191cf2f0e007c6f58cdd16ca3904248847f2512392c45c8f1b0d5e0894335968281732c7cb9c801382fe2c7c20d881701723234124864b284e4d3c471801315e22f145e480d9273d02e64e188e28027067c0bf833108361a343148ad9040620fc24992a123ca4f7c2f1951f253a32a445c8607037e06ec27087ef0fd200ec48d887b08ae114c42b8763017225f444280130f2e23c42ac82cd14fe0e445a84ad9967a2c4c6eb49c38bba0f6c0d8819f1a5e05fc20d8de917ba120c2498ba5098a40ba471cd2f02fe1be245bc4e919551be620d8de917ba2b6456e86f8902f106c3f88b1f0e3e106c66d47f189c62f7237cc6f30df11c7e08f9293048a19bc9588611046d1be69ef8493107e080c95088b91236114c3b188e308a21f5445e859510f61a3431485e30df21a743f892211386205c45b88572e1e1c7c0dd97488c97106c00f8deb17be5ed466e417f963e192c32191cf2f0e5ea40bf841b19b62d8c71f81fd14fe11fc7178d331c91192e0bf83db0bba06c40cf8d2f163e106c5ee864b248e2d8c69b8e3f00d603646e4821329ce48fc45c88bd1c92041c43e8e6f2bea181479e4d37a48e2d8c25f8bdd247a473c9628e490c2238bc2de9319010e001481993331aea12220bfc17f0836365420d8b1f2f52336c32191cf1c7e5e1c5b188c5086a37220bfcd2f08363654219817e9a671ec4bdd4d2f8836007c72f4d298c4a16d49464d258d265a3268cc49d092634da0bfc41b17ba05fc6e44cff99b65f046e4485d90ba1692674d7c1088d333e34d9378995715442c44ca18426119c49497a6992f124c24f8caa991b07f41018caa82ff1bcc0bf4b298c8e582258fc01f157a106e222841a943f07f48dd8d29118e287c5ac4541903e206c3ce441b8836007c58f8be1171207f424f8ca10c823bac5e58b29104210dc5d4854114fe1f9495d8bc696532ec4aae844117512c7e20d801f191a401421d8b291dd6106c58f8ca29653106c5944c8d8c52066c346927b19bd2ca64368cd8963f01ac6654a7b893a325a4cfc0d90bdd25a64b48da7091e34ca4b4c495091a34ea43fce8709ce267c012472386023d92231c20308c64fa4aca45ff87461212295c52b071e0e44674452b963e0e2c59445179c8221b471e441b888a106a26ed4c30545106e28b8c01003e106c26e8be1087617fa276c2032bf5137621d92810fca13b400f852b03363bac311806b09b9188e6ee86f31b7514ae775852b0fca13b42a7452ba506238c1018da6883710ec20d8517180214ac2ffc4411dd62f2c2ee87530bfe2bcc5d88ba901b2206424c819f191a) (q (ReplayFast.packedGroup 6 0x155c11c41b78026007c10485010892150c1298b0f2106132c0db85ff211516ce273801f19b62f745b1826b17f9155e273824d0d12007c66d8bdd1b9206f48dd862f118e23242338e6f24be59040f24239803e4f1c6f441b789961ebc9f7926310b208e4977957d0cda06da2a1d0830a1b132c3d7811f10c91406841824b1bd113f66e4849719b513c6bad8fc70e963aa202cc78b00b1139e00f8e58898b033c0bd44b7819e05d4168c081015607943198e2e82fb45041fe83f907d20fec8a990bf2272408c0be82d12e1906960d581a526d1114627284e70b6510a6464880f2e5503be1d8848f0a8603ba20dc43523610ca60e5824123590a7645a87b48047207419487ff0fea106a00fc013003e0a74011441b903a00bc9e5429d888a0a721ffc02f2d510a7632092d72e9e0a74286829d09fa190496b974f14f633541ff8bd5033213c214ec43b25ae395c214896509fa1904357866f0cda4b5cba78eeb1c722074b0d841b14724d8cb2287930f421e9c14e8b3303fa12dc5d78bc317363bcc5e6442992ca1904357866d0cd24b5cba7845110421314430841f085228d2228c9650c824b5cba7845089fb190496b974f09fa1404286ccd5093e10dc6c596e117a9140632086af0cda5aa496b8e56898b208441c84370ea2131227ec6410d5e19b4b5492d72e9e33546e18bd52dc213c62208d8a88a31d4c22097231b8611446c6436383420d8a267c75f034213ea262c1fd17ae363471481bd0332248a25bc1fd25465b844658d7d25323612228d6e117ad0ffe1ff8903175d106e2458491092e5e846d043bd88b225aa011c43b0045083e0858fcc80af21b45b340238046007c0098441088a015c1de841b0d1221b41078dcd20c62f8424b96e0841f2f4c107848b14d25b84506441b96c2106c6648a79041d106e24b91bb118e232478d84671cde249c5ed8d9109b60664109814b03bd083e31d86a5103a045cb4e8c81041d0ef602b8cd90c7621b466f86c3147a207408b969d041f0ca44af405799aa2d74728820f118a3702011c01f00ae11042228022865318ec3fd87471071021631d88388047008c042832910da0ca45f0862f20c60664b248886865339745ed849f284a23247378d9103325b84b2b81df147618cc04081d51c590216011808519b100b62da9304804710ec2228441022e1e9c3d687af14722074352863b0baa0934b4e87f50ff623540118029005a04ec0ed861f28b214920d3c1a70a01042624596e0810b21b466f40838f724e0202bc01f002611047288689041e52c408b8cd50f5e015a02cc2790651015e6ad855703fa367200fc0572e72007c96b8056803f004c00f8057010a2d746f282030106356c1c7848f1dd60162041cde517aa020c24181b11b1606640848dc1252a48bc72b4109942e131472b8493205d020e6f28203158a2b0432083db1dd648bc71c83f11cae35ec34780d92512390c24988b9117e154c2dc891b10fa28ac66789550aea15dc22887950f2e17e430085d10ba61bd436495f5241e04241de808325810fc609793d5279902164db8084844306647b04093ae0246fa042c093010a10ec6e04085810a2f545ae8eeb1c72036424c81c10882362c0cc8213117222f4233887d1cde24a49f68f0903be136c2fd8e2701020514afa87512b1e390a049c24325d5021696b978b1cad016655d8e3880af024c43680570126111402c843b198501662078441099e2f6a02bc0930026007c4368445109e094c3978cc904a62d841f8863b103212645ed8ad115aa07042208d910332015c6af838f180624ac25b8e6f0f3214340ef8e471c5a0204a554057897e078cac081252892422c7ff92f30912014402b805905da3d9c828909901b20212077c48d09b632a44938651190d024e22280ef01260884503841b01de024c1108be11bda52f42208d98883703bc0498e5d0443007c1108445172a28e4220841a84431104110409381de004c72b8013003e2d7404984f1041e0364344922f1bca080c2468d5b071e57ea278ca171b81137e03c85a9142103be00f80ef2f1613c4bc582530e5e33221b1c5d5137e1a54425930081df004c00f80ef0bde137c222868f2f1618ec27e80d90b8a17dc0838be103824b341b194071312262c04096b110fa25443a994ab100a39322fbc68f09fa1714129978b051256042458be11aca4b341c7929e8bdf5e2c077820b09be1a2427e8ae515c6390427f8e4d0b7e17bc2228be08bdf07041b1940701020754b5845598346069c9b444fdaf162d9a26fd78b1cb9115e27e85f681df5e2c22b401f9802007c07784de89e310f466444df90da11145ed40ef803e03bc43684410876133e4278cc91bce4a546c840ef803e21b4009801f088210ec1f8884f15aa33240e0849910320774077820b1b22357c0cc84cf1c7a137c15184f10cbe214493984b7117222f4601891310fa39bcb7293ed067a17ec31985a31c5a4be472344f195a2364440c863b0baa1a7435384f10ab21fd43fd851d1c5a18cc835974b1c8e143c09089371a1a187a28ec3ab27a6574c28e879c8ab31d4c56888390a824bda278c61b03a2574c716906b1c8e339403f44cf9abe2b4424c881909fe391c3cc84b7099d138696382a2896f249c494887b08ce49cc42b40ef8c762b4407784b689bf037c65043f1909e02e6a588e50803f) (ReplayFast.packedGroup 6 0x1d8e96b8cd525ae338c72b475f8eba004c1ed92d7003e082431387ed2de6547c06c8e410d9237723aec01310d64e7400992d7003e0824313868d033e1fb49368911296a5bcc1f2896712e2198406783af10fa230c5d383db036204f44039169200e120c2238249247e041c3b1875f2f1e4b143ae47638ab634923afc0111c991d760088e328807100c088829d853a232a388d3490e9d1be61c597268da34fcc23b46c98022111a362c01f088d1b0e2dc90528d0f07f451046718d0e5dfa327c6e31461192e76a94768c570eb49e944e582be4e0a25ec68d09790fce2dc9356836f13940db43bd87e60ef226fc37509bd185e423877c8c0f00e4972460190922f422ffc15d141117ee18989ee8bf31a3453745f7807629922f7c6f114bd178eb078012834f18f40d345a78ce2169a2e9c86f0025007e416801e8b671e9c3d087ad004a1b9a2abc7ad1586348c33d89a48a8719a430b43b78ace0eda280c471263d139e40f8d0c898b18d432744bd8c52178a25bd3f11936051476644298d2218dc1978327017e51aa107c20f17c1106e8d4946a88130d7c20485f0841f004c6cc8cdf041e39021b4c18b1ddd0ca61d1949e853b2574016426b802609ac40988c52376071471b8be31c410a3e6688cc519962714647426b99462a246dd423990d6004a107c1990d1e07f468e41cda5a646ba0d4c1c51dc246ea0d2c8232c89068e265829c82b71d744a2415789961ebca4081a510c9045604385bd02b501661fd83fd1111004e00f80590026395202cd2d700b103be0fe9288813b1e6494d4059803e396400f80131f16027402c801f1bd1016600f96af02ae016400f80ef12fe132c012811515b6520208ac15700b203bc0d4802f24c503be00f81a3013a23fc0778115041e420c1c782030d12007c26d95fb125e03644c881cc841f007c5b140ef803e068c3448059031e06a48418d9501de37220d1c01f00b2068c0ab41cd9c7e265cb5541a388365aba04dc09b2ecd055e04e801f1bd2055c02c81a30352007c04e811502ae2a94b578cdb1b922d8c0e288c504d638fc486835f06d1068e00f809d022a093cb578483005e5abc11c964519e6421a0abc01f013a045412780590c7a175421a848302ae20a40e7802f2bce420c66d885f16c65cfc10741158346007c04e8de900b210fc00f809d039a016408a82410c7a0ca4241896b210e08e66ca83b11b9104561478157003e027408a81cd099a01646e4843f09062c746ca41cd887201620abc01f2d5d045602c811502ae08e208ac059013a007c0e6828f022a13143518d95005e3724b2281c5085246ea147c01f013a37a20e6d42d0d45068e009801f1f15055eaf38435005d027600f809d01530044351409d813a007c55c409d803e1a8c054809d278e007c66d908303fa5b145b184bd1b9102a604e80a902ad026e2af835f09ea068c04d4157803e4eb2054c01f24ae041c0ab93c70152420c5618b630f5a0e3c9378e4881534f1c00f925709ce131402c80a91c7d055e92b8107003e0164273863d098a37145af93c71aba12541c784db125a228c0548e3b01b249ac0a981571c8a02042e194ab1c5502a695588470416072c353863d0baa1a54147861f10462a0204ec05909ce007c280809d0d464f1c08a80a9003e5b140fe8a390d12420c56d8dc91b3a5c8472483890a962e62054c01f2d8a07f451c868909ce016456d8dc91c7e5c8405491bb071238bc78d945d0c56262425b4115803e336a04ec63d0d4e072c10582412e7a0454194882b039a027457092308a030164273863d003e2b345658e5b1b8a5cf466b81fd2376125cb9088cb1e364f1c1c4895d124e3574bd38d170a9639142a18e3b01ee14022a5c7ad2da62b7c3e645438222154c0168e2b0eaa574c3e784fd8a1e13f2016c553005914060538acb159a1a54054878d28ba05d4717858f0f9a391408385110aa213f63c985a289cf007c0098dde898b10fc02c42d18f261f3202cc0590473007c55e41e584062104bd341b78da21b8c43f4059803e2f74273862f0472007c02c81b700223234126868919b607942a581bd118e232478d85b308ce39bc4938219019e136c1c4963e8473007c0db95e5210507966f486c519b501660db8829003e13240eb87492cb2481484192ef227e5ee40088f63001e37a4129867f005e123c11f815f137613f402c8485228106de00f81b704720b442d981b705a228e4126801f09ce08e43448cdb15b62f740fe81bd284a2ff431788c91e3639bc49381e52f4e020415183ab02f603dc71f8d9d0b82320a168c4e7036e0b4400f8239098a2d8c5ee826b09b6225494844c5803e0e3c5b142d1803e06dc27382390a020b443448013003e08246f48bdd1b92080c31781c109b657ec495892f019e39bc4c881e501020eb45ee862f02ea048425bc5431c910b4600f8dc9036e0e24009801f041228e427385010d122b6c6f48bdd0c5e070427e87fd096e04841198e490a86262c4c684671cde497c16884c4896f139c00f8bdd0c5e1a240098209096e150c72495cf0cf64a3a25bc389003e262c4c684671cde12dc92f45438d5614fc2dd8e3f292e38ba280ca390662211c2618aed04161b7c5618abf266252643d08163104613c422344fd8662393c5cc423986622dfa0dbc01f036e08e427e85b28473007c84181b7074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc5ed43e5875603dc0bd42258ab61ef2111c68d0d1e38e2107c43f049108069818b8d0b49054e009886b02a507fe1468eee82a707fcbc3815304022cfc4fa89f7044a004c0ff8223041e07f434f821f0c860f9434686270b9e586caf287af239e2d6c59c8b59102646ec0e297af143e231c464894107120a8c741851110762d4cb228eb5104648d2112c1ff2f0e054c1008b27167e088c3ae81ff041e07f432183e52c36473c5418b5b16b208942a98c9f0806231c465883b16a6119c4ae8f41236e19a415184f32bba13f4ab044f3967e27d44fb821f16721334bd787fd0712486a111c1ff02a65e1cb9c8b1083ff153c1f284e303fe0f940a982010a9e163c1d381fd0d3e004c31385cf176a2f84248961b2bca1ebc5e7963917621f3c1118813119225042888755178d07fe1f282010a9e1d7420b84f303fe10cc5d444f38402153c3ae83e509e607f410f9639099a088c2718f1b141a283c5ce89270ffa5e9c3be458f95e65ed459f454f83fe153c2c78623129210cc64c46238b1e153c10083e517460914a1394df27fe08041f292d725264ac4336860f10be1e4c00986530336188c95282030de606fc6db4653979e2f1c5e5838709d616d441795de8b1f08040a983e503fe2bcc59884332565153e100815307ca2d9c66f8be11bda09140cd92a1117a1654a6f94271c6610b4720420184025e1c0a9820103fe10fc598420182a6004c1f286270b9e080434f81fd09c62f845798011278e586cb0b963917622f3c1118813119e2534287851112422f1a279cd651eda2f82100c15307ca173c96b8013040213ccb0d854f05ba2e246518cd10382278c5c3869b115a13a4262851125b633122a7d61b004a2bcc4fa8b11167207045c384c3266213a45c8860f0c32473cb3a962e89e7054c1f28b6719be0914a6f94270a9d080610080112f82337a16ec2450dbd09ae3c6919701ee0b720ddc5290ff9054e1f280130c4e06ec27181530b1e4f1c2798389043e586caf287af0ca6190c8e7945304d5194e10f813d002609245d89639179e4d3c40991bb29222f1a279d5e509e6586c0fe95271bc65ebc6df458f83760f942718be103fe366421a81bb07ca138c5f08643239e39044628dcc82a706ec1f284e302a6163c1c78b9d2c36190c6aa91cf08fe35422c7c6530d1a163c3aec4912d21194e34680112c2e07f410f813d03fe586c09b8a83044a231c46584671146588c15183a91f92092432191cf087e36249358d828b1f07f409e95fb0ca603640838a8302165a3c6a8415383760f9427181fd043e04f496b8d6517c20e3cacb810b0c86232c8e788a31c8203649358f2302a639342e180811c66146cac991da897b03645d5428f8abe4db20ddc3e50d1a173c3ae81bb051e586c9e395e50f5e33446568ca31746080c2468643239e332c06c85b9251257ec45c88bf0722333c4aa82a323865e343bc84eb2bb23312147c95709964f1c3cb961b0f5e23cc931828f004a209c411838907222164151879d2b161f22147c957027a579447992630c1e19b48e78f41051e2ec4acd929c851f080c34686f3091a57ec06c8bca83771a340dd8c8f071e0a3c6518011195a080c25e8643239e1d8c93b8cca897b04f43468b890492066c9a792a919890a3e647961b19a2043c1c784bd0c86473c3b18ccb113e03642dc88150aa62544147850f0aea4d3c27481f70a8d12f609e8013171209246ea934f198906ee0ff81bb07120e3c1c88a611a4e298c15184631a7212f421f8b9c897b080c5318a610d1a066c37992a91a62353490d913e88c7130c2948b9083775ce43dc868d2c3600943ca87e903ae20a426495ad001e59643c987a70cda20ec33d88431e8206ec101846303364a8425e92a9117213a47128a2b0ebe3882231c02525ae2e745e787b5178e123c88d85bd08c6163c6429179062e0a8a0ddcbb51bc637640cd81bb25491fa66988da511262ec23cad61b0d1a33d45ce8bb5179e123c101810f09b62a9cafd89270546033c06c887d0f291ee69988ac30022183c3c987b91a62586c8e78dbf2dbe36ea3dccac30f264cc4411860f0416130c423975b19c6586c8e785b30f6a14a448247b5973a2f3cb6f8bca8f2f4b5c5da84cb27de5794931860f1b4a19b48e781c11e8257a45c3479597964b146928bc70aa25e3a3b1d61b239e33443b18cca8efb14a41514763821e49aa3afd11b0b111d7666f875d2e722f823aec3e50eba37340ff801f08662ada3aec0130336189c0e09401120a2e1c45784e908ce084c06780d91b26390235ec18f010216921f2d2d7003e08241f2978716b90f9696b801f0412190c1f292d7003e1df410441ffa5ae07fc2f18013003e0824bc38b5d10d64b5c00f81ff0bc6082432183e5a39e395c8f08e3883ff08e40ff43c1a4d21aca0ffc01f25ae1d740ff86bd07b6201c1f282430782120c84b46bd87b65e1c9fe43e583fe1d74bc38b108783338c107d78716cd07fe00992d7003e0824313868d033e1fb41f2891107b606c43ae8807206e111c2418489081e1124176900703fe159c10082450022083a100c01116cd07fea5a96f303fe080401f80e5112e293448394f10d7a0f023aec01310d61d743af801307b64b5c00f88070ec6120c3ca819f0fda40dc0f890968f2b4b5c3bed73919a91d8e00987632de603647208ce31995) (ReplayFast.packedGroup 6 0x34c009863502a6007c20a802f2106003c6c8848f2cae33620cbc0d302a6007c0c8d5b90d45034e009886f0352080c17681890c6a07740a9801f0d464bbc6e38acf15a62b4440981c10de6123410482071b2209dc1988157049a33648dd82cb11d21e5425d88c7119202045b08191032e119c48b83e5083a28ec71e806504320e5c069890084ef06a4009815310de371c2468ad1003e4bbc3518449031207743628277049a133484f87fd105e1d2c84e4277803e054c841801310de06a46e382071b2206240ee86f3041217542468ad125de0fe426d838f16c209dc71686390eaa147213bc01302a621bc6e382c7031206a4101848d040e364400f908307f2136c351838f16c2155c72383fb274209c436283a90de607044098ad125de18d4288852f0cb648541d782770c9a056a13bc5d10b363a7437d82772e19166e52787410e9659ac91a452f8d3622a4304893f123a257448c841d06660cfc19e911708a50fee34d81c1102618d44e589d11226246c1bb841d260e09f4199808108a613f432d8755130625ca1fcc6c5003e054c0c4801310de0ea40d48dc7040e364424681c110262b4497786a3124e24ac4898e6f0832107498383af04fa020452784fd0e821d2c3ce85b30f990b1e36281530312004c43783a90352371c1038d91091a0bb441782c7229a0fe41fd9026858f1ccc00f81532106004c43781a91b8e081c6c8818903ba1bcc10485d5091a2b4497786a304060e3c5b085571c8e0b1c71686390a3b590c055851d11de56dc27e42c78d36070440986350a220b1c98388ad1226246c4b9841d0cb651ca163c5110d361ccc17680810a6e13f413e841d122a246448e888b127e196c32c84530b360b1ca7743f98382204c31a84db229a3afc760892712560fe44b98e6f21921c6c983852f13fd1b1600f81532106004c43781a91b8e081c6c8818903ba1bcc104848d0382204c56892ef0d46080c22486350fca20043fe84cd0d8a20cc4e589d113a6244c48d83771262107498384db04fa0ccc040838f08a613f45b086550cb61d542ab84c51c5a144472346c5803e054c351801310de2b440d48dc7040e36440c481dd0de608243fc88010b660ea439987ce840f12340c481c1002618d49e741d183a2081c92944fd84e20ea415f41a98026054c00f81a910de118e35193c71bcd06a60098153003e153c43792ef2106379c362847d0312054c6e381c10026204c24a8ad1075209c42318cd903fa46ec0d48a2d11920ebc0c789771cde245c2069307083a1f94040827d09fa0afa362c18903ba1b123aec495083109de13b87f28313174c009886b03111a5678e91450a66450a2f1d12722f60d1c881427584ea0a8a279c485054629b4a344189831210fc27941898312153c01785e32bce1d749e3815300261d846e345e38ec613cc3ae801302a600bc00f8d2d1b8e204c0e291bb11d206a4464908325de0e241c583af16c2364448b82a30bc61074728827d067e1a541d88de68d2b029c56886a50a96391c3cb879b1c5a1f4434a82bf064258f234ad6430fa22b4450a869504e607b4b6588791e7d1e6e31894a88f2f23244bb875509fa38b441894a88d2b484450a44fd8e661d5441986311c59062634a81530eba062427e84f31cba379c3ca84351b8d1e560a98ad115aa004c47488c507120e4471e82a30f1a51743d78e472bae5d5c71646958eba0624279843502a6371c34a8d5e831306243b1c43909e5062627e81530312004c6e38cd90ec3379c9a18d908ebb054c0c48cd889fb13f40a9801f278e1a8a27ec153031213f46e38153003e420c66c8695871e23a227ec153002239720c4c01310d60622276cf1d027e3f7a0c4c5d3031213cc20a84ed285a054c5b044ed89e6062434a841509fa10d43ae87610722035c0a98dc71ca2379c246868d09d91d860a9897f004a2b440ab475d89960bb463f44fd89e6062434a84150722035c17681530026007c265942d0d4e122401787af074a219c7c7860f09f91cde10587368d2b174c0c484f30546153c4bf80250996054c5688b7c8c0b1d2c3e441898ba60622226c76100ca1c841a582418506239c3cd4189831213cc2a7844d03960904b9e815305da007c2429083173e379a226c189089a1a5427984350c091a5622681890a9e0bb47cc865387d248dc30b444d8a9e062401782ed089a003c302462387160e4459244fd89fa201cb01914c8c0b054c5b085a382a6007c8418dc71bce123410181e50ca246aa27ec1010d2a52da226c02f0416130c244923708ed06262e98189089a10d4279428f802e0a3a226c189236210560a98e5c831313cc27e8415087e054c6e3844d048206222c7c38719ee4dc20c4c01302a6120c6c883b12832421c72880a7031111360a98de6831318f40c4441589fa13cc0a9854f1b8e10fc15181530026007c97790831b22379c5b08ad1092a0ec4101838f09b6249c4948913123621f42338f3b082a3c9c22692890c0a0d241a5865f1c7a168c1d4945d1c8d13f6279858f02a65cf427e458f8546054c6e3820b02a6153c261884724ae218c998975b020e1e4c3d6860f0c32208c04985b30b1e55fc5638d5f058228445b08e47092a01b41c796df06aa38f447b888b2f5a38b44d48ce68b1f185c1608d5f16c212541c7890b09b5153e0a984fd803e2af2279c1530026)) (q (ReplayFast.packedGroup 6 0xf3407e8049116d0f36a1383b9239d0ba63e68a05058a53243b88743003a1d2c16a92d710061f6437187552416201c39280bf04c21ef441e82e901e64ffca8784752392593a174c2d501fa012421f843305d213541e6879b04661fba174c4752446082c12486b485ab313c63b886f18e900763e6801d05aa0ba43d7880f98ee31e44358c4e85d31d2c3e68725140a0b1405f877104c21d0c21982e90ee2098440788cf0f7a1b9c9ff8601078e135430792230d5d0b5600e874b0eaa1f3439282c505aa1ebc1ba82bd0f360f365838b0b10d62bfa16aca05058a02fc3e6877104c21d0c16a82e9908e21e216ac80f119e1ef496b86e7107a180407e80512e2100763a587550f9a1c9450282c5017e1dc413088bf101e4b5c00e9787027a06c446786e7118a0cc41b9836f06ea111c2078825138e0ba41768a1901e60b541cb9345106623f4b8983cd00be22d2462c7cd058a281405f88bf119e1dc413088c50e85233e5128a1a918b1b9c4e38446803b1f341628a05017e1d2c45f87550e4a00741ba82bd116d22fe130802f10f100763e682c50ee21d0c50280bf04c2203c3de92d7107a03f400e80490dce271c22397392b2222de3cd8b08916b293458b8a9304fe42aa393c6d70e4e1104bb948a9802226ea44fc2ed05c9188e0f882508a5714ac5a58a371a8d14ae151852b10da188a44bc897230920ae415905b2f4a382a44bcfe7249a43fa44acfa502823f9a02bcb4b00ae2d82449ce6d0dce20e42ec977091172d2c82d882b0b864ee2444c6a72f6122165728ad490ff06747fe487b8e4e1ef243cc7ad004a1e9c3d091f1134e1ff2432c3eb080259aa004c15f00111f4e3e98b4a8b2729b42c9442f8f5a00943d387a10d4a16cc8f88b150bb210ba42cc137266226ea42bc8571fba0ccc7ed4857866e3982428cedf066e3c521b5c15102963e9a0c0c9bb0ee20dac0c047ef8fde3bda422cfd71fc60f747e1479b8f363cbc0a48ede908342ac7eb90d710e24372419c77104c21b9c42587e1238e0dcc21845178a2e3802120c721048120c640680eb8c1a473a073c0e7000603aa148c847108a2c54a318291051a13323dac0c50f690f0612183c090575ac46fa481f989e205e63a886d18f120564368e40901f31dca9a8c74900b442487f85df202d200696b935e8ff73b4c0a7800a8fe31fc476981411dbd0be619582f88fe714cc8c447f1828a052c7a647ef82a2423a3f4c82310bd1f4e5b1886f16c11ee67f281451e550d161a28339066e3fba2e5c2fd232513be37e804709de59e42e546d18a6a1b423dac36d2c3d022e8c690d902a200e404585270a6605848c3479b82a205147f4479784c2212cb774795a15643c417e91048ee70d743b883068b07160c67840e981d2506ca7840e9807e03a2183c30727a11aee35d8a448ec7052419e87d3072e26bc35c476185fa1bdca90833f135a26c45258a4d29fa00044f9475d86660a0a3a4c1f704a51c8e378871d0b9626844d18a4b11a60a0c0008f068e3701140018f068de71d943e746d180761bbc731943d2a1109962b589fc816702cc0a186d0808305342b68040822702cc132806702251b46298856d0dde0102362c709268919966098c5d02222fba32cc62920b919566098c150b6a3042328c4cb0f5e2192252cd4f1a9613ac6ac4499894a30ec62184991861129661e8c51094a30ca304c66f0cda132c304451d8a3a1936326848f093a310a326cc0d09263072304d33d10c10f060e583c08ba71dccb7e45d1ab42048c3d885b10b4719ac97e459b8b36548c08581111689166e5868cb5021e322a2ccc5991606044457b45998216043460a454f97de2fb42758bf285d71dac1b588d705d514be58580db18c914766078c3d09523142286c2052bb500ae01595b489e7004c3478e00897754c465944638b9e17e445b86648837004c58680d9196500260049092882b3d9417d904e87f7424c391904e87f30124aa042d388fe3812125cf7307be3e7211ccd6f09d635b20f2c01301ae037c5a1409b834e026a0c8c4b32e8906262ea841a82fb042c6ab415b9696267c6fc415388fe3822069c84b0da1007e1698a108027174c069815b02a606240ee821f049a0a8c00f80131b8e153c0c880112bca121473a8d5e8027004c0ad81530312077410f824d15a22b5406982a3037a07f434f8635003e204c8dd88e9118e232435183890716119c6af962b0f5e4f1c71e848528ba3a2c84a8e47211e16644a0415b8ba6054c66c818903ba054c00f815b02fa25bc33f800f0d4505f6069815b002621bc0c481dd02a6007c2a7824b099621bc23184851b8e143424682532115056e11c80d30312004c0ee8153003e056c0be82a310de1a8c84181910e920e2c279417d90de11240c8415b82fa034c151801310de062431a81dd02a6007c35190830b46379c6e3838b16c2080c0f2848f1026070437985570caa194432d97a70412391c0ad95fb124e063c06f89731c7a14441af8e2c82fb034c1518013031207740a9801f089221bc35190831b8e2bb4261838b092a05f211cc5d304710b1e40981c10eb909de29b91448497092c66c4239802621ac0c481dd02a6007c72e8cd9040f00bc5c141e5891e07920cbd095069641a2069c5d301a6065caf2854e832f034c21981968353075c26488292a59065e0c481970472) (q (ReplayFast.packedGroup 6 0x23e452692270e35000e0018044868b0d144ed476380ee08ccade444ba17a3c748a187632a6d002622580090fa11d8e8a18535228d1bae4288f1c80130aa400444738f3611cc78e46e391520872284c9211321112e1508008806b1a8cbb68832803b0054853400988961d4c01a86e300120acc5024009806a1f4437180490012441401a90f1003a004c15b874b0eaa42ac3ca86f705461bac09e80f72486142402390fe8dd700d400486e3056e0b1405f875500921ee407e92ef0d46517448191008dc700d43e880091e1e00d4878801d00260ad442a8151220113b63f884ec8b070af43e8456b817e0c349ed44dfab16217a17bc46b2e0909963408a8d0192471a120c0d92de5022e0a08fcc801300d43e8803500120ad4502406580ca0902004c0350fa20ad401a87d105ee002407b82ed0c5604f401a801d002605842b5815d04ca0e7447e8a4d1272224426f80650116279486a85f721a515ae17b800901ee18ac0b0803505da0074009856b02d21b8c700456b8c56058409e801d002609941ce88fd149a224426f8065011627947eb90d521a615ac3b144df93a23c12132d149217a3c748a291430a660992004c0350fa200d43a984df0ea60a8c17b80350f9a002442b835089bf1f344e394c885ef0bdc225c0350fa10bde15a82f686a31a8c3d7908285ef1d543a980350f720b1405f82f7286a4bbc351945d1206112c35187af228a420c9be833d1fd10bde01a82c50ea61d2c3dc82f708960dd44dd92ef0d461ff43d684c3026d0bde01a835105ee1e6c239c8032289112e01a87cc86a300d416287530e961ee478e8e691cd60bdc3cd87cd0ee20dd426f8ef704a6093cb9a82332396298c8f8931c85ef1d4c3e94035806a44141d482a305ee0ab447742f785760bdc1d482a3006a44141568472806b0eb401a4347a2f205347d14193868e0d948be403585760e941d481930b0600d48c983511d7a260c48b4351855a3fb47d590d90dd600fc15c8f33027e3d7c29b918c806b0ea42c18193006a0ab475e82a315160ae41a8403583260aec15683a905461b4c37582b91382112c49085371ebe00e401a8f728b07064c1a4c2ad0659064e15d819305ef1dcc3e3419387520a8c15d82f70326160a17bc3a505ee44a47f6834913a646340a388e585723cca17bc2bb055a0ea415183a5120e239415c82f712be051c4e9498393060d948494089807202244f249d39646004c57b49d184aa3cb2490c9211f4e04fc7f44921829a051c7a64351938201941a889211259270678283011da501be03789c090af215c5ff49cb80020a0a42ad0f1220a1e544e590aa86a31d6c42a83510481272e01c943a939305a484949c78f5e1a8a4e2cef71eca053484749c38cda4ce24dfc069174126de33793749367065c48249b1802638022c1c1010ace17fc9c1896300aa160a4d7c01b01f91b96322976d0d8e48a2370c6e50dc2554a47fc8ff210526b603297d2934f4404892834b231d25de4448cec92d301dc5084917920a2464841491592d225da481c7d31206171c2de8e469207265c6f885bf1be9239e78a89031e69160e48a891711ce1bac38e85350b05265e717886f1c5926467978ed302863b7a4c1d195220a0d448be48bf917e440217bc2f71e09239e473918692fb25a48c289778a6e3cb24b4c5310a663cc24b2cf4d1fb63fac4988fd68dd71bac37890d8922b24548c9495f922e242cbb5895f06921bc478a81470a6e3dba4b1cf051e660bde17b8f1492bf42c485583491fad2536472918c928b3eb47be834b1f0923fe1a9819791fe0d940cb493f8c1e5dba498c71d0de21cd4a2a94f08ba75b042e99362925f3fb47a683011fad24b6868917d06023e8a494c85f2da65b8a491d1d12dc6218a490c36507f52466b6089b2922f11cc8824915a1ae0bdc89349119506323a485cfed120f3f5c17b8fdc920b351c6af886d1ac9240e1a58f0e920317544b14197832e417a47fc90111fe441c1a3912a920344848bf834b21f923fe1a8834d21d923de27580b891df3df418090aa865b0cb44fd48e9a31a112e86a83011f4d0d4e1a9910721da0d3c7ed435386a6112c1a58fee86a744ac1a98fdc91cf434c17b912291cb449417b90d4917f463c1a98fe888e742ac17b90ec803b1f443e6801d117e239451c87ad0f5e4b5c8a286a922921ee43a587550ffa239c91582b722863c7437a856b0a6611cc629813d028e3444a1348e78f721d2c51c87552b161ebc8a29149058a281485e80bf10f253249b982ed2286099429982bd1e39239645f92d7003a203c77587470ea21414471d6312285235634991cc919f2d2c5b1886b16cd22fe45f87d0918b093483b48bf8ea60b5245bcf111e3922d638e873490675ac471648259fbe43c45ff80672fa513b62768f8e9007051c7ef47fb9f860cf480b47ef9e2a0ccc78747b984ba098416246e3a12642342b5908e87d70b143b88742870f097473687f707d61f8a00ed2e100390ba61b587fa803b0074048c2b50fa100763e882d50d520b1450287cd0eaa007496b937301220dcc1ba8c4f09b20af4868917d22f23cac3dc9177194a1bdc2394091803a1d2c16a87cd25ae200c3eb87e50eaa1ccc50282c5017e1dc43c9874329920ba43d693310dc628641c38c6118b231bc0488c68870f318c6358c5b070e31c2371c2d5026e) (ReplayFast.packedGroup 6 0x528c48f437d801203ec3c685170d461e2c03287b1004a00ac1be87bf0f821e4c15f827304e2527422283211d0e150433f925b0172152418a8373106613641db8bbf105606746b840fb80ca00ac1ba80090f8203ec15985ff123d03ee03287b1004a00ac1be80090f7e1f043b280fb04ba1c2c743844d1cda19fc05c8441088a500c96996a5026615244198695098e047c126817a898f2d2c5988af309b227c2226c9c700c90dce2268f8e862b45e47d1856d22ed0bee79691850a6e460a07dc00900ca022e3e080678f7e0afa015c00900ca1efc3e087651d2200ac12e870b01160c84187878d0d46215c28b8e6d120a3a1c33f935f00ce0acc2a440679066019c47b8fe68117002401580650f821d94351808b120a215c17380170181022e35180090056022c02680c1888256a2045c06500121efc351802b04ba1d94748870b1cda3a1c33f80b906621e442b387c108821114a0192d32d4a13b40ba8af31662067480b90351dd2237c818402b8012019474887bf0f820afc04086a3105a1104222802b120a215c13093f701820bb43c5878d0a82259428b82fb0e52022c04f80ab02ee20ccbe880fb11ee175431d881f049a004c4448bbf1af2131cbcc81990ada40ca045c00927ee1f0440f825300262d2c04588fe85f7145c48286a3001201943df87c10eca1ef4373867f017209bc07d84eb10661914089c51b296503ee8a1833d21fd0306015800900ca1f0448288570d461114220876505ce005c013881f035a004c6bc8bbf03321fec810402b801201943e087bf1d221a8c222843b105a0afc19887ab0182098401582ed062a1e342a0879d12ca145c33f826f00ce191441c87e5103e004c6c74067817220cc47b83b722863e9487f9185112a044a015c06501820dcc13080090f821efc74886a3105a0cc403387ab088a10ec15f876505460bec3c4911b1cda176433f80fb0056027c04a8177103e0934009899d1b1e184495f402b888a002412988c5051200aa07dc261248a02fc024857f0b0e212c45f809501f50bee151800900ca1efc3e082bf0eca145c3c887090e0e0bec6b58509298d0bee17d844c818321a400480651d221ba43c685170f160bb43e0891f0f7e1a8c416833100ce1eac2228441057e15043ce867f04de030409e80ab106623dc44b914281831a5c060467f8c761fd441c40c185da012405e80fd018219fa033cea51d323b1473e80670de25f4a33fc5d90d02145c351800900ca1d9433f87e10fb2224c322863b10665f4498b80b911ee432c402912321a6480c7f346e9801201943e0891f0f7e0afc3b282a30dd21e442c2857f0b0e2094a6894d51db5209600480650f82247c3b282a30dd21e442c3857f0b0a1fc47568eed0f7e532c3d582bf1d0e2094a6a88ee904b002403287650f22161c2bf85850f7e1f0415f804920ce002403287c10f7e3a44351844508820afc3b2867f0fb2224c4cc8645017220cc98b8531100a56147f3887123111ba600480650f823bb43df94cb0d4620b437487090e0e26f44128833108214c41779122917f0984bb081a11e310c1e47f8f4c80cb0c1c0328009117e03142e9878b120d22fe0048065060e22fc3b5826108a21f3c26fc6ff09bd174e48b92ef0ba60dc4b8b49178ed609848f894ad2da65702483c1e7278e56d2481cfdf0286451245fc3ad00ca0024a7a845106120c1c3b58261074a1dd448b8919125216bc45f860f0c3247c4af5890285f70bec42048ff9f1e05247d3450991fe3dea1b5c1491f990c1e1b587cf075a002403294f50ed60e9418382b90a12015a045c08b20ed23fe7c78f7d10e23d32462c4151189239e1cd8f4c900742f42268fdf228600fc12a941b2dd11e560a781411fd11b8606b82e886d71d4c3514197832e1b848a2836b1e5d1b860a6814f1e39065e7c7836b1da5019603281970f9d01963a98064889b450c2b6914485d33d5c7d285df1f5d08de1788fdc82670ba44734065846e002409986a31daa200c3e7884f0e16097415b84df0dc21d643c282a30f2a113417890ed2256019478a444d9f5a3df47c2844d1da5200e099825d0d4600243858ed5100608dc029832101761f3c26f878302051b8637090f0900708dc40148e79e3a3e3c0a691448f2b1e544a282f111cd08de1d288fe8267065c11b813291df247c07b885091cf43b419f912a826704cc0cb891f00121a8c401815f02ba1edc454c7cf0012214476a878509be0b540098a9e90ab37d42da8e0690a33b6c151480390ae0e0c84146e1a226452c2268f1c8267065c11b8197001204cc370878d21061f4c51b87948dc304cc0cb891f21061f4c42b94a30f2a239c0a889a682671b840cb891f001204cc3c187890f1a4bbc3e794d109bd04ce0cb86e10702247c1c194a30012132c97781330f161e1405d82bf135e137e8f884de826702ec7ba80ff2ab6012409982bf0f6e562c3c8885f0c324c6a370c1970d4608de3a987ce832f0eb40cb823706a7110408b4237846e0e944d94197846e0e940cb9082846f002476a87c5074a0d4c84188032e2e5b049b184450dc208dc21d84cc846f4d8c33f8253046d1b8640e86110c36538439886e11629200e1a989048fe33a5c75d82ef00191ee6868912105ea3e8a3cdd7c91ec91e5687891130696452a3b1c0090f1a528a38dc15f0ec50e5619c839511fa)))) (q (q (ReplayFast.packedGroup 6 0x15e36580ec806b00ac15081730012015c9fb8035068a420c004803508a200ac12f809526c61d9c42187450f9d02560b9800900ae4fdc08d8035806a025423987d2812b00ac395800902e6015c9fb8035105a1efc23989d30882027c37594031eb210ec14b805f00fa5e444fc8ab10a6a02cc5a0838b2a6d015e01a84ed0fa602541a9803500ad02562768173006a00ac3e98179012a13b401a87d302f220740048e910f7e00ac395825f0f161e343ce87fd0cfe019448f8105087659ac2c88837002a01f4511842e82f3002474887bf00561cac3b28173006a1b9441981790a563c7413b914682f320cc015825f00121e342a0879d0a2e19fc47b960705f5025615185930129027e04f914682e70e940b9405789da015a0b9c02b054e05ca0bbc8f7106505ce0b987cf006a1ebc239805682e70aa4015411b868a241207ac07f1bf903b636a8790806b00ac150803481bb3f7417a8fd681870c1c7694035805600d4060c2a90f9d02ce45b8fde814f004c40b407f90aa17042db8df0806b3a4401580090e561efc14d82a702ea05e401a93f700fe0a8c3f88eed1d5a029c384878925b625f44198f69052e10e4533824c814f00ac15380090f7e1cac3b2825f0f22161496d897d10661ff458a842f19c207e4116824c80ff002401582a702ea00d49fb817905361efc3958e91027a097c176878b01e603b403f86a306a20b543fe8013084e0a5c02f80a700fa27e2053cf591562011c053407f8e56097c3ce85d90f1a1e2c3df8441088a10ec2a0867f049a0a5c34b86a725e6008403e861f00fe20dc903977902e659aa053c0a7089500d63d780350d4501d67828ee907ba3c9201ace9100121d9401587bf05360a9c0ba817905161ebc1b7837904be111406082a31dda00d43c880b301e900d6004870900ea25f401a40c1ab0e02ce8df824c814f1bf4921409f9fd60cdc89340958536504a03ac60d0c325382032c29b005700ac03287ad0f5e027c03a84ef012a002203ac09f014e019400487bf0f820afc01587af27ee215c03a8b270e920daa053c02b00ca002404f807514721e9c352876504ba1c2c02983210b662c543c885d90b0e419a04fc075005601943d687af00121f0404f80a7123e2e1400480650f82029c48f87bf00ea00ac3d7876501f602cc15182e51f321f4c2268445118902ce03280090f7e1f04053891f01f6098403a802b14721e9c3d687af0eca0bb43c5878d0f3a17248f880cb0fa6110433f8264814f0acc04fc00900ca1efc3e082bf001201943e0819700ea00ac51c87ad0f5e1d9412e870b23e21ff404f88591a1e131c4e9409f8056019400487c1032e01d43d7809f13a6215c483801701821f4a04fc30f10ae2c9a03ac02b00ca1eb43d780090f7e1f0403a93f7012a05740558169013e21449fb8857027a0bb43c685e30caa004c053409f8012019401580750566025651c87bf0f820afc3db949d10ca500a03ac02b00ca1eb43d780090f7e1f0404f8075057e247c04a81631376031436f813a80eb0acc03a40a79a7e34f46a1407580560974004806514721c2c3fe809f0f5a1ebc3e0817b0466555403a88652b5101d6004806500561a943d787ad013e09743b28a390e1647c43d38b150ffa1f040bd82330f7e16cc2ec813d05da1e3418780a706a202cc29392db26be18e403a813b018655ec2f482d50ae2004c0ee8e01023643c47c79147229a3c7406e86ed1ebd046e3f794f9073902ce92497350ae1029e12e8a3900121c2c1be87fc813f04f4015800900ca1ebc3e0876502ea05dc05580a706e6247c04f82e51f32093204fc00900ca1f0448f8261005628e43d387bf0eca0bb43c5878d0f3a178c8f897d1013e0c9444b80b306a2265c29885088167002403287c10f7e178c01587ad0f5e1e4c416867f0236142405985311c41046e08d84a486e7002403287c106e5178e8a28fe92316493488045c99d4639ec75d8e770b923b0a07fc5d9108603fc4304509a28e440c19e8fea84cb1a94017869704ca2f4a277c15d26f9131e82f9077066641a2226ca1504a10dae847836b20ed0df61be817a876f1114126437d888a15c21b9c2b302e90cd60bb953b02e90c964018f8e81ff1a9442d82648167215c9fb8373066a259404f833d0026440c7be80b32201027e07f809e862b462c797853523050c1e78a82f51e0903fe401839d112e23f452682552156435c1cd8fd681f70c1c3ca8902813f3e3c7be88e71f51022e1788fa680570024032802b01f6022c07f82b30056002403280fb011603fc03686a3105a1e3428b85a7110a1e2c17687bf0f821d943b183252b6603142a08315013e02aca3092492fa220cc2ed833511ee18ec33f88891e1a1b9a19acfa521fe434c4989184862b01b428b8905110a1a8c0048a1129c61b9c33f826f06e6015c1c789cd111503fe3c68517120a1a8c3df87c10eca1b9441982bf06420c3c916843b02660dcc02b817b01fe08cc26a40ff8bc60c5448a83352249022e07d802b001201943df87c11d7a022c15982a3123e532c77680bb02ba012407f852b0ace161487890bd228614c4277408b8056019475e82a301f600243df87c10eca022c38586a30dca1e444828833088a110496996a50d2a50741c580b9177e35e40ce90170666406a07dc37d056600ac1be8065001203ec3c683750f82) (q (ReplayFast.packedGroup 6 0x313c1be9787025601941be876718c61db43ca92d716f230e45fc8c2d18e215f425287e52d6e316a3cac44100c91db603286410eda2084095876718c64b5c3ca8b7886270eac03288210c8204ac3a8921b0fa220e43e7880b27c24f2418987850dae11ec25c87bc8f2b31c45fc8c2d093e220425287e52576316a3b6c43700c91d9e0328c0106f90876312821c8d3b0434973889d01b65a2a1bec37d00ca14a62228b7889cb4bac320875103ee1b1a252c6330ecd0df6584806506fa110424143959e6e4c0c8cc437d83ba019410d811300ca11042448c2d25fe1a446388a4318b610ec0df421b84924baa0dfc20b00ca190409593e51e821d443368691075214a43e887cf27920c4c3c287270f7a12fcbad847b0a82001c41c41138256318a032c4e5101e004c03292d71c210196407801309ca044c5a4812b1bfe5e1c5de85dd0c5201946fb94df043632ec1cf95d11aed01960cd8013037e4ffc38f8e0900ca5e920dfc1bf03fa32ea10dc6290b9e139440780131c321a740958dff02262d24a6f863f197607f420b81bd072a129468d885308fa020445c897305460df410d457583fa06fa2afc5dd0026066c4df44e5901e004c70d880f0026044c467978725ae025409584f31c022efc0cd855f09ca2ad421689670aea34043b68dd108fa35e49438ce919791db62e78013040620fc9f38ccf0f2a32f22bac19b085a25b44aa801301be1db433081fd0aea32f42da8795a7fe382a2afd4df0abd1db6275821b833617e48f3821a8ecf1a2c0ce84eb23d64172089c11309de385a089c4ef0226386a0f7c1ef2cb91d8e06c88b9129e084caf6978c848338e46b7960f1965044e96b84ef0256090427781130256313c7009739197a07f452084b1886a36c2120cc4f1c02384c1208d78822713bc5df84ef096204ac70d8c4f09e63744700883f04064a2445c88bd0b2a1c6c62782030b9e17e49a08ccf09d213942f1863f02251d1604395ee896313bc70b84ef09622efa38dd2d7012912c6277812b0962313c7008d7901b25e64b798087012a4adc27244b189de04ac6278e0101b21c6c2f192d7012a066c258899f0102065c272471b89de04ac700813d08fa040438d805980b2025238dcc4f0b720364258819b010e084c27288bd0eaa16547dc882f0bc91bae1d1921b1d4d1ba604e88eb28b504e634f81c5102604e49a946e38a2218c434f81c51026419498846d58c62043468a412ba73a04ac5bc826b80262efa095c12b284e09ac24191cf0c82091496b85710d92157a34ac20918dd19568e785e98c8213ba2c9cc770026385a135c12b25ae473c3208571284e09142af961b0256509c12291cf0c824b5c2b8855f0ba6183c962859304d5178e63580131c15174e65e85c980262fe2135c4850756530c915826a8b2711f4008844f26560a8c2458417189e31ac61c86f9183515c61048c708abf203c00983248aa32f844358bdc8a5b0ff4b9142fb945e0bea272cdf91c6621ac717412b9dd604aa252c1fd037a1292132c511010e16f4837412b8256586c272812b0d264b14a1391cf04924b5c307933111e6385c04a8265049114ae61981c1102631ea132c485189e2efc5a58dd11c1637e46a382030d36043c1328dd5107614260078db089cb04acb0d812b258a509c8e782490c1e4cc44798276862f14a489f42778026310462d8b79161231ac60d80870b7a123c1c7810f155d04ae2778e1b0a1220c43d48ab30d421a4c8e7860b0d6a092430691d9025604bc9ad876d09f613bc13b8849153e156cb4095f922361c0c28192bd0fa20c5c272427789de4b5c13b80948a1313bc70d84ef189e233c96b80950b9e4b145df8e171c1637e40cd88110b7a31ec0e08db108660e7c40381b1208513be0098aac898f4cdc989407380e64762258cbbf189e066c94b42778d2609dc5df44aba4e24c1a0f0c62903360782252c6291a36066c683446381ae25e2228ccb700262fca226cb3b00262bf2225cb0d00262bd2202ccb100262fb21cecb4100262c021cace1927ce373a1bec4e90a1e14b42a38df684cb173c346819b04ca085c19188b9117a24942ca8551278217e21bdcfbb1e86052c8ad4373895612a4645436b9b2e42241f1904c85f70beca8a8db286a732f42588db085f7101417d43459eb60f747cf433787ba45ba192cbbf09c632f218acebd28990c3e6fc84091c010c1ea248d9a85eb070417a42fba9d6327217ac19b29823cf2132c26524950b9640992b881e3157c0788d2484ef313c346819b0d3a12146e8878d107e080c10b8265917a230c2ca8462843b1a2c5c741f9829e3b620cbc63f295505e68a78f91029a3c7a0b9d0a5210a054477e413b8292053c7654105829a3d22076c49f17c9038e0098b78812b08246254065aaa2351201ac5372a72181a015d179231e0d34892400980120a84015400981da0254015803500ee097c0048065020a038c48f95bd28be1a8c97787ad261a51747b186c5052e1b2c36a94ad0f221c6c17682d50026413c8349077212a423437e8394823700640288a0a820b01940768095006a00ac00480e3123e02ec0af86a3020a1f3c37f88a8820b01dc082821c81c7038c3c586a30dc6174a082d7b90f5a04ea076c753005600d421d821d0f9d02ce4be8314813f1a8c97787fc812b00ac01a837b018100d601582a70069) (ReplayFast.packedGroup 6 0x449e3859b04262d145a08b35164618c4288802d038a204c13b421383fa004c23f92891b563504ad288b8837f4adc017961b002632d420d844b080a1d8c0df887d0f2600b4aee885f0b36327441193c707460f4c65383b11da205147c641a9a5ae06a2103c05900d60424003978703ba040409585dd035201940cf926d12e2230cb07841b042506a600982408213001c671848280d701640808013000e0b9434781a9040e4b5c0358695177611446b9810917a501ae080820703520b9402c80072c36004c035864117a60ffc245848300225a743f2821b170201945dc8bad172e07f40e281112e8608a210dd2250ba5081e0038059005e003c223800700b25e2c24141a98202004c416871b105a0b940808059000e081c0d481fd09c652d403241a9800e040402c8013105a081c5c0882d000e120c008888280b304040098059153e086a02cc007020201640d481dd08060b920d4c01325ae08242718bbe80b30164b9c85d280b3040400980590202004c5df82e50ba604040cd80072c3606a494982452562537c336860f10be1e4c00985e32f4a37e20d4c10100260b3c680847d035204040098dd1040636c41898b4a859f0bd41674065ac36004c0328ba12f0e2cb217ac2ed090a0bd408082e5000e10ac24b8ce30806101a0a9c01302a62d2224bc1010026280410d8bbc88570bd4080801303ba4b5c2158695152e086a215c00705ea04041be84e3080f04040098a33043632ea1bed78b0b250bd617682f509090886110845085eb0bd41be82e48443004c110437d800e0404009837d0807586c00985e3177e11fc1f4d78716950df62e98ce3177d0bd617682f509090c4e0e088b085eb077441682e50202004c00392d7012a037c008801305ea36c210dc0072c36009410d42e58202004c0958e0082030b9408080070256120c00882dd005e586cbc393c725ae1b24320881d17a64d8c97f969d09161e4c34187e506260df45fc81c507d2100c9938c1718ce154c08882272652232c5758c56880707140178b7516d2154c08882272652232c2da895d0f762dc21f4ce3911022dca1bec02f184e2f9c6158c2918122dac0e285530222089c3149329118e16d439d959918490c4e5f48c1f16da220461a42e585ca0404003848300220c4c1be8b0715f22f4c22c8af515f62bfc24b864113ce27a493a87e500462d74440844515cd0df6172837d0256001c0808483062600bcb0d93c707d2101c2cc81c5085612b49bd8f1b124e51fc6268403189110ae60c8c15080720742014407800e586c0808483278e0df4189802f17d62fdc5f88be526c616e41c78495021e1e4c43b94328807154cad343e9988e2fbc62e8c13071e5c9a1bec0070202120c18fc01118710c4ebc58c7685cb04042418b09000e0044095961b278e318c1728bf9189e302c2f185b925ce249c26d838f18350b960038011105a040436f8243088d09de25689de84bf1244215411389d61894288858e82030404975825f2f0e044a12fc10125d64d3c003961b04ee097c21a831e84bf04049a780072c360df413b4101800e0404123825f02270c4c13b80072c36044c095840307d20b92201d2d72c361ebc1d387cf0f9a1ccc3bc8c770ae231ac62d963126961a2c2a985b50d7d0c4e13b821f0626001cb0d83e9090a0eac90d8025043e289c95a43e984ee001c008847d18d6306c6278c390df20a8a189cf410cda001c9e395e52c865912172cc4118d6306c62d8c4f040a100a080c277043e092432180072c360b9408081130d5e19b418942e5800e0b9432097292d510df66358b0918b63ce45bc42e584ee0b9400395e52c360c7e6278c7718d62c2462d86d518710b967a0866d000e586c13b821f022604041728313843e04dc0038c4118d62c245418c1b040a16e42538ceb152a3fca172cf410cda001cb0d80252bce1ebc24296450746209c4118d1324690406003961b04ee044c095847d278e040410f813718d62c241518a830b72036c7a7427785ca2fe49a780072c360ed4089812b0dbe121413b83ab05a658c46358c5b0b6a428213bc43f189e001c36f934f2c360c7c304827685cb0b941228bf885cb0c4c003825f8ea614b20acc10f0b724c1c45688b3122621f445182e528660cfc0ac41a9800e586c01281a9001e3d8c53395e504be1cac03b89691086517c13883a9080d0c4e189800716122fe463b8c410486313c5bc831f0cda1a440078c711872173c246961b24c6178c60d82770d360e3c26d892712561314737850f23724c1a18fc0070226313c5148a272c363d0418f827702ae31c218fcb79189e2c24b0d8f410bc609dc62d8651010e041c694431388fa001c32985d2843714b425a83fd07d2293a0dfd7a30ec5056e4b68661271901960098d7108fe3252003c37d0026386c0ad837d0f2a04ac00980650c8206fcbc386af25ae19b433780070436384a169c9d52c0e1f4210dc9b10abe004c2e985751bf1001e24483ab09060194320812b0ea20c4c90d87d10f9e5adc05595d3063e1e142fd87270a3e0afc003859108f506fe09589b1043610f40df422185a62d720dfc57d0ba5056eb9c87950ece0194600837d0912120c09581bf1362056c09589b125ae004c6b98bbb16ba37cc043822082b7157c0ad4767887601922bec1fd00262d2c5208db082b7004c0ad437d98f2))) (q (ReplayFast.packedGroup 6 0x5d42204d0bb21920f84805440789a20bec83c440582be02ec99093db04ed100e2ae924f0b110ff61fe8c891a76127c69a43fd87fa126c6e943fdaa0232ba1a8c3510f5a24421a8c3fd1622043c1a843fd8f5a2a0a1e9cdfd0026317a0f1c26127e503d60f180f48777058c7489460875703143ba91fb0d010d86a6d836127690ea60fe934d284907860f0942487271a34936819f23d1034e34f850d2a7900c642581a1006211d41e780d283c306f44648e6f03c10c9e014801b04ba0984ad980fd0f1a0c9a140c0b505010896962878d0d2632143e68ea10ede08921c2c10d0dc50dce8f8932a86c71f7cad8432f8b124fdc2c5432b85fe451213cc32f065609e41c943518f5a3342185c4b3082d0346035877a812f0d8c3548013012e04f41d4820b070a03442619257108e00449e393311586526441187ad0b66024c1a883d51492185c508923700da0c14185874b057d025e1b980970d520ea41c2973d0fa50ea61b180131ba10e1635486a306e7111404b43638d5211241b942f5af4a2c644ee426b87561f720f1d6872d11075e920832e83ab26ac4da409783aa1aa404b825303ad07561a881d505ea111a0eac1d5012e0d4417a826b03321aa40098b4b03c622bc7378467131a3c84243961d054620cc28b87510f1a0ea43e842f58d52025c129872f06e5075e36f837283ab0d440098d788243014c07e409786a2025c0178b83012e1aa440e933106e5025e09083510d4e1a243548013177e1a8c5728a9f06e618bc0eb8e0b03aa52c40f18e6f131a4b3429f85bb0a2e025c41941e38c5e004c6bc93ed1b6107560098e1b0b9e1aa40098bbf1af21a8c0ea8db10a224a0c41987e52d6d075e00983511af21aa45df83730242075c28b862f0d521a8c34480131b624fb4737898d259a4be42e0883283af082c0098a9f15ca1aa427f91c50172143c2e78e1b03ab18bc34c80131b6207049f688191a3d028608f84bf0709025e0ea85f109ea025c05087f505ea0d8a090c6a903ae09ac1dd81e3247e1cbc083812102c6059c35480130d46241470583d310661d443ee87cf0eca1b921e9c0130b761444948898910fa16843cc8e1a87771aa41b9c24100110d7e2578db086a301ac3548008862b263c18a8994822716d408943178b721a72020c53300810c4e7489478861f004c32642f58c8a5aea172c06b088d0b3e1b68968859b206c33f427d80d65c4213bc06b081909c60358488848301ac24142298b0a1b12110c06b19dd086eb7b8c0684330eac2a5421789ae2372109c5d70a8506de035954882af06dc0ab4025825e00949b44207a82656d4a6d41ef8b822d020e3c79918f9071641f9347040a231c48e94d6837f386c0098c7880d701ac00384410d4506ee00386a2835336bc0098c36832b001c40f418997f6004c65f415382ce1f32084c49306e5035665c801317e901ae220810100d5034613182610c2e2a12035c4411c2e20b408080d510de20b403582a308fa0344084815309622a7c551840f099a06ea0a9c0d1105a351c03582a308fa374408485d3189e080c344862d000e2efc12684e32b3a06f42b888c71192119c7378219019e054c5a586710c060c3a0a9c62d075658fa084c43f105a313c03582a308fa37441018689000e2efc0848b4b04a65ee46d881c1280e165c6fc85710812380494491e32c3904264168a9f154601ac15185570756178c08483171b6104264168bbf189e01ac151847d1ba2080c34481c10b2e15c40a9818f0211054e4848a72821318b408492910a7e16ec700835f1bf10426416806b054609c40e080d11a8e11f46e884a110262a7c551862d1312263448989471cde107420c930704fa0ebc04082bf0e661d2c3aa958b07fa59ac6fc885f0b761444307853881a3001c06881091c290346437862d105a034403582a30ba611f40038c4f1ba2054caf28db082a70cc49a981c509463c6c486898906a20e8c3e6878d1c02171429f8b4b02a6382a068c00701a2004c63a886f01a3034406ac0071c290346416806b1a023ed426586990c5a313c6e88689040606240e5897f0a32178c5a585bf0d5626244c5898d08ce1cec10b82192512063c0678e010352384c21a8db101a2178427492630f1a270a068cc4f032a173c3f387eb189e035406880cf10fa080c54e8a9f15422a8c68084cb0662204c0df865f1076145443087150a26208c3c3859d020e26dc11f41bf923624942aa81c711da0b3422a8453082659944a041a98c7a0ff42fa4189905a01ac6808fb51ba2313c1018a9f1546001c5df92051b6207042cb81570129054e9e381528213004c63a406b80d60406009810880d7040421f8c4f000e385465e81fd0d120bb42428bbf14e206245a593c70022351c6d89279118e01ac4644189837a313c0038e1503fa1a2406b82191172119c78d898b25f64e94b0e81070bc65a3c7004153934a19ecad0412b8b8e17146f74109800e0b52080c2ed0ca61212035c4671cde0eb410c9641260d019631c845680b319b48da40078202001c02c961b00d65e1c084812b05ca019496b822080cb077403297872c36004c0c4815317a60ffc245859b03fa49f41dd853a8313004c2228cba825701640358109000e5e1c32181dd0202004c1678d01005e586c09586a1040e06a40328221076a1a4495b81ef031206fc241961b0026) (q (ReplayFast.packedGroup 6 0x11ec06383cb079e0192063c5cb06d214ea032c42b0a865394032404b8b96177c31c85d50482082c25f86a70e320c8c035842b000e494c4b781d10c361874063828d0cda11eca72804b00ca119c183404b8c72012c0d6428d84161a9c21584ff0e7e1eac146873083df090410584bf0d4e10ac00386970bbe172c05c92530c22186c06384ff0dae07ba063d1d5097e159406395d3051107be2e58719063210ac0ff853a817347542e585df041612fc3538719063201ac215928b0396191c092856509fe1b5c3d58eef052a062c33c969f08f5028618c800701720aac0f780a102fe0e0c71a85bd0bbe1fa470f43838f96001cb83851681430aac0f780a1000e05fc5ab41ef855602e40f7838302fe16fc2e383190fd638721c1c1ef0556028405c83190fd605fc5aa85bb169d07be15581ef01720e0cb83812f2d0a20521c1c2ab03de04040bf8cca85570c6405c87eb03de0404050800705560e0c2e185b91982388cb838832870702840f780070556004c58242ab8b8a17045a941ef8142001c15587ef168e17140f742ab800e02e4050817f0bbe0c646fe8b430fd204aa050c0070b6e0aac050817f1bf902862db80b90e320c6405042ab86321c6405c85b70556028608080070482028406a42ab81721c641918319000e1fbc03f812302ea0e0c15587ce8fdf02e418c87eb8bbe1fa621580070f9e1d4428986a310861fa22dbc3190e3202e412080a10646001c3f585b70bc6048c19a47eb82fe001c21582410bbe172c28b877f895e4e0205cc7b10f5e05fc3b2842b0f56172c3df853b0856001c35180a70a2e152c166807f0172191441c87e50efd1f9e0038ccd0202381a3e5c007198e04046fe47959f7e0f747e544e19d0a3a041ee8e88844f42b480483e1215106567728f028203040422482408203001c0ca879510de06540808da5087637a20cac1010026001c40f8013063d0406080801303290406080806b005e09c4009881d26c61e4c3e5824127225d4460d85e3044e0444b5e9405161216dc2708c628f97004c0038c748f771dac2eb4295874610ac38c82950a75146601185188f6f0044120457380d61edc6bc42f58aa615cc3bc82f48f6f004c0358c2c8f3f093482a479d9842004c6b44797985e5a8409f8f948f2b004c61f47918ee20b9a3c6c54b10711e2e2a589008f0f1c143e54785a2823e8c17891208e2f1bbc29887172cf5180ea6e86028eff001c053806b103e38546bc8097033e32f49b091e7110d1216344899485db0bb4242440585da324a1d5c2ed08090a8e17683aa840f0bb410341e383c60a8a1b0c2ed06c100c601882a2864f0c9c151477ba8560a8a112c2250545075e0eb82a284d709ac151405785da015a3bac2ed267d0c56176831487f30bb41fc46eb8dd60a8a078c0f105451dbe17689228edb0bb46b5476785da534200ec2ed00391d8e17689288ebf0bb4b52401f803e0a8a39dc2ed264116161768584839b0bb40e644fd89fa0a8a1f2c3e505450ca619482a2885310a4151421984320a8a2a0c54105451cde59b82a283cf0bb40f3472f9a4a0a8a393d21b05451be617689328dcf0bb473346e385da3aba36ec2ed1d651b561768d028d8b0bb49ed45ff85da17fa35fc2ed1a551aae17686dc8d3f0bb43cf469d85da56d229dc53b05451a6617692d28d2b0bb49d7468985da48da33fc2ed2dc50e861d082a28ce30bb4b7c466185da1dd232fca190545194e176940c8997132c151465185da5322326c2ed297d18be82082a28c530bb475e460985da4e0a301c2ed28dd17ee17692ca8beb0bb4404428785da0a1a2f8c2ed2439178617691fa86430c84151427384e60a8a13dc2ed04f50c8e19182a2861b0c34151431186220a8a07cc0f905450c0e18182a286130c2415142d785ae0a8a16dc2db05450c1618282a285c70bb417145df8f0a0a8a1d1c3a30545175e176879082070bb408142e785da0b9a2e5c78b054509c6176827081e703cc15142d985b20a8a069c83f01a503de07b82a284f309e415145a19cf2561417482f12036177c89143b195f60ec457e459da31a435417e914484db54e41364599a126413c17e907688271dc424941e38826078a018c413006109e620982788b2f104ca53437388260dca183c413060d137e20984de8b1f104c4bb429188260a421c3c413070d161620987968137104c04d41a38826068a2bec4130ebd13c620984f08433104c10c40238826008a267c413099d156620985588aeb104cbe14541882615022abc4132cd51556209911a8a97104c736454388261cda29fc4130ff914ee209879c89cf104c27345398826342208cc413023114b620992f28a33104c93a4501882614021d0c4130741145620993b28a27104cb49450d88265a0227bc41309ed13fe2098f1889eb104cafc44d7882613fa265c4132b0d074e20981d28343104c0d044b588261fda258c4130efd12be20991f0894f104c58a44a38826212a250c4131339125e20991f88927104c3734489a7764ac2243d0d70b96451a242c2a3065a534ca6d44838212352465f447da37e48fca7244678826187c444822f23d9115e38396c688ab17b434b4453a5c60092025c04b2cd91146209979b08572a7c0098a2681fb03f4196441d84c20974ad988c0883719b4a2844199812004c69044139546004c514440d805e) (ReplayFast.packedGroup 6 0x45bc7d0916d01ce44f2012c42b0a820092025caa9014205040f680050e3201ac21580e5009601f403d82930a761f5c30f80e9906e179c403404b8142172c002871900d6012c14c8125052e03a49c5872b2d81049621584270a7d03a6215823c80971c6400280a1028203940f680e900960944a8640e99552172c002806b270a20dc222843b28fa0944a08404b8e3203a4025847b048103a638c80050142050407281ed1552001c060909d03a211ec0c286a3106e111421d81db28f9039635386a50ce619d4a86847b29fe3b22050c141066a07b40bf871906460c642b98007014244f47cb911507be00fc05a915d0766455437e856d04aa27f407488d90a4e004c44c83d302560392050c33503da05fc1918573014243e47c083df221e0ecc073910a81430cd40f685cb02fe1c642b98291029e039c0928333072e23f447c8a4d244e0282092d11f07be0492073c14f007e1bf42b6825524862364009889901cd0a4638c83231f120ccc148433582820cd2148c337052105062ef8140866b0c648ac8719068a443419a829183da172c002806b0856001c8418905088a10ec29f84cd08be0a4401181b0868b443438c8335066f001400390830652241219ac33322610ca6bc58240851b1bc478388db130a1cd439c871d0a623dfa11dc013047507b619481ed051a0902194c1ed0e32001c12086170d4507b60f68240859305240a18ece83df051c3cb4105ad42054408241ed80d607b40f786c9037507be2b9800703da093404784e103de2aa40bf85df000a0c8c18c806b085620d441b87cf0332146420687a7108e495434b845d2af60cd416482aa833305fc0478323063215cc003881f014e145c5df8a5303323fd47fc90031ea600fca2141ed887207b2183c6a50d450b261a887bc85571e547e241ed83de2aa42e5817f0bbe00140478323063201ac00384452716522440387d70c7a07b41278099052e001c12781bb08565b4c28a87bf026e0b543e982bf002600cc05680f483db111421580072c7a0cd40f686a30d4a033450a87bf09bd0a6630b824083df090421585cb0bbe07bc0dd8295895e155cb6941ef83de1924120842b0a82496414442918aae4d8a0f7c24103de0a36bc582508513172c29d84a30fc50946003881f014e08ee04b8e1483df023c2b98007049a05da0e8c3fd0906042424781011921031e20480c7203e0f7c81340c787ba3dc205cc0c7017105ee24183fc82ef0dac7fd9006819b01dca3e40a18d7653c2012c7d7291100160bf80a1011e10ac2e58005004a1efc3d78e870fb61f7c0668573000e1a8c28b82cd10721914b038177207e438c1f1919e819b00142e5806b0856009474387db0f5e1efc00381870d465f2c16680cc8183001ca99402586321c64002806500d600944b583bd01820ca2032c421083e0e02012c00503a21f7c3f0802500ca217c0bd406580ca00140e887df0fc2001c43386a282f711642684065800a07443f096a90fb6009405083310e32023c19183190ae6001c0bd8449088a093403241d1800a172c38c8319085614ec14c81fe82f70bec268919d20720f8c86f40e1888a1a8a041c4af0522217a01eceff216e42cc29a8832800b00940508319010600f407083b30482112401280a106621c640478323000e54cc00281f30f3e41b47b590a1132623b45268254800b0094050808f06460c64002817b14ba415485089b90dfa112c080924281c3001ca99907c807b028404783190ae600f411d90c0807b023c05082410892020c01283310e320c8c00381d11eee42d480880b5132600f44789227113223e482a81ef01c2004c1cc41d1814215cc22485cb0bbe0cc438c83230856001c1a2828907ba44744c988ed149a09440e842898892172c2ef80a106621c642158007203a264c4768a4d0c5e09463df88350efe1a8a11dd13b07ba40920f7c13d029609440fb800483a315cc2f783370c5d06b642f86a282831efc21580070ea6137c35140838856001c04181410d46150439e853b0fc6212412041418106172c21581410a760904215800709464ddc35141418632524a041c5cb0bbe10ac52784af01060902092d12f2a0e44ca08fc63b019b19240d840c7818e43841f090cc818f0f8c1ee916a817340ac80783df2079019600385730f3e41b483e8f6b2002264c1f188ed214a293441a85ef2145012e1058240806741f47b581411f9d00961918319004a00cc08f889a806700940e5804b0066581c04783230856001c03282410d2e0a2483a8b2f024a07c4063854301720172063c20b0d4e176c971924f08ca508205cc007004a09043a4907480cb12fc120402580660194120871900d612fc10580252d461c1cb63884908f5019638c83190856001c12084bf04160a241d08241097e0a9c1bf40338482175402586a70e320c6421584bf041600cc94581cb165e18f409480c70dae2124292923b08f500ce10584bf0e320c64035842b000e494c4b781d10c22172c019948529ca11ec3ec81ff094500ce00384bf041607444b7871906460c64035842b0cd619b423d94e5004a08ec14480cd077605d2012c007097e07441059253089202841988719011e0c8c215822f004a00cc852906d1ed6415437d80b505924b74476404b83de18e42ea8241041612fc3538719063201ac215804b2516072c2ac80b90cda))))) (q (q (q (ReplayFast.packedGroup 6 0x39e3b586ff0bad0396070835b025e0dc409187b12c36001c60280e525d63bac396824925ae1f341699245087a0bec8a082fb023d039616b80e106b604bc1b681230f62098407380e50a421d04a7187310cd6183c09286b081cf301409780e901c20d6c1b6837102461ec436780e70256586c17d8331041e0ed4203909b20c2414409695e3057e4f2484e97d10e4614c484c412d8eaa0af44ea8ef921320544299839c82571b3c0bf95752cee20f412487f92f7d039e418961b05f6001c845961b05f6092459492d70f9a0b4c403924501ce13bc1cf4125942a0922074c12f024603a421c860d04924ac2073cfb322a643848cd80e7233903a61b887b106b610cc60280e1024620340748755024a49143e64125ac36001c96b82d3057a04940958f8f228a3c74403814d15924ff48ab412b89b2201c1cf8b4b06f605440fc4125919e05e408fcfa322ee4344073917881d30d6c9ec40e58a76181424940e186b603143d880e10f9a1a7433b40e18f620d6c0748123025a031460282df01c203942eb87b106b61f32074c70b0f0d0396130880d0d2622ec2ad86130a421c2c2c5858500b6133a070c26100a64dbc0d0869309ae13dc915850c818316c42d185ae807700ec38b40a7814e30bc00540a7985e04ea050c7250825023e26183148107008c548407380e6131c057407380da01ca03ecc9d0022329a006c981106a1f44000c06b000e0004041948b00fa0edc000808300d6023c21585cb001a522c29f8141088a0662047c001010601aca45843b07ed020e21585cb001a14fc00380e10856172c006853f000e1a8c2a0800700fa0934035842b0b96003429f81410d46029c0cc407d800e08ec00685cb0856001c29f881e807f00fc8a8407b8fc22132022c931051900fe7c890bf126243ca01ed15f22320d2c87a4025a1de0cfc89a400d8002001622c824080071d4c2234001807e00040028719011e003400186a70d4a19cc33a950d08f653fc74d400d80fa00fc00081ed0e32023c191842b0bb200343bb8e651ce614ec0a5872b29e63a7a001c03f00d607b401e85cb000610ac00386a30a7e293c213853b0142111a001c03d000e009400186a2804b172c0359385004a01ea01ec07d007e00040f6817f000a1c64047806b000e01141d980e9106a0a9c222843b010603943959703018200f2072c42b0a760a5c16681b281832414419833921ce439429a8f0a810700fc2e585df0e3210ac0018299010502d65ae8b4109d62d0a022c06b0856150401f81ed05520112053c085036102860f581f5031501f6000808f063201f486087bf218600fc2ef8005000e0a9c780853700061a8c3728832800700fc39581ed0b96177c002842b095e155c05a800280fb172c2ef842b00fa12bcb69824080fb0c64047800503da000401f8719215e431c74a8e9300d6001c48286a3069e0d34222843b1fa642fc03b84d5046a0a5c466818a807f00fc000808f00fa050482b407d83da07c412081ed0e320c8c18c806b000e06c4129824d027a185c050807d030608bc6828174814310ac00385410d4501f638c86170d4e00fc000808f06460c6400386a30b96177c215878b00fa14ec3fa828880fb1cf439490c31ef242dca7990e6807f00fc21c803f0e6600040f68719011e0c8c18c8007057e090403e80c104a6058c91f407d8892103c824904b208e3d7438e8333050100fe39981ed011e0c64035803f0097111c0f982be807f01ac0f687330096047c01f404b955207b42e5817f000a01ac215800700961a9429f8329099a117c22e975108aa008c3408d0b0ed1012e000857303da063c3f283e7121e0ddc0478319000e0afc2228081014e077c5df403f88561504ba640018482000401f873303da172c2ef806b0856001c14a86a30a82011604280ac80071a9403588070bce4e2c554812505ca0a5c0f5925080030004035802503da05fc1d9803f0de2172c1918319000e000c02288db130a012c9c281ad00d61bc418c832302fe0ecc02288db130a012c40385e70e66172c21580070d4610bc1538548800700040f6817f076600fc3788719064601ac03e80a10e2a4e2c395882d0e6a26844d1922711a653c47838f8700063eda050c42b0a7602843fa81ed00d602b205ac06b085614ec3fa80ad888a06c2050c06b085614ec3ec8001004a07b40bf83b3007e1ccc2e585df000e201c2f685e7060e06b4351842f0a2a152405280ad043501f6000806b004a07b42e5842b000e02844169385100e17742f3893d00f6149c03e40a184aa236c4c2800100d600940f6803f0de2172c21580070e6a1ce438a85270a761f6402588070bce01ec03ec42f0d4501ee00381ac80971114025400180d607b4047803f0e660c6415f81f30002111c00380a9048100060f6808f007e1ccc18c82bf03e60c8c38c817f07660004378804a80031bc44d089a31496234c12a94f11e0e01147bf8f8700021c743ae404b905a01ac21587350e2a14ec3fa81b0808b0954a788f92807f05042b9804b007e0f7c8d180a102820c8c0258573007e0f7c7de831922ba1c6489981ed0b9605fc2158007029e039ca7991a1234a502439585570a760b34351403f809605040f685cb02fe1c6419183190856001c8b98fa1227a447c37d803f016a3c1c4689227008a45c42ab807b0d4648e42a091f680f7) (ReplayFast.packedGroup 6 0x2c6c3c981c11ec630e209cc1310026049458440e38262473c32180e28263473c3218eeb02622ef409881251dd62d240988eeb189a04c43498f411dd604e46fb961b1c1216f496b8e1102fe04948e7860f284e001c132818509d223cc20d8d4510c2043c1198fe8827304c409291cf0c861a4c7a0961b1dd6001c6fb8e09010e16f462680d71f4e0fe47974131826204ec0a281391dd6473c32192d704121a34092860f0d263d04b0d818511e64cc46fc8e0b1ba2351c04385bd071a118a0a2c13b02723bac8e7864325ae04c410481250c1e1a4c7a0961b02fe06144798df91c16351c132810f09d2375420d8508827704945a54139a39e190c5df4131a39e190c5b78125239e190c30792d70d263d04b0d8eeb000e061457f8095188a312447980870b9e16f409896a71e5d04c6533852a824b04946278693239e190c94992d7024a3bac1928094824b3bac2c980070d263d0496b81250d264a4c8e786430b92004c310860f25ae3d04b0d8eeb0ae22de462d85e30b9e06f428881311882097c09c838b1872579460d413180264f1cb69801118361e4c61c9695102652a2092c4dd2456197a08fce971d8e0bf475d40e780b64b5c01f800701ce4bac3208eeb048606c408f86190a3629dc0928069206604b405a9030825b38042e18df8824b06c46118b2d1ae635bc6b682390abe170c81f411f80b6039c97592ff0cd619a432086a104c21b742d6822f0c3e1df427340e780b64b5c01f80072e7206c4403839f1af201a481b40798b5616c411991c880b70f3401f805b25ae384a02dc07900b600fc070961b0ba6385c6278e1b1c022d2c6a384e501b2042c259843d1bf213542e18ff3299e3ec203cc05b007e174c6278e01169607f406c8393087e35e202dc079007e092497583b500b603840738b4a820b19ac4c340e79302039c06287b52b8a13f4403839f02e5039e0539437006700cc0738f47029e3f22073c1492e29029e4eb907d1f9e051477d40798492038433086dd00cf1834958405b81c2016c3e180c1030a0314335828480b7038400382b500b6019c062959103ae1efc0d9406780ce06642d64067856a016c00380e100ce075c5018055085200fcb0d860d0a364ac41248753087e10e4403839f09aa386c2e98e01156a50548cd40678f7e030202dc0e70249002e082800b014e047a01fc13b02f2016c0c2812d00ce00fc070813b018a05e402d813100f24c6c1739591000e19acb7587c3056a075a096c067007e038409d80c502f2016c098807926365bf4173959115565714b0d80070d420984ac781830cd219ac336866f0d22538c283812d25d6190412487d10b1e10f4181881b09ce5b0c38984b507a9074e0098b0880cf038401f80c5027605e402d813100f24c6c17387b52b8a0c2433b806703670a140ccc66b030b1abc1dc86b482f3061401f80c501c21a4c2ad872f03ce4af202dc1b3290e066402d92d713aa0614070803f04c25e1c0bc8163025a4bfc3a3873d09ce19ac33781d30ed619dc90487bf0a7616ac30d81db036207b625a860083b7017408c83cf0319074e97f866d0e8e098439e81850276004c0038a030f9a1dc4050838703a2174c62d8b7918e2129461641d18026318a0d9c03f01c2198436e860d0366059c95841b381c200fc06281e70c05066696b8198835b068427a419981c200fc06281990c52079c3e34199a90e066433b87d08333521c0cc818501c204ec01f80c5000e09843bd82db035a4ac4a43800714061decb0d86a102c6091c27792ff0a821f3c334866d0cde20e43d485a9096a187c2f9845700ba074cb6141adac3617a20ccc05b030a00fc0708199245a031400382e703ce536c3668167076a14120ccc05b245a061400394871406062e96b960680b700fc08e8185018a04ec070826114ae0b9cb7e805b02c64d3a02dd48714ae18fcb0d80072b1e57c438185130e7e062c02d8a030f7e5eea0c5c0310c9e13520c2c03f0276038452c81850c7e146caf88055258a5294b02815f07690616070803f027629640c286930ab60cbc02a818b0ad647f449d803f027603842ad87b50d260cbc1da9559057d062e0af80f70c5255d20c2c03f01c204ec062921702be05e6b0d92eb09dd00fe070803f0cc216bc3c880170ca21dc42d686190c1a474ca7180132c36001c1308c5b02f21f043e192d7239e141c2778839096a194c15c897d11d105e601f801301c2306c1c58661027616bc328961b01da1e44064864d0b5a184c8e980070d4203ec8a08b0908de2a340ba84fb0d224c0c471403f82760384b0d80ed007e13ba08fc2c91db903b6009817901da307201fd2ff0cd6061428d898125ae3bac16992eb105a148c09d80e12c36001c222824908761d4c97b84d52b9219dc9fb811f007d06261398a02830b16b43358183a5fe04b20bcc49b093a062209dc12d25fe19ac96b92eb04863bac9ff801301c2586c63c8b0918362de46388c63093a04ec8e98c5b148605062208c2c82773bac63192eb04862de49ff8b0925ae08cc09d8c5b2c62021c2e1839482774bfc33592d71dd64dfc3a893c90c521df2096d61b09dd03863d880e1018104aeb008446820b07bc08240e99e663c7417e8f0481cb105483b40e182460d6c07080e5024a1dac3d880e90dfe4f62092c00729b60d84838805511a903a641885d70f99)) (q (ReplayFast.packedGroup 6 0x4c41eb90ca82fb09dc8658130824b04945418b1081bb03747a641418d421754348814082f305f4669810f192105ce20295a2828b1dac38585d68283198433f88d705c504ee03d8c22826301ec6bc412f818a079a07fc0ff094504a6010907080f7004c616406f802601ec037411b8b7a0e12071c05301c503fe36d817881f7057c67d40a184c20282078c42506c503b613187db092503ae130887881c70f6c08d40d3904603fa03bc12f00ed02be038813d109e008400380af0c7e3d049a784ef25ae19ac3a880d30bc61394ac791d3139e146c9bf93c90492049ca52935f04de0bb43be40d3909e13bc0e884450b72213c277844100262de46388c2d0362067481940afa5ae004c62d802103a2213c277801318e211040098c2d00e2004c521852880e725b44aa896710fa13ac34595fd027e00b2038c0131612001c01080730c823004bc386af25ae01c42e883a70d06004c6318a2716f2174c6358c710aa6127c2e780d3188202bc75a87510fba1f3c4de87651d0e152c2eb81ed1072301422b803a815f004c6388c6305a655a409c4071af0e01cc60092d700262de42e98c7100e23104523814080e33004038803f0c821abc4278007290600ec20f84d480e3213c60080ed2f0e008405780e30026318c5bc8c6b0272306c088807081c702bc4278c0101da5e1c32086af0cde19b496b80130042038c5bc8c6b18e2306c0e281110f32198c1c58c411192232c73788f50cb20d5461682c1036d038e3a8948704d61f3c2ef87bd0e523aac37240af9802174a03dc4eb18cd01de3d880c080e7213c2774071853a5a5a027c53b074609e201dc66d1f05008601d813100422d2a01dc03b026205140ee86931dd6001c027863500e2313c03992d7012a066c9f392871ba235e42408db1078606f46a384b913b22e1c8e493c280e707749ee871a80e31a4c09892931979013e34981311dd6013c9498cba809f3bac098814503ba1c6c2718c4c807704c40a280e30d263bac01d804f252632fa027cc5103ba138c38d403b826200840718b4c8043509c01d802101d60e24962813b1dd6038c0f4804f0bc606fc09c84ef177e071c6a3406f9be2004c62a404f874a008603b8173009e4b1401d813b1dd607a409e800701f60c3423980af004201bc1ed8cfd00e601ec0a490bd20420f8c1ee914d00e244da03dc3db21aa40cc1f183dd232201c48b1407387b621148398ff100e3487c78b847c80df038c09d81e9258a013c09e8007007611cc057805f00e201cc0b9807701f60c340bf85670d4201ec0788fdb1fae3fb473d876104d23fbc46888db0ee2292c90986b900dd03c60a4918d21aa440413488d111b6292c90986b92dcd01ee02f807102fe038c2b380070d423f7c85e8ebb229243c437b826911a2236c52592132a0a1e0435c914b0eb201be141833100f621ec037407782e605fc00382c5027a04ec19380f1009e00ec77581e9025214b403b822d09420a2c1bf4077a5860c6c223404f800e04ec0f492c5009e00ec03b404f800e05fc0274173a58a00ec09d81e9000e01de09e80fb07f211ca01dc03b130201dc094d1cf00f7038c31b822480ef001c01d817f13021f343e88375056a0b12027c0f90311013696b922a807704f409d804d0c1208bc115823325ae05cc77580e303d21a4c00386a1009e0e94b8081af0d5e4b14305860f26664db414782a30cf604d423b8077007610cc0ec843107ae0ab436787b90a160c3c0d9403b800e11dc34986af0c16038c2b386a1055a0cb406187c50f8222ac00383470932035c7d38fad1f5200ec7d2404f827a04ec0268609045e08cc96b8007083a013c1b09413018a18a40f3869d025201ec2ba412b878a0f24223407b800e107434992c50f9e4db43a091c9079e1552027c13d0276013430481e9000e04cc9629332809b04ec115823302e604f40038015002e04d41d2804d027608ac119804f0306006c003813d002e05cc00a8135074a06642aa85d90f061e2477580e303d21a4c35094130bfe15fc67084ff00f61f641d5812b0f7e0aa41c0404d80a60134099419985f21b14162418382e604f400b8015026a006c0bcc6d70d960e940ff404f833204ec115823302e604f400b8015026a0d6c167801b25ae1a4c00386a102f213e4915804f0a06536c10387830af6060a0bcc13b045608cc0cc858d0f1205e4349858b0be2001c8e483c70aba006c2498173027a005c00a813506b618a475b41b3812a1b84627419982f204ec115823302e604f400b8015026a0d6c167801b0d26001c35085ff0d8a01540cc82130b12106c20185f123920f1c27841998f121e0c2bf924503074b4427f4179827608ac1198173027a005c00a813506b618a409d81e90036005c00387cf0f9a1d043a5869d0962000a0b9d2d70276049c91e855b29c604f407186931dd6001c0b9801b02f21b1439d8055065e15f428685d924661f843ec8277219610643ce82c3225a4484187839e82f3156c3498007257a162c0f384f92456504c3e0883082e7156c3498609258a4db20a2d39d01c63bac2a88bbe81d703ac8ec40738ab61a4c039413b827a0f3209ccc5b002637e2098c0e30ca9049609e81311221038e8e794270c860494071824882632a0caa740e3a39e183c479813901c604c400986931e82586c62d85e3183616f4087838f18fa) (q (ReplayFast.packedGroup 6 0x3440e8005088a01ac0d882bb01090016a43823d088a15cc0038253000a05da028d57f0f5a024a01cc06b04e2090401c845b006a4e2c182842b00a21b3c3808538807300d401c82710b9900e600380a90071017e3b8837280a310ac003809e807309c4230845b000e0c141888c05006a00e435187410e96067a01cc06b088e07740008573000e1a8c84186a52656183c30e8615007202e410d80c706820cec11382a728fa03340ca805f045a069c0a5808880731a94035844703e207cc02586df019a05c201ac27100021d4c4c087d0804700e401a40198042190400c802325ae0144056801b088a04c4010800701b6004c057852f16f659547ab40db83ca01a47ab40ad80320e94098801b18024b5c5c580578ba606fc0578e131a8e313c0c88bbe80a34b5c0564019803204c40108641000e015c2ee80db00a22814202876b2d46175c7bd94e101c6073407897c50495038e00c800700a22814320802101b61dac2eb94e11042015c20285dd2d461c2400d817d0daa11ac0df918105d202bcbe28c0103b101460108051080a4b82028c0db017e015c2ee80190262001c0c1811f0c06014440587470fa101460db805500925a6402880150c82001c350925901c605f429288210845060e06d80570bba04c401086410ed65a8c2eb80e31042538206dc0570bba00640108007123e0b1493284052d46060a02bc019004210ac00392e1080a015c06d870909261dac48f9265256e08a206dc02125c2101400c800701b6247c0c192d72d45060e0e880212ae61be4003817d07aa060c20f948325fd074601086e681b700849708405003204c4320801b000e1dac2eb870729c255cc4108e3901c63dec06d80f103a2037c62580af18e507467b983e31ead036e0108e390262001c86581cd16ba036c12541cd971606c2071c00701c606de05f802102050066156875324c219043a981cd055a095c41c829b0d3204c4010882d0856001c3af827b0d2a152c00c82510eb25f2c0e8876b1cf208ec2d081b70dda2d7471c80db044a3df47ce83910faa2a6412c87651f590966390897b24cd07460e882f884af073401089ed0e1e175c3e842518042001c1d682b302ea094417c82558c521f32128c70b0bae1d4c3794227844e09441f183dd21f5094680c83df202908f6bd082410036002204bc097189d08ee7d48ef5228d08e67b2908120ed08d6849907705fe3d920b8c171096e0402118c049057d08b67a28f5107c23d2a0d3cfc11faa0f847ec41a1834e4fac26b8523034108967c68f9b07c23d5210dc21b044a45d41ee9044844b0f8c1ef902c843743a480983e1219d061e0358187042f1164abf88608427090400380ef1c1d00960128339066644420cac1951dca3ca41f18ee6833f078c2308a4e8203112c0808b4a80831bd4020418998de004c70840f381e60622077c0070026040416a978b17f100a600d859325ae384c01485e3189e35e40cf839f100e001c8c8903703620fa42dc80211c0100a6b0d882d0bba313c6bc819f0fda49b44b888c3100e00847008c4f000e40dc0d897392f0e174c077802883f316e40fc420f972e2ecc2548bc0841b0e943e6415b81b21a3c3c7842d09d6056a08ac633010e0efc08a4207a5ea17e20ffc48b2dae29d20fcc68f01b21b0c1f9818f129e1c420f4c09505d207960f281e883df38345a685b91c0507b66368b0b0b7231920f4caff01b6311a0edc0af0a5d07661a98e1a822f098404f40fd82521a8a05ac1290011020e010800880df093c1fd404584a60fea014c1d91699008e958816d20e1006e01184410262006c010881d0c82001c022808314ee00a45ae806f23625cecb4e81db03625bd40ce902920620ec400980b4805301140144083808a020c014c43b0051020e7a0868315221f940228023088204c400d844d16ba01bc8d8973903b64c9cab381c115f501be022844107fe2f4c00d84cd087a01ba011c42b0106008a022c4412f16011400d844500df04c400381db25ae09240d8887f16b90116008978b0882045c3d0864102620ffc00d80212c36207441680072f0e4bac35792d7036203f401d83ad25ee1d4ca7085d727ee19dc0f4884502ea0a9c13780ab2e2607b4037918321fe434c022918480df004c332854f272e044403741ed80d2408481a839b202d07a60b196b481fb1104320969d08ae4bda014c81d1802591c97f401b8052004c40e801b0c8200840118a772c36001c62d85e318c655a4638402980360084b0d881d005203f41ff802f0ba604b46278e0b1c02351c0fe8cea81fb00a400d80232c36110c2e98e13189e382c09c8bbf033615a2014c01b00460084bc5973b177e37447098c4f02724d04700401b827a0084b0d881d0c8220b4003884f0a4e2a443a88f410d6e4adc334866d24aa4d8cb548d0f0f4e1e8422282492f1608c40078217005203f425a801b04c2296c3e0885681fb001c3548131036201a481a8873041a1ce2014cf410cda04f435b8a91256e4d8c3d387a1088a0924007868300261f945138b79187231c425a81c1264e01ea00dc401096a00a400d826101f9008e010881d0d2211a4543842b0045076e577801315cd07660ec8b4b002621b458241d980e22d2a0e8c7710f91071e5dd801316ed07161388e8c836f095c12c825b21d506ce3b285d68117449404591448307) (ReplayFast.packedGroup 6 0x4b5c040807f2c36006c0108023011e50bc9af804113020c6c3e88133100e4ff43aa839d0fe64642020c0010c521e4400e80b10d12001c0928fe71e9a01047f4408f80021e8403f961b0042020c83880898c52007449786890249020e000808100fe586c010898103ae1f44502874300aa1d549d38abf08e604941ce8fe70a663fa203fc7af041901be6fd8b43196637bc79c8bb6807b0e3c63e402380de00f401181d280df00f40118b4a80a3000402980f90c520b1201ec001005e00f48a4918d029e3eac0a48fed02a23ccc01094a2807b000401e88e4808f00041a4403d800200f47d5814d231900f60008047232a1f0c00082b91e66008c15690d9007a011c8ca877322520a84882919300a20186035907080a3000430388d114961b0478981931fd9011e02382d0809701543ba404785761e4c3e340338e0203b2004c00125ae0022011c00100d604f41d6914900964364502802323261d2c3aa9345231a461c37e804700663ccc299803d02be3fb40308e6304da223c1ed8a4b0552441419e827f081e000cbc38008807b0004849403380020eb40258032804700041d6804b140a27240008733007a3fb41d6804b140a0b1405f914900d63ccc15f8023050e4654368918700aa040a011c001007a3fb4030804b21b204f4011918c807b00041d6804b007a2812025c2b526b900f60af909280672724502401d8f5e1932003c013010a001c00e803300964f1c000801300de586c028803c80df004c01081e480974f1c000961b026e166c7a682371fbd00ce0008033003a001c04280130042586c9e3805103ca00f62cd8f4c8067001c96b8001003a0d24003801b006600840b9403380020074003801b002600cc1cf8faf01ae2d2a019c43f00fd00760948007810a211c352824f006641c43b381c5000e161c67087890f0646a4257853f0d8a3b8c236803c800f0004019801d0d7e02141278847009613041d2850100a6001a025c00120e2007400995bd2d1e166c7e6403380020214127803300de0ab411a4033810a093c047808905c20314009884700963b8c0198b4a80970004062824f0106004c30786191046209c257804b0aaa1c2437f87c1211e15148ef80f4811f00043cd82ad0471022604288470112113c3c8885e81130004411882700960e940f382ad00dd012e000824f0106012c11a85550289021600084848107000412e82610f3501fe03f802f0002087c04180d7049204a47b2408380262d2a03fc07f00021214124407f8002023c2e9406b8002020a025c001049e039201ec24f00023b6a01cc001016a0012003c001049e1662002c001007a24b401c8007004228141d2832d04c20014474806b0f8e012c31487910d1248fc105823f002e13bc1898d4706be07ba035c0210f861d548e888cf09de04b2028c661018a18a4142403d800200e40038021140a001415d803d009700040038a05074a0cb402d8137024a24ba01ec4c309de07942c98001295d00e60008007140a0e94196864d05c619c433f8141002e009c01c8a9b078206bc0be841f007900e60008a05074a0cb444f86cd05c6005c00380210282496c338892f004e0984002892d0a7e233c01c83fd0906042401f8178807300041e0830f035e07a2003c001065a28141d28005000e24b401c864d05c619c433f80c90d464edc0ff403980020cb400286a30d1201ba003c001140a0cb41d2800705c6001403784c30d45001e0008a05074a0cb400280c5000e00e4326806f1ce21a8a01cc001000e0cb4062923f00dd001e0008027140a0e94196803d000e000450283a5065a227c01c80050d462924311804580020fea003c001065a28141d280c5019200e417084cd008a001cbac403d88d60f6444f4039800228140be832d074a0014022806f039610fc21c85fb0d564c642fa86cd0002045c196403587963ae2002c00108820012017c001001100960009430801b0004002c0190011000600282710001001600687d1056a0012006c2ad0009001e0f88252800b00d40dd8271130209c40008005007201ac00385fd00a208843db844703d607cc0fa81f104821b7c9e39083004a00bc006802504e2001401c80010bfa014412093c700d61edc22381f503e607ac11086a50856026c3aa862b057e4834a3e402fa78e1a9401c842b034208643d6920d28fa0752006c593000e420c16a8013001a38041f28101026e029a012c00504e2001c01c80010bfa014412093c7210601ac017818705aa004c3db844703ea07ac11086a50856201c0da839f28fa012c3a58557004a00f2028c07f000e02141278241007201ac9988ac30c2e130c9e38050810b0214035802f007209c400085fd019e00142b980070f6e090416a85932de6084c31e80990112160c0e44089a78e1b7c2b9806b0112085c0bb4089807209c400085fd00fe56f40028007210615cc035938b07de0a5c155835103a902160358005010901fe035800500fe02163db844680ff00e413880010bfa03dc002842b000e0b5412080ef1c0208649e380112e7a420c3158593001b001c03f800d0c5a36c467c8cbc801b001c06a81a90fce37d440984ad04210016138824100d600bc9b18039000200146ed823d103a11143528573000e0044bc58459049a00340bb8a4f03621a14110863b010a504422887570c3e1ecc208400584e2)))) (q (q (ReplayFast.packedGroup 6 0x6c02181392f0e08242e7806f197632cc65a84bb17021a6c288807b0bf2080c4b384c500f901bebc3802103fa01bc700807baf0e01d40cd8bbe80eb13ac2da862513360bd406f948680df586c0108dfb2f3e2ee202cd61b189e006c021813900b25e1c1048cbd0bc65e1c010806f09c62eda037d2b10c1e1ad4336885f0f265e1c00d80632f4a066c5de4059808632f4b0d85e300fe313c0108223003604e402c8e1100d237fa02cc1390a22313c03f81fd0042088c021811b1e72016483d86870d8601a404081b9031e02640e3405980fe586c010813900de36a4333882900b101a606c83f309d6253cafe4063a562044c30786b50f262e4a021c043005e586c010803d003604e470b8e010bc618c434d851125ae384c55a81130f263d8c6d8881300c62efc12183c112ae5e1c10093a713d62d2a031c5cf03824b7c2fc4043989e00f601781390026010c61c8949007a2c22021c013008604e4017806316f2586c2f1802118c6289c034848d1026070403993651612021c52a8c7b02b222b432e865b1836246c2f5815700f501ce09c85110d36318c2da863118e258c42e786d912e620bc9c74063ac36178c0108c6304860f04bc383b5020e2c246388d29010201cc42e403d8992004cb0d95e51ec6018c2f18c1b0f2600f45bc4069811201d40348043002604e463a82dd16120c7c0098ce316f207bc1d78a55115a244c16393c718350226034886f008501d60348013188101a60348b4b1ba20b7403a4069827237440348ce300eb025c70a4069827a2ba41be80112c362afc0838bbf1b6237542f14043802602cc63b403b8336056a00cc0dd017a14cc0c3400d874a1d4c3e8800d074a111401d80e3005e00643208753026210ac2a0883925ae06c422b810107ba03ba01dc02f003219040108753001a04c4215882d00d201d41ee80430076032c2a0883901124b5c22b40898662042437892e511b6234c4c288fb116a499c15280c902ee0de407c40758ea600bc21d80190c820084006842b011201fc06380cb0a8220e42f9807481970e940ec81410f92075c1b7823080eb04c421585cb01fe5bd407b814f02a2052408f8075294607fa063c5f30492045a044c069005e00643208753001a0e941988131085604f43e88397292a1df42f985410bbe23f40658839149a02240768607018e0a9c03a40698ea60e949ec800d005e02cc09885f302e600ec06992d700d1034e0178021002602bc0f680d2807702cc098813d25ae00ec034400d801a0e94970400d80120acc006403b80e206fa006c00d02fe4d7c01786410cee0c842158541074a0cc4059882d0ea609cc222843b107206c414d83f5007606546008453042201fa0cac2fb09a2069c0d0819501d61bbc4d6403b80761aba07fc4bf180a03fc11340b3803600ba04fc09f0045017e56184c300be07a2000c001016503ce00080f281170004045417d800205f211dc00112c508e6000892e80f3000403c4237800211ca074c00101d108d6000894c833300040cc404f8002013a01dc001007508b60008784845300042ce422780021cda112c001064d088600082ec843700042434219800223a210bc0010839084e00083608063000401841d78002075a015c001005504ce0008132842300042764075800201d2106c001138907fe000884483f700048c041f580021b4a0f9c0011ef507c600082f883df000452441eb80023bb20f4c001132907660008a0483ab000423841d38002242a0e8c001298d073600094c4839700043a141c98002247a0e2c001244506ee0008496836b00047be41af800239da0d4c0012321069e000917a834b00047d141a1800243f20cfc0011f49065600091768327000479641918002448a0c3c0012285060e000914a82f700047d64179800245fa0bbc00122cd05ce000900c82e30004869416d80020cb20a2c0011e09050600082c4823f00047ab411780023ff2084c00122c90406000902081f300048b040f7800240ca07ac00108ed03c6000847481df000489b40eb80023caa072c00121e1038e00090bc81bb00048a240db80023e9a06ac0011da5034e00090d4819b000479740cb800240d2064c00121ed031e0009016818700047c740bd80023c7205cc0011fc902d60008f4c8163000423c40ad80024482054c0012249029e0008f14813f00041958fa6804b05b4012409b8002030c0a380dc8133190c0fd408f861e05ea044c71d149a2c5c4e592e48107210c0d2407f83a62d2a020c0011e6a3cbc769875b0add0076000961b00fe020c00e8041140a0cb404489808083000400e8083008201fcb0d802120e24e9c4c081d707d6012455f81251dbd007600080830f4e1e84020807f2c36006c01086a504ba00744c08275063609cc2d9853f094e176404782f9274e2f6405e96210d22201c5278099024a130c26483d0813300041598ede811f586c00d80210196034c348880701d6293c01382f6803b0004041807f2c3600840119071055a0be4314801d0d1204947a682ff1fbd020e590807f010626043e640838002006c0109071000a0cb4130876325ae1f1c41388232b5e1d2c249404180821f1c15d87cc8083000496b808100fe586c01087a10082023c19690710105023e000935f011e1f0c05980938a9204e2047c0010fa20be414f93a710ae11cc4e940418002) (q (ReplayFast.packedGroup 6 0x65c09c92d7004a00fc00080270042000c30686210c82190c015809503b2033c03b807f27fe174c6278e01177e2ad40fe932e8007065c00592d7004a0004013802100061dcc3e18981027208840fa8219002e14dc29885070325000e01280e10016009c00081d90f46072c05f80330b52186c0cb81390f524b5c01f826100421abc336866f0d06000c03f80e700b6469c2d29319147e05f425a80768007009c3e8802501c2002c00081d90ca21e8c0e580cf0a46186c01f826127fe132cbc3800301a20f14245818d031e174c62783a9177d000e2f9966f000500ce00080270056076401986af256219ac9b34033804e000401581d900420094070961b00161ea40c086e305b2469c02d80e70f461a8435792b10fa219a433585ad019208cc30f81c504fa00cc04980a08057002c01286e31301002e01280e104c200ac02d800b25fe1acc047813914ae146c31f86c723fe480428996fd006a01e2047c02500164b5c97f803f0056016c359809500fe00840324077812a01966278e0100762efa005c66b26fe0094015807f007e000401380210f9a002c096804984322602015c027005619ac2d78153005619ac244402b804e0094070800100561984a4387cc805716ac2d7860d0d62059c0af81d8804b0004013816d028200840058025290d002e838898080030084005869126be012409c806500560ac40004065804e0adc02ec2af0fa10126010800b0d224d7c28d863f2be20adc2a2402b804e0242005c02100563d04916813900160abc000402b8016009c3e8400b8042012402e8563005601fc15b82b10242002a015c04900ba158433e867b00423d04916813900561c1412e80272c364ffc49b83ad056e05d4a1784930166134c0478019004603ac05680b70171017697e85ac80931c1412e8027004201243d187c30b4e1ad402e811d02be07c431489bb01e606b202ec0490d5e190c35a80210f861ea43d18705004e1a842d3825d0492049c11584ff137604840f84049804e0ac43e6402b804e0e94a6e402780ba177c02487bf018200ac091807f01c2038c013823300425eec96b87c52c3601dc335866d0cde538c12482250a760194058843909a10196019806509a20f1c00684ef073e04b40d4407780921efc06080e30056048c01382330309017602487bf018200ac091807f01c21f14010809720e203c2018c0bd028a0bbc053402b804e01243df80e3018208ccb0d84d5087201243df80e3004e586c060823300564b5c069402b804e01243df80e3018208ccb0d950e804f00ac0658077012e01243df866b0b56148ca71866f0cda0084bdd92d72c0e038c06086ff0f8a1de4b0d875308560ad415480ed01c2026401380c52412017401840ed8272008407a81c90702033c0af807f01da13bc04a80f71c021f942bc40f783f60252076c51d061e083c104803b1c0100ae0249787012e032c2d2805b00fe1efcbdd813900424b5cb0387c52c3600640158753055213bc1c08d46819701243e280210f7e030407180fb042e01dc33585ab0c32538c337866d0dfe586c07693ff2f0e048c2f980cb01ea0724047822d063503b601080490f7e030407180fb012e1f1403f80ed2e72016c07840ed80fe01243e280210f7e030407180fb042e01dc04b866b0b561864a7186ad25ae1bfc12481b107e203c4065c76b2dfa032c07681c481e304cc0e440cb8ed65bf4013860103c5025e15e804880ef012415e86af0c1a025c03b96530309025e02487bf0d5e18342d5867d0cf64c6c32192ff00425eec96b960701821bfc04b81d501ea03c49fb80cb025603dc02486ff0d5e183498d80cb25fe190c96b812b27ee1efc01097bb2c0e03049ff859701ce0fb402e40f7830a046402e83ed0be5025e02487bf0d5e18342d5867b0c16586c35082eb01ee4ffc04780490f7e5eec09c802125ae581c3e2961b003205e40568339012d03de35080490d5e182c3df860d0b5619ec17597bb0272008496b96070f8a586c03f8019012e00ae01581510685012601080492b1e04e496b96070001038e95886b50c1a2b5a064c611045e4ac201dc5c3007502ce05880f50796135204cc0e127ed01260598099009200842e5812902d24ac4081860d19c902ce01080c901c6172c96b826f279204e415980b31302072401f92d700fe00840738441012a313c25e8e0081df06cc3e740e381c600840d980ee81c7038c077c2b90f9d038e383870b01c5009e3b582e7025e005c013864a8193032438587070b96038c06081650f9d038e3e081c903a207cc371882f1d62164a064c2b3019101ee03d84ee819700842eb867681934b5c01093ff2f0e1744040961b0196058c0b780c1126e085c0e48765007e175c06485410c8220e425a80d380ae04c2065d3ff2f0e174496b961b25d64ac435a860d0cd616ac3e081c9007e032604a80970ba606fc2598c4f03c22efa04cc099018f05740b492b1020a1ad204cc099016707dc82c4099a5ae00849e49794812f351c0578d6481271b2c36687bd25ae00843a5871300aa141c28d863f23b6528c511408993024f4a03ec001012501ee057801b037d01be123802e80d31aa4017400f80863d04336800e80b34b5cb0d8c4f008604e402c806f049232f42f1807f0042088c00d80690312046c21c8dac80d301fc01080691c0101beb0d8021189e) (ReplayFast.packedGroup 6 0x18dc04385b90aa61ccc004895b1142254c9b885770e8a1e4c4704007805e0014009800700b1002e00285d300262efc96b89d91c25001e003807f000a004c21583ad00425e1ca6f92b71c022efc2e98e1313b2105c06f848b0e4e14fa003c0050026001c005800500260162003c0050026001c0078db0800f5ce40028013177e070400d8593008618fc09e802908564b1470080111c26173c4f188b125062e1c456865704061f9427484c51ba2143c003933100be24fc13395eb057a1c4a008d2b7008500166278025000a01a463a801b000200849a785930bc6318c09c83b500c631c2002c01100fe01bc0024011989e00440df8015027a02bc1274015802a0012008c0050022174c00ac243005d0046002806f043e093c0088c41000a313c21580010042178c00a8c6280230c7c01780111836001412185d3189e10ac0008021278e178c6318015188100460028c4f066212540348c75048e090c03f85d3071e042c00080210bc604dc63185b9062e26047f04005805e008c0028011003a10ac00c877d0a7e005c26640198042318c00085e30036164c0028c4f002230e400e8c1b092a2de40e08245007a01fc7a092b702b21a0c6388081250a1d549c3813b23e613f200bc001000a313c2158847002e09140f4803d00be4cc45618abf003e18fc393861900da26a200bc02118c600042f18553002230e400d859310262de40e085d304924b5c00c801700e50016627801d18360e2c0088c39092a2de4011801b000a136c2c98081095500765bc80111872313c00e8c41091a009c0028081005e008c00d8593260e0b2c73785d31256091426d839100fd009e0178c4f0856008c1d28027007a1c9c0d14027803a008c00d85930002178c3d783a50042004461c881316f20704215808325ae1f340398eb50a75008e03d8c4e803b313c00e85d3004630140f48025837e02bc0174023803a174c627802f010a01ea00ecc4f043e09349e3807a802300bc627807b2bca003c60d85d3043e09241268b79002200746204011989e087c1268249027a01c400881be803b313c24d813d040a01c40df801b0b264b5c2198a2d18e2067409d4019843e092412683ad027a313c000802100e2178c63181bf0b6a04e496b8f410c7e02acae9875525b6590c336851f0f9e4d7c4308591057d005e5bc81bd2c86217c99487af0222306a00ac5530922112410f97870c8601fc2dc810d062e1d34465895d2bea00b42cf850f02721e4c7a0831d0cda073cb22886301062a54413853b0dd500267378a6b2676077a002c00500fa0aec004400580120064011802b000a035418082ad0289001601580090032011c018802f005600240128019004600cc035801d0002009c002863f0a9a43143e34005800219840d786a1008248b400a8017000a28442f082e3271202d4348868104160492019c33106ae0d641ae835b036a06940bd80b50eb61c841b39504806300bc0158009004a01fc00c813f00620ab411c804506b60d94314876f006500c600c802b008e0022015c02b0012009402a801923fa01fc11d8235028e18240e9402b805600bc962804c805741c4012c3ad0011006600487c50055002601a802500320024932401980fa0ad4017802500fa008437f804902721eec00c803103d600fc29982ef02e1012696d806100690096012807f004600d411b80bb0092012c83886c50c120664074805500a205440c381832cee17dc167869f126a03941988d7e809700d4012807f046e02ec0254049806a009403f8237017604e4024804b8d8a08a2024c025009201fc01a82370176054436280e8809301fc11b803500320154304402580d618ac011803502720094029922d00320bcc01781b7007e029a012c139006a03a411480250a6e058410d402581d2008c0128018807f064429980a8806b00fc0f8803504aa05d201fc06b009200fc0e4802f1002012c3aa81388097022c00c804b0a66035417880a68097067c1788190809300fc0e4870b01de01f401f81c90b0200bc024804c807f00fc01a81750c521f3a024cf41005d00fe37f876b00d6175a01ac07f006a00fc06e814d018500fe0a8814b01b500d605e80cd029e0352015c3ad00fa2604035803f027248b4020801700aa00ac01a802e8057008c10c822103ea14dc0154041a45a4e8c9768038807f01f44c0806b00fe0e9401f804b041a00240208015002e04d40008b2904a501069af966324b61c3401c403f80fa2604035807f074a0024838935f007e010410c8239028e050c06a4041acc6005c0f3403f8136073201ac021031500ce03f802101ae076c0f2402b80820512013c7c5075a007403f92d70042260415887550ea600e409c938901fa08640a68533033d009611482fd0a6605c2005d2c51c02313c65e847f0002178a001c21303ad000601380010006002c03f8025290e031c0ec4025801601fc01380010006009407080210eda19840ec86dd02de019a012c14102d605b2005d2d7001604e431f851b027a000c000802700421d54052854527921c3401c802a801704f4012803f001500960008027028205b409489808017149c09e800b03ba000c000802700420094bca898103b1002e09e80030002009c010800b004a028c015c98103ad00960018001004e04a415c81d88017149c09e9795176e07642e180488007))) (q (ReplayFast.packedGroup 4 0x1fa005c0050ba6004c0178007001206fcbc392d7177e384c21b93dd1b61002600381bf000a004c215859300d2385400080210bc6380400483ad2f0e2efc96b8e130336003c2e981fd27ce4a1c03a8dd1026204e40058f41019e037c337872700223ad4602804f078e06ea008c009000a004c0348e15000e00042f192d71c2606fcbc38bbf0336003c2e9830b1a8d003e96b8e130042380438f94df1a8e3bc409c400980fe0024002801300d2385400380211c02036400085e30b2606fc2e981fd07e641ec0fc88b9129e259c0408e13042a5e3493685cf0c4e2efc2748ab50262190c21a85471b62143c4524009800a004c0348e15000e008470080010bc601fc2dc80d90aa613cc0df80090cda1a44709800f02724d3c1218bbf002213a400a85770ef2005c45e895b042a56ac1018d471ba20e941139071013d005e2ca85e50fca1d54044803900ba152200ac0050026384c0cd859312a639bc2ca8a730bca36c4219839e8023036410395fc801f001400980691c2a008470080010bc616e406c821d00ca1af40ad4009800a004c0348e15000e008470080010bc601fc2dc80d909e6164c0df86b31e822efc09c8635010e00ec9578e1309d21d3c0c78009022a14f41c48943129621f4446809d26e200b45398d470f26041c96c8db08013) (q (ReplayFast.packedGroup 3 0x90c3e887cf1b622efc94189bd0f4a1f943c64011800a004c004802f000e002c60081bf0002178c0078d47074a00340018e130042380403f85b901b20bd410e86bd00c9000e01086410d2241fc3ff8f4103562a1c205964d0005003e00980211c02300403f85b901b2043cad5895912c22544453978d09d2003c09c8ab50d221accbd98bbe801f0554b4c400b800e00bc0028013001e004403f978700164b5c02b8d7880230014009800f1a8e174c0fe8009105a00bc354800710ea278444880211c0200042f181bf0d8641ec4ba86e9006e070c0de808c801f174c004802f000a004c0108e010002178c006800b08fe) (ReplayFast.packedGroup 1 0x48007037e0014009842b005e190400085e3001630040078d47074a00340018e13002204e49a78751086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38394 : (runProg 6 (evenMask 217) (s38394,get4 s38394 0) p38394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [17, 51] [40] 0 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2992,(R (R Z7182 u16 16) u104 104),(R u1 Z3 1)⟩,⟨(R u45 Z627 45),(R Z4082 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1348 92),(R Z5096 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2216 43),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z141,Z3322,(R Z7339 u16 16),Z141⟩,⟨(R Z958 u20 20),(R (R Z4508 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1567 u96 96) u126 126),Z5219,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u109 Z2328 109),(R Z6172 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3550,(R (R Z7533 u30 30) u104 104),(R Z297 u78 78)⟩,⟨Z1114,(R Z4759 u78 78),Z1114,Z1114⟩,⟨Z1775,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z3735,(R Z7774 u30 30),Z429⟩,⟨Z1196,(R Z4927 u96 96),Z1196,Z1196⟩,⟨Z1986,Z5629,Z1986,Z1986⟩,⟨(R Z2757 u56 56),Z6954,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z3035 107),(R Z7229 u30 30),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R Z4166 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1388 92),(R Z5116 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,(R (R Z5794 u62 62) u126 126),Z2242,Z2242⟩⟩,⟨⟨Z180,Z3394,(R (R Z7377 u16 16) u104 104),Z180⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (R Z4583 u62 62) u96 96) u126 126),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1583,Z5255,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6350,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z335,Z3595,(R Z7597 u30 30),Z335⟩,⟨Z1140,Z4813,Z1140,Z1140⟩,⟨(R u107 Z1827 107),(R Z5511 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z6823 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z484,Z3793,Z7825,Z484⟩,⟨Z1230,(R Z4981 u96 96),Z1230,Z1230⟩,⟨Z2021,Z5657,Z2021,Z2021⟩,⟨(R u120 Z2815 120),Z6987,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3125 45),(R Z7278 u104 104),(R u1 Z42 1)⟩,⟨Z808,Z4318,Z808,Z808⟩,⟨(R u92 (R u84 Z1454 84) 92),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u107 Z2274 107),(R (R Z5837 u62 62) u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,(R Z7428 u104 104),(R u65 Z227 65)⟩,⟨Z1042,(R (R Z4685 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1613,Z5280,Z1613,Z1613⟩,⟨(R u49 Z2495 49),Z6487,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z356,Z3651,(R Z7652 u30 30),Z356⟩,⟨Z1156,(R Z4859 u96 96),Z1156,Z1156⟩,⟨Z1877,(R Z5544 u96 96),Z1877,Z1877⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6871 u104 104),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3830,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1280,(R Z5020 u96 96),Z1280,Z1280⟩,⟨Z2060,(R (R Z5696 u62 62) u126 126),Z2060,Z2060⟩,⟨(R u120 Z2870 120),Z7038,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3260 u128 128),(R Z7312 u16 16),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4414 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1497,(R Z5169 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z5903,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z268,Z3501,Z7466,Z268⟩,⟨Z1088,Z4726,Z1088,Z1088⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5418,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6742 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z382,Z3688,(R Z7697 u30 30),Z382⟩,⟨Z1180,(R (R Z4896 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u109 Z1930 109),(R (R Z5584 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z6919 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3889,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1317,(R (R Z5056 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2176,Z5735,Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R Z7112 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2996,Z7188,(R u1 Z9 1)⟩,⟨(R u109 Z659 109),Z4100,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1352,(R Z5102 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R Z5771 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z162 u20 20),Z3328,(R Z7351 u16 16),(R Z162 u20 20)⟩,⟨(R u84 Z967 84),Z4520,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z5224,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2333 45),(R Z6252 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z304,Z3559,(R Z7537 u30 30),Z304⟩,⟨Z1125,(R (R (R Z4766 u62 62) u78 78) u126 126),Z1125,Z1125⟩,⟨Z1780,(R (R Z5479 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R Z6787 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R Z7780 u30 30),(R u65 Z446 65)⟩,⟨Z1201,(R (R Z4935 u62 62) u126 126),Z1201,Z1201⟩,⟨(R Z1990 u104 104),(R (R Z5636 u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2772 120),Z6966,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z3044 107),(R Z7239 u30 30),(R u65 Z29 65)⟩,⟨Z750,(R (R (R Z4184 u62 62) u78 78) u126 126),Z750,Z750⟩,⟨(R u92 Z1392 92),(R Z5120 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2246 43),Z5806,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z185,Z3401,Z7400,Z185⟩,⟨(R u92 (R u84 Z1024 84) 92),Z4596,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1587,Z5262,Z1587,Z1587⟩,⟨Z2435,Z6406,Z2435,Z2435⟩⟩,⟨⟨Z343,Z3615,(R Z7601 u30 30),Z343⟩,⟨Z1144,Z4825,Z1144,Z1144⟩,⟨Z1838,Z5521,Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6837,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z501,Z3799,Z501,Z501⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R Z4989 u62 62) u126 126),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2041,(R Z5664 u96 96),Z2041,Z2041⟩,⟨(R u120 Z2819 120),(R Z7004 u30 30),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3150 109),(R Z7294 u16 16),(R u65 Z62 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4328,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1466,(R (R Z5150 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u107 Z2278 107),(R (R Z5850 u62 62) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3463,Z7432,(R u65 Z237 65)⟩,⟨Z1063,Z4692,Z1063,Z1063⟩,⟨Z1617,Z5289,Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6612,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,Z3656,(R Z7656 u30 30),Z363⟩,⟨Z1160,(R Z4865 u96 96),Z1160,Z1160⟩,⟨(R Z1886 u104 104),(R Z5550 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2666 120),Z6889,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3854,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1292,Z5033,Z1292,Z1292⟩,⟨(R Z2074 u56 56),(R (R Z5705 u62 62) u126 126),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7056 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3270 64),(R (R Z7323 u16 16) u30 30),(R u1 Z102 1)⟩,⟨(R Z905 u20 20),(R (R Z4462 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1501,(R Z5175 u78 78),Z1501,Z1501⟩,⟨(R u109 Z2314 109),(R Z5994 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z272,Z3517,Z7484,Z272⟩,⟨Z1093,Z4738,Z1093,Z1093⟩,⟨Z1731,Z5430,Z1731,Z1731⟩,⟨Z2522,(R Z6755 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z390,Z3708,(R Z7703 u30 30),Z390⟩,⟨Z1184,(R Z4907 u78 78),Z1184,Z1184⟩,⟨Z1949,(R Z5598 u96 96),Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R Z6925 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z592,(R Z3980 u78 78),Z592,Z592⟩,⟨(R u92 Z1334 92),(R Z5061 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2198,(R (R Z5750 u62 62) u126 126),Z2198,Z2198⟩,⟨Z2956,(R (R Z7139 u30 30) u104 104),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u43 Z3005 43),(R Z7196 u104 104),(R u1 Z16 1)⟩,⟨(R Z665 u78 78),Z4120,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1371,(R Z5106 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R Z5776 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z167 u20 20),Z3353,(R (R Z7365 u16 16) u30 30),(R Z167 u20 20)⟩,⟨(R u84 Z971 84),(R (R Z4548 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1575,Z5234,Z1575,Z1575⟩,⟨(R u109 Z2356 109),Z6298,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z320,Z3570,Z7564,Z320⟩,⟨Z1129,(R (R Z4782 u62 62) u126 126),Z1129,Z1129⟩,⟨(R u43 Z1789 43),Z5496,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z6800 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,Z3762,(R (R Z7785 u30 30) u104 104),Z460⟩,⟨Z1215,(R (R Z4964 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1994,(R (R Z5645 u62 62) u126 126),Z1994,Z1994⟩,⟨(R Z2785 u126 126),Z6974,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3064 64),(R Z7258 u30 30),(R u65 Z34 65)⟩,⟨Z756,Z4212,Z756,Z756⟩,⟨Z1412,(R Z5127 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2250 43),Z5815,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z194,Z3434,(R Z7414 u30 30),Z194⟩,⟨(R u84 Z1028 84),Z4624,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1591,(R Z5268 u96 96),Z1591,Z1591⟩,⟨(R Z2483 u104 104),(R Z6426 u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z347,Z3619,(R Z7618 u104 104),Z347⟩,⟨Z1148,(R (R Z4836 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1849,(R (R Z5530 u62 62) u126 126),Z1849,Z1849⟩,⟨Z2626,(R Z6851 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R Z508 u78 78),Z3813,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1255,(R (R Z5000 u62 62) u126 126),Z1255,Z1255⟩,⟨(R Z2047 u104 104),(R (R (R Z5670 u62 62) u96 96) u126 126),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u120 Z2823 120),(R Z7010 u104 104),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3213 64),(R Z7299 u16 16),(R u65 Z66 65)⟩,⟨(R Z828 u96 96),(R (R Z4362 u62 62) u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1489 u30 30),(R (R Z5156 u78 78) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z5855 u62 62) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z249,Z3488,(R Z7453 u30 30),Z249⟩,⟨Z1068,(R (R Z4702 u62 62) u126 126),Z1068,Z1068⟩,⟨(R Z1621 u96 96),(R (R Z5296 u62 62) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2509 113),Z6720,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,Z3672,Z7662,Z372⟩,⟨Z1166,Z4873,Z1166,Z1166⟩,⟨Z1890,(R (R Z5564 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u120 Z2671 120),Z6899,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3863,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1301,Z5042,Z1301,Z1301⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z7065 u16 16),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R (R Z3285 u56 56) u62 62) 64),(R Z7328 u16 16),(R u65 Z117 65)⟩,⟨(R u84 Z920 84),(R Z4476 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1513,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1513,Z1513⟩,⟨(R u109 Z2319 109),(R Z6037 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,Z3524,(R Z7503 u30 30),Z283⟩,⟨Z1098,Z4748,Z1098,Z1098⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z6765 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z400,Z3715,Z7724,Z400⟩,⟨Z1188,(R Z4912 u78 78),Z1188,Z1188⟩,⟨Z1962,(R Z5610 u96 96),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6934,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u92 Z603 92),Z4016,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1338,(R Z5066 u78 78),Z1338,Z1338⟩,⟨Z2202,(R Z5754 u96 96),Z2202,Z2202⟩,⟨(R Z2968 u62 62),(R Z7143 u30 30),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3018 43),Z7213,(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4148 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1383 u28 28),(R Z5112 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5787 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u84 Z175 84),Z3378,(R Z7370 u16 16),(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),(R Z4567 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1579,(R (R Z5245 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6316 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z330,Z3578,Z7576,Z330⟩,⟨Z1136,Z4806,Z1136,Z1136⟩,⟨Z1807,(R (R Z5501 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2577 49),(R Z6812 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z471,Z3769,(R Z7797 u104 104),Z471⟩,⟨(R Z1225 u56 56),Z4972,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2002,(R (R Z5652 u62 62) u126 126),Z2002,Z2002⟩,⟨Z2807,Z6978,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3099 u128 128),(R Z7266 u104 104),(R u1 Z38 1)⟩,⟨Z773,Z4232,Z773,Z773⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u107 Z2270 107),(R (R Z5826 u62 62) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3451,Z7419,(R u1 Z213 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4648,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1609,(R Z5272 u96 96),Z1609,Z1609⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z351,Z3635,Z7635,Z351⟩,⟨Z1152,(R (R Z4847 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1858,(R (R Z5540 u62 62) u126 126),Z1858,Z1858⟩,⟨(R (R Z2653 u20 20) u56 56),Z6860,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,⟨Z1275,(R Z5014 u96 96),Z1275,Z1275⟩,⟨Z2053,Z5684,Z2053,Z2053⟩,⟨Z2831,(R Z7022 u104 104),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3248,(R Z7305 u16 16),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4380,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1493,(R Z5162 u78 78),Z1493,Z1493⟩,⟨(R u45 Z2306 45),(R (R Z5866 u62 62) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z262,Z3495,(R Z7457 u30 30),Z262⟩,⟨Z1076,(R (R Z4721 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u64 Z1634 64),(R (R Z5305 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2513 113),Z6729,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3682,(R Z7673 u104 104),(R Z378 u16 16)⟩,⟨Z1176,(R (R Z4881 u62 62) u126 126),Z1176,Z1176⟩,⟨Z1913,Z5572,Z1913,Z1913⟩,⟨Z2681,Z6910,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z558 107),Z3875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1306,Z5048,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5723 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7080,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,(R Z7335 u16 16),(R u65 Z127 65)⟩,⟨Z927,Z4494,Z927,Z927⟩,⟨Z1517,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z292,Z3545,Z7517,Z292⟩,⟨Z1105,(R Z4755 u78 78),Z1105,Z1105⟩,⟨Z1770,(R (R Z5452 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z6771 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z404 u104 104),Z3721,(R (R Z7770 u30 30) u104 104),(R Z404 u104 104)⟩,⟨Z1192,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1192,Z1192⟩,⟨Z1969,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1969,Z1969⟩,⟨Z2734,Z6941,Z2734,Z2734⟩⟩,⟨⟨(R u92 Z610 92),(R Z4052 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1344 92),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2210 43),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2982,(R Z7176 u16 16),Z2982,Z2982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2993 u126 126),(R Z7183 u16 16),(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R Z4084 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1349 92),(R Z5099 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2218 43),(R Z5767 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z146,Z3324,(R Z7340 u16 16),Z146⟩,⟨(R Z959 u20 20),Z4512,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5220 u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨Z2329,Z6182,Z2329,Z2329⟩⟩,⟨⟨(R Z298 u78 78),Z3553,(R Z7534 u30 30),(R Z298 u78 78)⟩,⟨Z1122,(R Z4761 u78 78),Z1122,Z1122⟩,⟨Z1776,Z5473,Z1776,Z1776⟩,⟨(R u113 Z2551 113),Z6782,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3737,(R (R Z7776 u30 30) u104 104),(R u65 Z434 65)⟩,⟨Z1197,Z4928,Z1197,Z1197⟩,⟨Z1987,(R (R Z5630 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u120 Z2763 120),Z6959,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z3037 107),Z7230,(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R Z4168 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1389 92),(R (R Z5117 u78 78) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2243 43),Z5797,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3395,(R (R Z7383 u16 16) u104 104),(R u84 Z181 84)⟩,⟨(R u84 Z1021 84),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1584,(R (R Z5256 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z336,Z3606,(R Z7598 u30 30),Z336⟩,⟨Z1141,(R Z4816 u96 96),Z1141,Z1141⟩,⟨(R u107 Z1828 107),Z5515,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),Z6826,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z489,Z3794,(R Z7835 u104 104),Z489⟩,⟨(R u120 Z1231 120),Z4982,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2022,Z5660,Z2022,Z2022⟩,⟨(R u120 Z2816 120),(R Z7001 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3143 109),(R Z7281 u104 104),(R u1 Z43 1)⟩,⟨Z810,Z4320,Z810,Z810⟩,⟨(R u92 Z1455 92),(R Z5147 u78 78),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u107 Z2275 107),(R (R Z5841 u62 62) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3458,Z7429,(R u65 Z231 65)⟩,⟨Z1044,(R (R Z4686 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1614,Z5282,Z1614,Z1614⟩,⟨(R u49 Z2496 49),(R Z6582 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z357,Z3652,(R Z7653 u30 30),Z357⟩,⟨Z1157,(R Z4860 u96 96),Z1157,Z1157⟩,⟨Z1879,(R Z5546 u96 96),Z1879,Z1879⟩,⟨Z2662,(R Z6872 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u43 Z530 43),Z3842,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1281,Z5023,Z1281,Z1281⟩,⟨Z2062,Z5697,Z2062,Z2062⟩,⟨(R u120 Z2873 120),(R Z7044 u30 30),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3261 u128 128),(R Z7317 u16 16),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4416 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1498,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1498,Z1498⟩,⟨(R u45 Z2311 45),Z5953,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z269,Z3503,(R Z7468 u104 104),Z269⟩,⟨Z1089,(R (R Z4730 u62 62) u126 126),Z1089,Z1089⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5423,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6748 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z384,Z3690,(R (R Z7699 u30 30) u104 104),Z384⟩,⟨Z1181,(R (R Z4901 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u109 Z1931 109),Z5585,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2700 49),(R Z6920 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3890,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1327,(R Z5058 u78 78),Z1327,Z1327⟩,⟨Z2177,(R (R Z5736 u62 62) u126 126),Z2177,Z2177⟩,⟨Z2942,(R Z7119 u30 30),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2997 u126 126),Z7190,(R u1 Z11 1)⟩,⟨(R u109 Z660 109),Z4104,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1353,(R Z5103 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z164 u20 20),Z3337,(R (R Z7362 u16 16) u30 30),(R Z164 u20 20)⟩,⟨(R u84 Z968 84),Z4524,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1572,(R Z5225 u96 96),Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R (R Z6257 u16 16) u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z308,Z3563,Z7547,Z308⟩,⟨Z1126,(R Z4767 u78 78),Z1126,Z1126⟩,⟨Z1781,Z5485,Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z6790,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3759,(R (R Z7782 u30 30) u104 104),(R u65 Z449 65)⟩,⟨Z1203,Z4953,Z1203,Z1203⟩,⟨(R Z1991 u104 104),(R (R Z5641 u62 62) u126 126),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2773 120),Z6967,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3047,Z7240,(R u65 Z30 65)⟩,⟨Z752,(R Z4188 u78 78),Z752,Z752⟩,⟨(R u92 Z1393 92),(R Z5121 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2247 43),Z5808,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u84 Z186 84),Z3412,(R Z7402 u30 30),(R u84 Z186 84)⟩,⟨(R u84 Z1025 84),Z4600,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1588,Z5265,Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R Z6414 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z344,Z3616,(R Z7602 u30 30),Z344⟩,⟨Z1145,Z4827,Z1145,Z1145⟩,⟨Z1840,(R Z5522 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z6848 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z505,Z3800,Z505,Z505⟩,⟨(R u120 Z1243 120),Z4990,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2043 u104 104),(R Z5665 u96 96),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 Z2820 120),(R Z7005 u30 30),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3151 109),(R Z7295 u16 16),(R u65 Z63 65)⟩,⟨(R Z825 u78 78),Z4337,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1477,(R (R Z5151 u78 78) u96 96),Z1477,Z1477⟩,⟨Z2294,Z5851,Z2294,Z2294⟩⟩,⟨⟨(R u65 Z239 65),Z3464,(R Z7435 u30 30),(R u65 Z239 65)⟩,⟨Z1064,Z4698,Z1064,Z1064⟩,⟨Z1618,(R (R Z5290 u62 62) u126 126),Z1618,Z1618⟩,⟨(R u113 Z2506 113),Z6713,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3660,(R Z7657 u30 30),Z365⟩,⟨Z1161,(R (R (R Z4866 u62 62) u96 96) u126 126),Z1161,Z1161⟩,⟨Z1887,Z5554,Z1887,Z1887⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6890,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3858,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1293,(R (R Z5034 u62 62) u126 126),Z1293,Z1293⟩,⟨(R Z2075 u56 56),Z5706,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z7057 u16 16),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3271 64),(R Z7325 u16 16),(R u1 Z104 1)⟩,⟨(R Z906 u20 20),(R (R Z4464 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1503,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2315 109),(R Z5996 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z273,Z3519,Z7490,Z273⟩,⟨Z1094,Z4739,Z1094,Z1094⟩,⟨Z1742,Z5432,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6758 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z391,Z3710,Z7710,Z391⟩,⟨Z1185,(R Z4908 u78 78),Z1185,Z1185⟩,⟨Z1955,(R (R Z5606 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u92 Z594 92),Z3984,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1335 92),(R (R Z5063 u78 78) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2199,Z5751,Z2199,Z2199⟩,⟨Z2960,(R Z7140 u30 30),Z2960,Z2960⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u43 Z3009 43),Z7198,(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4124 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1372,(R Z5107 u78 78),Z1372,Z1372⟩,⟨(R u107 Z2232 107),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z172,Z3357,(R (R Z7366 u16 16) u30 30),Z172⟩,⟨(R u84 Z972 84),(R Z4556 u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1576,Z5235,Z1576,Z1576⟩,⟨(R u109 Z2357 109),Z6302,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z323,Z3572,(R Z7569 u30 30),Z323⟩,⟨Z1130,Z4799,Z1130,Z1130⟩,⟨(R u43 Z1801 43),(R (R Z5497 u62 62) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z6806,Z2574,Z2574⟩⟩,⟨⟨Z463,Z3763,(R Z7787 u30 30),Z463⟩,⟨(R Z1222 u20 20),Z4965,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1995 u104 104),Z5646,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2787,Z6975,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z35,(R Z3076 u28 28),(R (R Z7259 u30 30) u104 104),Z35⟩,⟨Z758,(R Z4214 u96 96),Z758,Z758⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z5128 u78 78) u96 96),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u43 Z2251 43),(R (R Z5816 u62 62) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3436,Z7416,(R u1 Z195 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4626,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1592,(R Z5269 u96 96),Z1592,Z1592⟩,⟨(R Z2484 u128 128),Z6430,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z348,Z3620,Z7625,Z348⟩,⟨Z1149,Z4838,Z1149,Z1149⟩,⟨Z1850,Z5531,Z1850,Z1850⟩,⟨Z2628,(R Z6852 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z509,Z3816,Z509,Z509⟩,⟨Z1258,(R Z5002 u96 96),Z1258,Z1258⟩,⟨Z2048,(R Z5671 u96 96),Z2048,Z2048⟩,⟨Z2827,Z7014,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3218 64),(R Z7300 u16 16),(R u65 Z67 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4364 u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1490 u30 30),(R Z5157 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2301 45),Z5856,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z256,Z3489,(R Z7454 u30 30),Z256⟩,⟨Z1070,(R (R Z4703 u62 62) u126 126),Z1070,Z1070⟩,⟨(R Z1622 u96 96),Z5297,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2510 113),(R Z6722 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3674,Z7665,(R Z374 u16 16)⟩,⟨Z1167,(R (R Z4874 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u45 Z1892 45),Z5569,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z6901 u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3864,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1302,Z5044,Z1302,Z1302⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5716 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,Z7070,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 (R Z3289 u56 56) 64),(R Z7329 u16 16),(R u65 Z118 65)⟩,⟨(R u84 Z921 84),Z4480,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1514,(R Z5182 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z6042,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3525,Z7504,Z285⟩,⟨Z1099,(R (R Z4749 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1756,(R (R Z5441 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z6766 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3716,Z7725,(R Z401 u104 104)⟩,⟨Z1189,(R Z4913 u78 78),Z1189,Z1189⟩,⟨Z1964,(R Z5611 u96 96),Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z6937 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u92 Z605 92),Z4020,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1339,(R Z5067 u78 78),Z1339,Z1339⟩,⟨Z2203,(R Z5755 u96 96),Z2203,Z2203⟩,⟨(R Z2971 u62 62),(R Z7146 u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3028 107),(R Z7218 u30 30),(R u65 Z22 65)⟩,⟨(R Z696 u30 30),(R (R Z4152 u78 78) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1384 u28 28),(R (R (R Z5113 u62 62) u78 78) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2239 107),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z176,Z3388,(R (R Z7371 u16 16) u104 104),Z176⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4572 u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1580,Z5247,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6320,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z331,Z3589,(R Z7579 u30 30),Z331⟩,⟨Z1137,Z4810,Z1137,Z1137⟩,⟨(R u107 Z1815 107),(R (R Z5506 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),Z6815,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z472,Z3771,Z7801,Z472⟩,⟨(R (R Z1226 u20 20) u56 56),Z4973,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2017,(R Z5653 u96 96),Z2017,Z2017⟩,⟨(R Z2809 u56 56),Z6980,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3105,Z7267,(R u1 Z39 1)⟩,⟨Z774,Z4236,Z774,Z774⟩,⟨(R u92 (R u84 Z1448 84) 92),(R Z5137 u78 78),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨(R u107 Z2271 107),Z5829,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3452,Z7423,(R u65 Z221 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z4666 u62 62) u126 126),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1610,(R Z5274 u96 96),Z1610,Z1610⟩,⟨(R u49 Z2491 49),(R Z6458 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z352,Z3639,(R Z7637 u104 104),Z352⟩,⟨Z1153,(R Z4849 u96 96),Z1153,Z1153⟩,⟨Z1859,Z5541,Z1859,Z1859⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6863 u104 104),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u43 Z516 43),Z3821,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1276,(R Z5015 u96 96),Z1276,Z1276⟩,⟨Z2054,(R (R Z5685 u62 62) u126 126),Z2054,Z2054⟩,⟨Z2833,(R Z7025 u104 104),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3252,(R Z7307 u16 16),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4382 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1494,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1494,Z1494⟩,⟨(R u45 Z2307 45),Z5867,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z263,Z3496,(R Z7458 u30 30),Z263⟩,⟨Z1077,(R (R Z4722 u62 62) u126 126),Z1077,Z1077⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5310 u62 62) u126 126),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2514 113),(R Z6732 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3683,(R Z7676 u104 104),(R Z379 u16 16)⟩,⟨Z1177,(R (R Z4887 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u109 Z1918 109),(R (R Z5575 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R Z6911 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,Z3880,Z559,Z559⟩,⟨Z1307,(R (R Z5049 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5729,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7086 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,(R Z7336 u16 16),(R u65 Z128 65)⟩,⟨Z934,(R (R Z4505 u62 62) u126 126),Z934,Z934⟩,⟨Z1518,Z5209,Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R Z6134 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3546,Z7520,(R Z294 u78 78)⟩,⟨Z1107,(R Z4756 u78 78),Z1107,Z1107⟩,⟨Z1771,Z5458,Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z405 u104 104),Z3722,(R Z7771 u30 30),(R Z405 u104 104)⟩,⟨Z1193,(R Z4920 u78 78),Z1193,Z1193⟩,⟨Z1975,(R Z5616 u96 96),Z1975,Z1975⟩,⟨Z2744,Z6942,Z2744,Z2744⟩⟩,⟨⟨Z613,Z4056,Z613,Z613⟩,⟨(R u92 Z1345 92),(R Z5072 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2212 43),(R Z5761 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2986,(R Z7177 u16 16),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2994 u126 126),(R Z7184 u16 16),(R u1 Z5 1)⟩,⟨(R u45 Z634 45),Z4088,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1350,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R Z5768 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z152,Z3325,(R Z7341 u16 16),Z152⟩,⟨(R Z960 u20 20),(R Z4514 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5221,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2330 45),(R Z6236 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3555,(R Z7535 u30 30),(R Z299 u78 78)⟩,⟨Z1123,(R Z4763 u78 78),Z1123,Z1123⟩,⟨Z1778,Z5475,Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R Z6784 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3741,(R Z7777 u30 30),(R u65 Z437 65)⟩,⟨Z1198,Z4929,Z1198,Z1198⟩,⟨Z1988,Z5632,Z1988,Z1988⟩,⟨(R u120 Z2764 120),(R Z6962 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z3041 107),(R Z7232 u104 104),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R Z4180 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1390 92),(R Z5118 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2244 43),(R (R Z5800 u62 62) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u84 Z183 84),Z3397,(R (R Z7386 u16 16) u104 104),(R u84 Z183 84)⟩,⟨(R u84 Z1022 84),(R Z4588 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1585,Z5257,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6368 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z340,Z3613,(R (R Z7599 u30 30) u104 104),Z340⟩,⟨Z1142,Z4821,Z1142,Z1142⟩,⟨Z1833,Z5518,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6830 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,Z3795,Z7846,Z495⟩,⟨(R u120 (R u84 Z1234 84) 120),Z4983,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2035,(R (R Z5661 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u120 Z2817 120),(R Z7002 u30 30),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3145 109),Z7288,(R u1 Z44 1)⟩,⟨Z812,Z4322,Z812,Z812⟩,⟨(R u92 (R u84 Z1459 84) 92),(R (R Z5148 u78 78) u96 96),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u107 Z2276 107),Z5844,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,Z7430,(R u65 Z232 65)⟩,⟨Z1045,(R (R Z4687 u62 62) u126 126),Z1045,Z1045⟩,⟨Z1615,(R (R Z5283 u62 62) u126 126),Z1615,Z1615⟩,⟨(R u49 Z2499 49),(R Z6584 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z359,Z3653,(R (R Z7654 u30 30) u104 104),Z359⟩,⟨Z1158,(R Z4861 u96 96),Z1158,Z1158⟩,⟨(R Z1884 u104 104),(R Z5548 u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u84 Z2663 84),Z6884,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u43 Z531 43),Z3847,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1286,Z5026,Z1286,Z1286⟩,⟨Z2064,Z5699,Z2064,Z2064⟩,⟨(R u120 Z2879 120),(R Z7053 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3262 u128 128),(R Z7320 u16 16),(R u1 Z91 1)⟩,⟨Z883,Z4420,Z883,Z883⟩,⟨Z1499,(R Z5171 u78 78),Z1499,Z1499⟩,⟨(R u45 Z2312 45),Z5970,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z270,Z3505,Z7471,Z270⟩,⟨Z1090,(R (R Z4732 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5424,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z6749,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z385,Z3694,(R Z7700 u30 30),Z385⟩,⟨Z1182,Z4902,Z1182,Z1182⟩,⟨Z1939,(R (R Z5586 u62 62) u126 126),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3976,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5059 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2178,(R (R Z5741 u62 62) u126 126),Z2178,Z2178⟩,⟨Z2946,(R Z7137 u30 30),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2998 u126 126),(R Z7193 u30 30),(R u1 Z12 1)⟩,⟨(R u109 Z663 109),(R (R Z4114 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1358,(R Z5104 u78 78),Z1358,Z1358⟩,⟨(R u107 Z2228 107),(R Z5773 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z165 u20 20),Z3339,(R (R Z7363 u16 16) u30 30),(R Z165 u20 20)⟩,⟨(R u84 Z969 84),Z4532,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1573,Z5232,Z1573,Z1573⟩,⟨(R u45 Z2336 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z309,Z3566,(R Z7552 u104 104),Z309⟩,⟨Z1127,(R Z4774 u96 96),Z1127,Z1127⟩,⟨Z1782,(R (R Z5486 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6791,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3760,(R (R Z7783 u30 30) u104 104),Z455⟩,⟨Z1204,Z4955,Z1204,Z1204⟩,⟨(R Z1992 u104 104),Z5642,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2776 120),Z6971,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3052,Z7244,(R u65 Z31 65)⟩,⟨Z753,Z4206,Z753,Z753⟩,⟨Z1397,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2248 43),(R (R Z5809 u62 62) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u84 Z187 84),Z3432,Z7409,(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R Z4616 u62 62) u126 126),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1589,(R (R Z5266 u62 62) u126 126),Z1589,Z1589⟩,⟨Z2474,(R Z6416 u30 30),Z2474,Z2474⟩⟩,⟨⟨Z345,Z3617,(R Z7603 u30 30),Z345⟩,⟨Z1146,(R Z4828 u96 96),Z1146,Z1146⟩,⟨Z1841,Z5527,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R Z6849 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3810,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z4992 u96 96),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R Z2044 u104 104),(R Z5666 u96 96),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u120 Z2821 120),(R Z7006 u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3153 u126 126),(R Z7296 u16 16),(R u65 Z64 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4338,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1487 u30 30),(R (R Z5154 u78 78) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2298 45),(R (R Z5852 u62 62) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z244,Z3465,Z7436,Z244⟩,⟨Z1065,Z4700,Z1065,Z1065⟩,⟨(R Z1619 u96 96),Z5293,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2507 113),(R Z6715 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3670,(R Z7658 u30 30),Z366⟩,⟨Z1163,(R Z4867 u96 96),Z1163,Z1163⟩,⟨(R Z1888 u104 104),(R (R Z5557 u62 62) u126 126),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2668,(R Z6892 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R u107 Z547 107),Z3860,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1296,Z5036,Z1296,Z1296⟩,⟨Z2102,(R (R Z5707 u62 62) u126 126),Z2102,Z2102⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R Z7059 u16 16) u30 30),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3274 64),(R (R Z7326 u16 16) u104 104),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4468,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1506,(R Z5177 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R Z6006 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z276,Z3521,(R Z7492 u30 30),Z276⟩,⟨Z1095,Z4740,Z1095,Z1095⟩,⟨Z1749,(R Z5433 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6762,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z393,Z3712,Z7713,Z393⟩,⟨Z1186,(R Z4909 u78 78),Z1186,Z1186⟩,⟨Z1956,(R Z5608 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R Z6928 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u92 Z597 92),Z4004,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1336 92),(R Z5064 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2200,(R (R Z5752 u62 62) u126 126),Z2200,Z2200⟩,⟨Z2962,(R Z7141 u30 30),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z3015 43),Z7204,(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R Z4142 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1381 u28 28),(R Z5108 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u84 Z173 84),Z3372,(R (R Z7367 u16 16) u30 30),(R u84 Z173 84)⟩,⟨Z980,(R Z4560 u96 96),Z980,Z980⟩,⟨Z1577,(R Z5237 u96 96),Z1577,Z1577⟩,⟨(R u109 Z2360 109),Z6304,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z328,Z3574,Z7573,Z328⟩,⟨Z1131,Z4800,Z1131,Z1131⟩,⟨(R u43 Z1802 43),Z5498,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,(R Z6809 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z466,Z3765,(R Z7791 u30 30),Z466⟩,⟨(R (R Z1223 u20 20) u56 56),Z4966,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1996,(R (R Z5650 u62 62) u126 126),Z1996,Z1996⟩,⟨Z2801,(R Z6976 u104 104),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z3093 92),(R Z7260 u30 30),(R u1 Z36 1)⟩,⟨Z767,Z4220,Z767,Z767⟩,⟨(R u92 Z1442 92),(R Z5132 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2252 43),Z5818,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3437,(R Z7417 u104 104),(R u1 Z200 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4628,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1594,(R Z5270 u96 96),Z1594,Z1594⟩,⟨(R (R Z2485 u104 104) u128 128),Z6434,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z349,Z3632,Z7630,Z349⟩,⟨Z1150,(R Z4839 u96 96),Z1150,Z1150⟩,⟨Z1853,(R Z5532 u96 96),Z1853,Z1853⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6853 u30 30),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3817,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1260,(R (R Z5010 u62 62) u126 126),Z1260,Z1260⟩,⟨Z2050,Z5677,Z2050,Z2050⟩,⟨Z2828,(R Z7016 u104 104),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3220 64),(R (R Z7301 u16 16) u104 104),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4372,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1491 u30 30),(R Z5158 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2304 45),(R (R Z5860 u62 62) u126 126),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z258,Z3491,(R (R Z7455 u30 30) u104 104),Z258⟩,⟨Z1071,(R (R Z4704 u62 62) u126 126),Z1071,Z1071⟩,⟨(R Z1623 u96 96),(R (R Z5301 u62 62) u126 126),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2511 113),Z6724,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3675,Z7668,(R Z375 u16 16)⟩,⟨Z1172,Z4876,Z1172,Z1172⟩,⟨(R u45 Z1904 45),(R (R Z5570 u62 62) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6905,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u107 Z556 107),Z3866,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1304,(R (R Z5045 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5719,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z7071,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7330 u16 16),(R u65 Z125 65)⟩,⟨(R u84 Z922 84),Z4484,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1515,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1515,Z1515⟩,⟨(R u109 Z2321 109),Z6050,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3540,Z7510,Z286⟩,⟨Z1101,(R Z4751 u78 78),Z1101,Z1101⟩,⟨Z1768,Z5442,Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z6767 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z402 u104 104),Z3718,Z7728,(R Z402 u104 104)⟩,⟨Z1190,(R Z4914 u78 78),Z1190,Z1190⟩,⟨Z1965,(R Z5612 u96 96),Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z6939,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4042 u62 62) u126 126),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1342,(R Z5068 u78 78),Z1342,Z1342⟩,⟨Z2204,(R Z5756 u96 96),Z2204,Z2204⟩,⟨Z2975,(R Z7173 u16 16),Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3031 107),(R Z7221 u104 104),(R u65 Z23 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4156 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1385 u28 28),(R Z5114 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),Z5789,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z178,Z3392,(R Z7372 u16 16),Z178⟩,⟨(R u84 Z1018 84),(R (R (R Z4581 u62 62) u96 96) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1581,(R Z5248 u96 96),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6329,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z333,Z3591,(R Z7582 u104 104),Z333⟩,⟨Z1138,(R (R Z4811 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u107 Z1818 107),(R (R Z5508 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6820 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,Z3773,(R Z7806 u104 104),Z475⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4977 u62 62) u126 126),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2018,Z5655,Z2018,Z2018⟩,⟨(R Z2810 u56 56),(R Z6983 u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3119 45),Z7270,(R u1 Z40 1)⟩,⟨Z775,(R (R Z4246 u62 62) u126 126),Z775,Z775⟩,⟨(R u92 Z1449 92),(R (R Z5138 u78 78) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2272 107),(R (R Z5830 u62 62) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3454,(R Z7425 u30 30),(R u65 Z225 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z4668 u62 62) u126 126),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1611,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1611,Z1611⟩,⟨(R u49 Z2492 49),(R Z6460 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z353,Z3641,Z7638,Z353⟩,⟨Z1154,Z4856,Z1154,Z1154⟩,⟨Z1862,(R Z5542 u96 96),Z1862,Z1862⟩,⟨(R u120 Z2659 120),(R Z6869 u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3823,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1278,(R Z5018 u96 96),Z1278,Z1278⟩,⟨Z2056,Z5690,Z2056,Z2056⟩,⟨Z2839,Z7029,Z2839,Z2839⟩⟩⟩,⟨⟨⟨Z87,Z3255,(R Z7308 u16 16),Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4384 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1495,(R Z5165 u78 78),Z1495,Z1495⟩,⟨(R u45 Z2308 45),(R (R Z5868 u62 62) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z265,Z3498,(R Z7459 u30 30),Z265⟩,⟨Z1082,(R (R Z4723 u62 62) u126 126),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5311,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6736,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z380,Z3684,Z7680,Z380⟩,⟨Z1178,(R (R Z4892 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u109 Z1924 109),Z5578,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R Z6917 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1315,(R (R Z5054 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2155,(R (R Z5730 u62 62) u126 126),Z2155,Z2155⟩,⟨(R u113 Z2930 113),(R Z7098 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3320,(R (R Z7337 u16 16) u104 104),(R u65 Z130 65)⟩,⟨Z936,(R (R Z4506 u62 62) u126 126),Z936,Z936⟩,⟨Z1550,Z5211,Z1550,Z1550⟩,⟨(R u109 Z2326 109),(R Z6136 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3547,(R Z7531 u30 30),(R Z295 u78 78)⟩,⟨Z1108,(R Z4757 u78 78),Z1108,Z1108⟩,⟨Z1772,(R (R Z5462 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z6777 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3724,(R Z7772 u30 30),(R u1 Z414 1)⟩,⟨Z1194,Z4923,Z1194,Z1194⟩,⟨Z1976,Z5619,Z1976,Z1976⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6950 u30 30),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u45 Z622 45),Z4076,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1346 92),(R Z5089 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2213 43),(R Z5763 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2987,(R (R Z7179 u16 16) u30 30),Z2987,Z2987⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2995 u126 126),(R Z7186 u16 16),(R u1 Z8 1)⟩,⟨(R u109 Z657 109),Z4092,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1351,(R Z5101 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R Z5769 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z159,Z3327,(R (R Z7344 u16 16) u30 30),Z159⟩,⟨Z962,(R Z4516 u96 96),Z962,Z962⟩,⟨(R (R Z1570 u78 78) u126 126),Z5223,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2331 45),(R Z6242 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3557,(R Z7536 u30 30),Z300⟩,⟨Z1124,(R Z4765 u78 78),Z1124,Z1124⟩,⟨Z1779,Z5478,Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z6786,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R Z7778 u30 30),(R u65 Z440 65)⟩,⟨Z1199,Z4930,Z1199,Z1199⟩,⟨Z1989,Z5635,Z1989,Z1989⟩,⟨Z2770,Z6964,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z3042 107),Z7236,(R u65 Z28 65)⟩,⟨(R Z749 u16 16),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1391 92),(R Z5119 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2245 43),(R (R Z5805 u62 62) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u84 Z184 84),Z3399,(R Z7393 u16 16),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z4592,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1586,(R Z5258 u96 96),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6402,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z341,Z3614,(R Z7600 u30 30),Z341⟩,⟨Z1143,(R (R Z4824 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1837,(R (R Z5519 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6833 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z500,Z3797,Z500,Z500⟩,⟨(R u120 Z1237 120),Z4984,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨(R u120 Z2818 120),(R (R Z7003 u30 30) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3147 109),(R Z7293 u16 16),(R u1 Z45 1)⟩,⟨Z821,Z4326,Z821,Z821⟩,⟨(R (R u92 Z1462 92) u96 96),(R (R Z5149 u78 78) u96 96),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u107 Z2277 107),(R (R Z5845 u62 62) u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3462,Z7431,(R u65 Z233 65)⟩,⟨Z1056,(R (R Z4688 u62 62) u126 126),Z1056,Z1056⟩,⟨Z1616,Z5287,Z1616,Z1616⟩,⟨(R u49 Z2500 49),(R Z6586 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z360,Z3654,(R Z7655 u30 30),Z360⟩,⟨Z1159,(R Z4863 u96 96),Z1159,Z1159⟩,⟨(R Z1885 u104 104),(R (R (R Z5549 u62 62) u96 96) u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2665 120),(R Z6885 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u43 Z532 43),Z3849,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1287,(R (R Z5027 u62 62) u126 126),Z1287,Z1287⟩,⟨Z2067,(R (R Z5700 u62 62) u126 126),Z2067,Z2067⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7054 u16 16),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3263,(R Z7321 u16 16),(R u1 Z100 1)⟩,⟨(R Z904 u20 20),Z4460,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1500,(R Z5172 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z271,Z3506,Z7480,Z271⟩,⟨Z1091,(R Z4733 u78 78),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5429 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6753,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z387,Z3707,(R Z7702 u30 30),Z387⟩,⟨Z1183,(R (R Z4903 u62 62) u126 126),Z1183,Z1183⟩,⟨Z1943,(R (R Z5596 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z6924 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z3978 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5060 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2197,(R (R Z5745 u62 62) u126 126),Z2197,Z2197⟩,⟨Z2949,(R Z7138 u30 30),Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2999,Z7194,(R u1 Z14 1)⟩,⟨(R u109 Z664 109),(R (R Z4116 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1360,(R (R Z5105 u78 78) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R Z5774 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z166 u20 20),Z3351,(R (R (R Z7364 u16 16) u30 30) u104 104),(R Z166 u20 20)⟩,⟨(R u84 Z970 84),(R (R Z4546 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1574,(R (R Z5233 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u45 Z2338 45),(R (R Z6269 u16 16) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z310,Z3569,Z7559,Z310⟩,⟨Z1128,Z4781,Z1128,Z1128⟩,⟨Z1784,(R (R Z5492 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z6797 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3761,(R (R Z7784 u30 30) u104 104),Z459⟩,⟨Z1209,Z4963,Z1209,Z1209⟩,⟨(R Z1993 u104 104),Z5644,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2779,(R Z6973 u30 30),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3063 64),(R Z7257 u30 30),(R u65 Z32 65)⟩,⟨Z755,Z4208,Z755,Z755⟩,⟨Z1403,(R Z5126 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R (R Z5814 u62 62) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z189,Z3433,Z7411,Z189⟩,⟨(R u84 Z1027 84),Z4620,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1590,Z5267,Z1590,Z1590⟩,⟨(R (R Z2482 u104 104) u128 128),Z6422,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z346,Z3618,Z7613,Z346⟩,⟨Z1147,Z4835,Z1147,Z1147⟩,⟨Z1847,Z5529,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z6850 u30 30) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3811,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨(R Z2046 u104 104),(R Z5667 u96 96),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u120 Z2822 120),(R Z7007 u30 30),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R (R Z7298 u16 16) u30 30),(R u65 Z65 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4339,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R Z1488 u30 30),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2299 45),Z5854,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z247,Z3467,Z7440,Z247⟩,⟨Z1067,(R (R Z4701 u62 62) u126 126),Z1067,Z1067⟩,⟨(R Z1620 u96 96),Z5295,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2508 113),Z6719,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z369,Z3671,(R Z7661 u104 104),Z369⟩,⟨Z1164,Z4868,Z1164,Z1164⟩,⟨(R Z1889 u104 104),Z5561,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u84 Z2669 84),(R Z6895 u104 104),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u107 Z548 107),Z3861,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1299,(R (R Z5040 u62 62) u126 126),Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5714 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R Z7062 u16 16) u104 104),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3283 64),(R Z7327 u16 16),(R u65 Z116 65)⟩,⟨Z908,Z4472,Z908,Z908⟩,⟨Z1507,(R Z5180 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2317 109),(R Z6008 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z277,Z3522,Z7499,Z277⟩,⟨Z1096,(R Z4741 u96 96),Z1096,Z1096⟩,⟨Z1754,Z5435,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6764 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z396,Z3713,(R Z7718 u104 104),Z396⟩,⟨Z1187,(R (R Z4911 u78 78) u96 96),Z1187,Z1187⟩,⟨Z1959,(R Z5609 u96 96),Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z6933,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,⟨(R u92 Z1337 92),(R Z5065 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2201,(R Z5753 u96 96),Z2201,Z2201⟩,⟨Z2966,(R Z7142 u30 30),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z3016 43),(R Z7206 u30 30),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4144 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1382 u28 28),(R Z5109 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z174,Z3375,(R (R Z7368 u16 16) u30 30),Z174⟩,⟨Z988,(R Z4566 u96 96),Z988,Z988⟩,⟨Z1578,Z5244,Z1578,Z1578⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6314 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z329,Z3575,Z7574,Z329⟩,⟨Z1135,Z4805,Z1135,Z1135⟩,⟨(R u43 Z1804 43),Z5500,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2576 49),Z6810,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z470,Z3767,(R Z7792 u30 30),Z470⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4969 u96 96),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2000,Z5651,Z2000,Z2000⟩,⟨Z2804,Z6977,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z3094 92),(R Z7263 u30 30),(R u1 Z37 1)⟩,⟨Z772,Z4224,Z772,Z772⟩,⟨(R u92 Z1443 92),(R Z5133 u78 78),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2269 107),(R (R Z5821 u62 62) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3439,Z7418,(R u1 Z206 1)⟩,⟨(R u84 Z1031 84),(R (R Z4644 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1596,(R Z5271 u96 96),Z1596,Z1596⟩,⟨(R (R Z2486 u104 104) u128 128),Z6438,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z350,Z3633,(R Z7634 u30 30),Z350⟩,⟨Z1151,Z4846,Z1151,Z1151⟩,⟨Z1856,Z5539,Z1856,Z1856⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6857 u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3818,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1270,(R Z5013 u96 96),Z1270,Z1270⟩,⟨Z2051,(R (R Z5678 u62 62) u126 126),Z2051,Z2051⟩,⟨Z2830,Z7019,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3237,(R Z7302 u16 16),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4376,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1492,(R Z5159 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2305 45),(R (R Z5862 u62 62) u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z261,Z3493,(R Z7456 u30 30),Z261⟩,⟨Z1072,Z4708,Z1072,Z1072⟩,⟨Z1624,Z5304,Z1624,Z1624⟩,⟨(R u113 Z2512 113),(R Z6725 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3680,Z7671,(R Z377 u16 16)⟩,⟨Z1175,Z4878,Z1175,Z1175⟩,⟨(R u45 Z1905 45),Z5571,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2674 84),(R Z6908 u30 30),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u107 Z557 107),Z3868,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1305,Z5046,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5722,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7073 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R (R Z7334 u16 16) u30 30),(R u65 Z126 65)⟩,⟨(R u84 Z925 84),Z4492,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1516,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1516,Z1516⟩,⟨(R u109 Z2322 109),(R Z6066 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z289,Z3542,(R Z7513 u30 30),Z289⟩,⟨Z1102,(R Z4754 u78 78),Z1102,Z1102⟩,⟨Z1769,Z5451,Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z403 u104 104),Z3719,(R Z7769 u30 30),(R Z403 u104 104)⟩,⟨Z1191,(R Z4915 u78 78),Z1191,Z1191⟩,⟨Z1967,(R Z5614 u96 96),Z1967,Z1967⟩,⟨Z2731,(R Z6940 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4044 u62 62) u126 126),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1343,(R Z5070 u78 78),Z1343,Z1343⟩,⟨Z2205,(R Z5758 u96 96),Z2205,Z2205⟩,⟨Z2976,(R Z7175 u16 16),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3033 107),Z7227,(R u65 Z24 65)⟩,⟨Z724,(R Z4160 u78 78),Z724,Z724⟩,⟨(R u92 Z1387 92),(R Z5115 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2241 107),Z5791,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u84 Z179 84),Z3393,(R Z7375 u16 16),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1582,Z5252,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6338,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z334,Z3593,Z7583,Z334⟩,⟨Z1139,Z4812,Z1139,Z1139⟩,⟨(R u107 Z1819 107),Z5510,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2587 49),Z6821,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z3774,(R Z7821 u104 104),Z478⟩,⟨(R u84 Z1228 84),Z4979,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2020,Z5656,Z2020,Z2020⟩,⟨(R Z2812 u56 56),(R Z6986 u104 104),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3121 45),(R Z7272 u104 104),(R u1 Z41 1)⟩,⟨Z776,(R (R Z4248 u62 62) u126 126),Z776,Z776⟩,⟨(R u92 (R u84 Z1453 84) 92),(R Z5143 u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u107 Z2273 107),(R (R Z5835 u62 62) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3455,Z7426,(R u65 Z226 65)⟩,⟨(R u84 Z1038 84),Z4684,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1612,(R Z5276 u96 96),Z1612,Z1612⟩,⟨(R u49 Z2493 49),Z6485,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z354,Z3649,Z7641,Z354⟩,⟨Z1155,(R (R Z4857 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1866,(R Z5543 u96 96),Z1866,Z1866⟩,⟨(R u120 Z2660 120),(R Z6870 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u43 Z521 43),Z3825,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1279,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1279,Z1279⟩,⟨Z2058,(R (R Z5691 u62 62) u126 126),Z2058,Z2058⟩,⟨(R u120 Z2867 120),(R Z7037 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨Z88,(R Z3258 u128 128),(R (R Z7311 u16 16) u30 30),Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4392,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1496,(R Z5167 u78 78),Z1496,Z1496⟩,⟨(R u45 Z2309 45),(R (R Z5872 u62 62) u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z267,Z3500,(R Z7462 u104 104),Z267⟩,⟨Z1083,(R (R Z4724 u62 62) u126 126),Z1083,Z1083⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5312 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6739 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z381,Z3686,Z7685,Z381⟩,⟨Z1179,Z4895,Z1179,Z1179⟩,⟨(R u109 Z1925 109),(R (R Z5579 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2693 49),(R Z6918 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3884,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1316,Z5055,Z1316,Z1316⟩,⟨Z2175,Z5732,Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z7109 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,Z3321,(R Z7338 u16 16),Z139⟩,⟨(R Z957 u20 20),(R (R Z4507 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1566 u78 78) u96 96),Z5216,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2327 109),(R Z6170 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z296,Z3548,(R Z7532 u30 30),Z296⟩,⟨Z1111,(R (R Z4758 u78 78) u96 96),Z1111,Z1111⟩,⟨Z1774,Z5463,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6780,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3733,(R Z7773 u30 30),(R u1 Z423 1)⟩,⟨Z1195,Z4924,Z1195,Z1195⟩,⟨Z1979,(R (R Z5623 u62 62) u126 126),Z1979,Z1979⟩,⟨(R (R Z2756 u56 56) u62 62),Z6952,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u45 Z625 45),Z4080,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1347 92),(R Z5091 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2214 43),(R Z5765 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2988,(R Z7180 u16 16),Z2988,Z2988⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38394 ok38394)
