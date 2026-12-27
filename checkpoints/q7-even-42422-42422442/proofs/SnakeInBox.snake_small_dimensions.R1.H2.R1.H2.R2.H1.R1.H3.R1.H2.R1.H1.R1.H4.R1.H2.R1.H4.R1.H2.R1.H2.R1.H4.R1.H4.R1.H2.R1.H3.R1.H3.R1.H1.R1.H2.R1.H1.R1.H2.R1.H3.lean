import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 57349) (lf 57349)) (node (lf 999903581552459918) (lf 711652306021744664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138551150149804) (lf 950352990869733412) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827023) (lf 747678905762365460) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209028) (lf 3457327) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 918844280247222300) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399365) (lf 116010422566962) (lf 14027399365) (lf 14027399365)) (node (lf 2039977) (lf 801730897383931940) (lf 2039977) (lf 2039977))) (node (node (lf 87420906365063) (lf 3375457) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 136351119769646) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 6051198663690790535176) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 1153014971685535786) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840616371454885892) (lf 138551552344092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 1004392885984198664) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 9445399575458545303564) (lf 1630359) (lf 1630359)) (node (lf 9372063017957968363702) (lf 9002947954557074407474) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 100065759117336) (lf 352291) (lf 352291)) (node (lf 140200551768223) (lf 1153037514090479652) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892581) (lf 801722101290909716) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3506487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 113260301500446) (lf 11611234443) (lf 11611234443)) (node (lf 8634004080183119200394) (lf 116011630624824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 7231970443788607258660) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174410) (lf 3309933) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 167129056083984) (lf 109963377180726) (lf 167129056083984) (lf 167129056083984)) (node (lf 114912858284177) (lf 747672308692598792) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 9002947950159027896362) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 786467) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1062972116733624328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 801717703244398604) (lf 14564368537) (lf 14564368537)) (node (lf 8523849851) (lf 1098986069003108408) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074117765) (lf 3227925) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631073957) (lf 810740295393411100) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 112713432342661) (lf 1062972118746890278) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9445579723841686962196) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3260741) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674276) (lf 109962437656616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 1153037515701092412) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 846767993437683750) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 846751500763332616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 882808885621522480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252196339615170568) (lf 783705503086903312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119913) (lf 950340894765252622) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810635) (lf 9002947933666353479692) (lf 1810635) (lf 1810635)) (node (lf 70926889492541) (lf 8707800054874742849596) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 95663954444316) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 1098994318964588586) (lf 15503843527) (lf 15503843527)) (node (lf 2023655) (lf 8707610890496253411364) (lf 2023655) (lf 2023655))) (node (node (lf 774698310208405636) (lf 3539279) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743847) (lf 13691617356) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 1099009165123027054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 7231970444888118886438) (lf 17114718443) (lf 17114718443))) (node (node (lf 114358941237384) (lf 878288798419763216) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864341) (lf 17046683744) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 9445615746041636225032) (lf 974919) (lf 974919)) (node (lf 9150688575524852891828) (lf 1153055653616320560) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269899) (lf 918828891647868944) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 950352989795991572) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 1152999578522812430) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 9003074071839315427408) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080612369) (lf 954846689523630104) (lf 2080612369) (lf 2080612369)) (node (lf 69823216672799) (lf 116009483042852) (lf 69823216672799) (lf 69823216672799)) (node (lf 8657838169) (lf 9445480644649884631060) (lf 8657838169) (lf 8657838169))) (node (node (lf 92919001325703) (lf 3244337) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 1135019264605519900) (lf 11342766217) (lf 11342766217)) (node (lf 14564335817) (lf 950373882530496562) (lf 14564335817) (lf 14564335817)) (node (lf 1925227) (lf 8707664933691781955620) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 100067638165556) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 666607515399782408) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 846770192461004842) (lf 1941713) (lf 1941713))) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 116007603929096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 6936714439023520940044) (lf 6510288981) (lf 6510288981)) (node (lf 13872528070710259515448) (lf 855787287454646328) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 113259898847256) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630403) (lf 116009617195046) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8707664924895688933396) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3277113) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053937981860438154) (lf 138549069316126) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388872717) (lf 130856044576824) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 9002857874867945439268) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 12214599734) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432081) (lf 765686707202113544) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 97860293378096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 16913031292) (lf 10268893319) (lf 10268893319)) (node (lf 855784546461073558) (lf 950340894631034892) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117012018828214424) (lf 882782497342423052) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 16980599027) (lf 1153035862406725688) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 927833887449874460) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1099000915765919782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876133) (lf 9002893894868871446548) (lf 1876133) (lf 1876133))) (node (node (lf 9887580933094851559428) (lf 3408201) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062952877763625100) (lf 11275075624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 1153037515835310142) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 801731996895559718) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864371) (lf 139651667968076) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 1071931485487300616) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 1098981670956531760) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972861642219094152) (lf 927820693310242832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819341491) (lf 122605076348942) (lf 12819341491) (lf 12819341491)) (node (lf 2056415) (lf 738668407435853838) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658288700) (lf 8781713131959281877052) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 918833285130780700) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 116011093688368) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 765702100364902436) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810447) (lf 16644407416) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 630578717843881992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 9002857875967457067046) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 9664225296) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9298113888429124780108) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 9445669789237164769288) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 936846584397103154) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093878285) (lf 9297942718657935556624) (lf 4093878285) (lf 4093878285)) (node (lf 1126003272882405530) (lf 116008409301012) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6241820701) (lf 8707709957593427836942) (lf 6241820701) (lf 6241820701)) (node (lf 70927023726655) (lf 9445831974898843418734) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 6509813777) (lf 7527028270378879615000) (lf 6509813777) (lf 6509813777)) (node (lf 12819292319) (lf 950363985986175012) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 9445498659048394145812) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3195187) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342097980609806346) (lf 92369580261406) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1663051) (lf 1071979318806954034) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 846766893926121508) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198697611) (lf 3228003) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071961176664260750) (lf 116560312827956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 7674512142180183867400) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 1153014971685601322) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 13087653934) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 122604673761288) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 747674507178983436) (lf 6510288969) (lf 6510288969)) (node (lf 13872528070710125068344) (lf 1071960072789655608) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 138548666662936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 116009617260582) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925315) (lf 882786895388934164) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3277117) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 9298275992726942973982) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 950363987596787772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590604) (lf 9002947946860493013028) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1140973577) (lf 3228021) (lf 1140973577) (lf 1140973577)) (node (lf 100617462112403) (lf 112163608428616) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745107) (lf 846751500763267080) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 1098976173398310960) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220062870) (lf 122604942131212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007699) (lf 1152998479011184652) (lf 1007699) (lf 1007699)) (node (lf 17114816747) (lf 7674701321951836094524) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 109962706092060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 116009885696042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9003074038853966594068) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797112474236461060) (lf 3391821) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26941189349391) (lf 7600977385056530694184) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 1071972722945146948) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 846767993437749286) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 138552290541646) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 7231970428395444469768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641074869) (lf 1098986069003108400) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118757524668552) (lf 7527028265980833103888) (lf 118757524668552) (lf 118757524668552)) (node (lf 12685041835) (lf 1004407180038225934) (lf 12685041835) (lf 12685041835)) (node (lf 1728667) (lf 6936741461720796839950) (lf 1728667) (lf 1728667)) (node (lf 141304224719037) (lf 9445831947411052724284) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 13422362652) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095364) (lf 116012436029488) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892553) (lf 801730896981262372) (lf 1892553) (lf 1892553))) (node (node (lf 43433863667727) (lf 3359063) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585039) (lf 98967723868206) (lf 61027123585039) (lf 61027123585039)) (node (lf 113813078204559) (lf 9002641686692668473352) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 9445588740936546369574) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 1135023662652194900) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777815) (lf 6936615359831718608908) (lf 1777815) (lf 1777815)) (node (lf 17114800375) (lf 1153019369732112434) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595983) (lf 109960827043856) (lf 2080595983) (lf 2080595983)) (node (lf 173726931255324) (lf 950367283447365652) (lf 173726931255324) (lf 173726931255324)) (node (lf 14832804045) (lf 6567779561946705330196) (lf 14832804045) (lf 14832804045)) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 6509764625) (lf 918828892184739864) (lf 6509764625) (lf 6509764625)) (node (lf 17114325151) (lf 1062965521542905892) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 882786895388868628) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3506485) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736874783047434250) (lf 98966650126366) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13758980235) (lf 1153044112099770418) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1071946878650089508) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198828687) (lf 3178861) (lf 113811198828687) (lf 113811198828687)) (node (lf 167129056133160) (lf 139650057355316) (lf 167129056133160) (lf 167129056133160)) (node (lf 114912858317001) (lf 738665109437841416) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 8781496949281563050026) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 13423370312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 950367282642059272) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 846753699786522636) (lf 5973286937) (lf 5973286937)) (node (lf 16712114393) (lf 1098982770468175928) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 819741997224149020) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 1004407181648838694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1098959680723943444) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 98967321215016) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 1062972120223285308) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 765703199876530214) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 3408249) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 801715504221143048) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 114354578456624) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1677893641) (lf 1144052856904466556) (lf 1677893641) (lf 1677893641)) (node (lf 31339772715033) (lf 950373879980359692) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007643) (lf 8781496932788888633356) (lf 1007643) (lf 1007643)) (node (lf 2072701) (lf 7674728343549600366652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3277089) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 11677319196) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912811079) (lf 950373881993625642) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 747687701855387684) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3408207) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 12081004596) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 1098994321514725456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 1062940778772758566) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 79724123619464) (lf 3506559) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538930286613) (lf 138552693194836) (lf 33538930286613) (lf 33538930286613)) (node (lf 974937) (lf 9002857859474782650376) (lf 974937) (lf 974937)) (node (lf 134705544077493) (lf 1153035862406725680) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579283) (lf 9297915697060171284496) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 1098994317085540366) (lf 12819194011) (lf 12819194011)) (node (lf 9224371956932425629850) (lf 1152999578522746894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 9002947964452679057476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760533807327459983364) (lf 3244331) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 786460) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039078920) (lf 130856849883184) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876169) (lf 936838887815643172) (lf 1876169) (lf 1876169))) (node (node (lf 81605370723245044590043142) (lf 3359067) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 96218744414351) (lf 112161863598126) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 6936615357632695353352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 9003083055948826001446) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801155093) (lf 1597468) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 1004379691844468744) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 6567707499954620760076) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 9002857882564526833714) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 9664462864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 1098994317488193556) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 7674584206371291693076) (lf 794719) (lf 794719)) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 90117) (lf 70927023841401) (lf 90117) (lf 90117)) (node (lf 999903581552427150) (lf 783709901133414424) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 122606552743972) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 6936723450620822208532) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432583) (lf 3522863) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920724719606218145800) (lf 927851479636181020) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455598217) (lf 122607492333618) (lf 114912455598217) (lf 114912455598217)) (node (lf 1646761) (lf 6936777502612443775012) (lf 1646761) (lf 1646761))) (node (node (lf 96216999387271) (lf 3408225) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523156041) (lf 6272559592575707807752) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958097) (lf 801734195918815274) (lf 1958097) (lf 1958097))) (node (node (lf 83418980840616371656237060) (lf 10603487262) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846776247694688404) (lf 950350789967396872) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023575) (lf 738667307924226060) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 9445669812326908952626) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 7822239225953552613400) (lf 417827) (lf 417827)) (node (lf 1144019320927797406) (lf 1153044111160246308) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925349) (lf 6936777493816350752788) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3522871) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 122609505796152) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7674692301558441803812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574581174406) (lf 3342701) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 6936723444023752441864) (lf 14027448465) (lf 14027448465)) (node (lf 66528306159701) (lf 9445669807928862441514) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691241495) (lf 786499) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 1071972718918615048) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 9002812825677532119052) (lf 16711885001) (lf 16711885001)) (node (lf 8523833459) (lf 1153029265336860728) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284316102788) (lf 11274616860) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377215173) (lf 1071972720931880998) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941733) (lf 7674701299961603538964) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 112161460944936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1153024867290570812) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 936839987327270950) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286643) (lf 13690994764) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771141) (lf 882780298319167496) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 936852081955274800) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 9663905808) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119897) (lf 950349690858405902) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056413) (lf 9445669791436188024844) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 8781587031169715273788) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 819750800968704134) (lf 1135002771930857500) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13893165191) (lf 116010422517808) (lf 13893165191) (lf 13893165191)) (node (lf 1892551) (lf 8781397866791225835556) (lf 1892551) (lf 1892551))) (node (node (lf 918813498284261508) (lf 3211601) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 13825835086) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 1153055659186454644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 7674692302657953431590) (lf 16040943823) (lf 16040943823))) (node (node (lf 114358941221000) (lf 878294295977984016) (lf 114358941221000) (lf 114358941221000)) (node (lf 33538661720085) (lf 138555109113976) (lf 33538661720085) (lf 33538661720085)) (node (lf 581655) (lf 8707800026287440527368) (lf 581655) (lf 581655)) (node (lf 9298262528114529304756) (lf 846774590507515954) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4093878299) (lf 927836090902626320) (lf 4093878299) (lf 4093878299)) (node (lf 1126004373065187498) (lf 116008409235476) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321693) (lf 7010609502809062080526) (lf 6510321693) (lf 6510321693)) (node (lf 9445872510601273245884) (lf 9445795929609149972560) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1106053) (lf 141304359002361) (lf 1106053) (lf 1106053)) (node (lf 6509813789) (lf 1134990677302804504) (lf 6509813789) (lf 6509813789)) (node (lf 69823216607263) (lf 122606552809508) (lf 69823216607263) (lf 69823216607263)) (node (lf 8657838161) (lf 6567806583544469602324) (lf 8657838161) (lf 8657838161))) (node (node (lf 110511187370119) (lf 3309873) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342749833) (lf 1144026463994478620) (lf 11342749833) (lf 11342749833)) (node (lf 14027399305) (lf 1004417078058942514) (lf 14027399305) (lf 14027399305)) (node (lf 7449976939) (lf 8781451909986754379812) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198713999) (lf 3514795) (lf 113811198713999) (lf 113811198713999)) (node (lf 855780147877691534) (lf 109963242962996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523123217) (lf 6936642379230459625480) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248919761) (lf 882798990016839722) (lf 17248919761) (lf 17248919761))) (node (node (lf 99516071190661) (lf 1597612) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 122604673695752) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385289) (lf 7231862344203410636812) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 882808885621522488) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 116558433779736) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663171) (lf 122606686961702) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3178813) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 139648580960286) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 134154579509304) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639378441399517284) (lf 9445579732637779984420) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1140973581) (lf 3342703) (lf 1140973581) (lf 1140973581)) (node (lf 11289920812058490978322) (lf 136351656640566) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027399313) (lf 6936741458422261956616) (lf 14027399313) (lf 14027399313)) (node (lf 66528306045013) (lf 846774590507466800) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282175639) (lf 17047249022) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 950350790235832332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 936825693676175372) (lf 761931) (lf 761931)) (node (lf 16980599019) (lf 1099008059235991608) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 954855485616750620) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 1153044111294464038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 9445615752638705991700) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797105876965343236) (lf 3424585) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1153044112905076798) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 6936777503711955402790) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398537) (lf 3441021) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538661834789) (lf 116562057658446) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 1098953083654176776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 1153024867290284080) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118757524684948) (lf 86871082516496) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819341483) (lf 116008006647822) (lf 12819341483) (lf 12819341483)) (node (lf 1826971) (lf 6936714440123032567822) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672121417788) (lf 9003074060844199149628) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 12214255644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 122608163455024) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 7231889378995314442276) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 3473749) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770711055) (lf 16912842876) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 630578718380752904) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 9445579733737291612198) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 13087408144) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1135019264605683788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827033) (lf 9445795890026731372552) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 1062947375842525234) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 9371729694952907980816) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372394033306) (lf 122605479067668) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389369933) (lf 8781496933888400261134) (lf 8389369933) (lf 8389369933)) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1138823) (lf 141304291885304) (lf 1138823) (lf 1138823)) (node (lf 1946361873) (lf 7822176175558769311768) (lf 1946361873) (lf 1946361873)) (node (lf 17114325175) (lf 950367284521107492) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 801722100888240148) (lf 942181) (lf 942181))) (node (node (lf 92919001325701) (lf 3227955) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966160039970) (lf 11544018974) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 5302231115) (lf 1098994319501459506) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 855774093315080228) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938911367) (lf 3260771) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 12080382004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 8707529810309797806088) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 7231970447087142141994) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 900827139535339566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 950362884595482632) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 747674507715854348) (lf 8120967257) (lf 8120967257)) (node (lf 16712130805) (lf 1098981670956531768) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 139648178307096) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336097181701) (lf 122606687027238) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990851) (lf 936830091722686484) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3326269) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 11544100904) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 950367286131720252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441399468108) (lf 9445669804630327558180) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 26939175854089) (lf 3277173) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945179827) (lf 113263120072776) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 936823494652854280) (lf 1728707) (lf 1728707)) (node (lf 112434676557187077582389300) (lf 1153019369732063280) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282224791) (lf 116561319559252) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813353) (lf 116007872430092) (lf 31339772813353) (lf 31339772813353)) (node (lf 679963) (lf 7231970430594467725324) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 8707718990081450033212) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 112161729380380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 950362886877184042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 9445804903823055896596) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3440973) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060971) (lf 7822338313941447966760) (lf 61026184060971) (lf 61026184060971)) (node (lf 8117504253868195217548) (lf 1098994320709419076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 855775192826708006) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697059469) (lf 3408255) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412517) (lf 139651802185806) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 7674692286165279014920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1153029265336860720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080612379) (lf 7600815242275805528080) (lf 2080612379) (lf 2080612379)) (node (lf 12685041819) (lf 950367283044712462) (lf 12685041819) (lf 12685041819)) (node (lf 2056395) (lf 846754799298150414) (lf 2056395) (lf 2056395)) (node (lf 141304224522429) (lf 9445615775728450175038) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 13690830876) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 129756532932656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892521) (lf 90163711967268) (lf 1892521) (lf 1892521))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 7527082325669036064814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 9445363544462503018504) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 8781587019075087368230) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 1135043453861691488) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728711) (lf 7674485122781442850828) (lf 1728711) (lf 1728711)) (node (lf 16712130791) (lf 7674692309255023198258) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080563215) (lf 112159850332176) (lf 2080563215) (lf 2080563215)) (node (lf 173731159187508) (lf 950373880517230612) (lf 173731159187508) (lf 173731159187508)) (node (lf 16980353237) (lf 738671706507608084) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1297089471254298640) (lf 954857689203769368) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 105015642808479) (lf 1071972720797663268) (lf 105015642808479) (lf 105015642808479)) (node (lf 942187) (lf 936830091722620948) (lf 942187) (lf 942187))) (node (node (lf 110512261177481) (lf 3522869) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745468587) (lf 100066161770526) (lf 11745468587) (lf 11745468587)) (node (lf 15772278987) (lf 116011093688376) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1098968476816965668) (lf 16040943819) (lf 16040943819))) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369121227842846736) (lf 954862083492184116) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027448525) (lf 6936714436824497684488) (lf 14027448525) (lf 14027448525)) (node (lf 16577880243) (lf 9445579735936314867754) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 950373879711924232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901657) (lf 936825693676109836) (lf 8120901657) (lf 8120901657)) (node (lf 17249018073) (lf 1153025966801928248) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 10603446300) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 950367284655325222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1153002877057695764) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 100066832859176) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1071972722408276028) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 6936741474914936373286) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 6936777487219280986120) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 134148203675696) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3825410069) (lf 83572547584016) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136297) (lf 1062965519932293132) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608356753915930) (lf 9445579719443640451084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889607229) (lf 8707746011679214305340) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 900815587817930780) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181639) (lf 1062965521945559082) (lf 13893181639) (lf 13893181639)) (node (lf 7986798631) (lf 6936723459416915230756) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 3440975) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637904994319) (lf 918833291573428276) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 1153037517043269712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 1071947978161717286) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 936828446616682632) (lf 3539327) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524332597) (lf 139652204838996) (lf 64325524332597) (lf 64325524332597)) (node (lf 729111) (lf 9445579717244617195528) (lf 729111) (lf 729111)) (node (lf 9298276040563618513108) (lf 1099008059235991600) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579275) (lf 9371702673355143708688) (lf 10671579275) (lf 10671579275)) (node (lf 16845889707) (lf 950349691261059092) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 846754799298215950) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 9445669822222513602628) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 79791760605864921497911300) (lf 3260715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 16643981340) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512069) (lf 134154579509296) (lf 13490512069) (lf 13490512069)) (node (lf 1876137) (lf 1071946878650023972) (lf 1876137) (lf 1876137))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 113261375242286) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297806) (lf 7674485120582419595272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 846770192460939306) (lf 1958125) (lf 1958125))) (node (node (lf 46732801187861) (lf 112163272884252) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 950337595827666952) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 666609714423037964) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 9445579740334361378866) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014032031887) (lf 136349106503696) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091061) (lf 1153037513016737812) (lf 16980091061) (lf 16980091061)) (node (lf 778319) (lf 9002749779680795328532) (lf 778319) (lf 778319)) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 90119) (lf 70927023841377) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 10200776728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 950357388916310052) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 7231871355800711905300) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454791) (lf 3178801) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 927853678659469340) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270277) (lf 950362887414054962) (lf 14564270277) (lf 14564270277)) (node (lf 16711753897) (lf 7231925407792333471780) (lf 16711753897) (lf 16711753897))) (node (node (lf 113809185431687) (lf 3440993) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746023) (lf 139649654702126) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412365) (lf 666607514862911496) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936145) (lf 9002812842170206535722) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516071190675) (lf 10603749406) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574692) (lf 1004393985495842824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002143725928598) (lf 6567779557548658819084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621122617) (lf 9003074055346641010738) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 950352991003951142) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 7231925398996240449556) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3178809) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745452171) (lf 10603986974) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 129756532932664) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 8707709969688055742500) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289650596080848748562) (lf 113261912113206) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14027432137) (lf 7674593206973476683784) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415221) (lf 9003083058147849257002) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268893331) (lf 1597536) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 1098994316682887176) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 9445534683447366664204) (lf 14564270233) (lf 14564270233)) (node (lf 8523833451) (lf 1062963868517138488) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682362613892) (lf 900812289282998300) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111478853765) (lf 1071979318001647654) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007269) (lf 9002866873271107174420) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 113260972589096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301325) (lf 1153044112770859068) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 1098969576328527910) (lf 16980484301) (lf 16980484301))) (node (node (lf 44533509398541) (lf 3219847) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579237) (lf 136353133035596) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 936823494652919816) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 1062952873400696880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119307280490633) (lf 900799095143366672) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279021593) (lf 1004393985898496014) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 9445795892225754628108) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419804) (lf 9002947960054632546364) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531660455) (lf 819754091852234780) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15503777927) (lf 14160429104) (lf 15503777927) (lf 15503777927)) (node (lf 1892519) (lf 9445480653445977653284) (lf 1892519) (lf 1892519))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 14228488276) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 1153055659991761012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 8707709970787567370278) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 810727101253836816) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 139654620758136) (lf 64325524299813) (lf 64325524299813)) (node (lf 974871) (lf 8781587002582412951560) (lf 974871) (lf 974871)) (node (lf 9298276040562678857908) (lf 855781789896474674) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946329101) (lf 95667175669776) (lf 1946329101) (lf 1946329101)) (node (lf 1126004373065187482) (lf 122605479002132) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6241820749) (lf 7231970431693979353102) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 9445804936808404729936) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 17249067261) (lf 1138821) (lf 1138821)) (node (lf 2080579601) (lf 86871619387416) (lf 2080579601) (lf 2080579601)) (node (lf 1432179319744348190) (lf 950362886474530852) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 106390194929471084095537232) (lf 765693304271880212) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 84122371432581) (lf 3326257) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919873962120) (lf 113256140750876) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564270217) (lf 1062965522482430002) (lf 14564270217) (lf 14564270217)) (node (lf 7315742763) (lf 9002812838871671652388) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 112162266251316) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412305) (lf 7010429355525432049672) (lf 53331750412305) (lf 53331750412305)) (node (lf 2105553) (lf 936842186350592042) (lf 2105553) (lf 2105553))) (node (node (lf 117108257235077) (lf 112163273670732) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 950357387037261832) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 9002749775282748817420) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466033208) (lf 936852081955274808) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 10201333784) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 950357389050527782) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9445534687845413175316) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3195197) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 9150539910550412492830) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 134155384815672) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 9445588739837034741796) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 138550679928886) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 941365585509941392) (lf 7674611221371986198536) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306044981) (lf 882803388063301680) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161174) (lf 950352989259120652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 1062926485121597452) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 1153051255569743928) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1134999473395925020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 116009885630506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9002947938064399990804) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474236461066) (lf 3457353) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 26941189349415) (lf 138549740404776) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 950373883738456132) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 7674647266661679644710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (node (lf 33538661834773) (lf 13825212494) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 1152996279987929096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 1153025966801928240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972861642219094152) (lf 92368640737296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819341467) (lf 950362884998135822) (lf 12819341467) (lf 12819341467)) (node (lf 1728715) (lf 747675607227482126) (lf 1728715) (lf 1728715)) (node (lf 114852675792886373586534460) (lf 9445795918614033694780) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541666164743) (lf 3260711) (lf 22541666164743) (lf 22541666164743)) (node (lf 1384489) (lf 954863182198259740) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 122608297689136) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 9002776810074652622884) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 17047060606) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858267791) (lf 6936606350433440595976) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 8707718977986822127654) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 878297595049787416) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 954876377143345230) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777863) (lf 639588116121894924) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 1071954575231483954) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663780156267462668) (lf 98965710602256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 950362885400789012) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 9002857862773317533710) (lf 6241755165) (lf 6241755165)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 6509797401) (lf 819749700382408728) (lf 6509797401) (lf 6509797401)) (node (lf 12819226783) (lf 950373881590972452) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 81367618945044) (lf 827427) (lf 827427))) (node (node (lf 110511187370117) (lf 3277107) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736874783047434250) (lf 95668115193886) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893214411) (lf 1099000916571226162) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 936838887815708708) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955783) (lf 3309923) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189333009) (lf 136351522422836) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750363153) (lf 9002677715489687502856) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 7674692304856976687146) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 13087703092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 1004406080123928584) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 6936723446222775697420) (lf 6510288921) (lf 6510288921)) (node (lf 17249018103) (lf 1153024867290284088) (lf 17249018103) (lf 17249018103)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 7822338305145354944536) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 950362886608748582) (lf 55531042086981) (lf 55531042086981)) (node (lf 1089999768121016514) (lf 1062930883168108564) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10403029131) (lf 3162431) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 95668786282536) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 950373883201585212) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484331) (lf 9445804912619148918820) (lf 16980484331) (lf 16980484331))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (node (lf 1990867) (lf 1098953083654111240) (lf 1990867) (lf 1990867)) (node (lf 112434528969722038816768052) (lf 103358120001584) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1144030866671910996) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 950362884863918092) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 7674692288364302270476) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 9002866895261339729980) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 116559775957020) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 950363986388828202) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9445831925420820168724) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3457357) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 918826689403387944) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1153037516237963332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 882796790993584166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 14227865684) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 8707709954294892953608) (lf 729171) (lf 729171)) (node (lf 139104664461493) (lf 1071971067906097200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946378259) (lf 756683908678221840) (lf 1946378259) (lf 1946378259)) (node (lf 16845873331) (lf 1071972719321268238) (lf 16845873331) (lf 16845873331)) (node (lf 1663131) (lf 936826793187737614) (lf 1663131) (lf 1663131)) (node (lf 139104664527037) (lf 9445795919713545322558) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 13825064988) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101460469257547055112) (lf 129757338239024) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16711999689) (lf 846766893926055972) (lf 16711999689) (lf 16711999689))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 100067235512366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 639585917098639368) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 9002947947960004640806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 286748) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1144050653250650208) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (node (lf 16712130743) (lf 8707709977384637136946) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 113259361976336) (lf 4228112407) (lf 4228112407)) (node (lf 173731159187484) (lf 1062965520469164052) (lf 173731159187484) (lf 173731159187484)) (node (lf 16980353229) (lf 6936714443421567451156) (lf 16980353229) (lf 16980353229)) (lf 141304358953151)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 140200551833775) (lf 1098994318561935396) (lf 140200551833775) (lf 140200551833775)) (node (lf 942147) (lf 1098959680723877908) (lf 942147) (lf 942147))) (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664843) (lf 109961766567966) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197963) (lf 122608163455032) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1153011673150717988) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 167129056133136) (lf 1116991671688233012) (lf 167129056133136) (lf 167129056133136)) (node (lf 114912858316945) (lf 7674584199774221926408) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 9445588743135569625130) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813060) (lf 13826023502) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855654) (lf 1004417075240370184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368585) (lf 1098955282677366796) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315284696) (lf 936856480001851448) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 1116979577059786780) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 950373881725190182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8707709960891962720276) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 7527091329569755938856) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 1098994320172548156) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 9002776811174164250662) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308920467) (lf 139651399532616) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 7674647250169005228040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 140746078748720) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759285257) (lf 756683904920027152) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 1071972719187050508) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 9445588726642895208460) (lf 1827037) (lf 1827037)) (node (lf 70926889558125) (lf 8781532987974186729532) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 918829986595848220) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 1071972721200316458) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 7231871364596804927524) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3457359) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123601455) (lf 12215222326) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 1071986467847127148) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182190) (lf 1098969576328593446) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 936828446616682632) (lf 878285499884830736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 16643981408) (lf 31339638464533) (lf 31339638464533)) (node (lf 974931) (lf 7674701293364533772296) (lf 974931) (lf 974931)) (node (lf 9298276040563618513076) (lf 1099009158747635760) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302683) (lf 783720902826508304) (lf 1302683) (lf 1302683)) (node (lf 12013887643) (lf 950350790772703252) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 936826793187803150) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 9445795923012080205892) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 16912449564) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399367) (lf 134155384815664) (lf 14027399367) (lf 14027399367)) (node (lf 16711983273) (lf 1098968476816900132) (lf 16711983273) (lf 16711983273))) (node (node (lf 96216999387275) (lf 3490139) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 116559910174766) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 9002650693891923230728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248936173) (lf 936842186350526506) (lf 17248936173) (lf 17248936173))) (node (node (lf 83417800140907063963435012) (lf 116561319460892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460773) (lf 950340894362599432) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 7231790286609372577804) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 9002893911361545863218) (lf 17114783927) (lf 17114783927))) (node (node (lf 999886538786652302) (lf 138548129792016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 950350791846445092) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 9445471637450629873684) (lf 1040479) (lf 1040479)) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 155655) (lf 70927023808609) (lf 155655) (lf 155655)) (node (lf 2080612377) (lf 927825091356753944) (lf 2080612377) (lf 2080612377)) (node (lf 69823216672815) (lf 1004400584444756004) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288977) (lf 8781397857995132813332) (lf 6510288977) (lf 6510288977))) (node (node (lf 110510650499207) (lf 3211569) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342766245) (lf 112156629106716) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 950367285460631602) (lf 13490495625) (lf 13490495625)) (node (lf 1117019166727536808) (lf 7674647265562168016932) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 96217938927759) (lf 3473761) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1135002771931267118) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523155985) (lf 6567707497755597504520) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105581) (lf 9445534699940041080874) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319574676) (lf 950352988990685192) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777753) (lf 738667308461096972) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259515480) (lf 9445831941913494585394) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 112160387203096) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 1004396186532397094) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7674647256766074994708) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3211577) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772016811) (lf 136350046027806) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 129757338239032) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 8781496945983028166692) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 11289920813158069854242) (lf 116560447045686) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 114912724066449) (lf 9445480638052814864392) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867093) (lf 9445831937515448074282) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671562903) (lf 16644595832) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322663) (lf 1153044109281198088) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 846753699786588172) (lf 16711884953) (lf 16711884953)) (node (lf 17114833147) (lf 1098992666072973368) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049348) (lf 918826688060915740) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 1098994318696153126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876165) (lf 9445588731040941719572) (lf 1876165) (lf 1876165))) (node (node (lf 42333143965709) (lf 3375433) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 116559507521576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 1071979319612260414) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 1153012772662280230) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473609) (lf 3391869) (lf 3288473609) (lf 3288473609)) (node (lf 31339638579221) (lf 138552156323916) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 1062924286098341896) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 1071960072789655600) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84122707067016) (lf 918813493921284112) (lf 84122707067016) (lf 84122707067016)) (node (lf 11511025036863824265240) (lf 950352989393338382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827019) (lf 9445831921022773657612) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419772) (lf 9445669817824467091516) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583082487942) (lf 12080021532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 14965735472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 6567806592340562624548) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637770743823) (lf 1409120) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 5239505895649074839560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 8781496947082539794470) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 9663963152) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 139654889193596) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038938879508502) (lf 9002947931467330224136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 882803388063350834) (lf 2023543) (lf 2023543))) (node (node (lf 4093878293) (lf 783705506442493968) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065121946) (lf 950357387842568212) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369941) (lf 7674692289463813898254) (lf 8389369941) (lf 8389369941)) (node (lf 70927023825007) (lf 9445831958406169002064) (lf 70927023825007) (lf 70927023825007))))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 6509813785) (lf 92369177608216) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 1004406082002976804) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 9002776801278559600660) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3162419) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 1135023662652096540) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1071972721737187378) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 9445534696641506197540) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 3195235) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071952929991475342) (lf 113261777895476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 7231790284410349322248) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198480) (lf 1098971775351849002) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117110136316053) (lf 878301994572759086) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930803) (lf 116007603994632) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385241) (lf 9445471633052583362572) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070710259286072) (lf 1062952873400696888) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 136349643374616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 91265035599910) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 846758097833099284) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3244349) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 9298113863140357341214) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 140752454680632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639378441399517260) (lf 7674728330355460833316) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 44531361898509) (lf 3178869) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 139650191573046) (lf 12282405043) (lf 12282405043)) (node (lf 696403) (lf 74770549178376) (lf 696403) (lf 696403)) (node (lf 66528305913909) (lf 936846584397054000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 1135017070347386952) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 116007872364556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680011) (lf 1098955282677432332) (lf 680011) (lf 680011)) (node (lf 17114816755) (lf 1153055653616320568) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 1409052) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 950357389318963242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 9445669795834234535956) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474035109892) (lf 3375437) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 34637904994347) (lf 139649252048936) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306960629901) (lf 1062965523690389572) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298226494919463764140) (lf 9002812839971183280166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 82209907429028706310520840) (lf 3359103) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325524299827) (lf 136353267253326) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 7010609499510527197192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205941) (lf 936856480001851440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118757524684936) (lf 7379454313390888255504) (lf 118757524684936) (lf 118757524684936)) (node (lf 16845889725) (lf 1004406080526581774) (lf 16845889725) (lf 16845889725)) (node (lf 2056403) (lf 6936723447322287325198) (lf 2056403) (lf 2056403)) (node (lf 141304224768245) (lf 9445804925813288452156) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 1135007169977434140) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 116011630624816) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040039) (lf 9445498667844487168036) (lf 2040039) (lf 2040039))) (node (node (lf 43433863553039) (lf 3539285) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 954875282731991116) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 7674476113383164837896) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 9002866883166711824422) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 1117009263874277460) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 639588116658765836) (lf 2023641) (lf 2023641)) (node (lf 16712130803) (lf 1098976173398360114) (lf 16712130803) (lf 16712130803))) (node (node (lf 1302559) (lf 100065222246416) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 950363984912433172) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369885) (lf 9445579720543152078862) (lf 8389369885) (lf 8389369885)) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 6509797393) (lf 11543969816) (lf 6509797393) (lf 6509797393)) (node (lf 17114325167) (lf 1004417077119418404) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 846758097833033748) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3309875) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130965958639626) (lf 9297942726354516951070) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772262603) (lf 1153037515030003762) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1062939679261130788) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198697607) (lf 3342691) (lf 113811198697607) (lf 113811198697607)) (node (lf 1369121227842846736) (lf 138550545711156) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396644407632368042000) (lf 9445399573259522048008) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16846332147) (lf 8707709972986590625834) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813074) (lf 13087719478) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 30239992635415) (lf 950363984107126792) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 76969572433932) (lf 8120901705) (lf 8120901705)) (node (lf 17249018101) (lf 882809985133166648) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 783713199668314140) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412128261) (lf 1004406082137194534) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 1071938082557067284) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 7527055300772736909352) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1062965523153518652) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 9445831934216913190948) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473615) (lf 3375481) (lf 3288473615) (lf 3288473615)) (node (lf 16308936883) (lf 13422559304) (lf 16308936883) (lf 16308936883)) (node (lf 1728659) (lf 1152996279987863560) (lf 1728659) (lf 1728659)) (node (lf 112434676543674628493180980) (lf 107756703383600) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1253401) (lf 138551552344160) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 950367282910494732) (lf 66524279136309) (lf 66524279136309)) (node (lf 614427) (lf 8707709956493916209164) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 9445588753031174275132) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 819750793317302300) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 950367284923760682) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 747687701318516772) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3359055) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 11678351406) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 1062965524495695952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291535) (lf 936839987327336486) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697043081) (lf 3473791) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 136353669906516) (lf 33538930286629) (lf 33538930286629)) (node (lf 729159) (lf 8781496930589865377800) (lf 729159) (lf 729159)) (node (lf 139104664330421) (lf 1098992666072973360) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1946378251) (lf 9150341744470226436112) (lf 1946378251) (lf 1946378251)) (node (lf 12819259563) (lf 1071979316391034894) (lf 12819259563) (lf 12819259563)) (node (lf 2056347) (lf 1098956382188994574) (lf 2056347) (lf 2056347)) (node (lf 139104664395965) (lf 9445831948510564352062) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 14227767324) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095304) (lf 130856044576816) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2040037) (lf 882795691481890852) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590043146) (lf 3539287) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015105904807) (lf 109962840309806) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297862) (lf 639585917635510280) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 9003074048749571244070) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190542357) (lf 548892) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 950336496316022792) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 666609713886167052) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 8781496953679609561138) (lf 17114783987) (lf 17114783987))) (node (node (lf 4228112399) (lf 116557896908816) (lf 4228112399) (lf 4228112399)) (node (lf 1423205656064065564) (lf 1071972719723921428) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 138553297895628) (lf 7231862348601457147924) (lf 138553297895628) (lf 138553297895628)) (lf 9445881521099734106334)))) (node (node (node (node (lf 873778601320824964) (lf 3293443) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 140200551833759) (lf 1099000915631702052) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 1153002877057630228) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 112160789856286) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772246155) (lf 122608297689144) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 7010609514903689986084) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 1135006070466150452) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027448521) (lf 9445471630853560107016) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 9445615764733333897258) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1062965519663857672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 1152998479011119116) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1062957271447273528) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 10000375941) (lf 10000375941)) (node (lf 810742502202318980) (lf 783718697226534940) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 1062965521677123622) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 9002857866071852417044) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 846771849111306380) (lf 7822239234749645635624) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 1153024867290472508) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 9445498668943998795814) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361882121) (lf 3473785) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177462849682) (lf 113263388508236) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102762089264516544363790356) (lf 9002812823478508863496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 855787287454646320) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3825410057) (lf 94567663894544) (lf 3825410057) (lf 3825410057)) (node (lf 31339638497305) (lf 1098994316951322636) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 9445615748240659480588) (lf 1810643) (lf 1810643)) (node (lf 70926889558077) (lf 9445615774628938547260) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 10134610055) (lf 10134610055)) (node (lf 127005338427527) (lf 954858784151683100) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512007) (lf 1071979318270083114) (lf 13490512007) (lf 13490512007)) (node (lf 1958119) (lf 7674593222366639472676) (lf 1958119) (lf 1958119))) (node (node (lf 112711552835717) (lf 3490127) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 13423181896) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 1099008065611399276) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 1153012772662345766) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114358941237388) (lf 107212047613968) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 16912449632) (lf 64325255864357) (lf 64325255864357)) (node (lf 679959) (lf 7674728314962298044424) (lf 679959) (lf 679959)) (node (lf 9298276040563618382004) (lf 1153052355081388080) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269907) (lf 11543904272) (lf 1269907) (lf 1269907)) (node (lf 16845791403) (lf 1004393986301149204) (lf 16845791403) (lf 16845791403)) (node (lf 6510321741) (lf 1071934784022183950) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513899808129212) (lf 9445804930211334963268) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79791760605869320014209030) (lf 3326251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 17046683676) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 140752454680624) (lf 13490512009) (lf 13490512009)) (node (lf 2040009) (lf 1153011673150652452) (lf 2040009) (lf 2040009))) (node (node (lf 113809185431691) (lf 3318163) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746027) (lf 11677728814) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092016033906830) (lf 9445372551661757775880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960209) (lf 1098971775351783466) (lf 16040960209) (lf 16040960209))) (node (node (lf 83418980840614172431630340) (lf 13087014940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 950349690455752712) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 9002677717688710758412) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 9445615769131380408370) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 139647641436176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 1004393987374891044) (lf 139100905971885) (lf 139100905971885)) (node (lf 778271) (lf 6567788569145960087572) (lf 778271) (lf 778271)) (lf 9408965512754617893054))))))
set_option maxRecDepth 524288 in
private def p37486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc34684ad0a760a5421e8875128622ea410c653104222b46a9837d05560902456c82112460abc1568cef13c222b414d8af2915b08dc699838106ee34446a28d3d03d600ac111816707e222ac45688af102a205c40d888f110e21041928319077205f2579ccef1ac608dc8388d5f09aa12b4579507380c2099a833c8312063251444349e18596208449182ad19de194c157823713c209141c083771a22351469e81eb04460fc44558815111e0c941c683911a4a29a6332826493c333bc6b18237009208ec0228d5f09aa344425681eb14d1248e32982370482090c1c08377004201046888d451a7a33bc0f5822302ce0fc445588af102a206c4478841064a05f41dc8ab29043194c11b8d2d04421a54410824104860e041be80411a22354c82c8cee90431a5469682210ca608dc69988211ac61a3449182c5008241bc122887510f20e041bb8815103634446a28d3d110a24644498167063a0c941958127071a0e443098d250d5a128c33280e3002609a2491cd2d1042358c346869504420df415b907119de357c05784ad0c72208e815829490430aec67782b91aa61a546968221046e20841c090591a211a566968d33203e0b4434a806119f5208615d8cef0572354c69682210ca608dc122800b008a344482c86959a5a34cc165901f05a6099c3348d64846f08dc34a43df9046248a1eec94310cd08de1a08221044634b469e88211a8a278411b82ab1aa60d641ad8d111ace1c6415082a307ae0f7c1ee907893c335141118d3d044234b41a090311a22011412386531ace0f441ad8d52904308846968341104220de32782af048120864109067106e359a34ac3410d2a27843278241048a0ae40228d5320e634424f0c3410d2a41c46af84251ac620846b3863713c2419c41b8d2d20ea09140108041008a33bc68880af095a40bc8268296a0eb1a544108d6720ce20dc69689e11ac618dc1a090711abe189483a8cef056e354c1a783670f8634f46888ffd1fde246483f881510ea41ba83ac0af095a40ac14b50718092195412246b18c6e109401784ad087a1cc435850679042359c1a0823f008a41c468849e19042359c6b183411a661a24345868d1aca34b441b903f047e357c0068041055233bc26a8301095a278241bc2ab20f520866b183410ca609041228021008201240228cef1abe3444410868d20cd20866b18639095a1094356891d1242206c41088bf106e10f40bd80cf015e419e83a8d2c8d2b34cc13686951a7a41f46a29067210a34b4830906e90d7206c43549178c3e208c48b508586820d1c1a48d111fe2359a83ec6951a7a41f4143901ea0fb419c6a2485992522162833c34106860d1c1a48d531a22359c1558ff1808a199e329824689eb10a403184f50cce119a34ac3411a66419c68880450d2a3fc412386250c9e194c7f78d631ace41f4165907f05520f5c05d8d5d05b633ea83ec26d0632221440a887520ca34b41e8907ba0f6354a832c68d05251a566a2907d1a5a419c688826d068234cc8428fef0e32359c1ad8d53056e4192349c6930d2a1762842d07d1a5a41fc8378875102a221413683191a6541fe6968d33203e0b3c1d18d5ca0fb419c68882ab1aa608dc1eb83df07ba0a84151907f0e3241f2841c3192103219c4a18884a0ff354c1a0907920fb359c83dc35b1a8941e67f7816d008a2e6c5ce9077085617642a3819aa0ef18d400f82610c6a007c3bf81b50761419e83390311a5941d61558d5320e70d646a2507186c23512836c7190eb9419e833906d1a8941be834829319de1a3415d8d62a0db0a3c1ac8d53056e0ae46778d63015e1a3414b8875102a2214143906b84da34cc80f8318a0cf35141ac83611aa6419c6b35069815e0a42833c26d068234cc32982470082419667783c9015e357416790638522418643a8815110a0c6282fc86920bb251443b432582ce0c9244ac81d1129416e154869d1ac941660f580af07e20a4482bd04d11554156826882ea0a7109c0248655089d414621380490caa1142827c59f0aa141364a18874a097251444844db800e0ca226ac4db0b821352824c49909ad411e490904591fe20da821c833208324d445f503f80921954121503d8082038281dc53b143540e61c88d44a06f247481ac93510bd40ce31d8031046140c66a28359068e354c1e88d3ca05f20bc45d80cf02f610f2488c81b1222187a816c69d055140ae356902990ea250c48c49e199de33ec0ae812d13c12136110805305c60942091c9511099048609080130245409e38c83770ec1409606085d8a04702f42ec5021927e233649688cca03f349469982cd1a591216300900088f7121423d8584a03b0fa480dc7b70f6a18d280ccffb040a405e0ed801ea02b109c2a4865108a51a6e34d86990bb1404e2d281cca02316940e7500f920640364a488e6a017124c2585009831e0732803c60108b6125428c84f8a00b0a6c18850038f5a0a6c1fe83e6a003116c27e4fff8f661fea471c7ad0fc122f624a84d08a2f169c0e741d190aa242c4ac41c783a215c40e343e388de10e428b88bd128a238a1f0c3e30bae0f827fec68d0d553fee0d681d904091b2e183826a8d771aec36586349ff307740ff4ff7945e2cac1da8b149feb34440dd8d449fe702d405c85d89fe3188c02282469fdf05b419f4fed843a08b27f5c03f01c5) (ReplayFast.packedGroup 6 0x2244849861b052502ae26d8d45103a407c6928d2d0442060413680ab1aba0e4c1278869102e21dc837818104da207469682211a4a407c26d8d45015635741c9824f10d2205c43b8867102a22ac11b873706de0ddc6a98d6720ca0fcc83a8d628e6f06041368d451a4a02ac6ae8393103a34b4110901f09b6093c434881710ee1924123804120d233ba055c73709b602ac40e901f1a4a34b40c0826d046e34cc1e48d5315b208e41ba83771a22359c4528d630d1a1f0c4478815110a22ac18b892f07ed229637d873709b60604055881d203e3494696826d046e34cc6b2868f0792223c40a882f110a0c5c0938ad904720dd468880e12109223e110886710ea094400282948e6f207480f8d2d04421cdc8374831928a20c226dc81d203e136c830873790ea20544428181103a41aa26dc6170302207480f8d2d044209b469984db008233bc057905a89b7185c40e901f1a5a088426d8292841b08341e344db9a8a1cdc0c08649048e349440e901f1a5a0884136823710ea21dc40a8817114a21a41e3824d000a136c69e83751fe91cde32482471a4a186430b860f1a8a207480f8391111e34f4688836f06ee354c39b8d66925f049c0f580e119dd1cde40e8d2d044208dc82c829319de21d440a88ab125e0fcc4ee823720ae41d439b506383d60fc240dc2210521136e40e901f1a4a34b4110818104da08dc30b8619052a21dc43c88171036351443488930722136c1265061903a34b4110906ea0b7418414a503982820c5a055c1810156207480f8d2d044209b48318d3293bb1f0c6b1488f86ea40e469e481d911e207469989dd016e02ec677815d19f604b44ef49dd843e27746ae8d45030209b4699905b05960bf467d90832119416e40e8d3305521a746b282d915ad277640e8d3320b602dc05d8cef02ba33ec09682db054a277282dd05b102a219c8488181103a351413682a92116423a848cd45030209b4699869d1aca0b741438d25043e0e4c32c824ea0b720740c0826d1a662214848831905960b7482d5091830209b469980b7017633bc67d82db1ad304b418b496585ba0c6240ec81d111f34941438180903b25946998d450556354c1578d63030208cc11b9091212a0b546ae83d71a7a1c046b487c107e622ac4588815103a223c48f90930c26186c3555095830208cc4b2823715e1424e10f8391064d424669982371aca0b6457849659a6635140c0826d0596259417c82fd1a4a357418c9081211525961658d331a8a0ab46778181046609b411b8cfb02ba04b44b28317110a2054433908d211f0a1c692508d8596422c0298d5d211a09421cac21f0596093c128839500a6357417e8cfaa11b196417f8d64a1170b2c10f8393049e093432c80531aca0c0467d5089926a2472843d081063d415e29c853b1abe2bce2138453899a114a56dc4250c7a14ec21e49e1808a0dec12348218b3a153a3f1c4c9097217623edc943111d06060c08d448e6b174c26b469593c2223a30ac7db0b861f8a0c0c1811aa620846b38af319de415c39a86110c2a18f46af903f20e20abc6968695015e0a5443a8815105e4214688837520ea2b6a842ccef015e354c69981eb005620d239ad0570302354c4108d670e6a41d63df9074a0f707a41f848358282032239ad0570c9e2bcc67781811aa620846b3823715b641ec39a8245055e0dd469686951a22088405781eb00560fdc45588af1162205440d881d10ea24c441a8295019e186c25187370a7214ec6af907d884e114a83dd05715e633bc0c08d531042359c11b8049008a357c68881eb0a760fdc457881b12621ce43c290758e0e35a256dd0570c9e06044108d3d15b61cd41208045070d2b6e11190570302354c11b82af1a5a1a5456d505795e633bc0c08d531042359c11b8d630c6e1f0c3249075084e012482b9070a0f3019c2c25057a0ae128c22990530a72167483c83751a7a1c4c39b8931103622bc1f950798a72359c3e18637173634442a781eb005617cc1fb8a4d115e206c420893103060f1439c50578302354c4108d671ac61f0c5798cef046e41e448f881d20ad41e64108d670302354c6b187c30c6e1aca83ac1811aa620846b38d630f8618dc5798cef1abe12b483a881d123e1aca83acaf319de358c4108d670302354c3e1823720af22c40f483f695e706046a988211ace08dc0208735055a0aec69686951ac608843e18adba0de415c1f949e1928622aa499c6ab0632248e818891a83030604456c041056e1cd63248242830322b46a2836f1a7a0dec68888211ace08dc677802b13c240fc6af84250c7a14ec460843d094606042568d630c9e1a5c1fd86ce830333bc4f0903f1abe20846b3863d115a0dec688802b084a14ec11b836f1a7a3514460843d02ce1c4c6998d2d0d2a248c40a883f110a24bc0bf81810e6a031c1e28316924722b41b78d3d044621d483448c182ce1c4c11188bb1182205440e888f108624cc491832893c322b41bd8d1106de34f40b388211ace1c4c111823705560ae469686951ac61a34057829510f2206c449832a92471cd41de817e915b20846b3823720e2357c31e88ad0c9e358c4918cef09aa12b456d82ab1a5a1a54411492380820adc11f48238d1a088405784ad104522b64108d6720e2357c31e84250482091415582b7057200840228d2d0d2a33bc6b18d110442)) (q (ReplayFast.packedGroup 6 0xa3c1f4510d8a62153a885c78b07570eac4a35109a1da1e2a883c1910312007a882c6050366077410251038be61f82880c4950bb143fe2ea84d8a1fb1d0431a43ab929224e21d4c3a90b060eaa87dc1ab21f316840e550f78b8617141f250f582f61502879c52f0e4e150242fc41310bd43c62d090b0a1df026480850eda01a24e2875c08d0106007a6b1c6051ac543a62d281caa1cf14bc217853ca1cb1e84816489d92a22272379c6f321bd438e8478936a1c3115c478c95111e2159a86fc7770ef618d286ec95721b724b446e50d98d8a14a426b50d78b1a43562f7852f0e4e1f240f38540a1a7181420c8ff88a9f063c2a7501fa036407a868c32f070d433e29a85d8a03f103c1f283e70676407a866cff3003d43063f685092181432e29184fca1931dd43ce50c78cee18d435a87ab0fb143163248240a18717cc2a748579172215a860d09b0c1942fe49e889ea17b2414422c93d108942ee3b9876f0c6924c649a8930a1731bb427b50b78f621ebc31a50b58a6a1ebc38f504f8a62413a859c6030f6610643ff50b18a6217c42a750af8a62153a856c43f0a952426298854a8153242c48440a7814e002c0544d2d8cee34b237ac6f30dea18d23a7c73f0e9e18d2855c32f07c142a619783e4a14f1b843738634a147169c0e550a18b4e349284fc1db01f607f2451c8b9114535766ae88e6a13b1a5c154509b9202423e4a8894ea0ff1eb483ac5f50d8a1f7a837c775036640c619783aca05b17f43b684090fd9407e15386349acb25244a3494b929635942a048e991d21f2449e894aa02b11e46b3c8e7129223226b2c93d11d1358e20881b31ff1357e4a38d5d9292254a699c65f0fed34b63b886030cde18d43d886e10fed34960d581ca9a3b1cec3a3863490ab242c42a484992922122688c9091216250267dc1ab0efa0eb2677c7a10f912e760d38ff8925f1d4445ac59f0f3908b601a822c914f17c421f854c912302dc17d902c90cf01ec43389431049223e336866b0b0921de11f837b038d217e3d988158efa1fe223dc66d1029114e02d8266881b00fc0744309853e18d2106c81d08f634cc1848d5d059603ac69e80ab1a3a35141c7827b08a6216c42e8943128a22d4453820d08192076075881d1a79205e2c0848e88f711ec6a246cb8ca215243b2447b9a660b2c0758d3d015634741a2827b062e0a4422943958c8e11ec3434309861202ac4488d1c861303ac69e80ab1a3a08741848d2505ee0c141818d2d1aca33ec14a8879126a217c365430981d634f40558d1d102e0e5469680ab1a3a114c43b885b19f6250c184888f1ac90e560758d3d05fe359432c839510ce250c42d80eb1a7a02ac68e86cb902e114e0558d1d043a08a41158021006a00c4016863b0c7e357c6888cef1ac6359c2669014852340c442e40eb9a8a02ac68e8d3304f603ac6ae84531a5a0f446a983570522217442f8945126a229c45783f1173a0b5416e82db1a4a359467d866900c21b2c197892f036e41ba5cec0ab1a3a34cc2298d2d07a2354c148885d128a221c6a2827b06312e6e1c98659211d2776332909a88a7351469980eb1aba02ac68e827b059e114c6a9829110eb407c42e445381d6357469982cf015634746a2827b043a2e6c5ce83d507a62774229885b10ba250c4a28875110e41a4832831719de358c0939075057a039a4eecd33015634746a2827b043a2e6c5ce834106ba0d7c6888d6713ba41fc116885b128621d48349065052633bc6b1868920ea0af43ea864b0d9d41fe0558d1d17362e74851501f928a221c18c44538522354c6a280ab1a3a34cc13d909f21410a466a280ab1a3a34cc13d835708a503ae6a280ab1a3a34cc13d821d07ae0f246968d5306ae114c42d894310ea03ac6b282d30d1e0a4a075cd4501563474699827b1aa60d5c696845310b6250c10e80eb05960c141488d2481d735140558d1d1aa60d5c6998d2d04f6114c42d894310ea03ac34686fb1ac503ae0558d1d1a5a087414b82930162407c83f909c81cf039c00680eaa14b169c0e650a38c8218ec6af8d63008e1f8c80a50a18156347410e822b045218fc4ee8d66a13f02ac68e821d06e60dc46b38d110c7e00c4117509d8cd233ec84dc06104d542662c181cca12f19443ae47338f0a1cca447c68f111d0a5634782e901620a52497cd45015634741ab838d078d114e0558d1d043a114a43bc05305c6087443b82510c1e185c115908b212121de10e886710d2250c4a2885b10ee08ac308909088a708ac49782290c76359c2298d62916324a44585095842e2812848c0b105c60a52447c2e50cb2223a847c21d04e20bb4127508d884a12b421e508ba09a216a461c8ff118542161ee885aa0eb12f426785d8a0df079c0f48d1119de41ae0b69061807e064a82dc4cb0bb141663308634a0af117c00f4ff5884a14ec21d49dd8156347401080350062357c688854902da066a229c64b015634740108035006200b46af8d1119de109c2a48452925f087431f8365045522ae056812d01910a4643a886705260a4430b800504a122962ce8584912334cc13d8d44903b02ac68e8817868a351240ac06704d1060602390148157060414380aa8e6f07840ef801e89b719a403086ca846f088482c40ab903a407c6928d2d0442060413682371a8a136c0558d3d0722093c434881710ee) (q (ReplayFast.packedGroup 6 0x17cc2214d338c0634ca800c51f20012b6e0198ada852b088414a4fff8ca6409a69ec6031ffd112e213844a88a3109c228471f8a6a1c7a0b8c53702e1154e29885528a9b14c42a645518a621542250c42b09411136213844c816b02d47f5444f884e113a27cc60109f1119e214846689f7180427d44f78c0213da27ec60109f913fe30084fe8fff180c3ff47f78c061fda3fdc6030ff503ae0758d3ca2ff06ac28b42038c0a080a0fec60503f907fe30281fe8ff3180c3fc47fd8c061ff2882c411220944be3d3912ea16b1ddc85a4ffb8c0a3fea8bec1a50391431e3ce866f0ede431a102c6050409117622e8584a2f710bc2395179892612ba8bbc49509ad45d684f801ea2e7041c8b8c1dd082a08063028200a1c7438c3c544438a621d4c2214d338ef634ca8b7c7530e82429a8b6c6b521bd45ae3308686a2d3160c0e551678c02116c2c24a1786c20da4748458795ce161c2af859f1316085410b820b142e277c54981a7213e45960e581cf030e43aa84fc605213d458e23f8584a2bb10440d983aca11314ec63d494b8e62252a2afc55f22ba2b9a45fd089117d457610a82170416285c4ef8a93218302640d390108abf157c572494b8a5e17bc1f7894a929b23b44a6455f95ce085450b8ae715be157c575915d15b92e760d581cc95bb162c2f782170416277c56e8a9292971f240bd894a95bb069c30285f922562e740ee8d6315da100c0fe8add0f4204243b690c115c545863b8915f8f3a1cfc696515d95d620144738aeca2a3359c238514fa1da1e322c3c587229d435607d8101003d161e57388e70b0d2b5e1dd876b0f15239e105912b1525161e8a78ae915da1da42af8aeb10061e8456b85870b422b9439388e70f0d2b5e56b8ae6928f1da440187a10bde0fbc394910b0f91239e49c894911ce251c86a4ad78abe204c56b8aeca1f7063c87d4ad795d2157c575880313162acc10b820b13be2a4c30281dd034e45446b181fd15ae2b74080824b0776098c76f515b8a12450a8acc7ab0f5218d28abc5c50bae1f82465c93d119544ce4089132a2a71afc8a951238e96448a425c8b91095454e35a8634a0031bc4800494f92a217f44a787eca2a345442949152912724d444951558e961e728a9c1a70c0a041c0fe81d903b643ac0e4840d02b145460d38605020e05840fe8083011a076480b514fa22a2b9a8a6c20b1525452e1dd91498ed61e3a2a7c5a10a9d2056302841f1029451e46b88c6a0031814800514581b6007a800c119200114fe297853ea287115c23b4ef38b3e3bca8a0c6630b0944fe405913d8ee21e72891c8112245207e00488ff103d152e209854a91bf1eb446f454f8eae153a89dc6430c6944e60f084990bb144de04c91358a56058246fc41711bd44ce37d861490bf180c42f455f95ce082c2af50b988b642e2896c5a50132058c0b080b301d2010c01f911b891e43d62c081c891db242c476483d917220f246bc95111ad430e3d683fb215142b6203911e8abf157c5494cfba16a34b246fc60319f5157e2af88de9de714c4861455b8ab615641d04e638a5e16340bd872f0bd21502730c5312159229e29888a69c0f165c03984570a1611da2afcae7225a157a67dc80d0dde1fea2afcd6315ce157c890911491bb15c42c1879c90ef17d436287d88c13161433f84668abf0fec0ee83c9082a44545598add15ae092c2018aed0eda069c304855f0bf2181410b81fd13be03b4084911b15c5157e20191330abe2ba2423c5f50fb1157e0d38add0c0a085c0fe89df02120404131855e8c1344cc57481a715662b7456b8ad90c0a0c544ef81fd021204041318cfb0abf2b5c5768ae30db603b42d38ab304962b641d9876d0bc617e41f6860b0c12227c1d0839d0abe158c27388d711ba2544496884711ca255c3f985b921ea398477c8ef306aa0d4c0aa8e071cc6011443b4e6195b2262c89a85750ee61be4311869b0d2209042fa85f315c22b940bd853f0a8207b425683531cc144d633f866f0e06119c61e8584a1eb1c843a490f515c944ce56c8aed100e33ec898c21713bd33ee0d38ab315ba2b5c12583b315da18140fe810902022b8c13186db18623b7c7648edb0fa21f4c76e869b06aa0d4c37c8e011cb218844f048df91be44c4549454b865e33ea221c4430a9544c68968ae6a25f180c40587710ff144b68959114904314c42f98757104144ae20c86031739237e46f8aeca2471854891879ca1871d24861512990221c3a890c60517393fe63028ff88a9f14c42f9854ea223069c30281fd039e072c07d912091bf44445598ae71526237c57451238d7e1ad485d48df83ba18143d68215042e358c50b89df15ba169c0d38b9d03fa100c20a80ed01f6042456b8ae30496448c46f850515c2449e4089074a24b17d43ef48df8db61db42fe889f11bd448e4c583b3039e072c56c9121830a43aa46fc39d07420c8c2b183e909ce0a3c47082f5110722e4441489f8bfa228444f890b127a237c4aa84e50b6a1fca888caed22222aca88fc24b0741447628f8484a2371b6c3f8911985e6445e4ab8881925a2202888cae71526444488ac215142d44463d681a72221444e36285f50fc144460ee8605100e1da42fe82171ac63fe40fe89df15ba100c20a80ed02120eec56b8ae304961b6c3f8895512ae24f4496889f11020e7417a8323221f) (ReplayFast.packedGroup 6 0x253c3065265914623ba931c10903f949862ee91e6a4bf1cbc2f291e6a4bb10bc29f494d929a33ba92dc72921c71e8487187eca4b31e2c688cd110c19495e05882d11035495615a909ca4a70a6c1f35251854618d2927c8a312b523b62c687270bce479a44cc8ed1131493682e8886a4971fe43fd87772262429c924c7550c29491e37787fca48b1b1445e52438dda1d924a7c94f120106762fa86c509a1065e0ce800f032d49068f684e6a47f1994135523d8a52057291dc0bb003d48e63218614a46f1e844a551d1a3a2139a91ac51b0e1d48ce05b82a8a4631bc428d84faa45f10ac2ec522d8dde34f2915c6ed09ed48a62178fb8a44f197c85b522584b6007a911c65f0c8a18d2910d0b70fed430e0ee90c2a43f1a4431a521d8f660f9290dd0430871486613e8f3ca42f23144325215a15e24243ec818d2427193422752118ed60edc3c6520f83b6043c0fe520d88ce1612905c5e5201646a429e52098a7a48168768786903320644a051a5834643943b688f312a943461fd90d0a31318ac3ae516d8e2e1d728a6c6c50d7e113a88ac0b301c12bb61db878a95d31ecc3ff4ae788b613da572c1ab039d2a4e84f8948949f02240d481c88b0f06ac809455f95ce44542af85a1149e161c1058a93034e2b940e7498b811206a485248e78132071a2afcae71316293c2af868115d2201c57688e7222944c635f916ca133124c47b50698ede1c7a575c56f21312b9604b913095c7175426b4ae180862b7e328845095bb115c8af498ba29a2b7c5738ae50bba1624834817315ba2bac9028ae913be2b8436285f51316150480689030c1a142457188bd008e2b66323845093172b940b989df15c244543978ad9030a062c527898b0abd277e2ee85890a1e10bc8d2498ba22a262c8c485010a2a14244ef8ae3012e058c0b080d5240f041400f51898bea1b142ee8589222a1834480890311ae403429f842d117a2b8c22b9131012e14a40b0918909a1481652786810abd2b7656e8adea3f7114432684d695bb2b7488a50c79022431a089c205021b0434089801ea0d32b9c88a81c723f641a488a52038f5a0fec3f048bd8a3622f2900c1eb0f9125463b88950a3ff069c84f801f02024672834c09720d147f604b81c6a3f7277c10b8a4e9017202c3d391f98ee21fda8fbc097039d2b765728add149d47d619d871ea1eb15b487a51f38eda467a8f8c65520f947be2c181cea3db436c48351eb834e073a8a6d1150b4a2b9c527855f013a073c0d3914ca3d3107c0ff5015885e179480a853ea3cf44242a051e583420ed40e051e38086113a8dfd1bf12ad47868068540a3bf160c0ff51b98a3e46e28eec5d309b1476e01e80a0a3b31df420f87fea3af10648e951d5802a064a8e9c7b30ff1474686d8852a39f45642ec51cd892e13428e5c77906661c7a8e4c5b50fd5471e222848ea38b18d48e1c49b0dc613da8e0c59b0786251a8dfd0db09c946f63d087690fd5466e23c8d679ace14f20d7c1af233546ee86f87f689e71a6c27984a0a2930ef48a451b988b613e28dbc66f22b21f728dac49909a546ce22b84e2a36300f422651af892e17628d6c0b301d140660da9018a01f403c29e51aba1ba13828d4c8d511d5469e0dc8d46a34b14fc80689030c1945462f2842f22a214fa8d1c1ad003d46863b4919f8f421fb28cec1dd03f9466e1988170a33319442275197a1da14f23b2c49509ed1d7e3b286250ebd46567f6919385220c828c8c49309c5463e2ee88090e4e18348078540a22b2b9c88a8a4ea31b06b40b8518ba06a3fb28c4c49101da138a47dc81f11f5461e323844ea30b02dc07451838092195412351818dda45963d387f6a2c345bc3fb515f89261382865c375050e0eba85cc32f075142b64849091808e113a846c009106541a62c38a4ea0cb1b4427e5033807200f42a6405d80ba1612817c447121140660d7801e9a5b12bc27088d7119d285e212902e92a3203c8af49498b4245921f1c42507c525162d3916091830d2446049438c0a406249ec76d215924ee4078d2c926b0b3c11b492d86ce285a495c51f217124a630090ca845b19041164925843e424248dc63921190c961118324922b0884834491384424192485c21d206522e62d09008849b087c126432d84460cb2194c22306510c9e11183268657088c1954251843e0942127c21f049d0a5e110829685270884149429984420a6221cc425087110ee212843a887b109421e422b843a08aa118c21d0461138e2fd84e28a8314bc2a0453d8a5e14f2306c5f90c191fb62fe87ec83f317fc0fc47ef8bfa1fba3f5c5fd0fd51fce2fe87f289d317ec27444e78bf6139a270c5fb09c113962fd84e4845f08741174229843a08a244dc8b9113516ee48585ba9033242c40c4009926a0022420c935108120a649a882891f3251447c485d928a2172487c9451235235649688d490e724b443948f3927a23ca47fc93d127523d64a488f491a3252446848f792a223da45bc8b71255231645b88c4907723fc41d482b91fe20aa454c9291151210e494884291fb250c47e490d9286249230fc9130c3d23f6486861e91f7245430f48f9921e187a2ddc8fd0b7523de47c85ba91eb23ec2dd456791ee159a479c8f30acd206647a8566801320640044253843e094a730c59d0be23982813c1a703fd1fc62fe87f08887)))) (q (q (ReplayFast.packedGroup 6 0x4d3c9d48a61a69e09b42e4823d0702472c5034a3794c228da620cc410f863122503c66527412806300857d0c0a15ac0e58be50376079c5038a0101e2280a9d4d3b127564ea463353b184da300c605827505022ffc9d78b80a75709b4137827b04fa30cc9d78b90a75309c413f826d18564ebc5c54b95993a31ac5ca8275186d31fe14a8c4ba49a0c725d3c37707d12e869a782af2756312c5ca8c7f275209b414093af17421f045d34b9584da31ac64e8281172a4ebe02d93ad8cca099a9d5d3ab18d609d464e53ab98fe09d49d4cca70f8232ba63fcc7f0f8231d2625cc3718961f0462053a78b9216f4941539386ea0fa2663d34510ba221c0a0832098f31e5c3ad4bd785360afa176cbd718f20b741764c79a72631b25ebcbd7198e0b6c63c53a58b222cd29a7c57d0ad64d3c9d293a714f2083c1088a0523ee270a9d3c57d0ad6082c104820713f247dc51653a58afa18142b58a3b154a085410b8a0d23ee272a93cd27901914e8e2e585c90af6180c2be860507ca0ebc21153a184ce4e7e00b8634a73b082c548539b84c20eba9cccaa7272f082c5ae534385f24d0a9cac05126e10bb616582f105da2f249a18c2aa7270b2c16f82d917a24d0c61c53918cd2099a9c7c38f064d4e361c9824ea71721749c4c88706354e1e10b8aa4a70b014412953558c0218140599354a7070bec9b153818c0218149bfc05702494df63478298a6ab05449aa42938d1e0a4a9bdc05305de4dc29bcc6030c0a4d74211537780b6007a530c20f14c14dd6442904d05254dce0df8076a6e31964128536f87f20b029b6cb6126d7082c53f53698d1e0b4c0589332a6cf2a44564821113994d9632c8053210609429b1c6010c061a7433486f8a6c31804301869d0cbe1be29aec5cb0b924d729afc79d0cde1d3a982c75126094d7619783e8a6b72b24562850515854d6603d9357905222229aac05702394d4e4e9850513a12ec61568bb0a6a302c41689332a69f18149a6cac915224d2e1058a42a69319a4839534782824ce29a2c02d04514d0e30086052685317e16586010c0a0b3c16d8c5f17ae4d0e05d8061024939161ac835d1d510e760bd8e4487370e742b2839aa683168c2d380a4855302ec17c82a8a67f009c7f6533d80ce018427c533ba06e1ab299cc0af26694cde2419052a66b1a3c16993338636493414c533186020aa2997d06701954cb616b831b21020942995c60f0c2e1ab2994c07b118a20b2993c0af059a0a62710d3271c420d8c7405327869a0d2c6f953258db61fba991c4570a12138a990c719067d37e66fc8e331d2a0d447b44e27806e054496a4df99bf2389c1ae8e869bf30d141a38df8a63f01640e192f8a63b167c2f9874912114c6e374846109ed4c662f884950a361b0422384d0a343200c8d051cf8bea473a98bc4870c8e00f422853058b4e063c85893050aa14c5604c81c90cf2160483e848ea6271644284860ca62316442f0860ca61f28947308a26a61b0184966530b92ae256486d80a909c2155c30653098b4202340c681c8a60f1c4c849530583560734981c03d0c8e121c2275301855a010407452ff8496101c76952fd8be617d483e52fb8c9a194430a48d38a1e234a919c69d24654be601c80a4a5ef002c00a8194a5c7193c9718242a5eb00ec979c64f048535f60188035005a35f2978c2fb04c90906329824086db1cbc1b6489b86aa38021b6ce6302f623bc44d836ca5df0d4c72a4d119a221e3a976c01903354bae7f992b701c138ae9758e2b1d1a0d846f84e2b86be0d7471552eb9ede38841b48e80a5d31cbc93f52e78c9e0902972c03f03354b8e00890dea5c349e47f652df8be61afc3a987d8a5bb177c30652db8bbe143c30645af8b5e23ca96cc115021e007a96bc04325ab02cc07152d3816e038a968c0450aa54b3e02280490a994b36135877b0cd21ffa955c51b25554ad68b792b50e1d4b2e3ef92b50fb94b26325875ca58f1aec3ef52c5a15e24240b6804703254b0e14d82c0a58345648b652bf9ff64af410289430baa118c27c52bd8b0206c427c92bb893a007a453c59d114d4ae6154869d0d2e1c3a95bc03f008615328d5c6db08ae124c8d587f2a1ab4a6486a52b58f4e44c48b050d5a1aa405e94c8203040206c480b52b3a1be1ff2958c0fd0206007a957c08f010a007a956c0b3023d4aae376849509ee19cc33d857f24411bce3fc86f30ff5234e21784570bba402c46992a9919611c2953c45722a211c446492a591a24a8e0f2900aa543174c268529f83ba080294ec463020a13e294dc62f0ec149ae3b4926aa53307640d681fea52f0d3c1cf5295a42e10e2949c52b02c546360ec918ca523228442a81f8a51f1e2c1d587cca51b0a6c162528b8bea1b343ef518b864218ec8c58888a51307642ec5287806e038a942c49309c94a0e36387dea5030a6c1f051a38362468a40cc8190f1d43862fd90e0a4ff16348a78540a4fb1b1c30a51d181e247440fc4e458e62391293dcfe71f060d4c7595279a06a20ca58dc7290e4e2c6a93bc6c7059149d63158760a4e71b1c1605271808e41f2451c10b02c1159e4518566a1371fc4331d09b0c1912262f2854088fb122423e85848cc3198c3308584a4df17742a0526da47245628d4c5e5096646a42a052398c8a48e2935c80724c149a6110822ca4cf1b1436380e4929f) (q (ReplayFast.packedGroup 6 0x2a36281850f1519465e2c69196a8373e8c7d684ad1b61506619a9414a82f15a42bb81c8a82b06940b851698ade45a2034c1a900d1228e29188a2a8273d047a184a71e895046247864720f9503e02b80370145503620b86ef15d1359e3d386ef101a1fda4bec97d003d1e466b3847083e71da446b81f32801187e0c791fc81031cac391832b112a187a03fc07f000202023c4c7890ab21e42a05c7f121ba4a128cbd1970f2147de0d591f6a81306a404581c8a80f10547fc54058bfe124c22b8471118e235c47881f383e6138aa01c77d0eee0cfaa00c5fd211e23c42d893f8a7ff17540fe53fd8bca4972935c59324d540562c59014a2a3162c8a84945901e2512983c349260d4ee60d681fc9c8b0d8472251498b3645229dbc5dd27714c0632893b6a5e319a497851e9816e4c02861c1b323d124ae20890c2845b180c495421d843a08b248dc02f12353fc61c08ff08887167422153fb866e42d29fcc7690fd94fde27e84fb08c64aea9fac77b0eee42dc85387fa914b14c445251098e4e442429e44e18a12115c27044f38bb202f4279510b8ed2442c6774d2d892634b29f9c1dd0c0a1eb42fa85d8a7e3069c0e7909f21d54fbe2499322a7db26a440489a6a7d73e3c6d384ad1f154fa63a58614a7cf1c340b148e98e6223a42a053e592a635943e253e392a6359467753cb8a4e4f2a9f0c4270c66189c2d0854d1212063c3ae53df838616129eece2b1c720d146fd53db8bae1f7a9ecc5a90b094f5e29593caa7ab082c4af53d38a5206729e8c3d90bb14f3e301853308523db63be8f6ca79b146c0cec427085606729e5c427085202642d2848ea793148c9e253c7934e201c4d553158b4a4c529e2c42b085248aa9e1c6c707fe18527bbc5a70a6610a43ba8f6d8356161274cc971042a25e2745ce8b1eda3a641a58f909edb0d141a18ea69d173a2c7b683571eed4f064cd842f133d4efe1198384a77b03fc24e84f8a777203c8fc53b98b1218329dbc54908a11f3620b91d28d33197c34c86348f8f1f1c2d687cca31f164c8c7533181761a7499853b5959e2a442048aba95e7010c3268af2a7670bb42af53a38a222cda9cfc6eb0dca18d29c0cacb158e1c9c566537980160034092536395fe2c144038b00a6c32d9436d8b4ea4ab02dc92a535d8e3e18d29a7c6a30c694d0e32c932d80a64cb2979c32f084549e602d809ea44b01049794ca78c9201041214c9f8e260caa648c6811025234e2cb88d298fb19241458c758076090a583c289160d31b62558a5298cf20ac4314c5f842229e212fc29f053a097c9cf8268989319a41344c458916028a61cc5c90b8e1b943514c33930e2ffe1058978979329e453d880714fd172e01680ad24f208c2176c3f905da172c2e4829b07d22ffc1ba857d0ad6072c5e48c2b980629e4613c20f1409300e103820b14592ffe2e483f90b960bb414d83e9066e4d749a7826d05822e04321866504d2005c5f5c6b90c69097e316825f003d2f96332826897bf016c02b830e97a30a749124bc98c0a2f165528a3b042a28325d8caa3085e2a725d0c1e511552e56309832897032e046338c0304e230aa5c0cb8117fe09ec6194b8184ea09bc60548238c72208a583c665152f016c1344a378d1a0a62176c3f905d9280e57f8a0184162a522bdc20b14f90bb6176857b14024d3c1368a03193e0b7416a82cf146e31149b08c26946f0b745c88c5e940715ec302860308450bb62bd8bd114024d3c9d98b9505da0e045c0857d0ad6280a176c60505da2f442e585c90b7a28dc1f482af0fc22c1c54b820b14c528de9a78a0117a215ec9d98b950afa15ac1ba8b811407072c0f38605146e280a5c0cbeb04ea2f7a2bdc57b071a2f4411e82ed269e09b41a08b9521524de41eb82a326c60fcc4578893176209849d0871117020c9c3a18ba119212ec613693ac8af715ec2be83b1075e0f5c9bc4a0198ce2ec49bc8bc50afa15ec1eb83af26860a8c9a7826d17a208f46358bc90cca4e845c0838114012f469d4934e978b180c302842317630bb49a785cb0b9216f463593a918920abc5d883e506ee0dd43f08be503d629f25d0c6010c062c0c5b386db16a12e463348264835f06140d74b8b91620fca5c2c06104c52e062e4857b14c30cdc38f42ed8b9617241768a6107ce2e04176934f268602ec9c08b8b170a0a046194b8b84ea09dc5c84b8185da29849a78c49268602ec6159381171609e46334a618af6180c2be860508464de41eb9343075d295e52b8c2b171609cc6014a5794ae09bc13b8b8094af2e1413e8bfe85db295c3dc934f0c061814176842326f20f5c15193a9274629845d042ed97922f446248c3905aa0bb49b18bc49873180c3028b05215230e2624c5cb0b920f9a620c68b0d5930e654a840915e9295e62485cb0b920f9c62480ed14ae0bb49b18c4118720b6c6154c4185d60b5c6364a57989242a49a78c4927520abc9d98c9f14ae172c2e48c41193a329c3e18c75195931062e585c904ea30dc6208c7586ee0f9252bd34f27520abc6358c67176230ac63a83930f86295c63e81eb07022f929d9c26d14d1327e1368c6d193e09d45348c38a153172c2e490a8a7632bfc4028b04a757303c635826f186d31269bc86050c06108c19787b918920e0c5d0c38717421e5c4094c498c0a180c211832f0afa15ec1d793790546) (ReplayFast.packedGroup 6 0xfbc2f79511145a17fc6138b2903461dac1db9515126e24e444e908f1aca43943e48b610abe16c4a908ac9012e45f4a9188f10b2e5492a91c9a508aa548c5a684572a4b1a0c59b55238a461bb427e8163020a5072a90cb2904da447c57f84170dde503414d877b061a0c44a8ec06104d154561db9514984f1ca453c83ef0bde544451685a10a6206ac8fb8ac92a3624dc49c88d71aca33bc3e48b610b6a180c3be8413281a16145748aff08aa1b443768b4d01e213a2242d4c90416309c5398a670e5216844bc85e10b265474535876b15da0edc92c89370a1e14148478a7114ea439404c848514fd54764bc85e10b2606ac984951d128202a430685010a1e14145388a75226e026422d93bd020a547e8be801eaa3b16848fb8a432a370f04a8ac7290f115326a88951b1806082c2d0861f21f6063c4d2951715922ca43b594192a2a24dca7c94c9166d54565948ac9134a227484790e516c2545488fc1a3080a447aa64c52b01325024a64912caa37544453c8a0514e625e42c985e10b4243eca898a6b126e250484780a921ca183453f850f0a0a29c453a8099090b45f424255198e522bb2a8bca2d1652187c1dd8ac8a5034a042af551595fe503437784170ef62bac04190eb04d20a9418655138c3e43ec521914b14d523ee06e855e886710cc47d5511841e081c53c536f84660a6c9b7550f8416299aa86c20b14e144260d181f891db16942f0859311da442492c8173085a140488d55058a5e1ca42f085930bfe5412a85c95511fe1e1aa84c09702c5541e1e08788aa0b1dac1db81a315da496488489372a0711ac47855018dda2cfaa7fc50f166935768d08d5d28dd53f60549312a4bb112426948e98bce23a28cbc527087e134a22cc745239502062f2858d0a5e068c3b585ff232e53e440c89371272116444e908f201a0e7c9fc925d0f4a0202a7dc057003d53e62cb914aa9ef14a40b1541983be5062a7ac01f283a03f40ac51fba3f6134aa79c097039e0a340d4923ea9e3024ca77c18b038d53b6041941d02bd53ae29484d4a9d3411c35654e78e8a1c7aa72c52902bd538e24a851d09ad53863208230a9bf103c94054c580c2046a940c3f925014ade21794c515b9111695b80e28097111481992b7259e012a56ec50315b951be2f3946e8f8f15cc2ec44478a5217c436480dd09ae057c26a8163092e126424a8057088e049486f940c87571e241d587c6a9bb1254a2454db81ba058aa6cd0710585535e39b85d8a9ab18d435b82a7892e0a9c35154d18ebe174c2e1916d088e5342a69c5d30b86398421f916d29a3192c26854cf8bc249662c99258a97b52f442f54a38dde528a84bc54d212e42ba242c52b0dda121422d80ff020a123c222801ea99b0a6c1615169a2d25032a65c099299350740b151918a0a4642a63c6ed29755316a478b1e8103059c04054c3885e2c7aa60cb2107762b025b8c9ed076e27ba58fc58d0bca14f258dcb7116362c7aa5fc77f08b951461569450a577022c95d54bd90261c14a5dc77d08262ba2a5cc64d089552de22d8521282152d687581c6a96706aca58c09d202552be0d58b2896e30d0458d872f16e11d563aa87430c6948262c69208a95b1bc427d46a18d421282a55d01b0bb152a67dc84ad1b6948b620b922ca94f15848af50578852415aa52c3c3077a2c22a15c2552855528e3be841d0ffd52863be841d248d527e3be87f691d305e4474549d8466095aa4dc6ef061d526639387c8a92f0fa497983e6a92b203442f54938ea61afc3f054918a421212941c7a7101a4a0aa47d0db11d551263769448a91b0104a2551898c4246221b1cf9306c63a6a710ce211d223d8c1a88e2ea917223c13454898c5a18cc3c08a8ca90f277414654858c5a099aa41c0730a2240527f8c2ad1fe1479e2c691e6a90302cca3fc05702354a4e04c9292a3e301248f8547d8c8e112aa3dd2fb089551e60228244a8ef03b4242547584660e2aa39c0b3023551c638a875d0c421e02452c26304ca0194447445f88be229212bc08504ae0a32a31c33920ed469ea3191a6869b3cd41a68f28a8d751ac1e283bd157d461e2409186a8df1634879546d8c9e0912a35ca130776288aa34c56f0ae20eb2a20c5710ade51041d754678c4618bc3ae546580ae027a9f2c7a127c9518e0dd81bf1a251a560dd8e3c87e31a541f8546184b60ec2a2fc651008641f2a2ec77d0ff94f969f291a08ad715ac2ec545b8e3250ba8d3d1a71c69516624985050db64c2c3f854578db603bc94254558a0a4b72a29d00d21e5514605b80e4a40f03fc903544f8216057aa26c2a107cd512e3298244a4b71da492d54498a4613ea8ddc6ed2375511e378810b09f55116300845b1149510e14d830ca32f17942179196a883095c00f4117822e007a8ddc22d0ba6126c33c91baa87f164c2ef872f201d50f649386dea87708ec16454398e4e403a5e8c31317a20c42a1bc6ed0f4e1fdc89887dea86b1e844a7543388b64ef2576c76b15d950c602d80a2a01f143c217900f0c1950be329875ca537188c94d542da0660722a15c40f217150a62cb85e5085e1cbc90454278ce619ec85b54258ed61da45975423a8461ca43938b10a8472c5c3978b58a84308cc1464a8d885214cc2c24a83951a1414541541f8c0614c42f987a71fe5507606980d9003d45f62d0818722f9))) (q (ReplayFast.packedGroup 6 0x82c2cb85df0a1e183448288cb00d6153c53b842f08f1532e61581f50a9e071c10594ca88db07d461592910f4e11a43c1880d08da025c69986871ac30fec91c446d83ea2034615929129be54143b581a31686153c5aa842f0a5e165c23485ff2a0e2b248fe947d02e635849fe88e511e2115c2368b4d0a463f6aa83c76b0346165c2ff94f9077624dc40c889d08ae447c5a688a315fd54162a58b28a9bf082c9488597185607d42a794cb23fa537c539850f25ba241447f94f91485537e2a58a6aa99705cc53989df14ed4a4661581f50a9e4a44a6580990b4a2b94a6f8b611652068c5aa858d013216945728b29134a53743c394e395fe538ca81c6831591538e1dd893d113a24dc8a554df841651da948d4772522532aa6ec1a5030a0722948cc2b0132169457281f50f4e074c2a7880d0a561a0ca6e8d6723a61fdc20186d10dda537c1058b4d16522b2457f81a3077603c4948911ea9bf15942b0876b16522c8c5928af50a0a4742a6ec5a50afe2bac0c59410a997549ca3bc1f51856532c2c6854f29ba29fc921897914e21e1c04c85a50a5629645728a6b034651dc49b94dea8ef102c3b48123211e1fc49fc86d10db616e453a947703f1537e8a58683148553760fa8c2b29961634538854b11be29ac52c86830ed6290c1dd911f113a24dc3c754cb8a9e29daa4bc7a7101a41d2a29c1770a8143ce06290f2a8931e9c40692df27e9154e85785530b3a414a9fad3f50ff151062878af695732ae450783c1143d2ae61e183c5157150ae2d08a4f0a9a112400f541f804e18ec117541982da01140cd53e1a83a056298ac047260147be1fd91eea25b17d489651efa48653c404b91f7065e50aca2081e1292e02ec05b8158a19715bc8f75081a1960a32802c31b21020932438c8b710e1295e2a69199215d1196207900483e7165c22b81f284c31dfc232826114ae161289ac5f501ba1b34a714927921e249a896c6c52405056e00f87371fe6176405e815a8f0f026429591350f0e058c07e8103228a44b2921c18528311e1e04c9135020614ac0b18787299603640c29314a2d306a42f985310c061eb439b801f0bb2507c05e8158a20716940c6804aa1e705640b180ed0a02138a4a0c32f29bd241e3a091f491db09dc9ca47878a4e536a2bdc7572205121640687a710ed11ae08586f11251111e466890683eb07d42bd8b5e83eb07d42428c2b088e16342f3852f0a5223b4235820b0f0e2ca43b58941126e2394a7c90f3159205cc8fe4941834617fc84788f121ca115422b924316c11e1e242844703ea082c29481d318561c9c2f38787162605ec73183ef11de4034425893903da541c062950915911e1e22381f5041630ac2c68727128224e42a58b610ed21e1a4a0d00d1aca152c5b087a121ad23b60fa8c2b088e163439385e701321d9c1058b290ed61e1c0e3893902e6514a3b3cc27185511aea9381f5985629e422388ed14e245a4533950514d6163439385e70bfe1d9c2358787126e250484780a9262607d453a91a1298e29fa3b3c7670ed229fc3d9841310be1c043ff51698e4e179c2ff916914d6465e0d1876b08d716342978787241224dc4a088f1015211ac30651698b1a1c9c2f3852f0bfe152c53f87690f0e482449b8941211e02a48d0860d03ea540a476cc2b14f2111c04c88ed184e29aa476c72711d9111e615844716aa442e1058a76888f12143c185ff0a52111c88591970bde549c2cb916927c22c4c594872907de0edc4a381a30ed62bb45b08937127235943e485b111e2115422b9243a4862d329f0c20b232d45a624284470f0614a488591972a4e165ca88861f031e082c5648b292a2e452c3b58937113a423c88f90e515fe45a45b051978f061214294910b088e17c49f0853114f229ac2c985e10ed629c48cb8a670e520edc5769259126e14248478a752a42180424a86ed0f661764a24876503c2077c03185812612007a8cbca6b0ed617842c9861f2a26290c49b89410776227484780a9223e54849898a5914ea042ca6e510b914e06340c79196888f121429487830be24f842d081ef21f606ac8fb93092a4a17bc8cb95290b2e54b4a978b1315920fbc1e0910b16c2111c2af552f84165492a96c72904162c4aa95c6c9059154a6a92952784162cdaa92c1ab261216848fb90fb090a14a43c185f127c214c453c8a6714861784394919714e2541c4a080a9262629d4a69c601092a4c6498d901b0bb24a7439b51978b4217c429888a7087e0264a698187091e15e482b8ff30932465aa91c953201a359486b552194d6439453f55158782251aa5ec0c5252511ce22b850308e54a069de80ff295a4c6c2bf8267065e0eba613c1ab21dd12162428c2716aa1634393852f14f217bc5a19511145a17fc9408b2903461daca5e852b013216943c39209126e10b44788455091d52f63b58b550e4e2d0c59b842f24114a06a888a2d03564a04a1cd0ef166d4a062c6872714f217bc0e99511145a1e0c217853d11ca23bc806908f109624e49408b1302f6252c1f7950703da1e8456480c516c2025ca5e8162a503152c1978b612342102c201928115fd309e2428c2b287253241058a77184e29ac393809911db1dac47686830776290aa1ccc2b090a50e4a64c20b14e550e60d590ef0416309e2f0859314ee50e45384485a9921214589872914f2) (q (ReplayFast.packedGroup 6 0x518a6eac7ad224d35ce6b9813d1ba948ae29b8535067d4826407885ea40b0a9406151fb900a28c28f7cb65100a2d8a49ec3b91279465e55a80f1158945a62cf90b0a1a3162486847c78f6e1b8c30084950a361f1c3b251618a0a529a80fd4a5143e0edc51047a3881e1e8c80f514d8a4250ca880c6792201442e3d994a2a20319c431a50ed81da4c8a86cc533245d4346390926ea19f14d43b050cd86725052840c9fd0a9e27da832c10b0a3a408624a84fa9e9f1b343f049a3892a146c26b446b8a62180424a851b263611aa4d0c60122011536224854c92ef180424a851b263622f436086b70881205e24a9230822f3f1c3e18fe28223044408b47a384ba0c4a28cc4950a322b9a3c3c4170de511e639794c288eb180498d844088d74c64a5544418c6a406c86741f5892a146c91541f38d0640fa0cec495045905c6291922a82b7116c235408183ea30ac040815b03e611e4035809702e226945898ac9078223ec0ce81c314f211044a484990ecd067656483c114f20674220cb5504c31cbc73190ed0f1106762fa85a121621534390842d08ea115c5a684950ecd05c60b8878703e6056ca87820b0bfe29dc53585dd0e5e465a0b8c787185611e404b808d03e6056c0fa8081088205c40b984690a521b1426a9301090a543c1058a43078209820b8c441185611e40fa8081035614a43b3819d0baa1264875833902e11e1e615847903ea02042fa8787102e070c3d14817985602040fa85f508f21e1c2d081cb0a9a06942138767093243aa3c3c81703861e1a40bc0d50b42072c2a681a5084e43aa3d1c5290ece067424c89488f0f0354105897912911d9e2fa90d888eb165c3c4902108e911e6040852902c6110647d808083e730ac0f981f50102056c046854f08d217d4294847923f61264220447981aa1106294819d08f107ce2208c2b038e05cc0fa854f02b6165c04085f50d8a1e8c1058b5516c217a40f9444183ea30ac0408a790a9e29dc2ee81c702e6056c2cb85f50d8a1e8c53f81f38ed207cc390920283e748142a0415b83e60204615852902b61d9c2d28099038e43bc2c081a5091e11040cd47679856056c2d280990ece07d40408529033a07cca6e94770f46082c5b08b2916aa1e1c0d1858d29c51e8e242949706fe071a3b3cc2b035643bc0ad4261934629e20f9cc2b0b420204294815b013210fc40b90ee82b7543459b408183e62d0c0ad81f304c202045898a7916522d541db876b1341056e0f9815b04c207d40408b1316aa52545b08769285111c62bb81a9219909860f9815b0b2e11a413081f518561e8c2d085f314f22ca40e981a30ed61d9c5b084090f5a11c449b8aed0e4224248578047229a25d645187e088e3165c238476783e607d44d2815b08d230ac2f987a70ece203489888f991461f7a230c4610b09098661581f50be616840d5930902b611a452b818723ee07cc2a78531134a2b243d688a32926091422789090e82157c36392770582034ca0e82a321d6098431a48a387fa157a3b3c7a70b4217cc3b347a38a9e2c4a0f9d4c91e9e07cc0ad943f22151cb61e0878e83e75324451815b0a1e177c7a79065041650942c9860d120a23fc480908f113a048c53f8a6b12ee25d4204902d03460edc57687f1074216e42da87a50f461cb432c81f903e623e4177943ca0cb164c2ef815b0a1e18347a78c2b03ea228c482820b0f4e23fc2d085f308d2164c5358aed0e42203490a4f4f8102543a451d4c90bbe30ac0ad81f50b4247dc04088a32a1e4dac3b4850f1a220f049a54d118b263442451c5a10efa4f3c3d385a10be611a43b3c80d22c248520adc08118561d9c0ad8b43166e2d845898a79013216943b488a316aa16340bd925f076e52bc0e748a382b630ac59b8099134a07d429885f322fa440c3d685a5013214ac0e7857d114507460e881f882b75434615815b013214ac2d281c7039e1604a088047091d268e53b8a7f14ce1cbc93548cd8e422bb20adcc2b013216940e7857d035219c461593d70a5607d42f99103088602648be853122b2056a3cfc5df28b11d9e040879f16862cdc5898a790ece2ca43b583b7119a2d544d0c58d02f6497a466cc2b03ea17cc881809922fa16944d29169039d228e0d4815a8f3f30ac3cf80992a191e7ea6481f5101a164c3d38c2b038e432c6b387f70da21bb43cf85a50a5643bc2c0848f0cf21bec0c0804725fa1f623cfc5df15ee2ccc0788505250a47b4306446d841629aa12ad0b5214d020661581f50682153c948846d299626844d18b4316aa2d8412a809715921e7c5948409077602023cfcc2b012e020c03581f50a9e2d544d281ab0f3e05cc0c2901521d614042818b4d093a4a023cfcc2b03ea153c5aa85e5085e2d843b492090e42434223cd24321d50956a658a7903a611b45b08769185607d42a78b550a5e2d0c948859704aa2ca40d184092a0e2b248fe817327fa2394238c123211e50040fc87f108aa115c07686d112522d3212ac46d29962d843b49291168630ac0fa854f16aa10bc4d2859708d207bc0d58ae5038e432c2b68173030a062c9fe844d11ca23ac806908f119a24e445184711592420412a8aff08164fe43cf91ee88e3165c3c7847108f2115c1408b4d0a463d3a451c9a50a02140c5a688a3277a2bfc00f840b020a41943f854cba522532461581f52996) (ReplayFast.packedGroup 6 0xbc460891aabab00f490947638c5e1d8a51ac4ad0a7628d2050c4690141570e1be8666a5a3025c28b52178d8e55aa4a1c10d128510ee320843b23b3485c10e50f3ab864f3a861c04925a1175e86185d723b1402e22b849321e6402a285c4570a16139a2adc8d911b6403485f855b0a81574e0599266aadb55b49db4cfb8ee233eaae8c8051631573e3b695c68b5b201c2c985090b564c8c46b90db1202255c30685ad27f116ae2c987690b6a16ac4a755cd8ed2571a871c7270ed2438a614cc6518c60e4461455cb98d21f0c63d548f8926523aae4c7a92395571e98986db2393240446b908f23921382ae2c5f50d9a55aaae1c8e511ae2b728e9c77123a557060ee85d8a8a717a4a2955bf8ee2475aadec75122d156ee20a8202ab73004c07155b78db61fcaadac5f30bb156ce2d39110ab63024c0e655af8ea23de2a9bc1a7213e54dc87555ad8b7e1612abec5df0a0a55f28dfc507237d56ae0d290a2a61b194c98655a983ba1ecc20c83e6ab4f04ec9b955418cb21a3c1729540ab4b0f74826884d0c2e2492ad1c6c7102255aa897c419225d56862f8843f09a1479e7e78f1b05ca3baa428c72f23cd16be4fc880513fd13a642990db10a217fc22b80f10b5e13a23e3c7750b4e1e7432287c6a023027480842f3862a0bcaacfc1a5030a428aacec2bf0abd566e08682fd2531478639783c323cd2ac68f088d8955f069c0fe40bd817a047a556caaf15621cc45564aaf8e521cbc557482d9b3a04ec69a4079918a20b403c5599a086033aacbc131025633a27b6c6031ed901760d4805ca847508c5b18b570e622c52acaccf5027635b2238c1a508e141be208906eab2714a48c3540f83b607f2496c27f04f2396a1b1d40f125a0d8a740c3651d0156461a78e8c9ec73d8c1a4835f1d053d8e74883531ec5563e00f944d8e6e5132924c511233710bc8cd46bf8d7e4922573c6e315cd5636381956eab17009c9c290851fd9562616c86dea37f1b6c07791bf0fd5561e46b908f22be15843f5558583560eb2ac1d0a122fe00e40cd51d188ae4742ac0c5b309c555fe0629572999333244528ef0aafb1b6c249930b2649448e2d39122aaeb0774aba557b8d8e20449f45579902a175c86145b38bfe236c47088f310ae16caabbd1af0c6955d620a9002aae70b141bd82c2a0631dd4818557180ce099aab7c93b0f5e4eeaab6d50f120155ae3d683fd0fbd207e40f887c8d831b0431a5569a066295aab3c0d701be007aab2c1b303fd529e28292dd294e2402ab1c7710ff9558617c866520e54d3e29985350b9a173c9a7555f894e11bc21c444b8902112aaaed04d1225556e05795598d1a0a5aaabc66508f5555636484d488f711ec13480650b094fb69f689a4aaa7121ca9e555196062bfc4048b00aa9f467421153a38cb209bc9965387a74627e262fc50b1699272e4e5938718be270a9c3c209041627e24e5ca3b270e272aaa6c013001a028aaa5c2af18f955267a08ea104de3b820bfc16702fd551e31f8369006208ba633c02918ce01eaaa2c013001a099c14e8242aa2f0e44a8b554384e208baaa0c251000a0a6296bd2d71c4e123aa9fc5d70409488637690df244154f63238686a0af169482b801f0116123aa47d3cf291e138aa9dd0eb29dd54e602b92acaa6f0554a9ac1d903f954ce0d4810103f946d604c85a50be210fc45385272206123c0c3905701aa46d2a98d53106ba0d447b855319c760d14716552f82ce05f2a96c27304fa3b1aa94c01b00220392a93c3791fdd549632287930eb9548600a8019023d49ae00680bb24d5533e40494ce98cf319c10e4b6b8bda17bc5b554cf8e52533aa8bc3dd0fb64e1430c8328847f51b4162823eaa2700eca3cc649048950b62b183a0a71b14dc298819aa5bf16840c6942ca1fb17cc96f90fd0fb14c361c09478a59b4b34986910d836208127bcc5a12219012e2ce804a9edf09d49c64e8daa263a347bc83571edd544ea898ea9068a3e4aa89c34306963a6a64bd22b192d54460839104aa1f235c84784e485e7092c17955078ee61dbc33b8634aa0b1bb44055161a11e235c36d91610fd5538e2d3879ca9bf00ac0f580c8a99702b40654d8b80a60b5c1284d7d80b60a140524d759afa532c6ba80331b15532e015802f1bed37ce6f983551d3552be447920ca9571db41d0528d87fa4a329f4c3ff27d1529e2fd85df2131529672a8faf06ba3adaa51c16b032551de29885350ec5518e0d3919ca8b3041c102815d1ff606c4a0e511f8ed60eec88f543f8efa1ffa272c4e709ca15848e4543d8b0207f22d9c5b303f143763f890dd09d150ce3d987f6a853299c589820b15315096007800b067e18ac1344a178c7212b450b540f9c5e38e41b28df2a22344440ec93f0a81306d41d6540196b220145ad53fd9676201459e502f8e9a167c817526f8b1249ba866c1df219947d63bc91f4a79f162c9fe53b982a2503a9b5c5a528114d2e0ec93b88c1319bc30452eb8a624baa95ac80d256948562f99214942f00bc50b51ab8a0646aa95ec1ad257949862c69260a34b17f48d2519b8b16466a1f1c02907c54c0624b86a292ef0ddc3e3c7190ec511d624a87ad0d8a146c3e389770fc2194423a52918e1a1c1c26a45c78b8e1612940c41715d149ae162946d057d497e1e483b0a463192c3b1522f8f8a0d6c3e551278676))))) (q (q (q (ReplayFast.packedGroup 6 0x257440988cf12f2267c4d487270ae2264410a960112e1176e4ae89aa8ae32674318862d05961b6c37c8fe8803b26740cf88cf12ba176c4d586330f06189c3ad8813003a15c4318862d133e26a439394070df2264436d8fe88bb700742b8895d03ba233c0cf8593133a10ac29993f3133625e44cf89ab28aa1da4481900d1cc6265449589972c12264420a81fe803b00744ae88cf033e26742fb85930c0a1e0c4cd8979133e5154481900d1cc626544959489034e08544b8401d8bb62574467819f0f06267421586330a66189c9f988130eb600744d58979133e26a44cc87270f4214249898fe7231e240c2628d652402371a00ec525003a2574302819f0f06267421380110852005c2478d632912069c4d5878f22e61a0c04f478f8db6264200ec19f085614cc9f9895d119e109c0088631085218b400b896d003a1be4292848f0d0645cc7b6809e803b18cc3c186270eb6204c2c98605084e004400e8fdf1fd226d43b4896f12aa23fc6b194890d06069c3c7819528d614ec729496fa37a26a24b6c633033e1e0c313842b0a664fcc3ad895d1026176c467899d12da3fa44da876912de4724989496f935e26b24b6c19f0f06189c4ae85db119e164c4ce84270c6218b437c841512da1a1c37d84d5253e105431985c303ba004400e801b0602041c1f580e126de559419f496d8a02183448088d7253e03b4273950f08ae26c24aed0d30b06475c38090b291e710640ee91df281915662ac90b2919f067c3c18801278e17768eb85598b06434a0cfc9a5134e30cc0cf900f1355067e4d388cf12ba30cc4cd899d033e15640ee87e50db6264420a92a32006157a2acc7e5133a109c951931d0cfe25e44cc8add11ae17720cfc98f0eda25f42ac85050bbe17ec0cf8595034218344a789010b6223c422b917312dd067e4be855912e6164422b85050bbe17ec306894f120224142d888d727de23cc076819f28c6080c20a896c92e7264cb008972932725b49eb8992931f15646b19173131d25f620185590a0a177c8b9929f224225b407685950c1a240446b93ef12df19fc4c945598a0a177c36d87eb0f4215643cf95c70806101c94f80ed2a1e55b4480897d28aa168c2ca8a8d224225ba2acc5050bbe15642b0860d23da457a985c901220a03b4a8751438132404a4dcc06b228525863b8880f28651fae2ef84932616561c3f589010ab218324aed3c112d5233e4d393c1119e25749ea896092bb233c00d8017137225729e0c21712f11f363b8880f0f99233e619899d085614cc9f9900f2546358c4cb917312f226ac4c8876d119e571c10a8973279626624b9c67f12e54a8e4d488051355403e3b8880f23ad3db600d80171373518cb00811e936b26d439389b8935f1c9c4d74e818b4a3db2715c52901ba55526ffc5250d92568240ac41f102a06cca9f4df38b12403a4dbce131c160b346ff49b3a7ba38ac1a483531be5257e284956c92bb257410a895e93033a344c08e811ec52606746835b1ec5233e467897f0bde17a44c0497d884e26b498e89ae919f17844be45dd934a14244cf85dd119e23949e9899f13364f0495193ce92fb178c2ee897c9303109c4db931d136525f62138011003a006c00b897d263a260286cc7ad21b1580e3a89602a1b318140ee90d8ac071684b0153dd9c564f741a383511d35544e1459512951b1dd430281b3151958962e785c90b09456e2c8915aac4702440b150378d1618ec3559037267d0aa634b82a8a7b717149ed561f842e27fa5bad61f23de2dd2936d26d0fbd4b3e9679478ac4317cc4844beb8d862faab0fcb6710122d8245bc8b710fd25de3298976ac3b0514190561b8d1a4c9ab0cc18f114d585e6989615826e33e28a3c457085e124c239914709c5496e1be944aa36f200c92d50f9831e43e26cbd1b7084e4c726c1cd911b2e09c46c150e39006438a10fc21f0cb2245ab09c6c90e1d06e60dc8e2f037e342a0dcc1bb03723502b08cf7b07223e52b07c03b0149583613d8ec6ac170ecc72c523fa47e0a32968c1a725a14906989845724815826203879eac0f0fec83f48178232205a8f0c1750bd24782ae4c7432b9158162ea84d0ac07063c2a852618e5e1dac1db9260ab7b063cade5601834e501aaffc76d0fe157f6842933eabf71db420391aaabf3107ca2e54c391e22394a6155f7889a46c40e34667a59e199aa57c57f0ede471283cd079295d1e462c5842f0a06115c3c855f5842e27da944c537251157ce14493aeabe3127427d52458bea491272ccedd1cb20d4c76455ef8bce578aa93c7192a4d57b62e186a2abd706a40e74e5f9cbe3ce476b826f1d29397eaf58e7904ea397aaf5c27104f63b0a49ec1a1127957a66978d2104de3462af3c0b31fd5431e2f9859f0e92431a954d0370439236e95488daabcb1b8435155e38b161502ab1c92d1a45489e3b89563244e1fe2af0cec11ba60b8c77d55df860a2e42226c047089911ae2f8846aa36f4c743a485f325f646da131c265170a098c316800b202d57763158686aba305ecae852498bca4922aedd2e704821852ae8c5e925d14b2e36d90f290df17cc3d392ca909b0b8c029884d01e620ec4374b17aba22c5a8c3c4c3230d576632391e280f3013c014863908de557c09a8078abaf16844844ff580663fd2a8bc1672a2d430e2f890c2993f059c64f48c18a76) (ReplayFast.packedGroup 6 0x31740008c010b9e16fc5798c510abe08cc11e83170fc21f7c1bb924b0e0219949a74317989a14cc29b8acd04ea0a046128b8700b64874a0e8bc7062e27f294ac4a323e12bce0008c0118ba2bcc1bb837095e7487c2988af318ae000460082bb17c215dc2b48c61252a14ec51581cd000231f46004b8b9716247a94ac1bb18a10fc61c783f106492e9e5d38c60a10f23b416c9086a4d723b416c8277210d492e6288c4f189a15d42bb8c25075e489613a83911575487e6298bad243e2f840f58c4d18ba000460085350a6631442af82c50466290c13a8c250cca2faa90fcc5d000230048f7c5d10b9e4e4a62ec001180214c429b85770ad247bc62e85310a6e00ec0cd51ef98a647bc5d68c5117c20d640f58a66a3df00046009513000230040208c510a6214dc5c38cc703322f840de8359143d331e2bb8569039d31760228c59839e066262ac469014d23b616c88ec8fab197c3ea4001800231425bac53b095a2bba4c3cb7523de2d72436c2c10abd1f5629a85330c86487a18bc127025a04cc09c8bad170e316401b805b05123112003c13118cd00060038c4d04f600046638bac8003313413d85770ad200045c381cf037e051c5078b87004e313413d80070faa316ca0f8863062e20ac02680768fab009c003853115e6315c320822f10c620ac03f846f0e12316218bc27b044a08a4430885d1152221c1e38317071a0b2c91f4001989a09ec0008c2500b648745e38137051214cc29b8ab3283a2732325c04f026601ea129c2c30abd001e1a0835706be314c0038c60832b00fc9c6407d8faa192a003c645114651da000c001000e0d5c1a28c530792313a003c00710c620ac03e8c57006a06545d6886d243a2e1c0288253028e3132436c00700fa315c01a8bc7189a0b5c4c3425384e24dca0cac001000e216c3ed807d18ae00d40ca88611086094c458907a86ff14c429b803906f2066a1b8c5cf0ba20fa2129cc5304a631841e48c4f06e22f840dd81e52a5d0dc601c837f2719094e62983c9260e313a0c1c1bb03ca14ec0c14195800e01f462b803510c620ac1388195170d01f6431882b00fa2eb42988c5d005a09c40cac0512b4d01f6431882b04e214c4021931715b22e1c234802700a206fc03e400784e208ac13885310329000613882490a6215d42bb83b106e20004434885d000e0656320863b18ae316c57993451759001e000886d115221a442e85750aee09241d8837118aa0e4c13885310a6e550c010803117c20f1c0db8194800315d42bb824907620dc462a839304e214c400387db10b60004129860f2a8600d40138c5718bb4c5c5c340018a6200040289543170e190498b8c5686e30d041a2922b189d001e62a839304e2001c935824e800f48946298c55072609c430c8371189e0ca4003929486e331545cd8c5d072615d42bb8249076209c429a8537067e0dc41b98be118c21becaa38c5b10c6230c9259295849a49ae16a8c4ca49714c40298051178e2e1c98b921d18ae2eb42568adaa44b17442e783ed07cd487601b85330a6e02cca7d50e797de06f45cb4fe397da06f45c94b8997c606f45c4456b8ad215aa7eec65926f621c436f4f63895a3332325c64b28ed3a362558cce96eb1e0c5ba4e45802e006c08d4b7596ea201c4018b5e9c7f0d8c1e489b29bf7162c8734dc58ef61ddc5f54dad9b5a36fc7ed84ab1fb913c6300857309e217626d6cdad1fc612a46e24dad894e12b46e14da99b5636a46d6436386c637ec7228df506be38fa4c0c9811ec63a328dbc597236d48560d583ae9b53129c6d44981ab2226026fdc3631c8a0d5c1ad8dfaa4031964ac551f5843a27647dd505f8d1e0b949ca905f05310f6e1ed93d0a3bf008c09f807aa0b31de482c51c9945a46f64fc821314f146060ee921c8cc717842c986631fbd1e1e3d98786974300ac5d05115816649aa23ac5f508e9299601a8a649b2f20446cb47918bca1e42817c7b12bc910ee01a843a8b57201c2d550038c72557a6f9c5df1be510f6320843c993f0d5464f4ff582a252027f6c58f28a52b9e24d8ae69fd318f47fa4fdf900646f26bec03b1af93e0638a95249edb20348c04b6b8bc62daa483c7b5120d1a8615d9224818303043504e998be240ba73dd3c50039395e9e4801c9ca74f3400e4609803a1822726c5f12855372628194049aff47dca794475a79a11d26bdc80d286d35e62d092148e5b165c3964d1590064f92615c0dd2a55241e3bc890697ff17cca49443d806a10f25e2c03722292a363da91f494cb190494a821c94830c1c9a449d98c763fb24dac2d1016228da4d8c27704ea57a24d7c35106aa3ada2a6c5f10a991d8e3118762935b003400d80bb202d269e7c08e4d068e3e9a4cecd4b1a2a0d1c69f49999af635fc1a48d78932f18ec99f49958b4a264e04a81c89323395c73d82ef1b91263e4ed89d5100a27624c3c26f026e0c5c444903510d63fb43078d8a906b079441a497d9482092c532497395522a8c3938aa692df30ac5e2496d901a492a4a5c7a7101a1fea467c58912951e3e0cd801f03522522318c58d0a5e17ec22b94c2803b00745ff89a48c4f068c24980f108ae165c28195808bb702044e5401d803a26920cfc5b521ad00764c3819f0c0a1e0c4ae801d1d32069c2d08d63291115c62f990d8803b067c2ed801d0c661e0c31390d90eb6)) (q (ReplayFast.packedGroup 6 0x2bc004832510b6088429a853317da2f6c1be8327112a21ecaac829710362fd434482cd0c9e2f743348634864f2fe43898341015e0c944429307064e4e3c5ee838d17de136caef8bc104da0b446b44325a09a1f6c14b881b24ae186c166832706560e340b38bc109b62f72004c009015e0d045fb8cbb02ce0c9460d822110b641343ed82970c360caa192c02b015e0df46708c9f062f225c11cd04510690026057828f018a0d042e685310b7e0b4c5698879209a40d4449888500122fb41108bdb06fa2fe4036930717e22f748f89051262e1204143831709ad0886016827b045100264499035015e08841a0802b02ce327c192832b071a0e441c786130c3a08c4004804d047209b45f2881f986a311c1be8bfc847335a411c8bc317fa304418189dc8fa314d429886450fa231e211cc81f050e08cc11c8c352b86311a40fcab317ca08ec61a925b188d030e32485d10b9e030c036881f050e08cc46289e12725231663285310aea15dc2b481cd14122f8c5c4836f0a7630a41d78a22903f01b406180010c92231440f8243008a15a42bb81cd0a6231945f18b892075207e3ea863d084a02bc11085350a660ae463b868f14120dd46318713052e207c43c4a0998ca31a429885770ad207345f18b890a7607ac50448c5818601b406285bf085a173426c85310aee15a446281cd17c631946398b8914692316061806d2afe19242bb8569048601140e6824717c6230606285bf085a173426c85310a76286c57781bd095a3292123c0c50b7e10b42e684d90a622e7c5ba8b7c80db030c21680c50c92173429885bf00da136457988c1173e12b4123824315de011429d8b7c848f2e7c25680c50b7e10b42e684d92ae6091c5be48c1818a16fc21685cd09b214c42bb8569118255cc0e688c5050224d45fa853b037a284a49ac4ad1585231606285bf085a173426c8ca517d212b4123c53b048d230606285bf085a173426c853104862acc022828117d22dd46524387a0aa032a1bdc2cd2665087e3e18b9280db0004061863d084a02bc29885770ad21f54036826d050e08cc1c3821f02e614ec0e681bb1435087e143826d000202bc10f837b17ee2df482f8bdc843f0a1c1368001015e2afc3478ad310fe23045be8b8306ea087c3898b8c918302bc09e9334870f2e3c654905f186101b63ea8001018618f421280af0c92088429a853300da0e1c5f48ca9008a0dd43478ad30486320443c8713103f244432b8bea870f030c00087d500da0c5c05783870c3204f440f8375266a2fda40fc0c30faa0004036831706e118662e885cf27262df21c3c6490a6a14cc140827516fa2e0c022866517d6090a18bc37b05722fa45be8281156501b6390802f084a02bc29885770ad205cc29d81cd062e0dbc15c8a1b156606ec1108b8f190232a40368167103e2b4a18bc5690aee05cc0e680af068214c41c3831703d624d45258a090c322e3c654813d15a64154a6f46198a620a04873827507722e0c1d18a6c862f15a42bb81cd0a62326c5c98fe30502284a061c001015e0d0401d828b062e23043ea80c3157a2e1c2548619030714ec0178001015e14c40f58ba7118a3fa42348a5f29be20cc4178841209a2b4c0c18ca894bf292c093831501462f7c52f4ba7815e20e441a4b87805e02bc56d88bb118a413441c8ad3019e07ac65d4abd805e31a40f58abd2b322b6a55ec4a9170d030e46083170c7a109455e84a901862e1e3848c708187030c5c346198e1232d2061c28b0076030c1ba870917e5030e00080af018a17442e685330a6e15d42bb86190cca016c2298b07003e0eb418180c28c332b4c43c886b10fe1a3c1698ba70c321c4c6408c2d191209d4245933304a2049c02680a2974f087c3848c3c970f1f5455fc5d10b9e4e4c5fb4abd91821f54145803b0c7a000455e8abe95a70b4c9be4abf805e02bc5fb8be305a61a3c14c887910fa41048228439019611a4093812d0146015c5e04abd862e47ba460c31718fa03141624317851631f421680c50b9a14c42df837b06de0ae426c88c1062e32046468be7185a318c256853b04ea2b4a18bc5750aee23041d780c50b7e10b42e684d905160c5c29d8be917c62fd42568bdd04ea0e4455e48c1851619242ba85770cca114c583934f060a0eb218bc0c50b7e10b42e684d90a622d0414585310aea15dc2568c73194a0c5c1d78c3f04ea0e4455f43178516192429a85330cca114c31a86e5269d091e2988b40800314c40008c01062e091c63e9513262e0adc15c837d06f60dbc62b8bad18b631846288be1189e18f4460424798a22e1c0008c01062e2f1c5f081bd0ad215dc0e68c4d0502173429a85330a6216fc3248247175a2e9c1438665142618d4612837d18c214ec62b91f120a240fc24086bd09ad30965d68317000230042e685bf218a41c415c8c5709b2316c2568a10978f14c429b85770ad201141bd8c58974f30940288023189a04f41408317037a01dc4128ba7178e313c1a39516978f14d429b85750aee497c19f4ba7989a0a0418b800118020d041b79517189d091e0008c010c922e1c18b85750aee15a402082b7115a091c4f0828706de2f840e68c25075e313c50ac1bd0722285218bc001180231748f780011802317418b8af38466157a18bc3170002300490f8c5d18a617442e786a118b61f0c5d34317a43e) (q (ReplayFast.packedGroup 6 0x246449083df07ba411444688ed01960c6c5ee80ad05960a1c3329073178114ce523823314a5109665b8b9317da32ec659813d004618e42568167123a24848208829208a246c06580d1000a05dc03b42318ce62aca07ac009000209b407a827504ee109429982af046114ce07a826f04ea3022212c0f504de09d460480f504ee09d41108009000203142e685330a6e16fc2128be9195232945c7802b03d60b6401d8c7d090613646508639095a059c52e8921053a411400f88ab00ae2f2a212c0f504ee09d40048001171e326c1558c7c84634bd45c740f584620314212848301ea109461f8231044a2f740158221188630ec31c84ad02ce24744909041208a2b6c40f81eb08970504068442584620e3e0048001048f0abc2af423181ea2ff413d8c3082cf1a2c25686ac81eb09b4110800900020d0429882310056059cab0866506e603d413d827d171e4c5c652890b048e218c5ea8cd1208a02b409684ad0195091e2989317068218ec485868b10c6219482283df0d5a12b45d08bd281eb19941b9826d2ac214c460d8bc301ea248460c868b071e304c98b8246871f0e3c1f8c6390d590dce29a853306e503d609680ad0056411407a8c1301960e3e25484ad182a1c2460c40f59076411416f812d015a14c498b864716fe013c07a84df01963054251844a848f2dfc1408c0882cf08c41368009000203142e685310b7e19941c78167048e0cac02d842505ee09a414e9545207e194c26c83f1196e32f45ba8cb287e315d42bb838987a20eb2123c16700120004332838f04da0e241f88b93174a0aac81f824717310fc60b3838900120004332838f046209b42bb85690502326c155903f195607344608ca087130df45c982811935059e00480010cca0e3c118826d044203141a085cd0b7e07ac0b3838906ee194caa2842517462e7c5c68b8f07e255842418b9716f613645cc82f705be12b452e438983d60fb41c785cf0a6a14cc2df87e1044618d4aa2842517462e7c5d283890f860a7c8398a6305be2dea212c5330a6e00ec9bb4223847a157a0b3c38f04da0a0430c81eb005603141bb8c810446059cab084831796109465046198c3232aa212c0ad009e22ac212908c8c3316fc2e783ed0fc203142e68531090613646508ca50c261f0c2568b688907173429885bf23e2414424084d6871f14d429986970c9e18d21c4c531207e295429d8b98846319941a08009000208c41c48b7d05022fa21c4c5330a6e00ec195805b054a007a118c26d0a6a14cc298823717b609f45be95610cca4c5c5e08bf1015a04b4320823110c64114065823906e71a5c89d436f85f6114a193d045112d0886110800900021a7429a85330cbe192431a431785aa3dba11ccbf5095a2fc2110c00900021a7411083d100da0e22110c00900021a741c5806d8a6a14cc911400980120a3c062822106de01b41294237805a00ac5ed4221851e03140368182818712a4746406d8faa01b2004c06d00120a3c5f380c3190a07ac11087d5191203142e685bf191a0b1426b8c6c844300245f3806d01860a3c06286ff03070b142af40c3805602bc14780c3180a08e41a082211901030e1be8c811926060c0618c86830700ac29891f120a2128c2348183019620cc4148237171a0a040de807e846f14c498b4183828a04f46448483171901b600480af071e01b41b7818280db0024057806d0307323c18b8be680db0e3c1b980af051e0d042988377103608cc11d887b00da2fa46548c31195600ac0f58ad310f221f4435904511da033c5c784a3030647c4650406d86e60e3c43d834100da20d45fb406d86e60e3c43d8377015e0a3c2988ad310fa411411b8bdd188e00ac0f5806d064e033a11bc373071e21ec16980af15a621e4435881b047608cc147834104ea23b499a9371024e051402682370c3231145f9487b86ee02bc1478531186a32ec65e8c9b04ea417c5c9806d262e32ca40dc38f06e602bc40d8c351976326c13a8ab320be0a2c5c9481b86e602bc1a0881b17ee2fa45ee82d30d1e09d40a093329037206c41acc43059a08da40dc2d3046d184e655853b19410e3e057838f17b6306c18bc02b062d0e3e1b98341005a184c42d8221071e08a2309c0af209a2b4c62182cd10350dce00480af0682184c1b98bed17ce2fdc5f4836f15a623145ed43738012184c41a80af068221ec44a8a0906e6338465589e1183928260578cbb193630344f0cad3118b422c110489586ee0dbc65e487b8012184c41a828f0a6a14cc298887b06de1994143864900da4d3c31a8cb323e21af481f487b805602bc1a08317015e14d42998ca918360884332885b209a0a5c344868d0c6a190c66e4835815e0a3c1a08c8f190a2b4c43c903519020884602837d19261994143864900da4d3c64382b9207d187631f82308c2719942e883ed051e0d042e7861307d20cbc11b82cb05a60b44135806117a9184e1f680af17ee0b4c569904d110a00245f3832f051e17442e783e7018a157cace823304ca09a45f4830300b62f045be82811ad1002614785d10b9e0c8c00483ed07d10e3e1378c30847308e4431432b850a114a193d29518750c9613a8391049f19641274317864a2b4a004c00917d202bc015831702ce00ac05783410656186c14b8325847221f2004c0af06820024192882f064e00ac41a43278682) (ReplayFast.packedGroup 6 0x267c55195b32be939c67468e709d6f1b2475b4e718bc62c9c57e8aa316222d648078e7116b650043d0840723e6254c6b287cb0d4a57d40d392d10abe3fe475bce7d1c5603741e594d89d1b157c2fa95a29cfb38ac8388c2a9ce7018c0924e7187de2d62722c4ff0039383e293809929b5383636d8fde8d7b1af414f82c48ecf20443b38877092e2e32705c107247a37ee06a91449b9b130c1644d69842a28aa670ca2b042a29da66ecb5910122d5a66bd4fd12b13356181907299a303041ed47c5874a0e9c83c44f18f421db40d18409205a254c4aa8d65217e1f143e5922f252d02f603185730bb213c405e443da3b210f2666c605067e48ac38e95c099770afc559481f808251e20bcc81f02f22812658cd1d0c2931de0848be70a4631dc654c161006e057a58acb191626201c58a489b91363b2264fca3323f628b2647d40116a932262558da8990f2b3c4028ac8990b0b341688dcc98f31bb4084852309f624a42ea943c98ef042400f92bd27fe4a72638cab9162931b65658ac9100e2b3a632c76b1a211e0638a878098c702dc2064a6394c63dc4747835f1f0d318631295dc94c7298c74e83531f5d3176362931d008e19fc9094c5b8016004c0744c599e320b7c6e84c578f5a0fa25f3c42b17cd314e1438c518cca5472170c2cb14d2313c7808ec705c23d32627cc4f1de20b3c75f4c4f859a0b5478e4c4dab4a2212621cc4318622c1c6268f3d04de3b7a626c2712c19310e74e8e7f050209d468f8b071cc930f66188e9d1cfe0a0468f4c319862353413d8d36986309fc90c4c2d9076222a36fc60f0c221b7a614c429085613dc00e4bf3816e2fca612c0bb02bd306e2f28dfa983330143874c138cbe1c3a608c5f30f521d043ee4be788522f9c00e4c058de200749cf4c018ce645621a6c34d180238521a6c34d180330041ac83471e55300670b83431c252ff62e9931b22b12fde00c800f01d12fce01b80e897e30b5c75d4bef8a6256d25f3c52309f12f863378d1d2a0e538a5edc1c5271a4f7a5eac0150016066a5e5c10d202d2f1e01f80411365199e2d08666978742ec3ce4bad892a4c6a333c5f32306199cb104ba7974e383478783551e052e9e5d38e0f068e3c125d3c3610692382a484c56f121120fea98883f1bf92e8e3308686809717cc0254ba1801a4bb25cbc34918092e3e01c8192971b19bc68e4b89a94a2e241af83611bf92e2671d83691d392e1e2d390c897071bc491a4b7f829604cc6b945d78efa06cc1d885d71482080a5bdc88f08a52dd63d093e327f12da63d685f51e9d2bbe2c98aec95b70994133877d2811251e1db89468fe71ecc9fa41d189ee13e436880ed03a21fca55fc80d27852af63d983ea94db41e41d74a63868a0d2475b4a5f94be298c79883451cf9298e1af83491ce1297e79d8e7306a63ca252ec1b30836044a52ac5750d3642ea525c5a722a913be20c918086030c0402b84ef02aa288a522c377289528d631c802f0871288e05d811e9437283c55d83bd15952866a868a9c942b17d426b4a1387ae4d72504c59f0b0927863cc95ac92171f7c2fa80e2918b0a1c52048c182660b444da924d0635225e7138d5a8f631ebc3d886f52565225601a919490f7002c8ea483f9d3a0d1c747483584b20ec240fc17b02ea28aa40dc20b154d1f560d3953322e91f46214801d1cae391437684fe847f08fcace417982f229da3adc6470c8a242230cc00f0145184e87581c88a6741c44844483808a51e2171c2e305d23b9a1c7c40f206108de20a81128187030c7b18cd6844347f44b74009801205fe1fc855e81eb15d42bb83ac801305fc004800101ea0f5c1c140f5868203d40bf8237071e08a443088b1044241ec6584221868203d40bf8237071e08a443088b10442120c16e8bf720c632ea241c34101ea05fc11b838f045221744439038849f0b64127442585be0c6a1c7c17f17b607940bf838f04423064212823701ea306c34584831842157c1ff8533183a1ef453e45338a6a14c4322875b0d02290a241c7d10e1a307460a8637028a12aca7480d0884b03141f8c2c90abd0e3e0bf822118362f6c07a800900020dcc3328bfd05b20e3c60681eb0abe0fc414d8a3e87e319cc1b9438f86e60acc118437da0ce0c6a11ccbf519be14ec667417f81ea08840048001018a0d042e685770b7e15a41c7848309b2109415583d106fa31f40e6817f15660a1c2998bf716fa2fc411c868b0c320fc2299c5750aee0ebc2998b99190e328450a8c3a8a6714c42568aef143214ec30981bd174905fe2b48577039a0314241853117ea2e7c6678c8d19be3294015853b037a05fc509883f050e545c61f4425818a16fc1c785cd0906136407a8425196e2fb465984ad03ca14ca192c2d906491096212828b018a16fc1c7848301ea173c3ea8239018607ac40d8ccf199a1c343ef8cd50f82293240dc531149612b42178cd7091629123eac0c50b7e0e3c2e6848309b203d40f48532884b03142df838f0b9a120c26c80f5044210943ea8b7d17322e7c0f584ad0a651f5606285bf071e120c07a85cf027a1f5411c80c303d6206c6678ccd0e1a1f7c66a855f0f8208cc526481b818a120c0618531095a335c2af8233149626f4217852b14891f5606285bf071e173424184d901ea088429981eb17ee2fd430c8bf10c72059a30cc023027a)))) (q (q (ReplayFast.packedGroup 6 0x50de2f78ceea37f46fca15cd63154946fe5af8aff154a28b45948b611626069c8ce8ff90bde101c8f989531aca33bc3988b550e522d7439087a112ae436c42481dd134a50ac5a191bf13f2494ca9980fb169a5014afd8099166d46fe0d3919d16ba1db406385a7034e26948f590a3007205cc0c381ed219216dc8df8b4ca8570774a1589f925a23adaa15c9a508d639845a6850b166d2dd620385ef16e94a561db8850a447031c56148358efe20d27f4c69b1fd12b86229815c8d7f1d0c91143ff901a237c35f41afa52a1b1c1ff93db035d13a62cb84e8934717d436292450a32268c57087e0a83f0ff436388e2a6df00740848be6914f4dbc45354098d1e014432c82e504a221c436e43e3894e0f8aa02d3092a3d4ffe5e280b3207a0a32975c0e70be24baa953c58d085e140c95348db91b62b729fcc0dd29ed4fde2f485ed1681488e19b92228def106437b53f5a9da058283cd4b320f14fce2019120a7df1b0426844fb892213ea428c5e902f621429f2d25107cd1fae28287eaa7c71964ac453c998524fda2ebc0d52791107e20f85d68cc7202433150e38b1a438a8fcc7b323f1318e1588c62946b12b451a4a618f6a29825e2c15117894f7e1bb945aa00700a4801454d8b4215328c3c043230d2b9e28f8ae6a0171b9c37086ed003a18d2405c80b0dc21b9ca82801d1a39332e281900a9993332c66453dd8ee652ba9b2cc292add33ee4078cfa88e315f423852b585ae4d92474ce7b25692136058884c8b1f163c47451c58efe4712222cff308894e7e80d939f29a911663da8458a38b15fc3bc91c48b6716cc8d953d788421bca9ead1a3046d4f4e1fc8f4e866b0cd48c653d1830e4332285c6db0a154f363628525093256829e5d18d0c254f262949048a78b1b8c151903a88c318043bf846089331264453843f0a4a061c82b53c1883215c4a244dc58dda148ca198dc50e1d46ce24991b28c27069c84f8612a52b0ffc94a486f901a21ba9dfc1a715251ec6214842b1c891bce3d886f2a14f04248ce8ca925793e6633b873d214e25827b2c73726ed3a4e7cc8e9306a63d9235dc59f0be61d243ad931d084e3bcc48383fd16d2238c84886750d754ef69039490a743063cade96032606071a9cdc6770b3e2a3433f866f0e021c1c80d8635054642b29cac01d0a4630a2856c6a32602170485690aea367140c8d950a58ea242922a6c18d0a99429646e90a48deb1bd4940539385f61be29c7d5211ff52976536801d0b3e1dd40d38411075a0ce41d885310c0a161488281dd14da29749b79079012a43d2179c6db05e508de0ee8236a14b063cb0195bd260642929bec6ed27754dde2988e990be24dc680d9576a6df061c0c6810ca35f1dcc85d901b235d4d769de8c7698bb3bcc3a485f30f5a31743ec53499eee2522819c1872829382e27c801c99c317c40838ce1082a2f9c1018ffb0362007c8198e0aa27f167c3a4913ea68b1dd449753078b0a451e033828ca133162c28191468bf717ec84c52f5aa6a31da976c51f15ce4c6c3aa52b3865e42ac1d4946901ea0a8c44793a0a52f0a8c1508635003e1dfc9cd5295a93a08cca0e9276a4fb148c3638b730e1e304c3718754a26730ac715867f20a10e261e5838887f720443a58a4b07f619dc89986150d6a1c2461490baa4c742ec9af525f8ee61dbc5f5525ba43e0ec227dc0ed09f5495e22b8503291d0b0e5f582c292bf1b6cab649178db6257a369c6d30dae245a929c10928c520ee0d386050b4e4fc441d81d924c549363ba95849e9b1dd40d58f4ca49705cc8515235a43e0eba4a1c41b075a0ec4198825b128548be0d48083039d488e1ff93be871f06ac1c7521f8b0a223cab84f4f83ba10549294a6d8232418a41dc1a70b4e1dd47a790a12b06430429b816d14d903ce41d80f2a11b358c4b7466d8e6e06ac1979243075e007c22982a10cda58941f44b7387fa49f24b6c73116e51f46376911c8d7f25b41ff87d125061b1c35f85c1214e4234a19496d8e864fea37bc96d0dee252a8a8c4570a06454290cc18b2b6125b63d9896ca3f747ec8594d3d883234f2907c5c10d4548363fe87fb0b0654fa902d1d723f710642c18202a3f310640ee83eaa3df00dcaa680e2a3b3079470b40799a823e3c7c58f8d00f2376a179c0ef05e5475625b84c50bb1460e160881f0589460600a81a5241945d6160948d0589208e16688228fa310ac3e846f78dda007237ac6f7003a1bd28aad0b723f1451601f890aa2773cd479f83931d81439e3b8880123ad13ce2fb84f2a193483c08a801ea11b437c151902ea1170424882507b901a17724b6c3fb12d9419e346902b1225142e077850aa0c7069cadd505f88324a7a6b4cd6916a940fe1378ea2a077126c35150398ef20eb2818c5a5013252da777c24b1ddd40b696982c0a02f148ca234d7f846635fa7f4cc130df13dc600595b89edf1db4b044f638ba617541f24bfd8a36491497d8bfc9e9f18147bb95b29e9b169c0e695f307613bc61058aa29d934c5c7154ebfa2b241d2738cb5b100e2d5a4cfc99f14ed338606a849903c203f4902499f968233841058e71133d1b0635b86c09d1b037ca1d4e71ac022a8a4cfc99f1ac62a8a4cfc99f1ce12da61fe8b689ce32bf45518e7122562d6a738c5e32bea2d5c4038b270ed6518c0848b4b2b8e430459a499f9ce2) (q (ReplayFast.packedGroup 6 0x230c75591e911523c6a461cf4b29223f3431d94b6916f0f1c7138def006e3d2c7e68a7901ce038c05b80b91e360b041688ab7116e3f1c44b89c713821414a5689c8878f3d2c6ad943d1f9a3d2c6ad83c723d23c6c02088c326a23f1c09388c11bde1c3c4628eeb00a20b34994831b08d222244428829209a01ec0018a36a6a3049c34681531bde50f49a848c381c602cc6f78133115326d41688c4a878f356c7a58fcd1d56009c13e899710c621744158887078e52cc09381531bde013c8f08076878f356c7e68f4b1d5609f44cb88631186039c16080b701c600fc0218e411f7e400c7e3946b1ab609f44cb885d110e2184454885b07ba23b42128eeb1bde0be413e89dd071a3e541ae81bd078d51461eb8f7aa7133d2c9b48f1aa66b0ad478d93031f7e4cd49acc6fb1f9d4cd6169933508d252449348a6510ba144c9c45335806e479c136826f0146016c77551e7a4d2216c1ee904d2a820a547758def05124ee27eec46904fa009c37d86831f9e2acc15a8f1b05a64cd418d800526b12b4642d8005056a41345698f1a916f09b401b815728a23c6c34681570916311429693b900b61c0c26e8def1dd63f3c4da88b727c52ade7ee803728a23c6c7e38f4b1f9a4c0c1458fbf094e1c3c4e894af0a1a2adc3788ad09fbb122c0ab8fcd0a5a1374a478def051631f46228703055a016c7e791e71fb9311601b8157188952de7a593031f7e00d4a5b54c3894e2992a5bc13723294ca682994531f7e00a4994900290e323b443893e2884b04cc21254b39e963f1c0a58320a95f0b441668def1dd60a1452054698046411441594690191486e7a58dbb1f8e12a40a2802f131a0344308882f209a552c9938f1aa08711a431c898d09163f1a4c6c02f028a12a490d80d08dff1bfc7e7483788d2356c09e90431f9a193c0178fc709520344419882f2082413421c86110c7a3f449938f1b0d2e0abc36786710d0626343aa8836a64f02bc99382991dd60b2c1688665050e41cc6f75043805e12b451a904301a152960aa80a2a88f00bca23882f209a1becaa58fcf293b3c6c0578ad2a9273aac10e949184f63e52a23c145288e0342a40cfcd0c723d2c017948f1bde5204455548f8076015c14580a2a5c336ec0118f4b027a3aac13e864125c20342a44cfc7004604f431c84ad01a2520641c83df02ce51ae3818fcea8d300148ef54499f8e3f342539448a8b719348f1545388de5126aec8fbea88f12ac2548fcd2baa3efaa1ec2811f2950ee0a38f4aa0ab41540645439818a3f3416484ad27354f8625593e0a7cb3f3c1808deea7c304fc4e3539ba0a63efa7eeceeb0d163f7232ecb2915fe092c56440558cba015412852c5a01a306a906cb4316aa10bc59b51e596c2102459451e1837e3e528e0c4210dde48328dfc03728c946f60778a74a26f020453d5119937628940398a0e912f051409c814b1bde225c6dd50e9a0aa2b4a5d8cbb1153d432654883bb15353e265158727145d2116083909c8f1709dc732467da752487a2edc40723e513c688c87f0894b3a941a28f74858705b4972407180e2081c161439f853a0c44624830a858701c42af8a2d073e129487482c2894b4324161439f80e211145ae42c396c22c4c0f78b5f073e2ca40d582c316aa48dc4e5858b28710b0e5af84a516c22c4c2228b5d073e2ca45c3873d035626940f789cb22fe2524a8982a101a619bc16144a596be11145ae8b6116260e7c59489a50f2e4e6a1cfc7a10bde074c2ff81ef034610243b690e509e2272c4a9895512b221246b288cb217e2154a1b81f901da0e7c0f680c5226e2cdc2c78b43094a12b40af815911ea148c035855508e62d321cfc35506c20e7a2c7c0dd29c911160f785da87fb14c42224175879a0f4c1d640719626157c2c7878b154a01c40ba8b6116aa21148748b5c82eb18140db85310be605d41df83c3076a2b245ae8b290b3e3bcc98e87490eea06cc9628685075e19f41fe83ac82eb358c0ba43fd8f8a44d4848417596c205d459483fd2aea38bc57f84071f120ff40ee87ad0be614c430289a5283e549c2a483e91c5633448bbc523214d01c68de878a80df01bc4e6807513e101be038806f158124de80d93e4908b1da48f0458f8f1606dc2af91bf16be2a945b0858f239224dc8b98aff080e47cc4aa90bf127a540a2c7c58f16862c4c5af8b61166e084c4fc89370b3205d43d089a522e62bfc20395fb23e62d344aa8109108a46748f281b1035a01ac9f0458f96c219fc3648b1316be1e842c78b550be2269459b821313f203742948e2b0bae45dc26b8449169a12448d184571ac62ca43b691731ff2467457f840301da50ea8dfc78b16be2c4c5b091c116b945163bc833b22b91e2e3c591bf0abe4324874cb1316aa05ec1fe87ad0d8e20446ea8fcd0c2a39045a18747174249c47df842f094e12b459b8fc71b7614ac8a250c9934a431a3c5ca2d237e157c5528b5d16c21da4589878b16aa4a5449bcd6316511e2e6b18b6116262d7459483b72aea2bfc20381dd0c0a1eb45f785f307fa069c4d2941f0e424b7c8ce878b166e43a424c81872a4e432406083e88f17069c8ce85f325be16840ee8769134a11a42cb878b126e423c3f886db169a11d452bd0c9030e295aa05c6db0a0e03bca05543b8db643728dfd1bf0abd21461e08850a37f46fc55296011459) (ReplayFast.packedGroup 6 0xb4067448d85122c1c01b80b32772406423f848d0b0a1adc3bc91008897015437f8055089601fc2638dbb09823efc0178f4b0946033c1238f1a819f02bc87480ce8897015403f84c71b7613047df802f1e96128ca498863208a112a1e3c2892ac102e682280cc80ab0154074807f0c9231f414580b9058a0f1c32f87030d3a135421393172aa618d439e859f17850f1e7e7870f1e9602e46dd80e900aa0a2c01d807f09160f1c775865908ee37bc0968399265911de02b94a4878f122c02d8529014502e6074805518fa0a2c324803b1e9601fc6608cc501ba0e5477580b9073309d47ca40b99e9603a402a80b90e063f1c63e828b00fe03740a689bc817301540748c7d055a0a2c7e6870f1f9e3c6c074807f0946122c26193b91f7e37bc31c8295205202e21cac05b055e199458384530146027c23f848d035616143bc8c1880ab3f347a5807f1d5618ec25180551dd609bc1ca8f1b0d1a0b343568919123a413481a8a37000627621cbc13905ae4cb418d892326550e5603f8f4b01d20c062518f9504de18ec18089d9043a08ac0188fbf06be390424393151fa10c0631d885b10ca0f743ed83df26561ab418b861b1f6e0f5c7bd8345212501567e68f4b1d5618ec074807f09461994144845300aa290417d8def1e361a3481589b480ab1c3c7e68eab00aa36ec1648301072a3baa180c02d1e9618ec074807f094609bc4ec885b10c62194826904507be586c180439581d23aac7a5828929222aca180c8ab18824f9478d405581d201fc25184c31f7e3aac01a8fcd1e9618ec1578eeb04de2764532843d10b621942c583dd07be31047e780551e360b341e340558a0201ac65f8cc3060237bc16b80531b160154126865b08ee231c4788399072e51447db42af80b60a2462240e9872a01fc0748f4b1ab61c2425c8dbb0046128c7e3814b01a220cc435882f209a1bec6dd8d5b1e963f3c4768eeb293a3f3c7a58d5b1f8e052c15782a91bde057481084df13c512e615d855e872b03a46ad8f4b00fe128c7e684b91b76008c09e80d1106620e443583df106e13543878dbb004601fc251813d01a220e41ef882f106621ac822888b209a225c78d88371f8e330466283951dd609dcb0e43958caa109c34e865f0c6a012417d828714d25514838901920b2487c1ca879914c1225e3469326906f128ca3584c9988223b431c86371dd63efc7e88665050e0124240953d28961d4456f44b98abe01fc06e89c32876356a1e3d55d10b507ce2618fbf0c72128c620891907ba41344768eeb050e329c1568f1b05a6244a074cd5b1e9601fc2518eab004e09f407481f31b764b8409e8fbf01a2132425c904511164d6409e93391e363304662831b05ba0f6c7db41f39e963aac13e84a3098e13347e38fbf08de2992074cf4b1f9a3aac31d8d5b004e09f40748fc702964652074cd5b00fe128c7a58fcd1d5618ec013827d13b221941ef80b98e061ab43458fce80ff02e47a5807f078e31f498182bb1f7e36ec4df8fc7243611a4a2340b99e9601fc4df8fc7017236ec45b8eab005a225c25480d1106640d4a4940b980fe389c4df8fc71d563d2c1e38a79017203a403f809b1bde0f1c37d911d1f9e137ca488a4881d301fc7138def006e3d2c4df8fc7112e0f1c53c86fb1f9e137c0748bf727922a0c54240e99d563d2c15a9491271102e699a80e680ff26fc7e38f4b01d2356c03f80b91b76231441b81f31f7d03a66ad807f017236ec7a5813d00460f1c15780e91e3620bc057904d15a64d62462d0531f7e18fe254846f150103a615780c9015e3c6a05cc07f1e96356c1e391e9057601043508f1b235a37bc05c8fc70df60a1c7e78eeb0d1e137c43840b9817201fc1e382bb0a56039a05ccf4b00fe47a478d83c7057601048d68def05a203a405c80e71ab629e43848fc728a62a0452d9017150501fe6ad88c5138a3d2c2348eab04fa009c5288fbf00fe4cfc114863f1fa206044c6407f824e218c41591e100fd2946093827d1393464c10e49c5918a356c4df8fc7138a36ec0938f4b1d5609f4528946913912946093827d004e29e428780d1208a27264458320938b26fc7e38d5b28a63d2c75588c5024e0f1c37d8fcf078e516c7df827d14a208745688c66937f1c241e3498d9c820d747ca48c59ab63d2c755827d118a36ec09e89bd0d0629e44e383c7138a143c3848fc6918b3aac7a58d5b078e23143848fc7112e3f72462cf4b1ab60f1c3848fc7112e514c4e248c3895a3efc454c48120a50f1e1e38dbb1f9a29e47a588c31f8e12ac4bd8a530e1e304c16282c90d3a192431a88a926060a2ca898fbf0c72263482185090d0e2a149ee873f14c122a61e38dbb1f9a3d2c4618fc70956294c16486490e1e22a40938d5b02ba008c46280d11dd620cc13b9041148e400c11a8683089e3efa461c3c71b763f344df8d5b11864cdc7df89c1895a29ca461c9bf1ab60f1c6dd8fcd0592230a4dfc50111520f1c7a589bf0a560f1c6dd8fcd29124e6a4dfcdbb0046049c7e68f4b1d5618ec13e919491533d2c1e38dbb1f9a22a47e388970956271a454c8a91ab63d2c1e38dbb1f9a26fc16493371f7e410ca4049bf9152356c1e38dbb1f9a230e52984ad116f4c0c7df48a9878e36ec7e68f4b027a4f844e389bf1f8e12b4a1c84811f7d0f1e7e68f4b078e389c6f788b7024e))) (q (ReplayFast.packedGroup 6 0x369c6a093eb027a271a1b7c05506de261c34f87f70ade160c0e78a051386086453c49c5826604f46b841b9827a355a04fc09f0372027c003828b23de122c387405d8146029c2d3805c813f271400391e9000e01043878153013e2a0ca3c8ca715a2296c1878a3e95a31c3c9ca852b000e192402a86650d0e55ec55bd56f150b29e453e880514fd2a0e04f8287061e2962540cb5f16c62d6459d8b5111a62d1a52dca5b1a46299613a8d4094b709dc529c2811da129463bb87f6949332f4659853b17d9291e6958d571a460b3418c8889110a21ac4f1d04d2a8127666ab8d411a460c9469d49c5800e010407180b312ca270a4dfc9fd13f620244fc49bd9aaa1ef46ac497fa7622c0a4b2c1472c2923167da87bd1f6522de6958d55136a33e204fcc5905a60b446f54007800e22dc73a88c5013e231e76082711e69231646283f10373055c387409f918a016c46383f1006e22dc6348c6b000e09b443680b7013e028c2d28519003a007c0d2888f08a60be417b81b8918f1c3c462886d07e202dc4b248c5916e34c445b8e75000e09fc79a41b99ba63cfc10181b8916f001c1f888c7118a25fc4de870f07e2128c26188b71d4a3a9c6e58ea1131a18e44df8c40916f09bc7738ee51b9e263445b89bf87be04dc446831c937b0abc387497f918a157c1f888c701be0374003826d10da02dc02b93b90a320074511959b0239231e462886d07e202dc4b2870e918b001c4628d1b05023a42462c00704fa20ae13d8d40837307dc51d40078e1e0fc400381b91a6200dc7a28f470d1639d443680b702ae038c25bc63b0946130c35692a91e810d460a68fc083731c3c00383f10372128c261882b1d4e355c7de855f14ca11a425b83511bd512de02a81d987e212dc436851b03b120ae1f881b9098a12dc26184a310da231c0dc8055000e128c1f884c3137a157c25b886d0a36149415781d9131a23144bf88b710ea246410e83dd26f637920ecc01d01ba037c05b882b26aa015c9dc811d003e288c33986810cf607649eb91cf130d26f66aa8d51255222da0dcc00710da0fc405b81b91aae259601b815701c50d468c382af1f7a3b9c10e82d710ba221c09b831a8373015400383f10372049c0a9815719f2346c6aa82df0d1618ec49991950f7a00d40188d591aa2060468541b9800e21b41f880b701c6008401f80370086346c68591f510c22174421888712ca353c1eb8d3b06a206e4a97498d85b20b7c6e7497f9bd23eec9bd90850439231677088c51b9d244e8c382af1aa233e4462c21d05be21d2415d21d1725001e387882b000e3d1c2518e751e8a1a2c462490b88523912462c63b2676265a415c00709460fc426184b7098a20ac43688c5118f303c6068ea51d421a2c31c86ad07be22344b283db1d3d2316436802723ea219442e83df110e259445b8cb719720f6c7d948b78c763102438c469089d20de17c94c490573f2445b8ea686fb009c1be47e99f823a940a5802700f611a423795d91f75001e1f880070e1d1e8e0a581331bcd001e00387a31e8e3d1473a863b049221b49008f350fb70e4489d83d71e551e8e00386ffa30e186a32dc68b10e1186e30d8fc91d4a23b4013908523e9186e45b8ea708fb23b416c9082852306f4a97411ba2b2242a003c55f023623141488007148d0a467608e5b1dca3b9c6e7899705221092003d18700aa21b400382f7106e013437f8641043a21941ef87db08fa19147a38f3f0fd226243798ace809b37946e98deb1bc608741488964800f001c73a8ea71b960b7c51f400780aa461c37f8641043a21941ef80070c8a01343ed847d9e8a3d1c7a4868b0f7a1aaa026cde90f461ef46f640078cca099c02691870dfe186c10e885d110e01940338a6910da001c23e461b843a218c41580270cb5001e0038469085e1a1c3ba81310c3627dc6358c69141111f6332826700ca29a45e78bcd1ba637ac6f487a312ca1ef46f18ded07ae0e9c91a847d0f321a1a462c86d2ac2231208dc11b118b3b0472d8ee5116f265c42e8887028e0c8208dd1870236225e22588368cb7049c32d48379cea3a847538e911b9604cc0148425009e2224419c82926e5112e22586fe8fb704cc30d47a39bd640dc6f446ff804e3eec7a08de50c76133a225c21d10c620ac32080270896013c098865b80ee186c0df8f348c37190401391948897009c22544cf8266465225ecf471e7e1fa41788b048897374c1bec14723290dbe296898727da488208dc67b0d0219cc02a886d016e0be40a9806113ba046c42f82a3228a18d49e3897e862711a48208829146a477c7df84811f8d05260a4937280ff22fc21c405580fe1bec02a40e98cbe0a241b740cf899e12f41ed925501722f1418940b98c86495402d8b07078e0df203fcfcf019e112c7e3805501d23d2c03f84a32a9631f478d82bb0d1e36ec9938145015e02e443e40cf9d56112c7e38f4b1f9e033c6f781390c364e8c775461b9d56033c02a864301d21994583828908a603a402d8fcf1e9637bc16f844b1f8e04e4614807f09460df46dd80ad019a4114445831c86fb00dc39b87a2819f112c7e38f4b1f9e0154074807f0946033c775826f05b20df46dd84cd091a3efc78d8a6508d2479a1bec02d028a0df4068448d856a157a067c44b18523f3c02a80e91e9601fc2518cc1198a0f1c78d848d1b76) (q (ReplayFast.packedGroup 6 0x321c62fc51518bd321e599850d166d274669589d11aad30066438acc972318843b04a6f949a3a0c1a38df4949b0d141ae8e22942719fc5f080a6941748e46004a0995720efc517412b825604ec67c46eb85de3f043758db685e33a9c6e582f11d3d0ba66958d5705d233e24e8c2e51a4525f62988a0890834ee428f95388dd712a47dd43b9930e296c33b867f089e0bbea5484ab094e36ca171c2e31dce3aec1748dce85c70bbc17182e51bd50bbe78c82ef1ba101563d492390d31001e4208055000e0ee437586f10dde1b9400e8cb115090ee66f28a591082001c37386e100aa1bb400e8cb10ee227446348f4518d619dc381867f244e24ec4be83b90306390482884d519a10ee637386ed003a19dc85b893b0d021b84685881f1e92472c4a287bd1416293453783b91e6925f637386ed003a19dc85b86810ee21b844368e751cae284c9048f2b0e9e2e4479a8ec1068a25f26f2c841000e01544bc8a851bc718543a5865f0d0237946f148c787223caa420c9d11e8a01540038bc9124e1b8437786ed0dce1854a4b801d22de1d545398fb51486231ca4691f11081231e73a885f1722231a7dacbc9124e1bb400e916f0e422f2449394970dda1b443418fb490cb3d141f88e7528be18ec7a0821d10ca0f7c35984a70e063d0a79fc1351ba5395e1eb886c9bc73cfc30a4c0d8036394c07149d1981a274491c861500aa001c3778c050e762f22606cc0d000e197c4e88de31cae3f7480bc6150e96197c40f9479030600446f24fdd93a2001c43689791bc9395e381865f0c2a01545e486e1292e1bb472b8a4314f229ec5398a750eaa141453383c11f19378e4e886150e42001c36886810d06378ca4b87a70dda1f7c2f98fb594e229ec5398a77256e29d26f1c6811bc53dee3a5944a9e7f21b48ba95da9bcb1a746584c0d800e1c0c4e892390cbe27ac3408de30dc21bb473d89c3181a21b40c1828b00822b44059811a981b48e432f90df181a2b4414583f1016e00dc08d4de39792015260cc703103e30624e8c00713a21bbc54280549833544c0ae49d19bc637944e8800700aa2a1460c8e459cae1bb43b886030cee19fc49d87f30a6a3cfc72090511c893cfe72b86e712761b840c18d0b27f6207a722ccc329d633462fb8cd09c831cf445a4c199bca01545428e57000e27441ecc86d07e248cc61586ed0182474c1ec87b30dce1b84301867712763064220873d0bed37b6902896e9bcb378c0038055150a1bbc4f54de38d0227424e2cbed13890f8e31c83e293d729645218315138527a677184a71dc1279e4f589e9100a279a6acca89085e323a6a7cb4d1a772d4c4028b509a171d3ca464cc58b5e323c54485112451330e156923298cf468c10245af8b5e27f262cd2a313493066376801d0dce1b8486f8a130fe52a1e5439550981f1c0c0b14c0da3ae04825f8cbf11ba20b346e74bf185a22fc25fbccf905a234aa5f6c14b027a36d25e1c65f0c921a1a568c7a31aa604e467c4ab78d3a19a49c94a87937e0c545e7497b807649e2420cf41095a3662068d019075d027e25684ab1e8222a47a1400780aa001c387864901a219bc04f851b003a55bc5e1409f80aa001c04f80d11e8a1c3c34088a91e8219bc4208d99030612b44bd956f150e18543a58cb105464312420c055000e03443408041103e329c9f48ab70523006c9ca80e281a303445f6809f14e61c3c7a2800700aa0a444938d99108212b42408f409083192402a916b15a10a4604f8f3517da1c3c7a28f47000e010440f91e9230e0d0477d8f410c7227443dc86151ffa4c345228919123a385c795904d108200cc14a82911ba6389c6984bed813e001c34182871d820a2c698826d1e8e3d148298f4117da27046cc4bed80aa47a477d94090fca2f225e7cac9159a20245654bc58f0a1ef45b14b93a78e269204fc055013e1c3c003851b003a2e4cab786490cde2f0e75f8a8489b3010402484d89727027c068c055124e525c5e440cd819a000c0684adf8aea173c3fb4a8b9b720b646ca441d883a517241bc0bb106d027e02a8007013e0a2c387803b091611dc3d8951318fa2a2c003828b0e1e122c56f4a8baade4fa45424a89a7fa2cda543ca89150e201454549db80122ed204fc09f0e1e14ac291939513b601545c9956f150a18543a4872113ad2e4e0038adf8c9201548b589d115a345945e44a839f7a35446f282772685296e5a38b49100a2d0a4edc68313b526364c68ee705ae37aa4edc6810e1e19cc04f8523272a001c32489d10c2a45643ef87210be6275e5398a7114ea1e4453b49d180aa249e53d8a79101229f232dc65b19da35546ab8d511a461a2c31c93e3124e059a49ac9d713b6201c4ea409f93a219fc04f436f9dd23b8429d8e02813f001c829836f013e060c52d90531269296e52d8ced1aaa354425689f293a30dbc003809f03061c3c4e88481138624d634f9561028e24d252dc9cd13e60a049f549d18c92414c3438665126a051c4e882811399274676893eb04ee274249acced1aaa348c6a08d5104ea24d21b7c68106dd271e6768d55095a35424e2cced028a02aa32dc13d1b7236dc32d8d948d3f2714676812d19f10dbe02a809f000e1a0c829869f0ce61c3c324818314e629c44bc89c314f61e141b791590fbe17cc53b842f249204f46d9436f8d0619cc324836e8d3f) (ReplayFast.packedGroup 6 0x3b941b78e5a85c7197c381861524721a1c37f82e30e26523417646ff93aa258c49a8fb523764d4a32bc70f00b2262432b867f04f309e478c4657813e3b04772805905c62f3c63686570c2a395c2c1877d1da24c348098a1a813f016404f86ff0f27186c1ecc9891bc630043778e4507b11cce4ea89cf131e142437689d28dff027c177c67f00b21c3c37f939504f314a4291956f15822b0c5628c010c2a1d243908791158d027e37f82790c92027c607873285db2f3c1768615227647741778ac28e670164387852b22d6195e5e7916518d9027e37f809f04f2192402c881f0e26049c6538321111221ac15686490e1e1ccc295815300a21a1c5f8865704a11ce60a389cc8e67329c1568a46813f1bfc69880511e8a09e402c8f35013e1c0c5e18f4308d21ccc0c18d990956477c412882707ba243c99587db27091cce3248059103e1c4e5e78c6d0c2a1d0c805409f9e8a016438785290a461c4c6cc809f15851c4e7a38659024e054c8f48dd31df60c3c8cb884c8dff016430dcee7000d168e1f886ff0e1d10de17182ec884f48e46068ebe87733d1431d8f470e1e054c6e995fd26f509e602c83b904f20bb65648989179e31b491c94970f4e2b0c6998687237614ac56285051f8109e602c8279077235541f8886d016e2f3c63689cd292e052c0718fc10e060bb21dcc05905c609e21b7c02723150bb61f880430c350b8e1f8886d016e03140038ac913122f3c6368acb0c2a48e4a4b886f0f4e1fcc2c9872115862b1c699868723762b14282920b0c7210dc1719093139a14ac06c870f05fe4ae2171c0e3024e14ac8ca8ea284f30fc47a28007159226245e78c6d0c2a48e4a4b886f0f4e2b0ca2f8d331e821a1c2538f430a563a9a02ec7930f32458c02e41bb84f20b8a02cc2ed00b206ec9048c7d2a26192401d8ec11dca0dbc0c18d950e261c3c771869d095640a433f8f7b077253ac21385a324c50ee65988b4307721424a804713824e055438195931b9e263477080ad063a00bc256932e86df055c06e8ee32606182c4f48b4285db06ec171cec114a6348a0e2d2b90dde261a0ddc27900b235c40dd82751d223e3c63e803b05da07147bd867f0076544c63e86491f1e32741718f930f7a26a41b785a315b2414cac9879d0be22b8c52a870e86df53ac9f58b4685c71cfc3a893171d924fac17141c5807640a40e285292b2638bc9f5930d0c2a4312176c127055a05447848bf11bb6312c4da41c5800e07946d341bb9ae239d4a89864900763cd47a281bb1ef60bb47a487bd16be26a40e281831b320dbca7585290b461c3c34e926286df027c5a342ed8cfe544c63e873f0ea24c5c7648f41241a07146cc809f05c7296c4cd893a838b055c3058f4283773d140dd8e17261a3d2430a8bc4837731f43248f45038a03740ab930318263d0c0dd8f410d0e129c04c8a26838b001c0f28d9880ff085464f4059a40201641768d23007630dc61a8ee51da21924a89834100fe1e0c33f80a70146017485280170f2642ec98b8ee90d121ef431b86ab123a24c439987390e260dbc1ba8eca80ff480402c8ed105da348c772807f1c064c3430a8bc51dd101fe63e86491dca071415682e31d76304c34695530d0e3b844f484690c7201fa0e2c1c5000d0bb602c8a531d8107160f28d9480ff00cc03f86ac80b3480402c827900763dec0e282ed04ea00eca89867f014e028c2d3801700ae369c4a88ddb025a16ba176c18304f231a4635803b0c9231f433f80a300ba005c15190ba838b0164900827900763dec176803b194e192440f867f055a4ee405380a317e2169c00b8951038a498a492c21713f90bb66348c6b0076329c324867f055a4ee4051805d2bc2005c3b890bb038b25fc372830e80b348040038279124a40a482b82750076192463e951309160bb405380a30d0e01646d38c9b0cc207140f28e2ea0af09e481480071b3231a4635803b0c92122c05380a30d0e016433081c523b140a60c18c130e1e554c34e95130dd61354862899b0eaa1852492d20104f22494171cca70e0631141568bdf05c640a2492c27918261c3caa98bc3124a09d48f38f8c924b329c1568469103e00ec7a28f431e823bec31c84a70d1a1ab448c891d209a410449284391ba600cc05994651c2e061498690570c2a39ec62c4a659e8a34c47a18d99027e12ac4df913b13e509e65328d3104f23cd2532c27714c9480690092099d82396c13d8ed0a40335c473a82751d2147d62e29604a3cf182c0a689f89ae309c41378f34825704ac6b8813119d93dee7bd861485c700ec381848b08ee0b8a8f0c2791f1d4776838875723e1168e2cf85a320a11cd62e18734a35b170c8ee5193838e25ba8b7cb2d10122caa571c5c515c544ee83a85d3142943a60d38204a18b2d1c5a188091689424e10b8ac8a0b73654691813f1dc5410e5a48b43100e2d1281bc9fb13fe201c4fc502b8c0600ec33f805ca05329647f1caff042e27927eec6150e96576a7e2c67f15113f0e25d905a9f6b3afc83a85f50c4a4bec2e993ee9e571eac3514f1994863b9e5648ea7842e273274fd2830f4e45942e086a321bd395e8b2923922d5388e42f92f09beb3f8c64d4deb9dc63c541728fc29bcb0d7c7e2492d925a558c768492d9bca09cc4968e909bcb346c1388d40944701845114dd1892a4cf26d9c9bf190f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222443588ed049a3f3c1c98cc305fe3eda0dfc2d70c760c644448887206a21ac487933f043a362c6ad8fbf2656128c98140c181821a0400140c1800606fc060828b07e103060df803701823b94760800304da0a2c33d86831cb618ec2af81c5024e03748ca844f006a3b820e2c0c1000606fc145855f10da02dc3418673006e3b9407183d9096e4fb44c38703255636cc77141bf8182348c7728ec1000609b40df83f11b2a04f401186831da2157c19082331112221c4148831121e07141f180cb0f721ef400290c5137e3ba403b94eb0d9606f470141c5894612b48298ee0837f000c341867b0ce603046918ec1051a01040e280b3037e3b8c38181530732038c28d8313003a261c3d98656837f02cc768814b069a06fc3058b3716ba28b4237878523fa3b8498a8ee8869b0e5c07141c581823b94760800304da373c1a688c11d7602dc8f482ad03890f8e35786110d6501562f980550fbd0e6605b82ad20790c4e7298ebe85c7509c3fb414985c6038618996168183000c34080e107e2000c145814901c253dc07083f1000619ec0a48683024e060c136905302c61c0c291939501820e641f1855f064222244358829084e168c4c3955105fa1fca213c2d91aae3e447de81bf00a200a403b43e3800603840a4868307e2414c0b18703272a0e640c185230182049c1368a83131a0c7c444886b07c6157c2d190c5138e12b421345a384da1ee430a93db14164e9c5f78fff13b2014447685a31f91109e4768fc887c733b44768db887330fc47a28f351b323d0425690c520861854505886f293e3ffc4638b22872f27e44df89fb100e525c4ff42e393f206e610a89ba829303841f880030ce619ec34086830516157c11a81490e060e5c28d801d1d7e261c4df94270fee437c35e955105c62a2c16c81b885c70b8c698439781c2000c340868307e20a2c2af823502921c0c11990530a5a13741cb865b12d627e44df89fb13e6201c50593eb13fe527c5b843979e8a34c47a08d99095a04ec4f9414987e229944e289bf0c2a44ec8cc86eb13e5038600180e10d06157c06e839720a60ab4093826d0d020a2c1cc870307c60c84444888710d64104414890f084e01443078f8f1f823eec01481488c1f014430782cd0dfe1ee42d1460f9e26400c78a45a384a2183c30b8932884f35546958d5101561a3431c84a70d590f8e7a28d311e863d0430583e28733000c34180c50e1e4e540a9852306de0c3caa88af926c62c0457f8af715f621bc4698afc872f03842af80dd00061a0c093826d2bb20e5c0a8815307720c844449035208220a402c80510fd2265c75190031d410e5e070855f01ba000c340886d01a62f9c1cb8097255e055c387869d073237b44c343998ce619ec31a8615141643f43aa8719032e46344b743978d065764093826d07321c0c1dc8321111240d4414805900a21fa44cb8dcb1d463a84253839680b3016468d43b99e8a39d46988f431e8211bca6143998e1e0ee42d183991a350ee673a83b91a610716294907f038a1c3a0ecd20513950386001826d0ce619ec340868303b20a2c02080e1055a186c1a680b301c6109c9f68987284e4aac6d986570e061bbc78a8f43059a554232bc7f72602437a1a6c0030082038411982ad0d061a0433d867306de195c1a686ff930e1bbcaa8434d8e0601040038615084e303439092c101c61f7c00c85f303363ffc3b08715069a359c7f1434d962a4d8c821834d0de21e8c4fa89f10f2227da32bc30f0f62554474f93628c3734c46aa8d2b059a0c644448885110e21ac826890f116e28dc059800501c6094423bc4a326550386340867301ce4ffc0708427016e261c1b7949b2aa1076600186830d0219cc136886d016e11dc0358037250e0f6407093ed130e4aac6d9861b0e1e076425b8de91e8a4ad47e4461b930e1c0c3778f432aa254e416b8de6896f000c34093ed130e509c035886d0d0619ec136870f03b21fdc86f8689053e55444c684b7132111de1468002886f3cfc7a143998e06461c6ab8d5105b221d410e431392ca04c46e942ef8f4e4a2a04fd095239101eead2885b132d016610e8d508007016477580031e963f3433f83991566027c6ad807b0e063f1c17782c91b760b1401d951309560e5c6f78057017602940519243131243aa177cfc71e963f349dc8def072e128ca24409f8cfe0e6423e8fcf0e063f1c0a583211112221c81a886b2082243c4cb90031d563efc829905120e2128c3a8916926560dd4b08938480073d2c7e68007013e2acc0018d5b00f6197c38195531f8e3efc25383971bde0bbc5e1861b1c56026456a821514210bbe5598fcd1d560b24a618469277101ee7a58ab30e1e3f3c24592b51bde11dc9dc803b0591000e559805108fa3f3c3818fc702960c844448885206a20a482689971d562f0c234831300f636ec00182ad1e360b3451b409f87323d2a02cc09f00b21e4c177436f97e25782177c2ef013d09e633f898904f10bb601d944a813f027c02c836f05da1c0c73d86e10cbe001c5e787b90c2a525c47487551dce544c21b886487b30fc44368037084e4b4a1b7c09f00b21c3c24582ed1cae2f3a176c05918d90b8e09d8d98813f0b8c02c8657013e1c0c7718d231d82052c17690170cfe0f6439942e380b2027c6918ee51d82195c3818ee302960b8c5e742ed9d82) (ReplayFast.packedGroup 6 0x3841368eab0c76000c144837d1ab50386003807500063aac7e6863b1e9603a42af80e1059103a63348a4105f637bc2298d5b04fa009c26740e19f9a3d2c31d80e10e1e55848c382af1bde3efc6ad813311290386a488f4a80eb000c03a828710d901d60038f1b1f9a000c7a58075148237bc16889b5209a221418e8139037d01d643680070abe0b1478d8f95000e3f3c0208f4b1f9a000c38782af1ab60a040f988c126a24b546f740678e2a50ba02cc66b2a3901565208e2302ba148c55b40078006001c38180670d021a0c33d828900aa0c040b080070e06019c34086830cf60154001830103b10156001828710da0bec1f888910d3a0a241368669156e261c5c9861500aa49b40e286350e3251f42e0871107724cf4135838d228a01d4093941d064205944449035112601641968e83132e3dd203ac003062620dc0704067800e1c0c0018a4100ce060c1f882fb01d21a743248e2302ba04ac1898a0680cf000c0038a410e0619a403a86ef0dc239ec9d68a691c46002c033881510da51e432490b72016472c29a8d0b04a22f0a03ac0070e06000c334839700ea0bec9c1869d25e22adc9d68a07267a005c0328a8d0a6a1de42e0921f24da01e63cc898680eb000c0038a410e0619a403a845302c2000c03a93ad002e004c003866908a621b4020839714821c0c08d8987180216bc33f8ad1151201cc698407590da207c9d98ca700820e5c001800714821c0c16586e5180a1bc429a86330292049c06e81af130e300452d867f2176478c544941300ea016c5838d7d268206ac3044075852201d41408078835f1d0c30a41498a6a207c9d9804100060c4c1ca804d95a210dc698400780061c3c332800703060fc414386492ac205243d881af0a5614a434388a904f2080402693ad14d2002ca3c8f7b268a296c6ac93eb138e0a047a0404d80060fc414386650c921a1c0c1804d151207fc52d4201850e19943248687160e544c6be90a107022e1a0ffc0030cca060c1f88287009a271c03a8c9f0b4e0a6c32482870486002c0228b9d17c906be001818307e20a1cab0866503ea04ac2d79037035e3dec00593ac83eb0a1c245803b286106be2d79037009b3f7414f8cb0800f000c387918703ea001c294815323d201341368897055e34c468d89131aad01360268003035e217c53441af800e4e543878003009a56342958e57179e07d40a486450a5247a40a98523055e031417b91c10ffa1fec2b785c30eb62a044de88c5035e1ef44b981f71bd106be7a4827d1d5101360fa870f000e14a48f481530a56148c9ca80b700060abc332824d0d02261c821861527b649b439085bd0b7e17cc1a6820126c607fc02683d705d21f142d481af162a3a2c36d8b4f100e2d32174c2ff247d0136136870f055e461c178804d089612f416f8d5683ff316c20682e904d6119c0ff4201a3d202dc17b820125860ba21a6cb53167a1e445ad42e9881a0882126c3970e1e001c0a985290a564e5400182af0cca1a1c13c824d275a29a4033806518b61dd48bf82e9151225fc64f80751a62355c16f8cf885d318549d389e124d90936001870f072e1994003852b0d0e0abc1269511058109360fa80030e1e001c29491e917ca4b0c62d400783ea000c38782af0732001c12682e905f2217ca4342e9800609340fa83990e1e0abc33d8681000e02dc3d894270fe6527c17b923f001603841a6424d800e07d4001870f055e55843d8958d029248e407089be829355843d88665216e1fcca4f82f714d1001e0fa8399016e000c38782af0cca001c1cb824d0d021a0c2af898717264f6c9d3926d038a046c2df85c10be614b401f814905f220dca4384ed03ff06cc0ff81c7074e4f620a4c4ff21ea0522126c39703ea000c332870f049a0ba41c98f7127590e5e91c8677130d0e4e0fa80030e1e0934ab087b1055e199417480e7053e18d407083138b5e27e44ff86150e760e4a174c3130a4a30041ec85ae849b55841cc82af1a62346c6ab882b122507d6001870f055e1994436828700821924a3c934f276607d409393950a56054c343956f049a09e454482e9193e01d46988bf705210ba68bf85a7219611ea148cd31189622da0fac00310da0a1c020864905d20e5c214801d03ea0a421cbc665216e195ca4f8f7117c90ba643686490082000c143870f055e199421393ad20e6004c00b8f71072e046c292897f18022a2403982e8884f000c4368287008251e43328649084e314c03080b301c60c4c5c1898718b204743ba90191285109e001886d0c921c3c15786650f6203841cb43d980e62a221cbc5af13f227fc1268393900e27ea180c85f09b50bfe032954e858345fc4b742519d0225ba126d26d22b2483c658423380ba2e1a0e2c5f524d903064df8053aade16ba001c0c1000609b47a580531b76157c164828b1ab604f40e28889064107160608f4b1dd6014c6dd800304da157c164828b1ab6008c09e805110663e52029c0c100063bac0e2828b1ab63f347a580531bde09b43418233055a0e6499881530e1d08ce0288f4b1f9a3c6c166847d06323f3c44488870e0621ac4878fc704a2052c23b9328838b3f347758f4b00a637bc1368eab0abe0b040e28d5b0602389a0e2c63b004e11f48ca8fcf029606fe3818fc680a709b402982d7037e3aac1458d5b1f2a23040998f1b063e)) (q (ReplayFast.packedGroup 6 0x316412e86c917d6296ca2d89871c823312067c987020e0b02008c053014e0be405c8a4100065674060825d083a00440678709037616ba067c0c100a6029c05c8a41083a0be4ace825d0022261c3ba810b01c219fc49790510abe3164067800281c3029c08580c100a602e4520841d05f2567412e8011130e1dd462c800325ce41c4067c6c917d6296c4c380030cfe390438481af03fe3ee2008c003019e00440f98b92819f02e400186c722a6572497340c1814e014c62880b980a6029c00181670d02030414280cf2b3a02e417180e1130e4fb49558e2681831a040b38053014e018400180c1038a033cace9473255a03844c386ed2bf248fa0e2c0c10d02059c05380530006033cace80b30236261c1008061038a136a067c2a90d8e1b0c4c38301019d0716abc86ed024906be6ac8a5a82cf029c029830706061a0400186430e1230a437981ae8293261c9f687f281830a1c02940b982a20a14ace40a780a603040538167275d029e05c805300061bec38487b1014e05240268b07083a06ba053c0030df61ec40b3864300a6199405c867f0182016c0538b0704f22e1c01d80372b3a1a5c17b86350e324932060c0b900061c2402686fb0f62046c06041678172014c00182890df61c2434087b1009a05264df81bf206d02e60e280b900a6000c384866502cd02e602980030e1202e4a50834c8173076491682f117ce000c0e281490d42014c33f824318020dcc12d8313017200dc18880a5074a42845c3931506fa157c36480d314b625246ac437d9f163d0413d8ea086e71c241a6cb0702c1090e33286c50d8e1ad468e915318b62a345f2416788a605820a4c1c500a6000c1a682f10f6207140298003029206fca50837302ce1fcc17b959d0486002c01d8269247a18a436741678c42193c134959d0026059a1b9c2f100a6000c36187b102921ae486f87f70cca42da0a4c55f00061b1c4c382f10f62014c92f867f0d92296c0e28c010d721b0c332870917d6057472093031ab205247c5827b1d4235f4a8985a724c50d36332870915c10cb60c4882086271c240b041ff83fe143c2828b32838b07142af4251a41a094417fcb3d100e2ce20e2c0030d721b0c36382f117ce071407342f18df6000a174caf928822bfa171c1512a710afe20c896e855f28b41de8b28852300ec0b14219a3ca2a9204fc219013d014e00186fb00a505260a48d9884a3410c2178e7124190936214842b1c15015632181c480a7000c2af86c300aa014c067c0cf049a25849f6424d8d2e09420b3d22d2139033e0df86c71296006c215890b05fa427202ac00300a6091c02a4075ac02272a02ac1d900aa000c029870902ce01d414882af019e0ad4364930314b65524254824c819f0a4400193ab0d2e190c3848c29217619bc1b9867f0d9e033c15f85a7184a43ac84e906523010abe33f8a890abe1b2452d85110b5d0a4600186970e1230a433786811a3a0abc14842bf82be25bc05d8844855f000c36286c717e61a5c5f088dd02be25bc05d940721390a460018697142509366cc8d9504de362202ac92d00aa000c02986810e12157c15a86c70376058c4c741678cfe000c384868118021b146cb8ac302ce52e45639229158106ee0dd824d1e862fb46a9424d827e051469841bb9b322fb46764055925a0a34636405380a606ec02a824d05224e54ab742918ee22b7c145902a849b014c0dd803b023601540018c59049a015c340867f0cde31f4a8980a517d6497c39f94e2843308648e442798d0219fc051424d86de0c3c4bf41bb8236015400180530c9e1a04384866f185245540dd8c0083e7193c3638681048505267a084a91e8503964ed8c6880ab000c029864f03b201549ca827880ab07cc12681d90fca000c0298055023626fc136828b0e1227140a4905a80ab193c02082bb00aa02cc9f680e50d6e07120f9c1d90f6207ca126c00300a60764126864f27da09e62af86b904a3437ca19424d8d6a1b1c971916480ab0104ae9405380a61a0402a805300060764100c6430006157c9ca86b9038907fe59b8503169907ce001836f061e06fcaa841d9800606be003898682933bec7a394091a610156029868100060154095c6c90abd015609580552b3a000c0a49551137e0dbc71381af13a21c240a58dea8257014c0958002838b437c17141498d8e4594a94913082575674187828d1c4e1b249ff40e181c2567202ac05300aa039e340898680ab039cace405380aa014c65d812b272a046c0a4416798da19fc5648ac30a1e2b02095c11b156a30045e7836f035e04ac6f588410e722742029c055000624b43848c2900a6046c0b3836f02a256720dfd13122c9014e00187091852015408d8167035e2a1c18a8052835f3b0477d82e51e8d059e4bf956f2aa1046e003800280ab000c02a811b272a001c0a4cc012ade2f3a08dc055061a046c600842126cd04ae9dd87af0a0230a449d411b80aa32ec073c00301c31b1436380e680eb3d0c81f8ee280ab157c15f892d061e000c3648e26800f1b1c2af400380060384143800300ea0384003805481d318e416f812d02ce248c18e40559e9603a43348a4105f60cac6618d5b0d3e0154a1e89cc81d33f347a58fcf0e1e55846f7855f05be0ab46dd812d063a2224443886b121e03a46ad84c90946230a074c48b040103860038fcd1e96) (q (ReplayFast.packedGroup 6 0x1fc2d381a70c0a178c8908d6308061b1429893bf13fa27944fa89ef0f4255f43b689f32b8e27c417786688d8b2bf4593899f1ede2d2a35ec07f2242358c35e89fd16062d4459692d11ede1adc5a346bd80fe44846b18589246e27b45788b0f16124b447b78b0d0d6f3adc2af427980fe1ad42d381a7214646748f5818b00ae09e235ac5a726de4442359c80b22791abe1249117086d1a8686089fa8857169427685250be210fc730842b09a653446ff92ea8b0316044fb46698a4a17c421f8e6108561cf49f74667831e1d44b0195bd20a60e2a32bc17f1d1916064f6837d13dd11b6587837d1649117681682c88893069c84f8605099e3ddc41d43018016005429e42ef8ee6117203fc07f0371090637486e3196101fe03f824110021772120c21500fe31e403f84190cce358c5108241145e0df4515876b0b2625c417781f30bc628a49e08a3107de1ca4a67928f0a0a43543528a270892036ca754241a01e01fe10a897100fe11b433690c714560bbc0cb8a1f0602358c5108a331002182c32b81ad143a28a420386db0482289c87986a084831eb42948dd510ee03747218681079209046fc446d842a06b403f8a3305de287c6b18a21145219a43b685e30db6101c7b795c70fe2289c4a98955201a23fc2c08a2f0b260df4576846d1455160636287ad12e220448638301108e4344515407f80fe08542c0469f820e105418845818cce358c5198a2114621604517869f035a28a234fc69f0d4319fc512469f9466358c510876d0bc6571c334c6571439199e1778215143d0376363852901ba1cd43b345818b26251a0d6c5230cce16040d6935c8ccf042484f92f488db1c8498744378eda101cadb42ef837208541774429900a2cba177c4291002157c0bf8971086e19b4517880918f228c451482ef0d8e2afc6b0886f144e1c843a1900b14561c3c2958791144910de214855f21ce55ec64f4429842a06e421486f708da28bc214892b1442157caba8a1d0cce28ca214c9710abe10a420c817f21aa17742ac823b01b21bf41644429946228cc21b846d145e1da43d0859312e2157c2f18657211a287451084072342253c4ac8501015210a48538a2514521414513843f1c5510de2368d69145e195c8468a1d144210dc20381e71ab911b6334846d037119a6abd855e88db41bc51089710cae287434f900f146619a43a8846c8d3f195c50e8a3120de28844b8855f02fe178c5158589201e28cc3b687a1080e253c28090a7145214148998a268cdb28bc4038a328cd74dbc4b5466792e207742f181b90cce19a65138f6f22ee28a2333c4070ed2164c0bf85f50d8a11d49018a290e421b6cae387f1144a255447f8ad70d06283a32dcb03080e2cb232bd17303710cce19990388bcb17948cd434d8a060d320dfc80d037d12661368a08885710ac24c44ed9ca613b2264c4c920e9193e0bf9122849b093495e42f1849a4afa139c50305e101ee139807a813f049c04f463386ae293230dc17f00e1185e3db93c48c2305fca3a460f85f2288a142c28512f518260a891be8b6f153c33345a98ede39022bdc17f0af5168e0bf90aa8af305fc854438b82fe0e2a1c2c17f07090e0e0bf8382880305fc200407d82fe01f20cac17f032915364a0866c87f30fe4959453d8f1e064a288d0d923fd13fe31190ac89ef1ec45e844998a9a1262276c54d2799133e0d593488993394c5fe44bd8a6e460225bc03917b50bce3b991408493101c17940bd8af202f208cc2491361043608c801d0219000e0018f4a89632004001447d8a1e27c223dcb53100e2d3a23bc6c901ba14a4571446d8a62077430285f11d3246bc530866f26ed0306a77801e81731e8440291211ac6100c060825b042e254c53d80b914ed112e59c8509169d10de5028f89145e28745ba8a20884f03642134429a626143c5148a270212163a138cd271a3e09c46a640c1818227ea213c52b2c4510862e290fe883b11b454d44178b124e92206ca9b04962a521ecd4ff133d0ee6298859f243d0e9639f91ca85070eeca7c8073127e21cc14141c1838242f430641b9813e06e44e1439f8a52584a1ccc20b15510e5e28a851316610e562228aa48727358c4e5437d8ed64a521b9c62124e90d36217858b08ae236a178c42f0bca0bc2189c18b13250c1e47588ef11aa212c25885b703d90c0e3b689ee860305cc7798178858317ac16042f188ae34b2160c42f0b161cc44a6853c85531dd490a425ba34247cc59541d188aa0742121c39f003d08ce95893f4840315cc27b41f3a03e3fda0eccacb01022a420e2c1c52b2e56520e2c147026e050467341bb9a96051c79d40b99aca02e20b3d299179504fe20b8abc82373d442568d9c81c304e40a28ce6819f04fc6b640c193fa27dc3d091a11abe02e62f39498814f4d84580405995422aac36d8a9480a7058c4e5401188d21a1a001c053014e018405c93ad0022014c05380b900c2000c17c830300b256749aa80370166054490e91bf277216940609267130e52849238583291503060a891bf243a00dc9aa8c51035608ca02cc053014e02e400883030006030406794a100b2491a067c64f18ea1ae401d946d00c2261c62c934124c5030605c80030022193c3638c748023014c05380b900c24eb42af8003014e014c00880b90182290420e811b019e261c33f87090eea) (ReplayFast.packedGroup 6 0x467446b80ed236627d42af86c716e6185c5c6428f8fca0a3a11bc41705ea01fc3f281ed0f5a201c40085e3133e08dc81b82ff168a518cb00925310ee581c07680a708f61c8458a850908ae05ec55884e6846f1f9411b828f13e508de17a830303db085c177853100fe07b42d281a70c0a178c17a87ad0ae2153c2f98443046e0b2c18984a3069e0ff486389fb0b260e6c4fa94450a3e1a0c8e289cd114a27bc5b8824b1b263b5c255855f0d8e3b621cdcf6f28aa141436d930b13dd0c4e276834f13e508de2f991030a9e15c42d2823706264304863818727a227944fd90af20021da45b8872113ea141492c434f8be6440c04c917d0a2108de0ee81a70faa08dc4f243138ae24efc4f289f3114e418a177c21705dd07b610b87e500fe069c189866b017207b48ce807f03ba11ac2f985a1034e4b7c52b431385ea1eb400e81dd0fca01fc30285e303da431c5f793bf13f612444f889f50ed24c4cae3890113ca235c876906285eb1f9405442ef8fca07b2147c07f0d6a02e40f69253003a0bbc0b991210806518c076960108924b440ee8303089a0c4c4cf8b2716962cd41ec8afd16222b1c8d9876d0db6227c1d9824b11c20e6c441832311460bd41478c56862701fc890840325a21124b009463170a03b492988010bc60c4c1a783a10db6100422590f30a12115c561843709cd112e1a7880116622b043059285086f0ecc125855b0e4210ae5b9855e88032c2c8798b0c87432c3c5998b3f158a10bc1d9824b1da90d3e57d8af724ae2be2189cb2516422bd49658b228607200412dd5c50abd07b603f81ed06060c4c929825a862727ec6b1858084b701fc860807f0bc6518c8908d632c0203b4201834f04b611b42d68b0b06fa2c82181c1ed017201fc181925313ee27b433f817b00fe494c3d681dd13e2277c4f985f5134220449228877262a2fea181c67f03da01fc2f1831317422f541d089f12c0227d44f2811f2b8e441418143a1817207b4189817300fe178c2249601069e10044ef83a115f22cfcae78b22874300741d04401803a10041d0c0dd0abd0c4e00e807f0bc60bbc4fa89f12c02279436483032b8d0bbe2d381a725a2518c89093cb0c2607241e483d7001e054411f41ed81721ee403f81a702fe07b4495924305de494c33589fb210227bc18989f10742062c96c919c8743116c2d2924303ba05fc0d3851f08ea265496c9411257646e2189c7690b2601fc9298a6d13ca101c4b3896903ba1ee42f1847513e637cc287842f0e461cac9db909b0b56240c36c86d511a22444257891d0d550bbe03f9243017224ac0f681a7003a0bbc2d290c113f627bc4fa83a113ca0c4c11b43a18ed2164c20386db1ede1fc44f98955225a23fc3908ad720222732177c01d00fe490c49581dd0bc61af412d82ef0ed2062c3ea89f513e2571c4f242ef80fe490c49585e304b61da417784010742571c9898af91202518c24988d721d90e8600e83a088032bdc5998b311ede2c82177c5e31256096c3b487ad00fe17d417784012b8e4c4c4f28af5120a23fc8fe94f91569100600e92430743069c4fa909f29690bbe3b4801d248607744f88af716662c84a318613080e1b6c8fe80ed0ad61fc4a608ac10922255412590dd217e50b212dcb2b169e2ce4ae78b0083db02e403f86b512d6193a05cc217015301fc05480b9135603069df89fe817301fcb0080a903da204c4c3807f0cd603049df89fb13fa27942c9825b13ea02e44f689471ac627ba05cc9e500fe168429881a70c0a05fc0c794b1139a02e44f788a504963bac0f38e088173168429881a7220a104423080b884b71e8403f86050db61fac4f9961908550306335807f015207b44c385e303ba4efc4fd89fd13ca27c42c987690f42571c4fa846b13e6143c9f9894e817341cc85c40a980fe58040f6898700fe069c33580a916ca27fc5ad81dd213e358ca998b2f06fa2c6492190eb018102a603f80a9017201fc1a7825b218227f212dc07f04b6254c8068d6505dd0d3e6b186c485df1e84177807e815301fc05480b9a4a627f403f925313f627dc03f80b92242079c2018d5c8153178c0548b6316062cecae68b50815301fc3d0825b12b20d3c0548b3507b24c4212dd1211ac6100c12d434f92a625648068d6501524edc86b844a85df435c3504279a4a627fa0f6c1ed2c3e0bbc13c8b1703da2d9c1f784b108024a8c03f85e325a21124a31912124a658049df8eb718022cbc07684031a7625fca008a5b0766092c0bd87310a0a124c937855b11ca138c44e85630ac20e820f6c2ef100a2494177880504f22c5c951807f25a21124a3192532c024efc600865b165a03b469d897f0c1650040bd85890db61db412583b300fe178c44f839b2956158c27388d921b6156c424900d12ae0d3c29f8437085a157c2dc8e2b03da52f40d742ef842e0bba364c4111e990bbe03f960105dd1af6b00807e85df09e403f85e30cd60bbc5b389ff16322c14968844928c6448492993bf159e2cbc076840316a62d6c1d9824b02f6233c39885b50ab64c8c334c67f16790bbe335827900fe0bbc33481dd24a627f44f289f708d627cc08789ef0eda101c8cf89590152045433f89f0822b143c988410f8b4e069c30291050eea10449e88115021e0ec400f83b9031a56c2334c07f0b12494c4f6923713f90bbe33582790d7a)))) (q (q (ReplayFast.packedGroup 6 0x2256a07801e8c9f193c7338e6d069239a2449c3dd13c522462588fcc90f721ec97c45ab8d3a18d2152c5ab054907ee2d581fa8a2316ac28844e38b56138a21bc5ab086d220e2d5925087f316ac1fc40c18b560302088c5ab022121d62d593ca821f16ac08748738b56559a437c5ab25b121ae2d5958e848316ac12048658b5653d206ec5ab01b9059e2d58166846716ac11942438b56090a02ac5ab00a906fe2d581be909b16ac68540d18b560342425c5ab18cd21262d59262908f16aca0248458b564dc2420c5ab27e920ee2d58f64906f16ac6e248338b563e62418c5ab273d15362d5854c905716ac97648278b5649f2412c5ab24bd20862d5935e902b16ac6fd480b8b5632c212ac5ab04a91b062d586c08ffb16ac85d41138b56044a3f9c5ab0fe51fee2d590588a7b16ac29e47e98b562faa3efc5ab244d1f6e2d5886e8fab16ac90347558b561d523e2c5ab2a6d1ede2d591a28f6316acacd47a78b5633ea238c5ab08e11e1e2d587868f4716acac647998b5651623c9c5ab24411e462d59100888316ac220478f8b563932235c5ab08d51e362d58d7a8f1716ac8dd477f8b56507234cc5ab0d311de62d593f08ee716ac8e747378b561cda3b7c5ab21a91d9e2d589448eb716ac4a447598b5645623a7c5ab0e9d1d162d590ea8e7316ac88347338b56437a398c5ab216d1cae2d5901a8e4716ac80e46358b5618d200fc5ab003d179e2d585290be214c4a6943e18bce0f82389c1a5039d1bfe32385b88def0bdc13346cd8d9a157a379c3b307822caa375c6eb1bca3a8a375c35706b63ac2150c2a10abd15f62d5857d0aee017c39b9023003d06e60dc91c88db3434c4b746d595722b2a35ec6bd195d1b3e73f8f3d068a3cca364c30d05c22ad2363c6c7181232ac1a98c808d8f1b1c5cb8c1c8d8f0d141af8c928d8b32bc611834519311af6611835f19c91a86759835f1fcd1a4e73f8f3d06be3d82200c17f080119ae3358daf06a63682335c34506be368a334cc6f21122f8a32dc8b529c6065a327c64f1e1e0d14782464f86be0d4c7814633a5320f248c6462d8b5619bc5f5461b8c3618b47b583551f5518b630d8361068e3e1230dce511c520d2471a46198a8e17da309cc15182e1762305d2730abd17be4d792ef1bf9112e2258a6e8bcb2da42af44178eda105a2e4c69b09fd16e62e192a08b6f16ac91d45ad962601fca1443018106071c009c5ab00260c022d5c9a512f201fc61945a38b224b6a2c0c7b326f90ad615a9184858f0b1c2af4579892e1a4c26845718a1e45ea2b5c5e12869158e376881283f71f540fd90d4854b0a949ea456196260f04564453fa72e29ea118c665046206ac1d1c77f04b30ec41e483ae846306ac2d08531074616dc33081ab0a62168412c8b81046109663bf825d04b219f455943a38be61b1c47186c70efe18b431586210a7e06ac2a783a3075e09648ba93d1252d0e8e2b085c90c5a18a4310853f0ac60e8c00d91268ac71b1c3bf81ab0a9e0ec433983d72305158629885a103561982096c561025a04e46d545619bba05146b7455b80fe01c229fc5f303564b7a299ca5914fe102c51d45218f421faa288c5310be2036ca6b450391fe452a276c5230de2042c38782bd02bd139e28191ab0db615948e844e38032148c07f93f4895f3b7479d826f04ee3a6ca898d4a88f7069c9b78a9288db17c4aeb44598e7a2a32226c1d3221100769de801d0a4230a2225ce210c660d641a18df0888734e41a58d18886f4564963434f8b420d3a20bc4072815100658d8b1d12da2dba1fec3591ca90f863938d14846f3d8c11b83e087f3406c39b801f07ca0cf449b43d9811257aa1dcc5ef02f61cc4af143a9871605b41c243a18b4e029c3ce951321950e6e1f6861a869f029c29943298496101476943278ed21c9ca8591a0862734dc09b8cfe85070c5414141c18bc216540e0430980e61792181c5e9254d0bfe3b4878c857717542e284d30576134217ac09102b2058c290937884e309c417a952d0f150bd669b952d1cfd0bbe2608dcc8593101477742c5896201c2147c93d080e493c8f9427987de01c200dc01b00260034a264251867e260211ec77507720ec20c8c74527f5005e19783a90322005ca4241918b460a8c150832f08b208f41c18385032206243ac9076847b168c1508579047608f480c83f8846f134492a84d283db532c193832881830b24162823d061102e600a86188153062c0e3803b00720e2a053d30d05da071a03fc2170152029c03f81ed003a44ac06040a9842e01fc895807f014e02a411b859301722d6c58c8e630e5e358c8068b2f1272484211bd12b16c907b60d390d304f102e605380b900fe1bdc0d389ab13fe0774921909f2a761f5205cc07f034e434c05c40a9842e029c03f81ed03ba02a498e8ef30ae244bc02381870faa27fa0f6c07f014e02a489789ab13fe09e45ad94632b662c640bd866901da2d4c408825b24ae2d22054c07f034e434c05440a780fe1f940f68237014e085c4008c5d206e4f1c9df40a7842e029a11bc7e50171029e05381ed0fca01fc0d3867f21de40da053c07f0fca07b440385e3046e128c147903705fe2d5c12894632c02494c28780ed014e11ec94290f3254a2362147c237082e01fc0f682f51002069c2f183fb051e25ac4f889f713da10bc0bd853f11ca) (q (ReplayFast.packedGroup 6 0x2594aa8455f8e0e1bec03e86c302561ae400382b90ee6157c2de86f503023cb41a28f368deb1dcc30c87af21223d441a98f2c8b7b1c1c37d86c30256001c15c82bd0ee6297c0bf8f810b7a360c2548a5b12ca45b43fb45bd8d9e1dca2afc7070df601f409586b9000e0acc15c877300aa3c047638f5f0c32224c0c0885b043a3d4a0a2c145005a19048ca44678ee61c24233855f1d9a0d1476b455f8e0e1bec384807d02561ae400382b305721dcc137805524f63f94791818111263f6c42d926888cf1dcc79783451e7101f6233855f101e56fc03e4507968227dc289850716d9157e003855f08ce04ac15c87070ee619fc41f81af28fa2a14647817b1c6237dc1a28e248abf119c37a873d0abd148653f8a7d14e629e42908a7488532cb42148b2888cf01f400382b305721dcc8fc8987102620fa03ec70900f904d65548aa5100a2aaa097c139025e33a2094c1350251033e6b9814b019d01f64b786f500fa0af40bf871d219a272c0d5812b000e058c0af92932142020c04687d523124b243af84670e2a1684ab485bd0b091c764e5871d0dea04ac00382b902fe1dcc6fc81c70132020c046934d0e6e505437d87071f02310c3a2943314b607fc07f95f08e3b0af4a8489ca8deb0ae44d987728b5f0c542d746138ee605fc3098c968c3339fc7b083531e65184e610835319c50da668c8d0906d2352a1cdcdd104d50e5e4cf8b5481d704ac07541df868a3ea2075c17f03be184c075806b000e0e5c15c87730e121bec38386f526061a844b0867f0c3225945448c8f035e4054757835d1f3903ae0ef83230d72001c1cb82b90ee605fc384870701d6184c1cd86a100aa0a0413e8e948deb1dcc15c83970e121c1c0bf81df0c261a8437d80070dea1c7438d87f7130d1a863508fa88deb077c15987e9079225c230cc8251169184e36180070e32157c83641df8e12077a119c72b07d5077e37a871f057a0ae41cb869f000e186436186b902fe1dcc3da803912de272c119815f0032077c0c3810b2462128431587170c261104645834519451ed634f82bd00a51c7e15c83971bf21dca02ac7070df61c7c3408055130d1c7e5e7896118011bd6003839705721dcc37a870724f6261c412866f0fd21ed438f46f58d861ae485a87330de917be34f896e875717bc74783ab1f0d25c632f8665061925b67eb8ead06d2391a496d17303711a7e8b88107125914367598fe706d2393a1d5c3691c590e6e73c8f5706be3ce21cbc3ab072e0e6c23ed3870a2611f21cdc3970df60eac36186b9000e1ebc2868a7912da0e6a286c5130a0a27d480089ca872f0eac0958b4313e60e5c2868b3f2002084454f43ab8d3e0eac0958b428757140415e83ab289e07fa1d5c69f0df61a9400386b916be1ebc3b9817f07da19fc3418b5d0e5215841d547af900219fc3c889870f5e29424b2c96114b51a7e15986fb0d3e140415e89650a0a513c4b58a7492cb04ac4b2496d8e664a02316c07f0c5925ae1058aa092d30af40ae4967953628ec1be8aa68a7f020429f4965a9922a7a4a1ce6f035e39aa496d601037123660c3801e8f7b1dfc129477382fe1dcc589422d845a174c9be427395ba09cc46c87bd25891dce0bf892d0ee601fc533492d83de05fca14477382fe2a62094cb7f1ae604a46cd43b5940a299c1da8a6a8c531edc0fe458f8c52125c3b940fb81f6163a19acc910e1d0a4634e86f881f7259407d892320e20cd40c4892d128503ee2948101102a03ec148801e92cb2bcca898942922f29dc53c8a7114b229d448b8a7e87c329ec53e83e114fd258e0c291fc92a31814944801f102a0124269494f89623302160c17f07da2d0c5aa8b1316be2d841608b36929b36946c083551b8d252e70f8f3306aa3d824a4ca9f29922d0a316c20b153d179e5af807f073114462f893190a46125494e931b0c021cac2f3851124b9106e20d81668abf18b42af44e389c6157a441c8830abd251e707855e89db13b42af43f987f2157a15dc2bb0abd21ce439855e8caf195c2af445d88ba157a177c2ef0abd006e00d855e90d721ac2af4017802e157a213c4270abd2196432855e88ef11dc2af40dd81ba157a1cfc39f0abd08ce119855e8487090c2af46178c2e157a4a2d3d30abd163e2c7855e92874fe42af4941a83e157a35fc6bf0abd1846308855e908321042af493fa42e157a49dd4cd0abd20de41b855e8d771aec2af454d8a9a157a413c8270abd0ffe1ff855e904b20942af49379e9e157a49ad1830abd24ce8ba855e926335fc2af492f9cfa157a496cec90abd249689a855e8fd31fa42af49239c56157a489d56b0abd243e946855e921744542af48efa886157a3ccc7990abd23ae9f4855e91d330ac2af48dba586157a46acbd70abd1196232855e91a725042af48cfa506157a27bc4f70abd231ea10855e8eff1dfc2af48c5a786157a12fc25f0abd230e9d3855e918349dc2af42b98572157a11ac2350abd08ee11d855e857b0af42af42b7856e157a156c2ad0abd0ac6158855e81bf037c2af42b38566157a155c2ab0abd0a7e14f855e85470a8c2af429d853a157a06bc0d70abd1ae635c855e8d871b0c2af429b8536157a069c0d30abd036606c855e916f06cca5f4437886e157a060c0c10abd229e2588f94913f12c478d489d881e518244bc1a72432072c1ec8185021a) (ReplayFast.packedGroup 6 0x209629b8b7d13fa04cc5e0849917ba1d8613b8acc886f14dc2b985690cea10da335c4d323d1141e072817702fe134c2e785cd0a6e16fc25c82ad04461f84335921d0cea46e424585cf0b9a14d4298867f0f2240bc35187010a0e261c66d4675810e1dfa335c5730ad210de40d848e81cb05dc0bf84d30ae615a421b848f0ec2209407287090cd50396072800917c607ac33a4825977e002463d466b8a6216fc2e787e11776219c5ac443782ee10dc33a86690cd600245df46758a6229da21bc1770cea03940bf85d10b9e14c421b866b15e6091c56383e9065e20945d781eb17c520960048bb304ea2c1c5d540e582fe0392335c669001219aa33ac17702fe134c2e785310b7e1f844128437106a219c5ac866b0b9e16fc0bf87e10a6219d45ac48678a6220143e18a49168120d65dd8cb703d62fd2412c17709a605fc2e785bf0fc214c43b08b41151e20145dd800918e5201640284ad19a61f0c6594805976a1f0c5df476182ee1d84335867502ed1d865df8675801219a2335cba90a762eda0bbd51302ed10de5fc8bbf03d632f20bbc5690ae61924247817700aa0aac40d41778c9214d429885bf086e19ac40294170a62209441a8a67143e2c440bb81e9175110dea3b87610f2e19d421b4835906a2fe41ac8caa906b0d6c1b38be8904b14c45248df51455206e3818671269d2016020868328f1134e29285cd0b7e134425c84d2900717442e785cd0aee16fc0dc896f0a4e427c0fe810112a119ae022938c80fb01f43358d868ff70d8c1d4816d13021c623dac4b11fa10e2e1a989ca86c70e2c1b187188f5f3fe44d687b68edf00dc01f81c68e9b1c241f8471f8dda06fa38ec07f16251c662d68a668dab14148bc46b38dda4d92102c6ed0a464d920edc109040a3fec0ed8c76811f023c3b7458f8c46163a2b5c8050ad50c9e4018326836b06d444e4035806a538230bc6b90c2d1a8638c86348cfb2034359465b80c20582319d1bd14b109e61a082788b7b248c82888e88b5703ec474406f80de4462130cc3f188e1f0c61a412f94e20fbc59d40e180ae16da067ca3b154e2a8c1308a988157033c05580e1025e33d2094c23507e1033e09480ce85670acc63843e187c229da2afc6cd09a912de03f8a42893302cc030801e88cf014443388ec81c303845bf80aa883b29ec5ae82671035103e5bb8b790bb10ec655789ca81c32dfc07043ad9ce22d521d1c65f0b550e261db835e86ff1074594435f965201fc535435393f201fc4e142b38682126436a426796ba01fc53d425d84ba0d7c1a28c9484bb307c1a48c0680fb19ac03e4175995a0d4c605414590be2a6a053c17f0d02169c0d581750eea096457290a1014e00e41d6938d081e05120bad30d05da0732053c3d507920ce438c8775035605d412c83890d02169c0bf8ae52142029cac1805b0072151c1bf874d003e0e8c133825d0565099e02d87190d0201541338c390c690e8e2ec888f093e18d219dd3212a4e56aa172c72b11060faa15ec4b70a2d0ae63199320856706ac1d88835028b19f49a6412d8b42575c84890ae81d73d7477f82e51d89029675e82d91e4901e623480a480ab01e40a287e90e321c6c096870702561ae400380eb05660ae433f85a929c651f415e83a312fe01540d7833b1f2e3cdc1678f0a86771dcc1df8c9e857b0f2403c42b980f205143f4812d0e0e1bec384812b000e03ac15982b9057a261c19d43a380f20ae438381450fd20af415980eb02561c2437d833b8ee61c64350869307920f4c19d8c4307461a0c2338b0704d627740ae910d1395119e62782e8874709943644145825a1c1c03c86c3000e03ac15982b90ee605fc31586650ce619bc338875d130e0f245c486931fde0e8c627931f04e22ad2096c7070df61b0c35c85bc80f31b0c35c846700f21ccc37d87070cca1cc43fb407d9b0a0d246c6407980fa1bec03c407d857203ac003846700fa1b0c35c826d02fe281c9d68a690a6a01943fd8a8d028a19f203cc70705720acc03c812d0d72001c02a8e6e80f304b435c8007057201e438380551d6901e603c812d000e03ac15c82bd05a625fc2af87071b1d157e9a38079825a0ae403c87071cfd01e637d80790d72001c02a40798572200423386c30d72001c075826d00f2281a233c6b90d861bec38385bd025a0acc15c82bd08ce157a2dec7332865157e74e8e651b1e39bc73f8eb5028209d499c44678e0e1bec384812d00fa1b0c09586b9000e03ac15982b902fe01544c38a5b12fe1ebc5448e5f104a19bc32d90910a1e1fa439e920d128639741668e7683bf181445b4199a976204a096c12d08cd051600a800b0a8a1d7c2d38198825b1b0c35c800701d60ae43b986fb0e0e19943f4812d00f2015436740798a6a19943b9826d04ca099c3fd81b5151a1c5c3fb93a90d9e01e491a412d8cca1fa438386fb0e121b0c35c800701d60af40a2826d04f6099422990730ff625a454687170fee30c409685af13cd051638386b9000e0ae43b9805514c6001c35c80550e0e1c2403e812b057a1dcc0c0814503be3e0a233c07d02561ae400382b9057a1dcc23387070abe16f402a86f50302051638e83451b4a05147bf471d9f4605146d846f594c61dca2dec55f0e0e1bec03e812b000e03ac15982b9057a1dcc137827b1cb2060476f8ed51d72364c76d84a905a6))) (q (ReplayFast.packedGroup 6 0xaac8fc82b700a506f61bb81db037900ae0bf802b008a1a04a3c41db89fe40ec25e819a837b4e34a5185c9032d05d694c896e82d329ec1db8a6a80ef29ec53b872f13ad00ae155817f2a26228c0158797102647e48c9402b856e0154155817f2a261dcc0b4861b174e02bc346955910f221f443f904d208220a482283df005601dc6848e391c2a008c09e86b1019638c425184ab115238ca03bc77300aa186c1558ba70d1a0adc0b480af02fe544c2b3807706921ac46838e25050204f48388287136e4cca03bc99d004604f406584a3095612b44d388a91c9100ae3b982ab174e0adc0b480af00aa186c0bf9513142e00ac0ba856706c20d1c69f8f7d050204f40de907100ee0a1c0288ece82eb1dcc15b81690056015430d82ab174e1a34057817f2a2605d44ce8f3b1f4204f406584a3095622a44d34175815e05fca89877306aa3ca47b38d3920e204f4136828706f6226a0b4c53b133101ee12e807a803319dc00c413f87822a4200cc0190e02228c0cc41198ee6272c05cc53f12cd01ee0ba8c8280df2b24521821f27390066324864502fe189400c8fef0c8e190c31186210e1a1c0433b87910cf601bc00a826900f605a4451881321a6272a03dc77304be05a40b58173100205fc45188130db240cc89581d9095e1004556820b09a501be037877304be05fc3128fef0c4201ec83092e5056216843bc95d72c421714409813f04ca103203dc77304be05fc3128fef14be1884129807b102624ec1e582a115b63a4c72c82d5156a04643a28b8e80f705fc3e9807b2bae2e843a2816280f705fc43d816280df1dcc310817f0c4a3fbc12f806f09aa01ec03ec8a3102501ee3b9807d04a6297c49d83cb15b627ac7498e590ae60b541748e5e80df1dcc12f8a5f02fe418497282b108da193c7b895e723de09a4642830f05d201ea00cc6470c8a190c32486250c4618840bf87731366174419f83d1002a1c3438086770f2219ec134830d0ee626cc1e8825302de00640bf922b07a60f5412f88a31026180c574856f03b602e40e6806f06d1076e2b785510afe248c2fb85d90942076c27e896f1fea2baa206ce59269a1974308820b08191846535824b14b1174671f87728253036409445cf92e62a7c2bbca9d154637cc5524573a44627322b4d43f259901ee40e8f0d1dae3a546ee807b1f49044e3db81128acf159c1b083471e61159e70e83491c2514ee29d8da3068e36ba29dc36106aa3682283c0bb0166094a273c7810e2a2e4205fc0bf2049134e89b8773154a2a8c51e9261147112de45186148933228c3ee444b8e42184221cd0750d9a46b221bc4551031044608893c8870705dc1c1871884a31fec1288718881f43a44e543858ade15fc247916a870317042e1902f0e661fda1bbc5c12bd90dc61dd835e8657169c4244261870a1c6212fc6f315960edc55d4239875a0db45e442239e0e38441aa8f26843f12dc564417788963882099c69d0d2221b207ac73f0fd1039602b801e8187102c27340338bfa1db40d0856712790026044801e8003000429891f1100600042989317198d00062e885cf09a605dc0bf800907020dd409980e5000231bcae58b47095a030c5d7400189a605dc0bf800907020dd409980e500021a941118535006608e4140827504c2199431a821f065603d414f934e843f087c5d240f58cca2c1c195830501e908e6019813301ca05dc579800906ea0e040bf84d30ba2173c561880501870ab41f4403389a605dc0bf800907020dd4579813301ca000401982ad06e100ce3528b47159a0a040198bb71732122c0614033894e12b45dc848b16ed000664d8ca119561f0c0198001055a2ecc2568b468267173c2e8817700120dd40bf83810b7e04cc3f040e582ee2bcc0048375070214c42ba8577047203d41d780e50002091c17b8cdf18e6329433f938105024ebc5cf40e582ee00241ba80e4847305dc004837502fe17442e783e902ee088c579800906ea01141238c73194a323411c9225187d08e629a853704be29a2072c5cf0ba205fc887400982ee03941bb817f0ba2173c0048133848e0fa2004c00902ee05fc2698c69026600043358be318de31cc5d781eb138104ce0bb817f01ca0ddc019c5d10b9e443a004c17701ca0ddc0bf85d10b9e0fa4099817700120394329866b175200cc1238bba80672edc01984690a6a18e42458bb90746129c5de8439117e3102099c177001217442e785cd0aee16fc80981330cd62ecc5d4840f050206f45798a0e8267173c2e8817701ca0ddc0bf83e881e70b444da8133009e03cc43e40e5847231ec0bb8af317f215dc0728ba5202632ac14081bd141d039611c8cd301ca19ac0008c7b0972337c31c8bf9006611a490e8bd9136a21e48208439094e122c66c423981ca05dc11c866902fe31a42e785310b7e12e43f08c730f862d6211cc0e50cd60004020817702fe173c2df8239196612e457987e1199e18dc3e18ffd123241344da8bd30a6e487424c8b990ec230ea11cc0e502ee05fc2e885770472292421b850702ae054ca0b81fd12dd141e29b85730ad219d4247443782ee05fc29885730ad227dc21b848f196a487409c8bcc886f19ac0bb84b90446206a11cc63d01ca19ac000804102ee05fc2e785bf09722bcc11185070fc208e429d87c30d1a10dc412921d178226d443f83df0d55) (q (ReplayFast.packedGroup 6 0x154129800f0ee606bc170896d052e47bc13886c9156a1c0c378935b0a190a5e02a8253001e44849da82c1069209c45008151061506be3b98c01150a323c0d7817b1c3238141378df68447228c02a86810b4e003c3b9817f115a41c411183c923a60a5c6008a85060e0e2c33f94eb06d2544c2418551191e06bc0bd8e191a1e09dc7024369801e2e1c340817f284a51e2183c127060e088a14bc223052e049c183c3c92242272a14bc00f04460f248e9817f170e0aac3409071115a01541c5912129d60a5c1e482ab02fe41c4456800f28f20b84a128306852f36f47ea8fd3052e3c72183c055001e0d2410c8307140236b438188ee852f00bc057955b095a0e1a111c2ab02fe1a04456800f170e169c3b9866f0f4e0da432484830e56088c4a6894b20d202bc31a8689052e4134442836b071621d418e82cb08460b821b5c00f0ee625340a0894a86d3169c33788a305561a0402a83690b8641a40bf9071115a192424186350aa20ddc2fb870309a90da6451817f0f4e2a1433780550d021dcc1a78c8f02f61924a3c867f0e562a2483486350c2e0da452d91511a9d0da624b84d886ab0ecc214434994fe29ac2048a3a860f18b45a140f98ee60fb40bd842f060e4f3a07bc5910ad5001607b800501f10d1e3a087530c690cfe3b6856a861b3bec3e18efe86030184a3942e986ea506216ac1750b420f62119c73704650b462538b4084bf36a42548c891f3d08f60228252821f1dcc1b08e1a817b441420887750b4e07740d386050a6225f452e823d017a043c2a3907884bb127400f402b80560f8a12bcf5106c238620dec3c9036b272c89081b8831b20540af416f940a01fc51641138a62433a03dc05504a5018e10f865d00fe1842009c8a300f60154007877302fe018c4c3816f14c60f4400982c304a5004e0078063130e1dcc0b78a6307920f4c1e886bd00f601540bf83ed00263fbc0c689cb0ab64a7c0b48f111f36003c3b98a6302da01540bf86931886094c28382cf20d600fc0898175147e0224a43418d8e3614c40b6825320d6034c3bf85a10e8a06a422f8585228e3182009c063130e05bc1c9800f0ee6298c1e8807b02da01540bf80130f7905be031898700f6003c3b9817f0c8a1b2ca3b916d0ebe3e04836875d0a8e1514362816f22ba272c8ae8055017e25bc0d58175075e06d412b921e82eb063446c416f801e1dcc362853900f601540bf83ed02ea318413680bf0d9e05bc0b481f30ab606340c389cb003e1d140d4930682df01540078e9d1f5a3e8c21e821d0946506c253885d1fd6318c7d48887024e3c44381815302de0c6a0bac00f0ee611a4341825f18863a7421d8fa280c7003c03d817f0f6606f402a81750c8a018a0bac00f245a01ec3d981bd1a66217c02a90b504ba0b4433d868304aa05d431a87f70ade13fa168c00f0ee6298caa88bcf04be29a472c865d049645ba135c5a1079642d40078d3304aa18d43fb838109fe575c24390ca84bb003c916877300f605fc3d981bd14c65544699885f17aa09aca11825d079610641688255002a297a168c17f28461dcc33d8bcf04be3b74125837e84bb003c0bf87730fe619ec5e7825f095d06f60bf816d0792500c3fc407b801e1dcc03d8b89011e228c0de87b31c7e1fe43f9856f0c8e15440edccdd16a906f63b9807b1146023c0de872f001e1dcc5c489271c7e217c0bd87f31c7219ec12f41bd801e1dcc03d8b891146023c4938b631c7e217c916839d1656099caa88405154d02ae03f8ef0811f003c3b9807b171210ac4c3407b8c8a0154007817f00f6023c83640a58cda28b203dc055001e1dcc41f807b011e261a03dc055001e01ec047c7d7122501ee007864500aa05fc031cf810fe6475c1e583cd037a094a015d047019900663b983ed06d622649374015814a0b4c1668ef8801f01ec031802b003205fc451881307aa0f441e983c900aa1c34380860304a652ec3ff922b0ade160c3bb877b0e66500c7f7902f06ee125c24f8015001e425c83e80e303b6023c5d183850156450c30491fa811f0a3404b808f12dd076e583826b039a1e644b740bf9fe602fc129407b914601ea0b7c2d105a6377a03dc0630032204c38087b300f60a8c1e587330ffd01ee03188130e021ecc02a802b003220048fc825302de2ba41e6807b037b25bc0bf875f2066272c08cc3010efd01ee8fc94bb0ee62f1c03d896f0b4204644e5853f154501ee3b986c7281a47e4a5d860300f61a0c12f9557081905be3fa873307d61754817407b8ee626cc85a91f9297605fc3d9860300aa503403d86730cca097c206407b837a18d2031c02b003205fc3b987970f361e5438087070cfe19bc3958063136601ec8348635110606f401f825280c719bc33f86810e0e1c043ca879b005600641e883c9269e094c0b780631ff225ba031c3d104a60f240ed8605040616149dc850700c607340b6803f003d076e0bf89cb0602428c0b6877e82df05bc0ed81a703521dfc4e541db82de25bc0dc81b10efd066605e81fc82eb220c1e890b4815705fc19f8fef02de450c4b7402b82fe544c0159479008a071c0bf81b9056e544c9f3407d94f60f0c502402b80561a0403e402b8e0200aa029c15d01560e2a015c17f0056544c4b0880d03320f24574856f0b061ddca018fef039a05d2015c17f2a26228c01588130e1a) (ReplayFast.packedGroup 6 0x15405a812700f60374007877302fe0fb42ad807d1f5a35340cd8f10837b0194208808f056e03cc02a80b5024e01ec06e800f02fe088c0f98fad1a9a3c446d881e50379088e03284190065023e03280f302e6003c3b9883f1712088cabc8033011d088e0bf82b8836b003c0da40f380ca003c07981b5ab7e00ca079c00f036a015405a812700f603743b980f300fa3eb46a68f1100260adc0cdc1bd1b6103ce032800f01e655e40da8055016a01eca8890c108f6071c0cd934b01da042448b40f3836a1dcc0b48055001e088c11980f31f5908ce3b9816900f6003c6a64223836a1dcc0b480dd001e3c42079c0b5024e06f43b98169001e03cc6d841bd815e008c82a955a81e70adc00940b1816203ca0cdc0dd02fe4b9411e819a836b019406e800f0ee605fc1f6855b0f6655e40da8267071238ec0de84030ff21ddc7f791f8837b1dcc032800f02fe0fb42ad9579036a099c1c484191f3506d6032800f02fe0fb4adf855a80cb01940da8a3b036a111453d41b5883a0e5420e8013056e02d403d800f0ee60fb42f185930416058c280860d120624146b288ff11462aa43948cef2a320514555419595da2a6a0c9d1ed0b4504ee3db919c81b3064c236819a816b0e2c03d800f016a050409d8d36816b02d403d800f19e6051c6cf40b583720174007817f016a06f44e581b50c0a069c2ee8d632c0207741e78223032a228c3af94710b4217c406c422380ba01ec0bf81c90b4205aa0dec0b50372017403d817f11461d7c2d089cb034e077455795e7039102d61198223037a0adc0dc800f0ee60eac05a95e7076108ce1e781b484470adc0dc800f0ee6272c30281a71ff2358c0ee83c90716184c8ea927b029a18620d7d20509b634f203dc07b037206bc02e801282d7228c3af407b80f6088c0d78037001e1dcc0bf815111f6034c29e816b02da4d2c531896f12921c8402e8099206614fc2bb4223801e1dcc0d7883f079203e4009407b82fe544c03d40e5806e02cc07241c3815e1a3431c802f0d5a24744909041208a28d448d80cb08d2145429c920c80f7037403d41af82fe544a0ccc2db03ee2a520bcc8071555037615580dc829329cc53d847914ed04fe45189868233003c0a440f9801e474c01940dd8026003c01983cb23a503660cc8584806701740dc80dd0b3e019400783ed006601fc53f8c5d150a29f42f0867f14e2036453985a31202240c6b28cef0e4203e452c88dd280d03e684787a100fe45842ed8a75211629aa06cc05503ba14c4302800f19c217c429485111fd20e7a019c05d00ca1a0433f8b370ee603645b0805d02de166410f81ad1ac645cc5a6835f0cba2bfc5348457185e00ca06ec06500ba1dcc0bf819702f2037403f8b6101b21a040dc8d63125a06b432e8aff169a380436d82632bbe38da06ec05d037201940d68a7501f229dc542877300ba05e406e867f14e6454453840f981f205fc1f680650ab601740cb800f02320ed471d41199ac6019207cc05d02f21dca06cca2d077e1a0456440c580fe50a4105813f154d02fe1d28634817b298431a40a79f5e0d9c71d407594860eec535406592de01760328075014e01940bf833b00b901d6032805d02fe01d4a9382b880eb228c03a81a70c0a017403285a702fe003c3ba87c70c8a14c4330872b017a096203ac05d00ca05fc224833a80bb228c02e8075001e1dc40bf80650c8a1f7c1e694330f66180c340947700aa081435b88330dc217dc27985d9183202fc2504075835e1a040628a6900ea228c00782ab079644849a68c4312fe10a407c832925fe2aaa03ac075001e1a040bf83a100f501d64518681035e0314534805d038601942d3817f291a0ac406c80d311f61dfc03a87370a6e069481982f30ec617dc32287370466110421192530941031602e9601035e070c032868102fe003c02a88a3269a088c176808d013224ec08c8737018a23ec8198253150a2a2452d8c8f09da2dac1344253801e310a111c68102fe003c1d0805d00aa070c2d3893b0e261dfa0e1c5a7245d06be02e80650892029a07cc3550ee501d600787730d8a2e04600405d80ea19bc032868100ba09948399105014d017645180650d0201740e3930d035e0aa407c89cb07161dcc0bf83ed043e156c1af8063076634840398fc481f3003c54280f91395017603a805d2146069c4e5405d8cfe05fc01c938d038619bc340845300ca0bb40518057233a01745c09366835f003c3b891d7139503e6138821e80cb019411180f9001e1bd207cc1af00ca088c451800f170e169c33787a70cee19fc542872b20d2272c31a861711062a24395805504a6031447d8a5b16d607fc07c8c8f025a13fc2e28c0508460b92134c1ff01f1089e8a88b4c835f003c03282230ee6580453188a3001e2e1c3408a692b7e0194111877318020d7c031960a80cb19fc00783d1170e088c02a85a702fe094c03280432bb22b6425d90b111f6132c0c38ccd13950196007817f170e019482785a91fdd01961e8822300aa094c0bf800f0ee60b0c03284a311f62e24451800f0792474c1c5817f07a2088c02a8253058619fc1e986810ee630045428a89191e01cc0bd81af2772103a0d7cd011a0634146898d0d044e0b3c833406582fe228c1e8822300aa094c161867f0b4e003c33783c923a62e1c34081af04d22a5c03281c8835f))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc10d814d1e8901960058f8f00ca216c436800b00ba355401c802900ce015c1e385b71dca05940b68f7507223d14127886900ee412c5ca4065801601746aa80291f1e019c1ee807b078e3b9438c800b00723e3c014806506f23dd41928f4480f7002c43640658016015c1d4806480ef002c1158ea480cf002c02b8ea5094a0d7471e803902da01962db80e5058d01760058f4500163f040a5804b800a0e2a014c00b1d4a37a47a282df0052355413e80671f82137c2128889110a40d448686df267d00ce005821d230e3eea014c0670016003c4368f451bd21b440028fc10272137c014902113e900a605b8005250d009e2349314804b002c258402384fe3e3a00cc6450d4100160058f45001600146aa80191f76019c7e0846f009600a40118033024e00946f493ad059600bc02e40258016019c0258005004600cc33280252ac23354059886d0c9201041fc4019801600146aa80230066009c33f801910023d1402593ad1f1e0a04032810703b10196002806702c1012e03380050cb6008a017c00b05023e3a012c00b030655840ae40058016008c00280330a56016c0ab83f12c1e1f147a280251f9205546f482df005e280c52c402f8016008c00280330a56016c0ab83f12c1e1f1401d804b00ca3eec0aa8de903060bdc14e8fb3003e07dc0d2875b1761001600580250046016c019804b024e3f043329303275a2c1c7dd838d000a36dc1f88183095200bc01d86492a261bdcab0829f0c6a13dc1a083311bd21c440b281ed1ee90016005802300b600cc01293ad059619947e08fc91e8a049c0a88de909be01dc37b8fb303ee0c74616800480ef002c6f482cb1f923d1463f8f16804b002c011805b0066012c5209391189237a418282fb0de23ecc0c1886d0082055c20d8fc103ee2a8454f85051549008e005804b1dca008c6aa802526063eea032c00b02ae4cdc1f8402580163b940118d55024e00947528f4507e209bc0a88de905ae4e2c10e40258016019c77280231aaa00cc0258f45004a36dc0a882ad1bd20dbc78b8f8f04ea313418c402580163f04254802480a309d47c7402580163e3c13a8ac28047002c8f0800b0066012c093802300ca11a40128fbb004f002c02590532bb20fc2012c00b08de019c7e04023801601440148027004a008c7dd8ea51c7a36dc838837523d23e3c7ba8f171e8a0e44166900480cb002c093889100161c047e484671e8900ce019806480cf002c38688908067002c019828b1aa900ce0058f45024e00cc448406580160fc47528f4504da012c093867b0d06478c4e48fba80bb0c7c9ab864a8097002c02588e880ab4d2c4b7404b801603ec02a8f45009625ba02ac0fb0a5223ec491847715e61cd402a93170be215ec4b785d72b5e3de49ef818f282a1d1202ac00b1e8a23ec0c18891024e355491e800b00aa1c04ab08fc9210e3b9202ac00b04ee5584772404b80162244093892f012e3554019c00b0e020a1c7e4926b1dc900660058890802b002c1b1401380162604130400f80160fc2006c183001701540bf80132a26002c02e896f036a002e0098065001e05fc324800d050e199424194790d0e002c5f293ad2942261c02580190b0e0aca006c17f002a00340b54019823603aa006c065027e004c32482b701ba05fc00787b30fe634cc00c94790d0e002c006878b01f20e0437787030832049402940199146004c3418235001e05fc3d98d330c921fcc301801502260adc032892700ce4f7ca33841908261e1c1e694330f265544381896f00a606dc2d0903309ea01ec2c280b50afa17c4862401580261924032817f0066005408c90c3048a19cc00c8987037a01f200cc00f03e50056032813f0026192400780dd0f6600543ec838104aa0ba419187030dda12148f88033056e0894032877301e6043c3c283c1038602c49ad868300ee07fc0bd80191685070e7f08ef51b823c844118fd8821f099c8c940f380260adc032877304ae03cc1b0810f0f0a35dc2548b4481e7004c15b80dd1eae03cc7ad8d9d03863bfa00ac00f02fe1fcc03280dd28460f243c38255002a5542019c013044a01943b983ed0066088c451892703b60db4553820700f503ae0328bc901d64e62111c03300261924032817f001e046486182450ce625bc11181bd8026192400787b30fe60f2413541198026192403280dd001e08cc4c38119079209543879433070222a448440338026192403281bd006608cc4c38419023108ce009864902fe003c2f985530fb2120c33987588067004c324806502fe003c07d90c3048a19cc0198223930e07ce3ac8876837b004c324800f0236066e20c87f2823703ac13340f9802605fc2ce8683259d03ce08d8f5a81d7004c11280650ee60fb411c407b80ca01ec4934015802a03aa019c0dd001e05fc8eb8d3d23f210649168032816b019405a8809073102d65528b29169a2cdc3b584050c4d02c65aa8b4b0a0a2d0203dcaa7041601ea019d4030dda4e3a009c0330025023e6a38d43095a33aa019c03301f2017415f407d80ca003c0bf898710be07ca03dcb5d00ba28b2032c07b01e605cc0e3808f056e03cc03281ef00aa02d4093807b01ba003c0bf81bd01f201f4abc81f31e7a3eb46a68f111b623e6c3468025016202bc1678de10532041c43e8aff208a01fc064407d837a03e404782b700ca) (ReplayFast.packedGroup 6 0x148c4088007048244a2071c76700d902ce23484a3085e07d40db40af95fe01fc52c4045815e00ec14d805d00f61b0c37e86b901662f7c71380370e6e0c3c188841513960114159866501971a840de40b3853601ec01d86fd0e16017405780b3062210540b089ca816702cc2f7876f038e145c07181a50a79011638586fd195205840af82b517be1dfa01dc03b008a02be095821c808b00ec10d866f0d0200ec38c804500de032c1f780af0bcd032e001802502fa09ec15b404580da1a04521866f007602bc022806b150a30f2022ca730cfe29c434080450df61c2424680cb044a389c5ef846517c9032e106850f14f102be003826f053e08e2022c21d007700ec340829b049d00ee003806d0e3200ec0128a8507de2d7c03f820b026900ee340813d28da011401d8719019604bc0a380ae825f387c1ac8f3c8197345c1ac8d4c815f001c09584b9048e1a0409e946d008a008483882cb0e321c2433f80af1b8636fc237812e815f02bc7088f1f1e4607ac31f40af815e245443e904529be032c72584a91c9d04f6a36803b004241c412384b9000603e413f81b701d602bc09e86fb0e1205fc0798ad309520e1a167c1b701d611bc07940a7814e0d6c1fe4225891a4ee41874177844a39ca036c2cf0cfa203c3b886030e3216044b091d30dce1b8433f879d0d021e8c37d801900da20cc16b819702ee41c442684d519a2093a16bc79d003212f416b817725ca003a16bc4832a26071a167d00f0b4e25ba166ca7300fe2d0a163d29b10221d8a162cfff021d0b0e247804305e90b063168a72857f3e747d284ad1b51002e005830c8253002c09442b980161ed215bc00b114d0ace00587fa8563002c1c1425180160942155c00b087104ce00581328553002c3a64299801616f2026c00b00990a5e00585aa850b002c89242818016253a13fc00b113d09f6005893684ef002c46042718016233a137c00b0c1509ae00586ea84d3002c88940038016000a060c00b018108de005823684cf002c22e426580160bba00dc00b0035098e005886a84c3002c16242418016090212cc00b1345095e005915684ab002c2a6425380161322127c00b126908fe0058932847b002c60842398016202a11ac00b047d08ce00584ee845f002c9ed422b80161f6a112c00b1215088e00588e2843f002c23a41178016045a10ec00b11b5086e00588d483ef002ca4b4177801605da0fac00b28f507ce0058bfe83db002c3c641db8016230a0ecc00b2471070e00590f6837b002c39141b780163efa0dac00b1e81060e0058fb882ff002c7e7417d80163aaa0b5c00b1ee505960058fb082bb002c65f414b80160f9a0a1c00b07c904fe0058f428273002c6da412580163a8a08dc00b1f1904660058d98821f002c1f440fb8016350207cc00b1b7503ce0058fc681d7002c6ad40dd801637ba05acb3700fe29c203ec07f169901de00581dd082a0f9a033c00b092a4c6c1a389a280cb002cace84c710d90176005959c80a3002cad4404b94f60f145024033a60218d2018c71d14cd00be366807a80531d6439888128047099c1b8821e8013490c00440058096002c0028fc900461c14448402380160d447a24005801600147e080231b6e050c0254023801600147e0802900460ab47a28f17005e37a409c9368805f002c01182ad005e35540118005051600c2017c00b00463d141568f1705a61a3c0028fc10052052c9ba831a800b00140058d551e8a051c025400580460a2c005800500ae00bc6228182800b002c0178023000a00cc0fa8ee48067002c6f48f451e2e00a432c8d8b10d2417414a402f801600cc0178ee48067008c00281f4805f002c01182ad1b6e00bc1ee88851e8a0b640148318805f002c7a282d90cb23e3c0148005062e4dec7d98de905fa05044f2402980163e3c0058023005e01047a2802904da1b440028cb719720a0413a8d551dca0ab41428b070cca50c422983110b4a06ac23f83a70b0900be0058f4504da008c0028183005e35547c782751dca544c02d8285160e199437b845303560ccc0604029801600a46aa802f801600bc7a2402984da008c00280570076028c245802304da00a415680318016008c002803b28ca03940d28057014616943688cb71972192440f847f090e19840c2858525ae47d42dc941526021c6c31a40298046002c002826d0076519402b80a30b4a32dc65c8f45030616dc0d2802900a23b92014c2f916f5008e0058ea5005200c401980231aaa015c1f8826d1889008e00580228067002c1f8886d1e8a00c40148005196e32e403280331dca0c0402e80e51aaa051c1a9405d8c1e13ac180929907ae0f6c8c684c52bcd00ce005803300ba3552019c00b07e23d140188ea511da4214019405d801601940148f4507e201747d9850710da00c40028cb719720b8c27583db098a4a1a02ec00b080601746aa80e525323fd2032c00b10da3d1401482cb05f20bf47728fb32106002c7a28659062e3e3a02ec14724d500c60058ea51f1e00c413d8f448063002c014805d1aaa3e3c03380571d4a00140328e3d006201ec03b9547045e3f2c3208fbb090e4c5c01e91db0a8616dc0d281ca80ef002c02e8d5500520f1c77280bb1d4a38f401880671f82001442d886107ba210c42c8b9b1f660bf434a947f00ee03941f84077801607bc71e816502fa)) (q (ReplayFast.packedGroup 6 0x5cc88d4139901a10aa097c22b14ee14bc406842f025e239460d8721096e372438f8a74825f08ac53b852f11e2438422a8a7502e217040f64117822e04662f38a7c822f25744b785930f0620240408a9b0016128c08b89471206241405a900d11fe5464a7c871900de47f430f817312e657bc1cb4117901202042f0896f128e02d49898aa1022b144414c40b18dda07dc11580b11cc60ffc38c41058ca2005207cc25f057d037608b8fe6819f061c2f8817510e64122062c717018a1a6438740c58f9e204a000c5310002414202cc4b70e8e1cec3378882803b335c992400b816625bc4e58aa514760164a148003003a2004005806f018a02d42c885a3120a23fc0678aa30b4217cc8fb8a9b1022107457687210f5a07cc09640cf82f6277a062c059003a02a6341806e80b328ec55285e3139625bc05980a90b4a02645728a9b019e01bc295867f083a0eec06e8059018a3194074c8090bcd03764b789cb013216945728a9b29ba28ec55285e30a9e063c2f3936b21ea20241208c65003e14148a68aa0819f02a44e580cf12dd02a651d8aa5139625bc05980b50a1e037420e80a900de025c8fe861f219605cc55189df231e201c2f38aab22a23db455040dd92de03741fd80e3026903764b793a117622a8cafb80b3154a02d451d89df03ce0fec00581b6815328ec552896f083a03742a785e7101202a206ec0b5083a09b40598aa50a1e28ec4e58aa317620c0c55080dd13be07940f38523027257640c140dd954610740598aa5016a143c51d89cb1002009440488070a46079c2f38aab202a07d46b08f6d00d60e12062caa512de153c5518a3b0bc6272c2d2809915ca2a6c067806f018a037420e83bb0ed603a401281e724fe1c8446240e9813216945728a9b0b124edc281890481bb432c52540cf81321694a6e901129e206a44328930818b28ec0058aa50bc619fc067841c803b28ec55289cb12de02cca148003001628ec001880104da178c408880d083a0314555876910a22a8c2f98d110a0a143c55080b50132440c380917d0039033e4b789cb154a02cc2a7826d0b4a026457290c91536200463280598a0a109c8188aa080172a944e5896f016617b440085e700161074409805900de02a42d28099019e53745728a9b21920374550850518c90376295856302b6116c161801c819f25bc4e58aa5083a164ca1480c511ce1ca406e9455154245343e880cf020a05d206ec90511fe1e22054c41d154a25bc05980b50b9e045448288ff29f22a6c87d951b28510166552841d0b26272c4b780b30d0602d42e781150c3e1684482942923ee23fc39481948017002c022c67f0169002e2f3896f01c62aac3d085a7154a272c05985ed1002045406e89031aca50dc3e587210d4a1a0403780e900162a84acf80a90fd648bc00f80590efe0a74006400ba8521c9405986a90d4e1c844e58801154a045448088d712de038c55587a1024e26144c1826d01d22a843f591612366016436b86d3008a244447e888d10fe41c448e88bb063a0a540da86b1001647a408c40e9939602cc552896f0cfe02d428786010a46138c07493a1099e50a454d83b3023503a6a3e8bb1030503761f781e70e32277c9d08aa2817329fc03f8b6081670b045a140038e3202e4001912b16c202cc33f80e88167358c594876d083a11ec1c495d116a9000e38c80b30172079c00184a3154a037405a80e9083a11142cb827f085624fc39085f316aa07d4906929b06e64f3c8a8900d169a24e4291883716c2076400c82ff0d0e032c1ab8343044254247f88e8481d302d400180b301721eb40f380e916aa04bc11340e98be61d2424c40b98166079c00184a300fe082c05c80dd813216942958007127e109c0b086830be640c4a089479043a05da05cc0b5017224fc2f98aa322a22a84097883702f2107205cc0b513be089455140b3800617b42518719004a037403f820b01722aac07480b50166168407c841d263a1d247798047242612da07cc0250b46241447f850f0ed21cb403791f715360edc63240e9804a128c2d280990a5603cc2828aa115ce116c33c879111ce123c11e92708173009414087190f6603a42d2822b00da14ac55180f3017214140d5877d22ce2a82074c4a3016a16442d1890511fe02cca4a8d79227e2a6c3908aed083902ce0598aa281bb0094130912b154a1114036841c809f026405a40038e32179c1f7802500060984036841d088a257455240038e32179c1f7802500fe082c0018aab00da10742c987290572519c8c4804f28aa2a843228792809f1ca448288ff15da0512001c20b00fe0fbc01285ed0f42000c02780b50a5603cc303868300de19fca8a841c809f0fbc07587a100fe26144c1815d0bda143c2c885a301e62404481852311ae23446b28aa10f961f24a538add2366332c35386a90e4a075c0ea86d7009e10ca001c02500d6026405a850f0b22168c079890112062414291815502ae235c6b288cb1542037407c80030f962b74074847284ff2004003822e84f717042e988f884df027405a424f8a124902120c59d0122471a0e8c7a1034646943b681d082870774208832f028508e64c38801044b17cc49f421b888e456a106c35f077a05ba0f5d59f003d06de01281b682ff01f453a417d80de018c141413d867204a40808262816b2cdc05a8a18825f) (q (ReplayFast.packedGroup 6 0x4ce01e844f23621eb40f94055800e00f409b813301a605440a79199010e01520a7c03d036504ce0998276826f001c099803d04cd04ce003905323e2195401e81330372026c0438245065a1dfa099d05323e200f432a9337001a06e404d8245065a03840af41318b9a0004268412394e6144c53c40f580fe0652055c0ab16a903a60018444817b048c84787ef0fda1b442b2855d03f213ec47b40b182e6112a052d0c1016901660d3959f0a2e428c01c886e807700ec0a381311bad00ee67e81371a6900960a381311bb1008600380210d0220443a58059047d0086408842a800700ec003803b1002000c47584b700b21a0411f40038076200412d80b12086009420e8bc904720eb42c680e903ce10ac3908489201a24e4010871900060e4c9088b288007200401280b1047200ec215802106e64a6c38c83ad04b6410c20e858d1792079c390848911ca078c0748b610a5e4fdc0998003169a02940cb85ef0bf60f0c37c87e71c6d00860588801004a08e41d6803b04b6410c20e858d1792079c21587210912239407a81e903c603a45b0852f27ee1ee41a083f311660f7c0108827169a124c90585fb235210d43d286aa804300ec3dc802506820fcc45790350162200411c83ad04b6410c20e858d1792079c21587210912239446b893f0b8209fc07a80e916c20e2c4e581b9017a2abc921936328ae2d34415886f016a07d490680210476062ca4182291bed03d601280b11792079c20e80e916c21da44008239075a00ec12d93f72086001c0a781ff0d0603d42b092e90e31053e01d8801127e17042df81db0856140405882391792096c8218617263606d409989cb08fa06e41c981a708b6169427385848267200400181ad12dd03d601d8801045e12dc28080b104721eb46b087430e1e304c31a83a3058a04ca074c0b1083a03a45e440b1883a03d408b803b292a03d44ae88df1002096c53c8b43154a2ca457f876b034610140a786d10dda2d34078844d109e214c80690db01624a120a7c03b04562d5440081bf0e1e12dc291852b0e42053c5a640f5807641ec4e540e9900e01fc073d36d155502f6400803b000e12dc3a18d6104f6301405e829f1e5502f601d8801000e12dc20e874301ce31b40128239075a16345e485e90e421e4405e80b52086094c5a68e07119240340f3854081cf001c5798673038a1d5205ec791061202d201dc03b017a10740748926807703d45528b5f100200ec20c87f30d86217c0d78157017a039c5e780250f822ca476c83bb16b9055e05e80e7179e00ec400922d2aa2217c1258b2881cf03d4400803b01ce19ec0cd40f583de03d44e5414f8c6202d207ac0bd100200ec42f8b29083a1dac0a781a3245a55442028837169a03d4368892701e21dac0d18405089a1a0c27480b481eb02f401d8801245a55440788683016a165c07a839f2189053e05e88010076217c594922d2aa210145e7841d223e228442a814f071620dc5a680f1089a249a0a7c1ef0273049c4e541358b4a02d2073c0bd1552039c55340f588ae16ca073c809154902f601d817b01c600ee4c38025026a2d7c01d86770cde185c54280bd0271030630b8634807704d45b0898701ea0e2c01d897f169a030433f80b5190e142c470883d0d0201ac01d897f01ea0e2c0778025180216bc0a781e91509030607a80c10852261c8bf81b8818304d40ab80f5071600ec4bf898701820c543408c00818304d45b0838d01ea0e2c09a803b12fe261c01280c116be1eec0738c010cba1abc5a6866f14d2185c3a78ec4818304d4060802481eb04d40db81e5191e261c4008a8501ea1dd433f906f016a0a645528a5b040e075464f86170b4e208207ac9870d0200ec4bf813516c210a42038b5f004a1efc3e081b703ca323c4c38c010cba07b464f86b5154a108c3378a691dda03d416441ed9fda499449e41e5a76604d401d8987004a2004298859f0ea24d14340866f0cba2d7c45287c10f7e3bdc36186b90179075609a803b12fe2d7c5b08b4d0db609ca0dbc13502af009438c8b5f07de2a1209ac157026a01fc542415784162a12060c7bf16bd00ee54281e5130e19fc3378677100200ec012829b03aa08ec0ec872b0c5e1b9435c8617128a0304351870f026a175424f852d041606f40ab8b5f06ea06dc3e091a7193d07964c3866f0cee200401d812b053601ec0ec862f1061076632481d78cde02f20eac07b0d8600ec0ea832b0bdd02f63a787fd0179075635c807a838b0a7c03d41b7ab3e169c917801e836b1d54462405580aa1dfa0d9c2570c5225ba0ccc44508390656105800a8307082c5944093822e1072004c093001105ee4ae896e82f305bc50641778a4a02d20acc159038a0e2a0b8c733102505960d3814482bb14ac05a415b8ce618d20a2d34b112904fe1b2861c827b116c05a413987de1c62097c4130f6606cc1018233027a107a08bc117025e01fc105896f001607dc2f38809184e01fc105800b03ee179c294896f0bc602d4a63910b082652ec2a58aa10da21c64284824f07de04fc0cc8164825f1df43c1812f016a257451d84451002249c0fb822b22ca3db40598a770da20d3453a412f9ac6309c4b741178b2617e44ae896f022e07dc115800b0166082c5358a770ed6068c09780b50a56026409c87210d06051403a914e828b169458f8489085a) (ReplayFast.packedGroup 6 0x24604880b48137026c05a40a98ce202d2052c6790169027623f80b4812b121c05a4087810e02d2045c08b0169024e04a80b48103167405a401791a6005a03ec1c3046d01c614d810e80633a541a18e86803b02ac4b780ab003a01c4550803100fa1dd43008093035625f4231859f0a62118422c8aa513960654984883a80fb01c4055807d1532020408c8093154a00745508031083a531c2c9821515562834a8a89cb0b4247dc0374093810201c4055807d15322a8c5528589003a2a840018031023248dca638aaa8103020403880ab003a055c550408180e202ac0ca8aa480fb02ac4b780310a9601c4055807d15462aac040856d0b4e10740558071154a007455080031396065428e87650da2249408c87a12a463f7a040c031015601c4552801d1542272c0ca8ae51a4a48bc28e8039030a1f540c6407da1f600c2038c0ab1396082c0388b61014a000c04080e3083901c61058031014a06ac05580a900fa01c49828b550b1602d487789ca80e301f401880a501521dd43f2820b035602743008003162601c41f781190d762d542c580b508b60af4850407d81521f94105800300fa2c4c03883ef0042046203ec031014a02a42d3877508161f9410581ab013a18040e980ab05964c145aa85e90042046405e88e501821c845c3870d0d0219bc33b8701012601f410040bd8f4217fc00180bd0a46272a060c0310152082c05281ab260a2d542f4924b0a8102fe11887ad120e07cc06040a5815625ba04ec01d04162d32049d25b25e648d203ec5d3093602fa00ec01d0156272a02cc6850169007600e807d01262a9407480590839024e01894bb10be1bf4097407d803a01fc049805981c625ba00ec0e5013a178c02c80b500064c4c480908f11ae142422b84dd0db61394270915f01e216d403e801d0a52029204ec059016a000c5b080ab154a074c074841d0042046413c87a10e32030c04e8299168502ae6b1803080b300c405580590232008420e80e9285502ae03f8215041628344a38194814b0b6c17382eb1eaa3bf455b8ec280b3016404bc0b901cd016601880590156000c04b82790e321674298809d03be19e43958142813b00c487d896e812f1e8436d800300fe082c3f5807d236a25ba02cc0e50cfe016203ec2cd153d0166001841d0b1a1c9c3b4950b1c1900c6018807f139600c403e841d022e03bc096876b0062178c03f800300b202740998aab0f3e571c54f8947016901f6077803100fe178c096800300b202740718aab0eda571c022403181de04b40018059013a2a9408a8b61080e01f44aa895711fe220404b806f04920e2c052841d00421ad401840a5a9f2029204bc09d01de2a940d3812d0006056c1c592d1012e467484f841d0202211c5aa837d0e32258ca7881fa82b7016400180ef025a04545b0840700fa255c86d850b02531a0c05a411581de2a94895809c81df074c0c18003013a082c02c840501e2068c0fc885712b601f45b080c781c602a203ec6db2bfd016602c80b500fa04a406380e90229031e04e868300de000c2d282cb025a092c06384230266332433f88131396249400540c7813a1a0c037824b0172494c3b6840707160c5407780c7022b19fc20e40ef8006146407786d109e1031e3c1809d0d0601bc929838b062a02e40d3807f0496116c28f8ae70c02169416582cd018e04543c88a690a6a459c0ad92d71b21056e003911d23721ba42e085d30f0225d208ac06f07761e0c18a84070496000c16581191026438c5aa8531114a3b1a03ec09d00b202d403e819d022a44ac005412d86be2a6a08ac22d015303a420e407d969a01f408a405980b203940548003013a04b455280e30331054604b838a825b016407280a9022b082c4e58aa1022e081420e40e581522d841058aaa80b311a404e87e5000604a408a807f00b2165c2c5841d16aa00843338031823209e40184059822a0d7c04e92530716000c23482cb00b2008420e817d03ba087c010841d0f5a185c1af807f00060394018837d16aa07cc2f9812d0ce60d1a072c6bf0cf6056a02cc7e502a2045404e81a700fe000c08c82790e3201640728517083903961af8407013a069c03f88b9064e2d5202cc2cb03ba0274929838b06be069c00180e502de05f420e805903f905be579800905420172072d24301ca553a0a8c1152242027208ac46902a204520abc9251395045600581151395054604e820b1652272c20580030fca148c09b811921ca09e4222942912b21074acf8855089a03b44204137800600840cc4129969a01f44b5409d800602744b780a992ba02e204ec96f00fe17f4054835f02de05fc0d0876d080e02741c58109026e0464010841d055e166c09489550fe21fb436885b1086e24a2094c7e5000e148c08482cb217e24f40378129029f0bc4126954e826f25bc1af840702de47cc147895500de23fc3408136813b02744b740a992de05bc4b7807f01522ca209bd149083902a64b784070db61db43f8895721b602a405a8add0a160b3414b838a8153101c36d876d0fe2255485f893d015104ce2038405155503be07680ef200e05fa04ec07f042628b204cd05301321a0c8ee40998092195497e8099000e25d204cd0530f561ea43c84055801a16dc0ac403d807a015404c865523e2414c97e854f013a0d3a04cc00700aa00f4099809904cd)))) (q (q (ReplayFast.packedGroup 6 0x4bc0b7402ba766055c05185a103521982014c02902ba3512014cd2f029a023c690803502f234a401682471a8e00a467580c510720f7c995882f121a03ec01587c31a961f046a687b91a5e056c3cb8d490d160b640bf86dc811f03ec0bc8d29005a091c6a3802919d600d401587c11a9a1c34143956100a500d60bc8d29005a091c6a3802919d6128c255808f1a8a19540248168805b00a4675800f0256062c01682b1002600d40c088631a86411406284a90e123512016c1791a5200a4007869719d634640168d2f019a218c42e9045110e03441908cf704da5582066c02919d600b407d813f1a96199400c402982f234a41518028806b34640808013006a06046a1402982f234a42468d47055a056c6a4868b1a3218ec01487b90d56247c458818b0cca03ec0b180cc805305e4694848d1a8e03ec08c87c3055a1f046a68d4b0f2e19140c586650262204c01482a301f61f0c3e08d4d1a961e5c20e8789127240343868d450c8a1ccc0b186350d421c6415894e702e60604a3782d11a85062e14695e900dd05e60ad8d491a5e0b4c1498d4905a6312a0b4c8710265058e68c80fb06ca040400c8d4a82b71c040ad415d8e1a056e0018d4c829303a4026400b8016172a091c00b024504d600581488097002c025412180160f82015c00b0055044e0058610821b002c1a4410b801605a203ac00b00e9040e005863281cb002c29040e3801614ca068c00b1155033600583f68193002c06440c58016033205ec00b14f102760058a6a80fb002c53b407180162812033c00b14b101360058a3a8023304c31580050cde19cc38091891026004440f94bb04a1004608584d4800b001400886730219004608180050d9a037c0988621004217d413885e506e6044c062809f08e2168433986650cc2207c5c0806e800b179408186cd013a00142af80e5092e0d1c0ad8049001d001606f809d02061b34322875901c61c04002801100320d1c06191f500e1004636682a6800b19143ac80e30e021b3400282a32601001600580bd0c8a1d6407187010042027400880df01ae04c42fa82710e32040c36687b9094600641a380670c6a030c090871523ea01f40658423055a001406883e30512247c02688b107e902f632287590042044c06f80d7026202742fa871902061b3430287b703ba3fe409d858f1342032c1eb811f033a0ab45ea8c5f1bf1027601085f502061b34052812902261d6407180bd0c6a043438a813101be027c09a8471039e554c04e85c709a102f608185f50d9a0b1c05e91cc821b040c366855f021741c400741038e1a096a002c00502063a241a18e96820700141ab834b1ed503f68be878e81b71c341554055949e07240d2805481ab04d42d080c2815f002c53a4093813e04ba00ec0930039022e083815280ff21bc0b1401d8116007a005c1b7003a01fc0bc800b0412013c8c9401d81b600742d681b70016082c0d7401d82f201fc09a801d03160614057800b021a47ac0458164815f036c03f81790412013c05780d501e9036e20e801d01d21a7c005c07f02f22a94005821702b9035600e80fd01a60562057c1a90106145a03fc179003a035405780fd0206036c20e807f01ea06bc38c407f81b6107400e80d5015e040c08580fd020e01fc08c8179035a17a4001820b15424c4c481900d077216b407ad59f003e062c04681c681b7007406a80af0216041c076807f023206b42f4800301d22a9455093131202240c46b900d1aca067c99140af803a085c05740d5803a1a7c0ca80f5016605e455280e9041210740d7812f02a6050c2d680db01aa020c0f54195842e03d4059812f026f04c40a940f5894603d400e81b7154a03a420e81370f9a2d8209bc179154a03a420e820903a606b42c5807f023217a4297801d000648dc2d6838f0f421f942ff80031652086487291a512a6115c47a8b4d092204b40e8407f80fe06dc09b8aa4815f08240d9407f803a01fc10b80af03290576027815c834717042e9897482f3068c0bc41ad834606b40bccc0302f106de34f801c835b06b45aa801d03724e840db41b9803a2c4c0d781b7883a03a40d9c69f154906be00e800300421f3413c8118835b01fc0ca8217003a0a6c09880e782560032057c6cd0262243a00ec01d015e039a0d1c215034506ae08391708347084c1038aa5032e041c1038aa522e2065a0aec0ab02b906762f989750e82220a0ccc4c110e104463788110832f2bfc00e8a78831b042c0a941838212050a0bfc7e5102505ee03d84cd00b905be095873482c71254093416180b6028a0afc12f02a90576098815482b719440614127827a13e2050c1270141028e09380a2823b049c08e411f824e047a0abc12718a90486093812082ab058c1c5415382be0e2a0a1c161071502ae055838a812302441c5413382ba0e2a04dc09b0715021e043838a809f013c1c5413191f60e2a06dc0db071504be294838a825b148c1c5411782a60e2a08ac1550715042e085838a820f041c1c54085810a0e2a081c10307150426084838a81a7034c1c540d581aa0e2a041c08307150236046838a81ff03fc1c540fd81fa0e2a080c44301f503c62ef86d480ef0a9403b40ef8b7e04c2073c01d140503963668a1481c71b3414240a388d2028a061c46908a102d628f80b48183120405a40bd887e02d2055c5270169) (q (ReplayFast.packedGroup 6 0xe8c15891450736310c037868102520a343af800925ee0282009c0130566010c43782f0802b0044095800f000a00343b2870f0afe118c85988130f2e0acc4394011803e00540008005001a04ac02a80490b720044156805126020cd440981d9103d00460088059003e00540068c5f009204ac001800500f60074151871903ae00aa000c1dd0c0a0014006800100aa01240bd84bb09960a8c220866f0055005600f801103ba003432486770c8a190c33d864700260acc00a85b909aa00fc03b8005001a01643878043102615a4012401f801a197c37d801f0dfe1caa00fc6fb0e0200440ee8003003e1924322867b0c8e003c03d80130566005406b80df07ae098c06c806f1096310c03090b8803f1bec32f870104fa066c0ee860500060014006805905221be40de807b0c5e03bc422811918be17c44bb80dc802307740018059015201140528129003e170c20e806f00521c040cd827d052200440a58f3d082201d2014c5c3014a02a401486c1006100a60528045000a18bc014802b902600ac859401f803e029402280a9000a00bc40980288063220c019402f83ba181485985750eee2112014c00d0091007e05280a903ba181400687010df6066c395827d05221be434d80ef00f50076002800d06820074079811b024a09ac1a286450f2e41b40b5401d86820014006801f1f523a541b2834b1f4e00747b4401f86820014006835704d63acc018801d8c8a1e5c8364005801a1b34002801f003a071401480530dfe1d62014c00d00b219cc33280a9175a0096023806e803b00343668029000a195c2fa801d15e60ab415d84d10b72068c522810e803f0034366800303ee00149d985f500b2007c00e82bb013e03bc26888bd0a9e15e401281a2803f1b3400181f70bea001402c825b04461c043ab87cf04b2007c012c7550152317c04c401f854600ba006c0590a02003403780ab00e6146c001801f000a153c051401f80b200340bb851b023201e4037400d801a025406f80d700b2146c0128093003e1c6408c81c705aa2f5497281a50a2e10743af8729037600ec085811f0836047200fc093001a035c06f8089003e069428d80590272051404782e2804b003428d800301be035c02c8af300ca027c09c8069004a0b8c08f8061118d00960b280890e1a0092034c7b102ce225c0b282f70ada022403440ab813e016204ac00d000a131c26280950446096c40087570a02016428d80a383ee02660338103032e01f4057895f012d02560028af3001a131c0e286730e1a06d2039c00d098e01642518095000602643dc8005068205dc386807301d635ac5c583e28133016408c851b02ee01e60398078812b02641368095001a037c02c82ad02ee0584381830e812b003406f805900ae028c0bb4011862a019a006c51b018a03040378059013e04e40d380ab02320254013817702561084007800d204e2abc57980bb0022100c38c805f0a2e107408591b70171031602c80c39ac604e2060c1770a3601640558073023201e628080788157009c06d405fa1a6417c02f811e81330a6c032409580b2023e34f813880f3000c05780bd04364c4202cc12f02620156095802980521352024c12b0e1d011e62f8e5e80870f5c03d4027818200041328001004e010c1544027804e00040828870806b1ebc1eb918c805b083c0264027a30e011c01380298002003a013c64d0331004605d8057023d000600090710516004404f8035000241c4024865510e204a2012c0250625004600090710d02000404781190e32107439480950022130c260865500920354838812f02ee030c03c80550a9220b40a3814119e100460009071012a195402480290186009c00890f1019e03541ec4029800204a4838402782560252008c0950256000404780110d961d7c9ef8001012a01e432a804901aa41c4527802701ae03f2013cae3005200b2008c001012a41c4024865500b2030c01385f10e7a262c00895ab10e50166000805920e1004600884d7092e18d204ac00120e21954024887104de03548f5800120e21954024887100b20202047c005013101e6000907102a204e432a8049000241c413788710186022406a81a702ca072c0c388730b6e039a000c00100f202060a4841c800300040d3801d23e2063c32a804910e202040e54079803a47c49d08001803a47c402480990002046400bcaf300de25bc04f80710006005c1af804b00ce0a3c80780968097105403c4001803a47c432a804910e202640008af300de012c04093b3011e000c4b785ef1ac622940898ede811f204c0c8900b0ab225ba03cd407020e4a640d88242802f104400b40538eaa09a2016d033003d00ae3fe81708053003405d8052803b00ac9218001276600a400e81e101ae0a843f1800c803b195402480d5003e06a40e7801d21f2030a015c09f00522bcc098802b025604bc006802d012a00d6098815e805b012432a80c30be200b406a9243031e03842be81cc805b055402b8078805700a49d980490caa000409b80ab097e12d401580c30bb2077439b896f0092195406a81a9201100ae0248001097e12d408a91390bb204ec39b808312dd00a632a872b0152170c57980490caa030c037802b005a01cc01a930d0ea2150c014841d00960eec5ce809c806b3de404f402b8caa0124061872b00022bcc015802d8262) (ReplayFast.packedGroup 5 0x2e00080bd00e21654001800701660044005800d015e0424009895d269600dc088814e801b168c48288cb0a1e003c07689b90285002e022841d001a0044106800a801b001c0848013024e4d2c01b808704b9002e0008011013a1dac05980bd0bbe000c0048d10800f000400587190022027405980bd001a05540a980ed000e046400b806d012e1db400c80af031a0424071801d0a1e03da00cc001012e02f4001809d0166003c7b7809b012200740258066802f02f404e841d02161dac0a494cf02120022003c0010e32001c010803d021603e2006c001017a000c005871900220274059812d026602bc2c885a3001e240448280ed211e23fc00b8119004210740068aee802f1c64a8c841d00da025c87285db009a00568b88066801700040058af300de0054057823b002202740598003017a006409984570b22168c007890501da23fc465815929f201ac20e8571004201f408c93a1002d0066000800b15e6005405e8009000602bc059801102aa054c076800f003a022c022802300c62e1476b4015825a05540a98057021203fc00f400b8682017400a800b02aa054c02b80bb0032042400fc04d01d225bc07a841c803b013c4b7401986820054005805d000202bc0a980ed02aa02cc00180bd001e013c048896f006a0382007c1932365002e00080b304ee04642f5800f0d4a14040968133004e1c2c0578003017a35d4249859125ba240448188d711a246cc56e84b301e202b40648431208a002c4458e7f05be0c7200ac001016609dc08c85eb001e1a941a08011013a05cc00c8501025a04cc3858015015e000c05e91510926164496e807d1202240c0c788d711a201c48d984b301e20684076843102b2002c035808500b6399473f81c104ea01ba00cc277001e1a9402e815502a600e4070818502da06240388019021200b405e401980020a6c03e80bb01da01ac05980af26fe42643d78233008a100c0904015800205cc059805d025a04cc057915100fa0a8439c40119ac600440404013825a060a008cd63009a02f40018011041e01c2008c0010eea02cc8bf81510106013c04690a10b4e05cc12a89df00fa05d406982a10469003639087290e5e046403e85f31281002600080b30a0a02ba002c0750839000602c8139025600140068011175a192439581dd00121d94387800108c64a4443982ad00620cf4087400983ba0044002800d175a192439580ef08d6205c30280030e021b8c31a800900823f0c661810f01960ba419b833d0e32544c03f80a7059d00260068054800b00340088bad102e0774001800500b204ac03d800f08d602dc00a87010dc6037c00986450032))) (q (ReplayFast.packedGroup 4 0x842c9841c800b003c0038139000a004400ac001000602f405985a31202423c033800b012e008408c85db1ac60272008c001017a001405985df000e04e400780670022002c04b8003083a1da400a81190c2e005c04e817d0cf619cc6888635076e1afc38c40178002000c05e80b30b46240c80680bf125604d438c40158002025c20e8769017a02cc2d18901211e019c3dc919f0cc6204c16e8f58800b000405980bd001e019c0058097000604f48e1801525ba24048478005002604642ed809c802b02f42c980450839004e0618006800b000405980bd0bbe001c09c800b012e000c010841d0252029405487691a2218d48a28004801f023c003400b8016003c0044011813e001a007c0070ab21bb420c87b30036017a005c00711e604e2004c139000f000400880b3013a000c05e800b015e00240268007012e3dbc0d58066800f001c004912b0099002600580af017a00240038011018e003600081ef0166124c05e85df0bf2000c04e8097021a1db4074841d004204643d090e50ad6255c4ac85550aae436c2dd81f12321002e00080bd00220274059812d00160134074841d00421acc0228119012e04342878591067d002e00381a702124672003c96f017a000c0038011013a002c0968117015e003482f8096801b00040598f6f0029) (q (ReplayFast.packedGroup 2 0x2cc05e85a3120a23fc481900d1202423c2c8800b012e001c00480670422013400a841d002602740be85db0232009c008807d026a37cc4ef80b10e31004600185a10a9e58844668718801329b4004400f8002048c00340058002002c04b80b30006001c0078067000a02bc08186db2a1e240405e80e528aa) (ReplayFast.packedGroup 1 0x400580970166000c0038005015e004c04e841700ce003c006869f00990016003809f0002000c0078005016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37486 : (runProg 6 (evenMask 217) (s37486,get4 s37486 0) p37486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h81 h88 h92 h93 h96 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R Z4904 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6298,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7205 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z167,Z3540,Z167,Z167⟩,⟨Z1006,(R Z5157 u78 78),Z1006,Z1006⟩,⟨(R u116 Z1875 116),(R Z6494 u92 92),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z7434 u92 92),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩⟩,⟨⟨Z331,Z3758,Z331,Z331⟩,⟨Z1190,(R (R Z5548 u32 32) u96 96),Z1190,Z1190⟩,⟨Z2049,Z6749,Z2049,Z2049⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z7577 u88 88),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩⟩,⟨⟨Z484,(R Z4184 u78 78),Z484,Z484⟩,⟨Z1353,Z5972,Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z6916,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3047,Z7721,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4992 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1618,Z6346,Z1618,Z1618⟩,⟨(R u113 Z2506 113),(R Z7238 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3578,Z189,Z189⟩,⟨(R u93 Z1076 93),(R (R Z5270 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1939,(R Z6542 u92 92),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7454,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z350,Z3816,Z350,Z350⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R Z5663 u32 32) u96 96),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2082,(R Z6796 u92 92),Z2082,Z2082⟩,⟨Z2946,Z7621,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,Z6016,Z1385,Z1385⟩,⟨(R u107 Z2272 107),(R Z6982 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3108 45),(R Z7752 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u81 81),(R Z5075 u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1770,Z6388,Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z7264,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u88 88),(R (R Z5373 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,Z6598,Z1981,Z1981⟩,⟨(R u120 Z2772 120),(R Z7503 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z367 16),Z3863,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1307,(R (R Z5762 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2178,(R Z6839 u92 92),Z2178,Z2178⟩,⟨Z2978,(R Z7653 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z589,(R Z4754 u78 78),Z589,Z589⟩,⟨Z1428,Z6102,Z1428,Z1428⟩,⟨(R u109 Z2315 109),Z7025,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3173,Z7783,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,(R (R Z5110 u78 78) u112 112),Z982,Z982⟩,⟨(R u107 Z1827 107),Z6442,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7407,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3688,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,(R (R (R Z5465 u22 22) u32 32) u96 96),Z1159,Z1159⟩,⟨Z2017,Z6702,Z2017,Z2017⟩,⟨(R u120 Z2815 120),Z7532,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3984,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1323,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1323,Z1323⟩,⟨(R u43 Z2222 43),Z6868,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2996,(R Z7687 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4805 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1513 93),Z6182,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2332 45),(R Z7136 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z7838,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3276,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z779 16),(R Z4915 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1591,(R Z6310 u92 92),Z1591,Z1591⟩,⟨(R u16 Z2454 16),Z7214,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z175,Z3547,Z175,Z175⟩,⟨(R u116 Z1025 116),(R Z5170 u78 78),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1880 116),Z6510,(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨Z2681,Z7440,Z2681,Z2681⟩⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,⟨Z1194,(R (R Z5588 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2054,(R Z6754 u92 92),Z2054,Z2054⟩,⟨(R u120 (R u116 Z2878 116) 120),(R Z7588 u92 92),(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩⟩,⟨⟨Z495,(R (R Z4276 u32 32) u96 96),Z495,Z495⟩,⟨(R Z1357 u92 92),(R Z5982 u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2243 43),Z6937,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3074 u52 52),(R Z7733 u92 92),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),(R (R Z5014 u32 32) u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z7244,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3585,Z193,Z193⟩,⟨(R Z1091 u81 81),(R (R Z5275 u32 32) u96 96),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1956,(R Z6558 u92 92),Z1956,Z1956⟩,⟨Z2751,Z7459,Z2751,Z2751⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1278,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1278,Z1278⟩,⟨(R u120 Z2091 120),(R Z6808 u92 92),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2959,(R (R Z7633 u88 88) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4584 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),Z6034,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2294 u112 112),(R Z6994 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u109 Z3137 109),(R Z7758 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R Z5081 u78 78),Z936,Z936⟩,⟨Z1775,Z6396,Z1775,Z1775⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7276,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R Z268 u22 22),Z3653,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1147 u88 88),(R (R (R Z5377 u32 32) u96 96) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1986,Z6626,Z1986,Z1986⟩,⟨(R u120 Z2776 120),(R Z7512 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z371 16),Z3875,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1311,(R (R Z5767 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2201,(R Z6845 u92 92),Z2201,Z2201⟩,⟨Z2984,(R Z7658 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z613 u80 80),(R Z4761 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6124 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z7070 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3181,Z7791,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z139,Z139⟩,⟨(R Z986 u81 81),(R Z5119 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1837,(R Z6458 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7413 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1164,(R (R (R Z5470 u22 22) u32 32) u96 96),Z1164,Z1164⟩,⟨Z2022,(R Z6719 u88 88),Z2022,Z2022⟩,⟨(R u120 Z2819 120),Z7537,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4011 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5826,Z1327,Z1327⟩,⟨(R u107 Z2226 107),Z6873,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),(R Z7691 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z685 16),Z4824,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1517 93),(R Z6194 u92 92),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2336 45),Z7141,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3220,Z7852,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3301 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z786 16),Z4944,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1610 93),Z6318,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2491 49),Z7226,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3555,Z180,Z180⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R Z5198 u32 32) u96 96),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1890,Z6524,Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7444 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z342,Z3769,Z342,Z342⟩,⟨(R Z1198 u88 88),(R (R Z5611 u32 32) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2062,Z6758,Z2062,Z2062⟩,⟨Z2893,(R Z7596 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z505,(R (R Z4384 u32 32) u96 96),Z505,Z505⟩,⟨Z1362,(R Z5992 u92 92),Z1362,Z1362⟩,⟨(R u43 Z2247 43),(R Z6947 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3078 u52 52),(R Z7738 u92 92),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u22 22),(R (R Z5019 u32 32) u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1743,(R Z6362 u92 92),Z1743,Z1743⟩,⟨(R u113 Z2516 113),(R Z7250 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3602,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z5310,Z1129,Z1129⟩,⟨Z1965,Z6570,Z1965,Z1965⟩,⟨(R Z2759 u22 22),Z7477,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u16 Z358 16),Z3845,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1283,(R (R Z5753 u32 32) u96 96),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6820 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2965,(R Z7641 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1411 u92 92),(R Z6056 u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2307 45),(R Z7000 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3145 109),Z7770,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,(R (R Z5093 u22 22) u78 78),Z959,Z959⟩,⟨Z1781,(R Z6410 u92 92),Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7288,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3672,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1151,Z5390,Z1151,Z1151⟩,⟨Z1990,Z6642,Z1990,Z1990⟩,⟨Z2787,(R Z7522 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1315,(R (R Z5772 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2205,Z6849,Z2205,Z2205⟩,⟨Z2988,(R Z7671 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4791,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),Z6140,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z7098,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3197,Z7796,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z159,Z159⟩,⟨Z991,(R (R (R Z5148 u32 32) u78 78) u96 96),Z991,Z991⟩,⟨(R Z1858 u52 52),(R Z6470 u88 88),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u120 (R u116 Z2660 116) 120),(R Z7423 u88 88),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨Z320,Z3716,Z320,Z320⟩,⟨Z1168,(R (R Z5511 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2035,Z6729,Z2035,Z2035⟩,⟨(R u120 Z2823 120),Z7545,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z455,(R (R Z4084 u32 32) u96 96),Z455,Z455⟩,⟨Z1339,(R Z5855 u112 112),Z1339,Z1339⟩,⟨(R u107 Z2230 107),Z6892,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3031 107),(R Z7696 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4859 u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),Z6206,(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u109 Z2360 109),Z7191,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z795 16),(R Z4958 u22 22),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1614 93),Z6334,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2496 49),(R Z7231 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z185,Z3569,Z185,Z185⟩,⟨(R Z1068 u29 29),(R (R Z5237 u32 32) u96 96),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u109 Z1925 109),Z6532,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7450 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z346,Z3810,Z346,Z346⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R Z5616 u32 32) u96 96),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2076,(R Z6783 u92 92),Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z7602,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,(R (R Z4556 u32 32) u96 96),Z509,Z509⟩,⟨Z1377,Z6002,Z1377,Z1377⟩,⟨(R u43 Z2251 43),(R Z6973 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u116 Z3092 116),(R Z7746 u92 92),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,(R Z5061 u78 78),Z923,Z923⟩,⟨Z1754,Z6372,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z7255 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R (R Z5342 u32 32) u96 96),Z1139,Z1139⟩,⟨Z1975,Z6588,Z1975,Z1975⟩,⟨(R u120 Z2764 120),(R Z7491 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,Z3859,Z363,Z363⟩,⟨(R u93 Z1292 93),(R (R Z5758 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2155,(R Z6829 u92 92),Z2155,Z2155⟩,⟨Z2972,(R (R Z7646 u88 88) u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u16 Z576 16),Z4732,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1421,Z6078,Z1421,Z1421⟩,⟨(R u45 Z2311 45),Z7006,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3158,Z7776,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,(R (R (R Z5105 u32 32) u78 78) u96 96),Z971,Z971⟩,⟨(R u43 Z1792 43),Z6426,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z7401 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3682,Z285,Z285⟩,⟨Z1155,(R (R (R Z5433 u22 22) u32 32) u96 96),Z1155,Z1155⟩,⟨Z1994,Z6666,Z1994,Z1994⟩,⟨Z2805,(R Z7527 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3885,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1319,(R (R Z5777 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u43 Z2213 43),Z6854,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2992,(R Z7677 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z657 109),Z4797,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1506 93),Z6162,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2328 109),(R Z7117 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,Z7821,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z163,Z3521,Z163,Z163⟩,⟨Z997,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z997,Z997⟩,⟨(R Z1863 u52 52),(R Z6484 u88 88),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u120 (R u116 Z2666 116) 120),(R Z7428 u88 88),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨Z325,Z3733,Z325,Z325⟩,⟨Z1186,(R (R Z5543 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2044,Z6739,Z2044,Z2044⟩,⟨Z2839,Z7564,Z2839,Z2839⟩⟩,⟨⟨Z475,(R (R (R Z4152 u32 32) u78 78) u96 96),Z475,Z475⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨(R u107 Z2235 107),Z6906,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),Z7703,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,(R (R (R Z4863 u32 32) u96 96) u112 112),Z750,Z750⟩,⟨(R u93 Z1550 93),Z6226,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7196,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3265,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z775 u80 80),(R Z4907 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1572,(R Z6304 u88 88),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7206,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z172,Z3543,Z172,Z172⟩,⟨(R Z1014 u52 52),(R Z5158 u78 78),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1876,(R Z6496 u92 92),Z1876,Z1876⟩,⟨(R u120 (R u116 Z2673 116) 120),Z7435,(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩⟩,⟨⟨Z332,Z3759,Z332,Z332⟩,⟨Z1191,(R (R Z5549 u32 32) u96 96),Z1191,Z1191⟩,⟨Z2050,Z6751,Z2050,Z2050⟩,⟨(R u120 (R u116 Z2872 116) 120),(R Z7578 u92 92),(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩⟩,⟨⟨Z485,(R (R Z4213 u32 32) u96 96),Z485,Z485⟩,⟨(R Z1354 u92 92),Z5974,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2240 107),(R Z6934 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z7722,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4996,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1623 u96 96),Z6348,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2507 113),Z7239,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3579,Z190,Z190⟩,⟨(R u93 Z1077 93),(R (R Z5271 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z6548 u92 92),Z1943,Z1943⟩,⟨Z2731,Z7455,Z2731,Z2731⟩⟩,⟨⟨Z351,Z3817,Z351,Z351⟩,⟨Z1254,(R (R Z5664 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u120 Z2085 120),Z6797,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2949,Z7622,Z2949,Z2949⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,Z6018,Z1397,Z1397⟩,⟨(R u107 Z2276 107),Z6990,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3117 45),(R Z7753 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u81 81),(R (R (R Z5078 u32 32) u78 78) u96 96),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1771,Z6390,Z1771,Z1771⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7266,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z244,Z3639,Z244,Z244⟩,⟨(R Z1144 u88 88),(R (R Z5374 u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,Z6599,Z1982,Z1982⟩,⟨(R u120 Z2773 120),(R Z7506 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 Z368 16),Z3866,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1308,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1308,Z1308⟩,⟨Z2195,(R Z6841 u92 92),Z2195,Z2195⟩,⟨Z2979,(R Z7654 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z593,(R (R (R Z4758 u32 32) u78 78) u96 96),Z593,Z593⟩,⟨Z1429,Z6110,Z1429,Z1429⟩,⟨(R u109 Z2316 109),Z7026,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z7784,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u81 81),(R Z5113 u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u107 Z1828 107),(R Z6450 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7408,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3690,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (R (R Z5466 u22 22) u32 32) u96 96),Z1160,Z1160⟩,⟨Z2018,Z6710,Z2018,Z2018⟩,⟨(R u120 Z2816 120),Z7533,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3988,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1324,(R (R Z5786 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u43 Z2223 43),Z6870,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2997,(R Z7688 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z674 16),(R Z4806 u22 22),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1514 93),(R Z6186 u88 88),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2333 45),Z7137,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3210,Z7839,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z781 16),(R Z4919 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1592,(R Z6312 u92 92),Z1592,Z1592⟩,⟨(R u16 Z2455 16),Z7216,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z176,Z3550,Z176,Z176⟩,⟨(R u116 Z1031 116),(R Z5171 u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1882 116),Z6512,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u49 Z2682 49),Z7441,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z336,Z3763,Z336,Z336⟩,⟨(R Z1195 u88 88),(R (R Z5608 u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2056,Z6755,Z2056,Z2056⟩,⟨(R u120 Z2880 120),(R Z7590 u92 92),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z499,(R (R (R Z4332 u22 22) u32 32) u96 96),Z499,Z499⟩,⟨(R Z1359 u92 92),(R Z5984 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2244 43),Z6939,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3075,(R Z7734 u92 92),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u22 22),(R (R Z5015 u32 32) u96 96),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z7246,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3598,Z194,Z194⟩,⟨Z1126,(R (R Z5276 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1959,(R Z6562 u92 92),Z1959,Z1959⟩,⟨(R (R Z2756 u22 22) u56 56),Z7460,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z355 16),Z3825,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1279 u29 29),(R (R Z5669 u32 32) u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u120 Z2094 120),Z6809,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2960,(R Z7634 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4588 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),Z6046,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6995 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3139 109),(R Z7764 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,⟨Z941,(R Z5082 u78 78),Z941,Z941⟩,⟨Z1778,Z6400,Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7277,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3654,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1148,(R (R Z5379 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1987,Z6628,Z1987,Z1987⟩,⟨Z2778,Z7513,Z2778,Z2778⟩⟩,⟨⟨Z372,Z3876,Z372,Z372⟩,⟨Z1312,(R (R Z5768 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2202,(R Z6846 u92 92),Z2202,Z2202⟩,⟨Z2985,(R Z7659 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4774 u32 32) u96 96),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(R Z6130 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z7073,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3182,Z7792,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R Z988 u81 81),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1838,(R Z6460 u88 88),Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z7416,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3712,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1165,(R (R (R Z5471 u22 22) u32 32) u96 96),Z1165,Z1165⟩,⟨Z2026,(R Z6721 u92 92),Z2026,Z2026⟩,⟨(R u120 Z2820 120),Z7538,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4012 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1332,(R Z5830 u112 112),Z1332,Z1332⟩,⟨(R u107 Z2227 107),Z6880,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),(R Z7693 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z688,Z4825,Z688,Z688⟩,⟨(R u93 Z1518 93),(R Z6196 u92 92),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2337 45),Z7142,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3313 u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z788 16),Z4946,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1611 93),Z6322,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2492 49),(R Z7227 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z181,Z3557,Z181,Z181⟩,⟨(R (R Z1064 u22 22) u29 29),(R (R (R Z5212 u22 22) u32 32) u96 96),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨(R u45 Z1892 45),Z6526,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z7445 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z343,Z3771,Z343,Z343⟩,⟨(R Z1199 u88 88),(R (R (R Z5612 u32 32) u96 96) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2064,Z6760,Z2064,Z2064⟩,⟨(R u49 Z2902 49),Z7598,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4388,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1365,Z5994,Z1365,Z1365⟩,⟨(R u43 Z2248 43),(R Z6949 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u116 Z3080 116),(R Z7739 u92 92),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,(R (R Z5020 u32 32) u96 96),Z920,Z920⟩,⟨Z1744,(R Z6364 u92 92),Z1744,Z1744⟩,⟨(R u113 Z2518 113),(R Z7251 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R (R (R Z5317 u22 22) u32 32) u96 96),Z1130,Z1130⟩,⟨Z1967,Z6574,Z1967,Z1967⟩,⟨(R (R Z2760 u22 22) u56 56),Z7478,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z359,Z3847,Z359,Z359⟩,⟨Z1284,(R (R Z5754 u32 32) u96 96),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6823 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2968,(R Z7642 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z557 107),(R Z4676 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1415,(R Z6062 u92 92),Z1415,Z1415⟩,⟨(R u45 Z2308 45),Z7002,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7772,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,(R (R Z5094 u22 22) u78 78),Z960,Z960⟩,⟨Z1782,Z6414,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7291,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3674,Z276,Z276⟩,⟨Z1152,Z5391,Z1152,Z1152⟩,⟨Z1991,Z6646,Z1991,Z1991⟩,⟨Z2801,(R Z7523 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z383,Z3882,Z383,Z383⟩,⟨Z1316,(R (R Z5773 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2206,Z6850,Z2206,Z2206⟩,⟨Z2989,(R Z7672 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u45 Z622 45),Z4792,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1498 93),Z6142,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z7109 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3200,Z7802,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z160,Z3512,Z160,Z160⟩,⟨Z992,(R (R (R Z5149 u32 32) u78 78) u96 96),Z992,Z992⟩,⟨Z1859,(R Z6478 u88 88),Z1859,Z1859⟩,⟨(R u120 (R u116 Z2661 116) 120),(R (R Z7424 u88 88) u92 92),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩⟩,⟨⟨Z321,Z3719,Z321,Z321⟩,⟨Z1173,Z5513,Z1173,Z1173⟩,⟨Z2038,Z6730,Z2038,Z2038⟩,⟨Z2828,Z7554,Z2828,Z2828⟩⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,⟨Z1340,(R Z5866 u112 112),Z1340,Z1340⟩,⟨(R u107 Z2232 107),Z6895,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3033 107),Z7699,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4860 u32 32) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),Z6210,(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u109 Z2361 109),(R Z7192 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u16 Z802 16) u32 32),(R Z4960 u22 22),(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨Z1615,Z6338,Z1615,Z1615⟩,⟨(R u49 Z2499 49),(R Z7232 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z186,Z3570,Z186,Z186⟩,⟨(R u93 Z1070 93),(R (R Z5248 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1930 109),(R Z6534 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z7451 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z347,Z3811,Z347,Z347⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5638 u112 112),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u120 Z2078 120),Z6784,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2934 113),Z7604,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4560 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1381,Z6006,Z1381,Z1381⟩,⟨(R u43 Z2252 43),(R Z6976 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u116 Z3095 116),(R Z7747 u92 92),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R (R Z5063 u32 32) u78 78) u96 96),Z926,Z926⟩,⟨Z1755,Z6374,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7256 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5353 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1976,Z6590,Z1976,Z1976⟩,⟨Z2769,Z7492,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z364 16),Z3860,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1293 93),(R (R Z5759 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,Z6830,Z2175,Z2175⟩,⟨Z2973,(R (R Z7650 u88 88) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4741 u32 32) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1422,Z6086,Z1422,Z1422⟩,⟨(R u45 Z2312 45),Z7008,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3162,Z7778,Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R Z5106 u78 78),Z979,Z979⟩,⟨(R u107 Z1815 107),Z6434,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2590 49),Z7402,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z3683,Z286,Z286⟩,⟨Z1156,(R Z5435 u22 22),Z1156,Z1156⟩,⟨Z1995,Z6670,Z1995,Z1995⟩,⟨Z2807,(R Z7528 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z401 u80 80),Z3886,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1320,(R (R Z5778 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u43 Z2214 43),Z6855,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2993,(R Z7683 u88 88),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z659 109),Z4798,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1507 93),Z6174,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R Z7128 u92 92),Z2329,Z2329⟩,⟨Z3206,Z7822,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z164,Z3522,Z164,Z164⟩,⟨Z1000,(R (R (R Z5154 u32 32) u78 78) u96 96),Z1000,Z1000⟩,⟨(R u116 Z1866 116),(R Z6486 u88 88),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z7431 u88 88),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨Z1187,(R (R Z5544 u32 32) u96 96),Z1187,Z1187⟩,⟨Z2046,Z6742,Z2046,Z2046⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z7569 u88 88),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨Z478,(R Z4160 u78 78),Z478,Z478⟩,⟨Z1350,Z5958,Z1350,Z1350⟩,⟨(R u107 Z2236 107),(R Z6907 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),Z7704,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z764,(R (R Z4865 u32 32) u96 96),Z764,Z764⟩,⟨(R u93 Z1552 93),Z6230,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7200,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3267,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z776,(R (R (R Z4911 u32 32) u78 78) u96 96),Z776,Z776⟩,⟨Z1589,Z6306,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7208,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z173,Z3545,Z173,Z173⟩,⟨Z1018,(R Z5165 u78 78),Z1018,Z1018⟩,⟨(R u116 Z1877 116),Z6498,(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u116 Z2674 116),Z7437,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z333,Z3760,Z333,Z333⟩,⟨Z1192,(R (R Z5550 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2051,(R Z6752 u88 88),Z2051,Z2051⟩,⟨(R u120 Z2874 120),Z7586,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z488,(R (R Z4215 u32 32) u96 96),Z488,Z488⟩,⟨(R Z1355 u92 92),Z5976,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2241 107),Z6935,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,Z7728,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R (R Z5012 u32 32) u96 96),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6350,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z7241,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3581,Z191,Z191⟩,⟨(R u93 Z1082 93),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,(R Z6554 u92 92),Z1953,Z1953⟩,⟨Z2734,Z7457,Z2734,Z2734⟩⟩,⟨⟨Z352,Z3818,Z352,Z352⟩,⟨(R Z1275 u29 29),(R (R Z5665 u32 32) u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u120 Z2087 120),Z6800,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2953,Z7630,Z2953,Z2953⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1403,Z6022,Z1403,Z1403⟩,⟨(R u107 Z2277 107),Z6991,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3119 45),(R Z7755 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u81 81),(R Z5079 u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1772,Z6392,Z1772,Z1772⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7270,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨(R Z1145 u88 88),(R (R Z5375 u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,Z6600,Z1984,Z1984⟩,⟨(R u120 Z2774 120),(R Z7510 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z369,Z3868,Z369,Z369⟩,⟨Z1309,(R (R Z5765 u32 32) u96 96),Z1309,Z1309⟩,⟨Z2197,(R Z6842 u92 92),Z2197,Z2197⟩,⟨Z2982,(R Z7656 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z606,(R Z4759 u78 78),Z606,Z606⟩,⟨Z1433,Z6116,Z1433,Z1433⟩,⟨(R u109 Z2317 109),Z7033,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3179,Z7785,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u81 81),(R Z5115 u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u107 Z1830 107),(R (R Z6454 u88 88) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7410,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z296,Z3707,Z296,Z296⟩,⟨Z1161,(R (R (R Z5467 u22 22) u32 32) u96 96),Z1161,Z1161⟩,⟨Z2020,Z6712,Z2020,Z2020⟩,⟨(R u120 Z2817 120),Z7535,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z406,Z3997,Z406,Z406⟩,⟨Z1325,(R (R Z5787 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u43 Z2224 43),Z6871,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2998,(R Z7689 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4816 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1515 93),(R Z6188 u88 88),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2334 45),Z7138,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z7841,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3292 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z782 16),(R (R Z4927 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1593 u29 29) u32 32),Z6314,(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨Z2456,(R Z7217 u92 92),Z2456,Z2456⟩⟩,⟨⟨Z178,Z3551,Z178,Z178⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5173 u78 78) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u116 Z1883 116),Z6518,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u49 Z2688 49),Z7442,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨(R Z1196 u88 88),(R (R Z5609 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2058,Z6756,Z2058,Z2058⟩,⟨(R u120 (R u116 Z2883 116) 120),(R Z7591 u92 92),(R u120 (R u116 Z2883 116) 120),(R u120 (R u116 Z2883 116) 120)⟩⟩,⟨⟨Z500,(R Z4340 u22 22),Z500,Z500⟩,⟨Z1360,Z5986,Z1360,Z1360⟩,⟨(R u43 Z2245 43),Z6944,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3076 u52 52),(R Z7735 u92 92),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u22 22),(R (R (R Z5016 u32 32) u96 96) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1731,Z6358,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z7247,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3599,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,Z5300,Z1127,Z1127⟩,⟨Z1962,(R Z6564 u92 92),Z1962,Z1962⟩,⟨(R (R Z2757 u22 22) u56 56),Z7467,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨(R Z1280 u29 29),(R (R Z5670 u32 32) u96 96),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R Z2097 u112 112),Z6812,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2961,(R Z7636 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),Z6050,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6997 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7765 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨Z957,(R Z5086 u78 78),Z957,Z957⟩,⟨Z1779,(R Z6402 u88 88),Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7281,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3656,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1149,(R (R Z5380 u32 32) u96 96),Z1149,Z1149⟩,⟨Z1988,Z6630,Z1988,Z1988⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z373 16),Z3878,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1313,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2203,(R Z6847 u92 92),Z2203,Z2203⟩,⟨Z2986,(R Z7666 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4789 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1495 93),Z6134,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z7085 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3184,Z7793,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z149,Z3503,Z149,Z149⟩,⟨Z989,(R Z5132 u78 78),Z989,Z989⟩,⟨Z1844,(R Z6464 u88 88),Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z7421,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨Z1166,(R (R (R Z5472 u22 22) u32 32) u96 96),Z1166,Z1166⟩,⟨Z2029,Z6722,Z2029,Z2029⟩,⟨(R u120 Z2821 120),Z7542,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4068,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R Z5838 u112 112),Z1333,Z1333⟩,⟨(R u107 Z2228 107),(R Z6889 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),(R Z7694 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z696,(R (R Z4828 u32 32) u96 96),Z696,Z696⟩,⟨Z1519,Z6198,Z1519,Z1519⟩,⟨(R u45 Z2338 45),Z7143,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z790 16),(R Z4954 u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1612 93),Z6326,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2494 49),(R (R Z7228 u88 88) u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z182,Z3559,Z182,Z182⟩,⟨(R Z1065 u22 22),(R (R Z5225 u32 32) u96 96),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1918 109),Z6528,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R Z7447 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z344,Z3773,Z344,Z344⟩,⟨Z1207,(R (R Z5614 u32 32) u96 96),Z1207,Z1207⟩,⟨Z2067,Z6762,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7599,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4432 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1371,Z5996,Z1371,Z1371⟩,⟨(R u43 Z2249 43),Z6950,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u116 Z3083 116),(R Z7740 u92 92),(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z5030,Z921,Z921⟩,⟨Z1748,Z6366,Z1748,Z1748⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7253 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3606,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,(R (R Z5330 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1970,Z6578,Z1970,Z1970⟩,⟨(R u120 Z2762 120),Z7487,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨(R u93 Z1286 93),(R (R Z5755 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6827 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2970,(R (R Z7643 u88 88) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z558 107),Z4692,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1416,Z6066,Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z7003,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7774,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R (R Z5096 u22 22) u78 78),Z967,Z967⟩,⟨Z1784,Z6418,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7292,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3675,Z277,Z277⟩,⟨Z1153,(R Z5392 u112 112),Z1153,Z1153⟩,⟨Z1992,Z6650,Z1992,Z1992⟩,⟨Z2802,(R Z7524 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨Z1317,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1317,Z1317⟩,⟨(R u43 Z2210 43),Z6852,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2990,(R Z7675 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u45 Z625 45),(R Z4794 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1499 93),Z6158,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z7112 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3202,Z7814,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨Z994,(R (R (R Z5150 u32 32) u78 78) u96 96),Z994,Z994⟩,⟨(R Z1861 u52 52),(R Z6480 u88 88),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u116 Z2662 116),(R Z7425 u88 88),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z323,Z3722,Z323,Z323⟩,⟨Z1174,(R (R Z5522 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2041,(R Z6736 u88 88),Z2041,Z2041⟩,⟨Z2831,Z7555,Z2831,Z2831⟩⟩,⟨⟨Z471,(R (R (R Z4149 u32 32) u78 78) u96 96),Z471,Z471⟩,⟨Z1341,(R Z5867 u112 112),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6902,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3035 107),Z7701,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4861 u32 32) u96 96),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R (R (R Z1543 u22 22) u29 29) u32 32),Z6218,(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R (R Z1543 u22 22) u29 29) u32 32)⟩,⟨(R u109 Z2363 109),Z7193,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4969 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1616,Z6342,Z1616,Z1616⟩,⟨(R u49 Z2502 49),(R Z7236 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z187,Z3572,Z187,Z187⟩,⟨Z1071,(R (R Z5268 u32 32) u96 96),Z1071,Z1071⟩,⟨(R u109 Z1931 109),(R Z6536 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7452 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,Z3813,Z348,Z348⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R Z5644 u112 112),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨Z2079,Z6787,Z2079,Z2079⟩,⟨(R u113 Z2937 113),Z7611,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4564 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1382,Z6008,Z1382,Z1382⟩,⟨(R u107 Z2270 107),(R Z6980 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3101 u92 92),(R Z7748 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z5070 u78 78),Z927,Z927⟩,⟨Z1756,Z6378,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z7261,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,Z5355,Z1141,Z1141⟩,⟨Z1979,Z6594,Z1979,Z1979⟩,⟨Z2770,Z7499,Z2770,Z2770⟩⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨(R u93 Z1299 93),(R (R Z5760 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,Z6833,Z2176,Z2176⟩,⟨Z2975,(R (R Z7651 u88 88) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z579,(R Z4752 u78 78),Z579,Z579⟩,⟨Z1423,Z6090,Z1423,Z1423⟩,⟨(R u109 Z2313 109),Z7015,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3169,Z7779,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R Z5107 u78 78),Z980,Z980⟩,⟨(R u107 Z1818 107),Z6438,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z7404,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3684,Z289,Z289⟩,⟨Z1157,(R (R (R Z5444 u22 22) u32 32) u96 96),Z1157,Z1157⟩,⟨Z1996,Z6690,Z1996,Z1996⟩,⟨(R Z2809 u56 56),(R Z7529 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z3976,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1321,(R (R (R Z5780 u32 32) u96 96) u112 112),Z1321,Z1321⟩,⟨(R u43 Z2217 43),Z6857,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2994,(R Z7685 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4799 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1509 93),Z6178,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),(R Z7131 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3207,Z7829,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z165,Z3524,Z165,Z165⟩,⟨Z1001,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1001,Z1001⟩,⟨(R u116 Z1869 116),(R Z6488 u88 88),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u116 Z2669 116),(R Z7432 u88 88),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z329,Z3739,Z329,Z329⟩,⟨Z1188,(R (R Z5545 u32 32) u96 96),Z1188,Z1188⟩,⟨Z2047,Z6746,Z2047,Z2047⟩,⟨(R u120 Z2868 120),(R Z7572 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z480,(R Z4168 u78 78),Z480,Z480⟩,⟨Z1351,Z5962,Z1351,Z1351⟩,⟨(R u107 Z2237 107),Z6910,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),Z7716,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4866 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1554 93),Z6294,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7201,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3270,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z778 16),(R Z4914 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1590,Z6308,Z1590,Z1590⟩,⟨(R u16 Z2453 16),Z7212,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z174,Z3546,Z174,Z174⟩,⟨(R u116 Z1019 116),(R (R Z5167 u78 78) u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1879 116),Z6506,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u116 Z2678 116),Z7438,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨Z1193,(R Z5579 u112 112),Z1193,Z1193⟩,⟨Z2053,Z6753,Z2053,Z2053⟩,⟨(R u120 (R u116 Z2877 116) 120),Z7587,(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩⟩,⟨⟨Z489,(R (R Z4216 u32 32) u96 96),Z489,Z489⟩,⟨(R Z1356 u92 92),Z5978,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2242,(R Z6936 u92 92),Z2242,Z2242⟩,⟨(R Z3073 u52 52),Z7732,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,(R (R Z5013 u32 32) u96 96),Z898,Z898⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6352,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7242,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3582,Z192,Z192⟩,⟨(R u93 Z1083 93),(R (R Z5274 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1955,(R Z6556 u92 92),Z1955,Z1955⟩,⟨Z2742,Z7458,Z2742,Z2742⟩⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,⟨(R Z1276 u29 29),(R (R Z5666 u32 32) u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2088,Z6805,Z2088,Z2088⟩,⟨Z2958,Z7632,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4580 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1404,Z6028,Z1404,Z1404⟩,⟨(R u107 Z2278 107),(R Z6992 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3134 109),(R Z7757 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z934 u81 81),(R Z5080 u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1774,Z6394,Z1774,Z1774⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7271,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z262,Z3652,Z262,Z262⟩,⟨Z1146,(R (R Z5376 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1985,Z6620,Z1985,Z1985⟩,⟨(R u120 Z2775 120),(R Z7511 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z370 16),Z3874,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1310,(R (R Z5766 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2200,(R Z6844 u92 92),Z2200,Z2200⟩,⟨Z2983,(R Z7657 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4760 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1434 u32 32),Z6118,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2319 109),Z7036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3180,Z7786,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u81 81),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1833,(R (R Z6456 u88 88) u92 92),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7412,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3708,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1162,(R (R (R (R Z5468 u22 22) u32 32) u96 96) u112 112),Z1162,Z1162⟩,⟨Z2021,Z6713,Z2021,Z2021⟩,⟨(R u120 Z2818 120),Z7536,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4009 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,(R (R Z5788 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u43 Z2225 43),Z6872,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,(R Z7690 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z683 16),(R Z4821 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1516 93),Z6190,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2335 45),Z7139,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3213,Z7842,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3295 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z784 16),(R (R Z4942 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1609 93),Z6316,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2490 49),Z7225,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3553,Z179,Z179⟩,⟨Z1042,(R Z5181 u78 78),Z1042,Z1042⟩,⟨Z1885,Z6522,Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7443,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,Z3767,Z341,Z341⟩,⟨(R Z1197 u88 88),(R (R Z5610 u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2060,Z6757,Z2060,Z2060⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7595 u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z501,Z4376,Z501,Z501⟩,⟨Z1361,(R Z5990 u92 92),Z1361,Z1361⟩,⟨(R u43 Z2246 43),Z6945,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u52 52),(R Z7737 u92 92),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R (R Z5018 u32 32) u96 96),Z907,Z907⟩,⟨Z1742,(R Z6361 u92 92),Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z7248 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3601,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,Z5301,Z1128,Z1128⟩,⟨Z1964,(R Z6568 u92 92),Z1964,Z1964⟩,⟨(R (R Z2758 u22 22) u56 56),Z7468,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z357,Z3842,Z357,Z357⟩,⟨(R u93 Z1281 93),(R (R Z5671 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6819 u88 88) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2962,(R Z7637 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z554 107),Z4616,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),(R Z6054 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6999 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3143 109),(R Z7768 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z958,(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),Z958,Z958⟩,⟨Z1780,Z6406,Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7282,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3671,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1150,(R (R Z5381 u32 32) u96 96),Z1150,Z1150⟩,⟨Z1989,Z6638,Z1989,Z1989⟩,⟨Z2785,Z7520,Z2785,Z2785⟩⟩,⟨⟨Z376,Z3880,Z376,Z376⟩,⟨Z1314,(R (R Z5771 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2204,Z6848,Z2204,Z2204⟩,⟨Z2987,(R Z7667 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4790,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1496 93),Z6136,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z7086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3185,Z7795,Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z158,Z158⟩,⟨Z990,(R Z5136 u78 78),Z990,Z990⟩,⟨Z1850,(R Z6466 u88 88),Z1850,Z1850⟩,⟨(R u120 (R u116 Z2659 116) 120),Z7422,(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z310,Z3715,Z310,Z310⟩,⟨Z1167,(R Z5482 u22 22),Z1167,Z1167⟩,⟨Z2032,Z6725,Z2032,Z2032⟩,⟨(R u120 Z2822 120),Z7544,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,(R Z5854 u112 112),Z1338,Z1338⟩,⟨(R u107 Z2229 107),(R Z6891 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3028 107),(R Z7695 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z724,(R (R Z4839 u32 32) u96 96),Z724,Z724⟩,⟨Z1538,Z6202,Z1538,Z1538⟩,⟨(R u45 Z2339 45),Z7144,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z792 16),(R (R (R Z4956 u22 22) u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1613 93),Z6328,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u49 Z2495 49),(R Z7229 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z184,Z3560,Z184,Z184⟩,⟨(R (R Z1067 u22 22) u29 29),Z5233,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u109 Z1924 109),Z6530,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z7449 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z345,Z3774,Z345,Z345⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R Z5615 u32 32) u96 96),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R Z2075 u56 56),Z6763,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2924 113),Z7601,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4476 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1374,Z5998,Z1374,Z1374⟩,⟨(R u43 Z2250 43),(R (R Z6972 u88 88) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u116 Z3089 116),(R Z7741 u92 92),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R Z5059 u78 78),Z922,Z922⟩,⟨Z1749,Z6368,Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z7254 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z5332,Z1138,Z1138⟩,⟨Z1973,Z6586,Z1973,Z1973⟩,⟨(R u120 Z2763 120),Z7488,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z361 16),Z3858,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1287 93),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6828 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2971,(R (R Z7645 u88 88) u92 92),Z2971,Z2971⟩⟩,⟨⟨Z565,(R Z4704 u112 112),Z565,Z565⟩,⟨Z1417,Z6074,Z1417,Z1417⟩,⟨(R u45 Z2310 45),Z7005,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7775,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R Z5103 u78 78),Z970,Z970⟩,⟨(R u43 Z1789 43),Z6422,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z7399 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z283,Z3680,Z283,Z283⟩,⟨Z1154,(R (R (R Z5421 u22 22) u32 32) u96 96),Z1154,Z1154⟩,⟨Z1993,Z6658,Z1993,Z1993⟩,⟨Z2804,(R Z7525 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z392,Z3884,Z392,Z392⟩,⟨Z1318,(R (R Z5776 u32 32) u96 96),Z1318,Z1318⟩,⟨(R u43 Z2212 43),Z6853,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2991,(R Z7676 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u45 Z627 45),Z4796,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1503 93),Z6160,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2327 109),(R Z7116 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3203,Z7817,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z162,Z3519,Z162,Z162⟩,⟨Z995,(R (R (R Z5151 u32 32) u78 78) u96 96),Z995,Z995⟩,⟨(R Z1862 u52 52),(R Z6482 u88 88),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R Z7427 u88 88),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨Z324,Z3724,Z324,Z324⟩,⟨Z1185,(R (R Z5542 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2043,(R Z6738 u92 92),Z2043,Z2043⟩,⟨Z2833,Z7562,Z2833,Z2833⟩⟩,⟨⟨Z472,(R (R (R Z4151 u32 32) u78 78) u96 96),Z472,Z472⟩,⟨Z1342,Z5954,Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R Z6905 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),Z7702,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4862 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1545 u22 22) u32 32),Z6222,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7195,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3325,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4981 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,Z6344,Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R Z7237 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,Z3575,Z188,Z188⟩,⟨Z1072,(R (R Z5269 u32 32) u96 96),Z1072,Z1072⟩,⟨(R u109 Z1936 109),(R Z6540 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),Z7453,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z349,Z3814,Z349,Z349⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5645 u112 112),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u120 Z2081 120),Z6792,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,Z7617,Z2942,Z2942⟩⟩,⟨⟨Z512,(R (R Z4568 u32 32) u96 96),Z512,Z512⟩,⟨Z1383,Z6014,Z1383,Z1383⟩,⟨(R u107 Z2271 107),(R Z6981 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,(R Z7750 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u81 81),(R Z5074 u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1768,Z6386,Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z7263,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1142 u88 88),Z5357,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1980,Z6597,Z1980,Z1980⟩,⟨(R u120 Z2771 120),Z7500,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z366,Z3862,Z366,Z366⟩,⟨(R Z1304 u81 81),(R (R Z5761 u32 32) u96 96),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2177,Z6837,Z2177,Z2177⟩,⟨Z2976,(R Z7652 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4753 u22 22) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1427,Z6094,Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z7021,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3171,Z7781,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z981,(R Z5109 u78 78),Z981,Z981⟩,⟨(R u107 Z1819 107),Z6440,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7405,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z292,Z3686,Z292,Z292⟩,⟨Z1158,(R (R (R Z5464 u22 22) u32 32) u96 96),Z1158,Z1158⟩,⟨Z2006,Z6694,Z2006,Z2006⟩,⟨(R Z2810 u56 56),(R Z7530 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z3980 u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1322,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1322,Z1322⟩,⟨(R u43 Z2218 43),Z6863,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2995,(R Z7686 u88 88),Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4803 u22 22) u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1510 93),Z6180,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2331 45),(R Z7134 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3208,Z7831,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z166,Z3525,Z166,Z166⟩,⟨Z1003,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1003,Z1003⟩,⟨(R u116 Z1873 116),(R Z6492 u88 88),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R Z7433 u88 88),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨Z330,Z3756,Z330,Z330⟩,⟨Z1189,(R (R (R Z5546 u32 32) u96 96) u112 112),Z1189,Z1189⟩,⟨Z2048,Z6747,Z2048,Z2048⟩,⟨(R u120 Z2869 120),(R Z7576 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z483,(R (R Z4172 u78 78) u112 112),Z483,Z483⟩,⟨Z1352,Z5970,Z1352,Z1352⟩,⟨(R u107 Z2238 107),Z6915,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z7717,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4867 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1563,Z6296,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7204,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37486 ok37486)
