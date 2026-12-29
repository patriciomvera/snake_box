import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s27508 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202021) (lf 3589) (lf 3589)) (node (lf 13838863879) (lf 12527378394136) (lf 13838863879) (lf 13838863879)) (node (lf 17070649) (lf 28361959444) (lf 17070649) (lf 17070649)) (node (lf 30726757) (lf 6626916047021092) (lf 30726757) (lf 30726757))) (node (node (lf 52761223) (lf 221525) (lf 52761223) (lf 52761223)) (node (lf 62225069) (lf 23117987884) (lf 62225069) (lf 62225069)) (node (lf 11687544482993220) (lf 12940772145160) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 15195754063) (lf 16378886672432) (lf 15195754063) (lf 15195754063))) (node (node (lf 46482065) (lf 21918941214) (lf 46482065) (lf 46482065)) (node (lf 8201201173) (lf 8951011183467574) (lf 8201201173) (lf 8201201173)) (node (lf 16520780028104) (lf 6485214337452052) (lf 16520780028104) (lf 16520780028104)) (lf 16807945781)) (node (node (lf 7612490269928584) (lf 17074693664880) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 25685227163) (lf 34124382272) (lf 25685227163) (lf 25685227163)) (node (lf 47643) (lf 14316510158890) (lf 47643) (lf 47643)) (lf 33349183))) (node (node (node (lf 75399) (lf 203057) (lf 75399) (lf 75399)) (node (lf 48587429) (lf 11840973199390) (lf 48587429) (lf 48587429)) (node (lf 30789702341) (lf 31733923948) (lf 30789702341) (lf 30789702341)) (node (lf 27037223) (lf 8317827504185380) (lf 27037223) (lf 27037223))) (node (node (lf 53288587) (lf 200035) (lf 53288587) (lf 53288587)) (node (lf 62750379) (lf 24444431412) (lf 62750379) (lf 62750379)) (node (lf 6020685853485732934) (lf 7331012052807688) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288293583) (lf 8601228507404338) (lf 34288293583) (lf 34288293583))) (node (node (lf 9714463336047620) (lf 42793012) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 5552520258781471780) (lf 24997036090) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 32940337813) (lf 6626913899537428) (lf 32940337813) (lf 32940337813)) (lf 33350338772)) (node (node (lf 96923) (lf 19352545296) (lf 96923) (lf 96923)) (node (lf 8809174868251802) (lf 17481623715912) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128715) (lf 14317583900722) (lf 128715) (lf 128715)) (lf 33350241))) (node (node (node (lf 70277) (lf 215355) (lf 70277) (lf 70277)) (node (lf 10492234942923786) (lf 21231599646) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8106588688450694) (lf 15349720840234) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65919723) (lf 6697148158074922) (lf 65919723) (lf 65919723))) (node (node (lf 10611334667) (lf 203119) (lf 10611334667) (lf 10611334667)) (node (lf 20905770115628) (lf 32538676) (lf 20905770115628) (lf 20905770115628)) (node (lf 8389164117101710) (lf 11428945218574) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29679153) (lf 8387374836385852) (lf 29679153) (lf 29679153))) (node (node (lf 14429703) (lf 27700010048) (lf 14429703) (lf 14429703)) (node (lf 24878343831) (lf 17067426234426) (lf 24878343831) (lf 24878343831)) (node (lf 6165082517612825622) (lf 8597925945964564) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31779433)) (node (node (lf 5155429569463331854) (lf 8458012553416720) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 49641133) (lf 17482429022286) (lf 49641133) (lf 49641133)) (node (lf 65119) (lf 16380510395452) (lf 65119) (lf 65119)) (lf 201607))) (node (node (node (lf 39654023) (lf 204101) (lf 39654023) (lf 39654023)) (node (lf 46488235) (lf 17477865596972) (lf 46488235) (lf 46488235)) (node (lf 7614145052117128) (lf 16246165788732) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561611630829422636) (lf 8597242509288496) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 6581132809) (lf 213919) (lf 6581132809) (lf 6581132809)) (node (lf 5516420955310679586) (lf 32555060) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040392721) (lf 11291507836948) (lf 13040392721) (lf 13040392721)) (lf 32408983760)) (node (node (lf 5047131659050690568) (lf 27431598156) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 48590489) (lf 27412961344) (lf 48590489) (lf 48590489)) (node (lf 111193) (lf 16789606033444) (lf 111193) (lf 111193)) (lf 32298555)) (node (node (lf 22051) (lf 17474107537424) (lf 22051) (lf 22051)) (node (lf 34275686071) (lf 32244818016) (lf 34275686071) (lf 34275686071)) (node (lf 120551) (lf 6204153822991396) (lf 120551) (lf 120551)) (lf 198933)))) (node (node (node (node (lf 5639) (lf 197927) (lf 5639) (lf 5639)) (node (lf 10351222038742022) (lf 20426293272) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 35395) (lf 28363014180) (lf 35395) (lf 35395)) (node (lf 30722597) (lf 6627328363884580) (lf 30722597) (lf 30722597))) (node (node (lf 40182409) (lf 221527) (lf 40182409) (lf 40182409)) (node (lf 46487183) (lf 14179330202668) (lf 46487183) (lf 46487183)) (node (lf 53843653) (lf 16239307053064) (lf 53843653) (lf 53843653)) (node (lf 12885191691914318) (lf 8316180115779634) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 28097987217) (lf 21918971934) (lf 28097987217) (lf 28097987217)) (node (lf 15717393941) (lf 17066889363510) (lf 15717393941) (lf 15717393941)) (node (lf 16520780026000) (lf 8596276678510612) (lf 16520780026000) (lf 16520780026000)) (lf 16271059509)) (node (node (lf 81563) (lf 33337178232) (lf 81563) (lf 81563)) (node (lf 33738290867) (lf 33318563904) (lf 33738290867) (lf 33738290867)) (node (lf 63003) (lf 12255731147824) (lf 63003) (lf 63003)) (lf 17557085609182))) (node (node (node (lf 83595) (lf 202035) (lf 83595) (lf 83595)) (node (lf 12668049639560) (lf 12528165349406) (lf 12668049639560) (lf 12668049639560)) (node (lf 8036082504795268) (lf 12941295122468) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267923017) (lf 6626778876502054) (lf 16267923017) (lf 16267923017))) (node (node (lf 88715) (lf 209251) (lf 88715) (lf 88715)) (node (lf 62738063) (lf 24981304372) (lf 62738063) (lf 62738063)) (node (lf 6020685853350202382) (lf 8316449356544008) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62770895) (lf 8316455798995000) (lf 62770895) (lf 62770895))) (node (node (lf 40184467) (lf 24470405174) (lf 40184467) (lf 40184467)) (node (lf 7664854567) (lf 8458018190561338) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530516) (lf 8315763772384276) (lf 8600134121530516) (lf 8600134121530516)) (lf 31247927)) (node (node (lf 113313) (lf 12801166832656) (lf 113313) (lf 113313)) (node (lf 16794286651) (lf 8953899817431112) (lf 16794286651) (lf 16794286651)) (node (lf 113245) (lf 12943999662136) (lf 113245) (lf 113245)) (lf 32830049))) (node (node (node (lf 76421) (lf 205117) (lf 76421) (lf 76421)) (node (lf 8245948021818506) (lf 16513910226974) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132549) (lf 28364558378) (lf 14114132549) (lf 14114132549)) (node (lf 62772939) (lf 6486179362923562) (lf 62772939) (lf 62772939))) (node (node (lf 38084235) (lf 212339) (lf 38084235) (lf 38084235)) (node (lf 63267501) (lf 26876088372) (lf 63267501) (lf 63267501)) (node (lf 15187877453) (lf 14315163262990) (lf 15187877453) (lf 15187877453)) (node (lf 15195230769) (lf 8388199470112828) (lf 15195230769) (lf 15195230769))) (node (node (lf 48050839) (lf 51167296) (lf 48050839) (lf 48050839)) (node (lf 8668436978551958) (lf 8953348182564922) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126681) (lf 11429486808100) (lf 126681) (lf 126681)) (lf 31773241)) (node (node (lf 25677344399) (lf 14175564766224) (lf 25677344399) (lf 25677344399)) (node (lf 8740697631) (lf 17070111649870) (lf 8740697631) (lf 8740697631)) (node (lf 114335) (lf 14319999819844) (lf 114335) (lf 114335)) (lf 207763))) (node (node (node (lf 43851399) (lf 214345) (lf 43851399) (lf 43851399)) (node (lf 31855040165) (lf 12530062748716) (lf 31855040165) (lf 31855040165)) (node (lf 14871377053832) (lf 11014210853896) (lf 14871377053832) (lf 14871377053832)) (node (lf 32408721069) (lf 6697973597108272) (lf 32408721069) (lf 32408721069))) (node (node (lf 18702439554056) (lf 215423) (lf 18702439554056) (lf 18702439554056)) (node (lf 32662972051) (lf 33318563892) (lf 32662972051) (lf 32662972051)) (node (lf 15187874321) (lf 12253580518420) (lf 15187874321) (lf 15187874321)) (lf 32408969392)) (node (node (lf 24872563351) (lf 28496937044) (lf 24872563351) (lf 24872563351)) (node (lf 33334586520) (lf 16520352668736) (lf 33334586520) (lf 33334586520)) (node (lf 25473609) (lf 12666705834022) (lf 25473609) (lf 25473609)) (lf 65922747)) (node (node (lf 87715) (lf 11840167893016) (lf 87715) (lf 87715)) (node (lf 50163359) (lf 34124396640) (lf 50163359) (lf 50163359)) (node (lf 124651) (lf 7330053738222628) (lf 124651) (lf 124651)) (lf 208149)))) (node (node (node (node (lf 34315) (lf 208167) (lf 34315) (lf 34315)) (node (lf 118439) (lf 8950594840072216) (lf 118439) (lf 118439)) (node (lf 100933) (lf 29975199786) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 6909078220601380) (lf 62245541) (lf 62245541))) (node (node (lf 7047339141565572) (lf 211297) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62743207) (lf 17065547186220) (lf 62743207) (lf 62743207)) (node (lf 62235341) (lf 6626087655197704) (lf 62235341) (lf 62235341)) (node (lf 32409245391) (lf 8597929972496434) (lf 32409245391) (lf 32409245391))) (node (node (lf 39660179) (lf 23128211500) (lf 39660179) (lf 39660179)) (node (lf 7664323093) (lf 17066890424374) (lf 7664323093) (lf 7664323093)) (node (lf 108227) (lf 6274520420209684) (lf 108227) (lf 108227)) (lf 6705727163172169780)) (node (node (lf 41760403) (lf 10464704606224) (lf 41760403) (lf 41760403)) (node (lf 25684694683) (lf 14045642004552) (lf 25684694683) (lf 25684694683)) (node (lf 113355) (lf 14317315465264) (lf 113355) (lf 113355)) (lf 8989227831901374))) (node (node (node (lf 6836920372497540) (lf 219445) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 24742284424) (lf 21238933534) (lf 24742284424) (lf 24742284424)) (node (lf 20746823) (lf 16247770109988) (lf 20746823) (lf 20746823)) (node (lf 12674634408839240) (lf 6909078489036838) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 105105) (lf 207209) (lf 105105) (lf 105105)) (node (lf 16378902432910) (lf 24997033012) (lf 16378902432910) (lf 16378902432910)) (node (lf 32132931215) (lf 7331836686534664) (lf 32132931215) (lf 32132931215)) (node (lf 15195757161) (lf 6909218880781372) (lf 15195757161) (lf 15195757161))) (node (node (lf 55915157) (lf 26221248570) (lf 55915157) (lf 55915157)) (node (lf 8470154775) (lf 14181201910842) (lf 8470154775) (lf 8470154775)) (node (lf 45639) (lf 8316176089247764) (lf 45639) (lf 45639)) (lf 65400551)) (node (node (lf 58030741) (lf 19352551440) (lf 58030741) (lf 58030741)) (node (lf 8740170285) (lf 16520084242508) (lf 8740170285) (lf 8740170285)) (node (lf 24422989) (lf 24738058296) (lf 24422989) (lf 24422989)) (lf 32817729))) (node (node (node (lf 51718789) (lf 213313) (lf 51718789) (lf 51718789)) (node (lf 14642600491) (lf 12530044397612) (lf 14642600491) (lf 14642600491)) (node (lf 14112033289) (lf 12942905735216) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 6909079025907754) (lf 121453) (lf 121453))) (node (node (lf 54338191) (lf 207221) (lf 54338191) (lf 54338191)) (node (lf 63267501) (lf 27674057780) (lf 63267501) (lf 63267501)) (node (lf 10892382737) (lf 6626775655276558) (lf 10892382737) (lf 10892382737)) (node (lf 29676113) (lf 16792815718460) (lf 29676113) (lf 29676113))) (node (node (lf 48053911) (lf 33337176128) (lf 48053911) (lf 48053911)) (node (lf 7664855577) (lf 14183076237376) (lf 7664855577) (lf 7664855577)) (node (lf 108183) (lf 12666437398564) (lf 108183) (lf 108183)) (lf 33484826808)) (node (node (lf 7824008820894862) (lf 16512031178768) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062723103) (lf 28486713428) (lf 17062723103) (lf 17062723103)) (node (lf 54887) (lf 27959283792) (lf 54887) (lf 54887)) (lf 198921))) (node (node (node (lf 70153) (lf 210255) (lf 70153) (lf 70153)) (node (lf 25413638821) (lf 12804940657708) (lf 25413638821) (lf 25413638821)) (node (lf 54368971) (lf 6624850704607240) (lf 54368971) (lf 54368971)) (node (lf 16524545476812) (lf 8316454725253168) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 42279567) (lf 26210269200) (lf 42279567) (lf 42279567)) (node (lf 16654588003474) (lf 12806282834998) (lf 16654588003474) (lf 16654588003474)) (node (lf 28105874065) (lf 13490531108884) (lf 28105874065) (lf 28105874065)) (lf 30729779)) (node (node (lf 29173822101) (lf 32255041632) (lf 29173822101) (lf 29173822101)) (node (lf 8202774059) (lf 28479367232) (lf 8202774059) (lf 8202774059)) (node (lf 23368217) (lf 16240118650918) (lf 23368217) (lf 23368217)) (lf 32831037)) (node (node (lf 10280715588487714) (lf 13764315342872) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 17480431529118) (lf 17488066181240) (lf 17480431529118) (lf 17480431529118)) (node (lf 124579) (lf 6486041118662692) (lf 124579) (lf 124579)) (lf 220441)))) (node (node (node (node (lf 75397) (lf 204075) (lf 75397) (lf 75397)) (node (lf 43862665) (lf 17475181264920) (lf 43862665) (lf 43862665)) (node (lf 5840188786643076100) (lf 29977296946) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16799287838884) (lf 8386821859342372) (lf 16799287838884) (lf 16799287838884))) (node (node (lf 79499) (lf 218465) (lf 79499) (lf 79499)) (node (lf 50157223) (lf 16515792429100) (lf 50157223) (lf 50157223)) (node (lf 62241485) (lf 6626774849970184) (lf 62241485) (lf 62241485)) (node (lf 63299303) (lf 14317569220658) (lf 63299303) (lf 63299303))) (node (node (lf 7400970914441363) (lf 51150900) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719492133) (lf 14593515618362) (lf 15719492133) (lf 15719492133)) (node (lf 15725791765) (lf 6486038971179028) (lf 15725791765) (lf 15725791765)) (lf 33350345956)) (node (node (lf 49100427) (lf 10877021469712) (lf 49100427) (lf 49100427)) (node (lf 8809175004832938) (lf 8951013599386696) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114331) (lf 12668316446770) (lf 114331) (lf 114331)) (lf 33356353))) (node (node (node (lf 18092549) (lf 219447) (lf 18092549) (lf 18092549)) (node (lf 10488934528992266) (lf 12803045880862) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 52792967) (lf 15348110221354) (lf 52792967) (lf 52792967)) (node (lf 29153899) (lf 8386822127777830) (lf 29153899) (lf 29153899))) (node (node (lf 105133) (lf 203117) (lf 105133) (lf 105133)) (node (lf 90673) (lf 28476211252) (lf 90673) (lf 90673)) (node (lf 8389164252632262) (lf 8599298724896776) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29679209) (lf 8598068753628220) (lf 29679209) (lf 29679209))) (node (node (lf 77335) (lf 25007290426) (lf 77335) (lf 77335)) (node (lf 5588619561984091158) (lf 14593518774330) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42519) (lf 7331288541329428) (lf 42519) (lf 42519)) (lf 66973367)) (node (node (lf 10069194215795726) (lf 17474107506704) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 11122667829094444) (lf 17482160601164) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 113365) (lf 13494292351036) (lf 113365) (lf 113365)) (lf 29672001))) (node (node (node (lf 10228231) (lf 222127) (lf 10228231) (lf 10228231)) (node (lf 8200149541) (lf 23110641708) (lf 8200149541) (lf 8200149541)) (node (lf 27030030985) (lf 14527773057072) (lf 27030030985) (lf 27030030985)) (node (lf 15195216429) (lf 8597928898754602) (lf 15195216429) (lf 15195216429))) (node (node (lf 54337159) (lf 215971) (lf 54337159) (lf 54337159)) (node (lf 7933291059) (lf 17070915889204) (lf 7933291059) (lf 7933291059)) (node (lf 13040392777) (lf 12938347837454) (lf 13040392777) (lf 13040392777)) (node (lf 32409246417) (lf 16245742162000) (lf 32409246417) (lf 32409246417))) (node (node (lf 7656974857) (lf 34142485568) (lf 7656974857) (lf 7656974857)) (node (lf 8739121689) (lf 26876088384) (lf 8739121689) (lf 8739121689)) (node (lf 126663) (lf 14315704852516) (lf 126663) (lf 126663)) (lf 33484288184)) (node (node (lf 42283665) (lf 8742236311314448) (lf 42283665) (lf 42283665)) (node (lf 17062194719) (lf 17070916956244) (lf 17062194719) (lf 17062194719)) (node (lf 118501) (lf 16799269709932) (lf 118501) (lf 118501)) (lf 208137))) (node (node (node (lf 9293624183622660) (lf 211285) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 62218925) (lf 14591636570156) (lf 62218925) (lf 62218925)) (node (lf 105037) (lf 11703821554696) (lf 105037) (lf 105037)) (node (lf 16317982808236) (lf 14317300785200) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 28093784719) (lf 26212352024) (lf 28093784719) (lf 28093784719)) (node (lf 7664330277) (lf 16517131436086) (lf 7664330277) (lf 7664330277)) (node (lf 32401365705) (lf 16789066016788) (lf 32401365705) (lf 32401365705)) (lf 64874163)) (node (node (lf 6484940155332744) (lf 42793056) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 5660817894048293914) (lf 17483234322496) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385161) (lf 12667242704938) (lf 65385161) (lf 65385161)) (lf 32815677)) (node (node (lf 60119717) (lf 17062862809112) (lf 60119717) (lf 60119717)) (node (lf 8740696625) (lf 15352396292104) (lf 8740696625) (lf 8740696625)) (node (lf 28627557) (lf 12116666900516) (lf 28627557) (lf 28627557)) (lf 217375))))) (node (node (node (node (node (lf 5637) (lf 204069) (lf 5637) (lf 5637)) (node (lf 20210784158726) (lf 12802240574488) (lf 20210784158726) (lf 20210784158726)) (node (lf 17070641) (lf 29972572180) (lf 17070641) (lf 17070641)) (node (lf 28625477) (lf 6697284791723044) (lf 28625477) (lf 28625477))) (node (node (lf 20573393541) (lf 210263) (lf 20573393541) (lf 20573393541)) (node (lf 8316454742348964) (lf 17477865603116) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 11688645606021706) (lf 13490527963144) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 17075330639) (lf 8390122004863024) (lf 17075330639) (lf 17075330639))) (node (node (lf 54870673) (lf 26213908510) (lf 54870673) (lf 54870673)) (node (lf 15719492147) (lf 14592981903414) (lf 15719492147) (lf 15719492147)) (node (lf 14390073069712) (lf 6625951826855956) (lf 14390073069712) (lf 14390073069712)) (lf 15733664309)) (node (node (lf 7612490269927560) (lf 32255047792) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 33738816187) (lf 17074673999936) (lf 33738816187) (lf 33738816187)) (node (lf 42571) (lf 22859010090) (lf 42571) (lf 42571)) (lf 6885977045520137278))) (node (node (node (lf 83591) (lf 208177) (lf 83591) (lf 83591)) (node (lf 46484105) (lf 11840981587998) (lf 46484105) (lf 46484105)) (node (lf 28641168005) (lf 14522669618212) (lf 28641168005) (lf 28641168005)) (node (lf 62770887) (lf 8599302482993188) (lf 62770887) (lf 62770887))) (node (node (lf 44906123) (lf 202083) (lf 44906123) (lf 44906123)) (node (lf 62740111) (lf 14592978742324) (lf 62740111) (lf 62740111)) (node (lf 6020121941324106766) (lf 6909074462504968) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66969323) (lf 6697974670850104) (lf 66969323) (lf 66969323))) (node (node (lf 9716662359303172) (lf 34142485556) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 5552520258781471764) (lf 17479744651322) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32939281045) (lf 6697282644239380) (lf 32939281045) (lf 32939281045)) (lf 126583)) (node (node (lf 82581) (lf 17061789067280) (lf 82581) (lf 82581)) (node (lf 96829) (lf 16519550525512) (lf 96829) (lf 96829)) (node (lf 104091) (lf 23932751922) (lf 104091) (lf 104091)) (lf 33350209))) (node (node (node (lf 39129733) (lf 219451) (lf 39129733) (lf 39129733)) (node (lf 49109675) (lf 16513910210590) (lf 49109675) (lf 49109675)) (node (lf 102985) (lf 14525355555882) (lf 102985) (lf 102985)) (node (lf 62248651) (lf 7330466860392490) (lf 62248651) (lf 62248651))) (node (node (lf 10611334663) (lf 205711) (lf 10611334663) (lf 10611334663)) (node (lf 20905766180880) (lf 34124365876) (lf 20905766180880) (lf 20905766180880)) (node (lf 107089) (lf 11703823127566) (lf 107089) (lf 107089)) (node (lf 15195742769) (lf 8598481070491708) (lf 15195742769) (lf 15195742769))) (node (node (lf 40185491) (lf 28496930880) (lf 40185491) (lf 40185491)) (node (lf 25684176535) (lf 24997052474) (lf 25684176535) (lf 25684176535)) (node (lf 111315) (lf 8598063384919060) (lf 111315) (lf 111315)) (lf 31779385)) (node (node (lf 21650812559) (lf 7262018771392528) (lf 21650812559) (lf 21650812559)) (node (lf 49640620) (lf 8742244632813646) (lf 49640620) (lf 49640620)) (node (lf 48671) (lf 16792827258940) (lf 48671) (lf 48671)) (lf 203659))) (node (node (node (lf 43848327) (lf 206149) (lf 43848327) (lf 43848327)) (node (lf 31856089771) (lf 12530047020076) (lf 31856089771) (lf 31856089771)) (node (lf 14320680929416) (lf 16243057802812) (lf 14320680929416) (lf 14320680929416)) (node (lf 6561189211801688108) (lf 6627329974497328) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10876100105) (lf 219517) (lf 10876100105) (lf 10876100105)) (node (lf 5516420680164066322) (lf 34124382260) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15187876369) (lf 11428946791444) (lf 15187876369) (lf 15187876369)) (lf 32408983728)) (node (node (lf 9857679021583368) (lf 27700019278) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 65368759) (lf 17482160576576) (lf 65368759) (lf 65368759)) (node (lf 25473621) (lf 11704633152550) (lf 25473621) (lf 25473621)) (lf 66975475)) (node (node (lf 26147) (lf 10878095211544) (lf 26147) (lf 26147)) (node (lf 50165407) (lf 17486992433248) (lf 50165407) (lf 50165407)) (node (lf 124647) (lf 6485628801799204) (lf 124647) (lf 124647)) (lf 199957)))) (node (node (node (node (lf 9735) (lf 200999) (lf 9735) (lf 9735)) (node (lf 10351222038742022) (lf 16513104904216) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 101059) (lf 22053699108) (lf 101059) (lf 101059)) (node (lf 26511909) (lf 7331015810904100) (lf 26511909) (lf 26511909))) (node (node (lf 27017945737) (lf 210267) (lf 27017945737) (lf 27017945737)) (node (lf 62743211) (lf 14591639726124) (lf 62743211) (lf 62743211)) (node (lf 62233291) (lf 16789062871048) (lf 62233291) (lf 62233291)) (node (lf 12886153900119118) (lf 8386548860481586) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 7330465535302792) (lf 26213939230) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8202250789) (lf 24460181558) (lf 8202250789) (lf 8202250789)) (node (lf 16520779501712) (lf 6274245542300692) (lf 16520779501712) (lf 16520779501712)) (lf 16807930421)) (node (node (lf 79507) (lf 17488084270200) (lf 79507) (lf 79507)) (node (lf 25416259227) (lf 17488066179136) (lf 25416259227) (lf 25416259227)) (node (lf 6237280849675981850) (lf 12668048011312) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17557085600958))) (node (node (node (lf 99979) (lf 205107) (lf 99979) (lf 99979)) (node (lf 24742284452) (lf 12803044304926) (lf 24742284452) (lf 24742284452)) (node (lf 8036632260609156) (lf 14525085546532) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298765219912) (lf 8597241167111206) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 105099) (lf 199017) (lf 105099) (lf 105099)) (node (lf 62750351) (lf 14181197182004) (lf 62750351) (lf 62750351)) (node (lf 28105873095) (lf 8386818101245960) (lf 28105873095) (lf 28105873095)) (node (lf 66969295) (lf 8386824543696952) (lf 66969295) (lf 66969295))) (node (node (lf 28628560531) (lf 24470419510) (lf 28628560531) (lf 28628560531)) (node (lf 8470687271) (lf 13768892387386) (lf 8470687271) (lf 8470687271)) (node (lf 8599858840176788) (lf 8597238751192084) (lf 8599858840176788) (lf 8599858840176788)) (lf 6741826535768509494)) (node (node (lf 58030753) (lf 12801182561296) (lf 58030753) (lf 58030753)) (node (lf 8202775085) (lf 17481623730248) (lf 8202775085) (lf 8202775085)) (node (lf 25475669) (lf 13081438616632) (lf 25475669) (lf 25475669)) (lf 32830017))) (node (node (node (lf 84613) (lf 205119) (lf 84613) (lf 84613)) (node (lf 88621) (lf 21238956062) (lf 88621) (lf 88621)) (node (lf 10890807817) (lf 16246161070122) (lf 10890807817) (lf 10890807817)) (node (lf 62772907) (lf 8597241703982122) (lf 62772907) (lf 62772907))) (node (node (lf 21378702983) (lf 199029) (lf 21378702983) (lf 21378702983)) (node (lf 90769) (lf 14595931543604) (lf 90769) (lf 90769)) (node (lf 10892384785) (lf 6625951021549582) (lf 10892384785) (lf 10892384785)) (node (lf 29678161) (lf 8599305704218684) (lf 29678161) (lf 29678161))) (node (node (lf 41758355) (lf 32255041600) (lf 41758355) (lf 41758355)) (node (lf 8668436843023510) (lf 17067427295290) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111255) (lf 11704364717092) (lf 111255) (lf 111255)) (lf 33485089465)) (node (node (lf 7821947101064334) (lf 8458424870280208) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062723131) (lf 8953900622737486) (lf 17062723131) (lf 17062723131)) (node (lf 12391577405141072) (lf 26348671044) (lf 12391577405141072) (lf 12391577405141072)) (lf 209815))) (node (node (node (lf 52240007) (lf 211277) (lf 52240007) (lf 52240007)) (node (lf 49633963) (lf 12804924929068) (lf 49633963) (lf 49633963)) (node (lf 104011) (lf 6624438387743752) (lf 104011) (lf 104011)) (node (lf 32408718029) (lf 6909079831214128) (lf 32408718029) (lf 32408718029))) (node (node (lf 9575653213215752) (lf 21915271184) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32664020627) (lf 34124396596) (lf 32664020627) (lf 32664020627)) (node (lf 15192072721) (lf 12665897381908) (lf 15192072721) (lf 15192072721)) (lf 32408445104)) (node (node (lf 24870465161) (lf 28505325652) (lf 24870465161) (lf 24870465161)) (node (lf 95803) (lf 17070110579776) (lf 95803) (lf 95803)) (node (lf 31769177) (lf 12941583743014) (lf 31769177) (lf 31769177)) (lf 65918651)) (node (node (lf 91811) (lf 11840176281624) (lf 91811) (lf 91811)) (node (lf 66944695) (lf 17074675052656) (lf 66944695) (lf 66944695)) (node (lf 120515) (lf 11704350037028) (lf 120515) (lf 120515)) (lf 211225)))) (node (node (node (node (lf 4650039322884967428) (lf 197931) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 48057991) (lf 8951007156935704) (lf 48057991) (lf 48057991)) (node (lf 11428729413) (lf 28366159920) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 7331290688813092) (lf 64342725) (lf 64342725))) (node (node (lf 71179) (lf 213345) (lf 71179) (lf 71179)) (node (lf 50160271) (lf 23118004268) (lf 50160271) (lf 50160271)) (node (lf 31867640517) (lf 7329775102217224) (lf 31867640517) (lf 31867640517)) (node (lf 63299307) (lf 7331430006815794) (lf 63299307) (lf 63299307))) (node (node (lf 47000211) (lf 23103045676) (lf 47000211) (lf 47000211)) (node (lf 15718443557) (lf 17479207811126) (lf 15718443557) (lf 15718443557)) (node (lf 124627) (lf 6485626654315540) (lf 124627) (lf 124627)) (lf 6705727369733253172)) (node (node (lf 41760395) (lf 10464712994832) (lf 41760395) (lf 41760395)) (node (lf 33738815147) (lf 8458294947518536) (lf 33738815147) (lf 33738815147)) (node (lf 128733) (lf 23664316464) (lf 128733) (lf 128733)) (lf 33356409))) (node (node (node (lf 68101) (lf 210231) (lf 68101) (lf 68101)) (node (lf 24742283400) (lf 6556821374921758) (lf 24742283400) (lf 24742283400)) (node (lf 27037191) (lf 14522670142502) (lf 27037191) (lf 27037191)) (node (lf 12674635349150792) (lf 7331290957248550) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 53828241) (lf 209257) (lf 53828241) (lf 53828241)) (node (lf 16380783056014) (lf 26862452788) (lf 16380783056014) (lf 16380783056014)) (node (lf 32132404935) (lf 14311932076040) (lf 32132404935) (lf 32132404935)) (node (lf 29679213) (lf 7331431348993084) (lf 29679213) (lf 29679213))) (node (node (lf 28628560517) (lf 25007276090) (lf 28628560517) (lf 28628560517)) (node (lf 15988452903) (lf 8458430507424826) (lf 15988452903) (lf 15988452903)) (node (lf 61017) (lf 8597651068055572) (lf 61017) (lf 61017)) (lf 65400503)) (node (node (lf 113341) (lf 16512031162384) (lf 113341) (lf 113341)) (node (lf 16794286645) (lf 27412971596) (lf 16794286645) (lf 16794286645)) (node (lf 32815701) (lf 16242534570040) (lf 32815701) (lf 32815701)) (lf 31777377))) (node (node (node (lf 51726981) (lf 215361) (lf 51726981) (lf 51726981)) (node (lf 8199099941) (lf 12804923353132) (lf 8199099941) (lf 8199099941)) (node (lf 14114132489) (lf 14525088692272) (lf 14114132489) (lf 14114132489)) (node (lf 14657821229) (lf 7331291494119466) (lf 14657821229) (lf 14657821229))) (node (node (lf 41754251) (lf 209269) (lf 41754251) (lf 41754251)) (node (lf 32392960657) (lf 27681397812) (lf 32392960657) (lf 32392960657)) (node (lf 15192072783) (lf 6627325411094542) (lf 15192072783) (lf 15192072783)) (node (lf 29676081) (lf 8390123615475772) (lf 29676081) (lf 29676081))) (node (node (lf 48049799) (lf 42793024) (lf 48049799) (lf 48049799)) (node (lf 16255315509) (lf 26868748352) (lf 16255315509) (lf 16255315509)) (node (lf 114375) (lf 12941315307556) (lf 114375) (lf 114375)) (lf 17144231342264)) (node (node (lf 7824008685366414) (lf 17061789089808) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8471211551) (lf 17483234328660) (lf 8471211551) (lf 8471211551)) (node (lf 58983) (lf 16245755795536) (lf 58983) (lf 58983)) (lf 200969))) (node (node (node (lf 9802355207) (lf 213327) (lf 9802355207) (lf 9802355207)) (node (lf 46488229) (lf 13766999703596) (lf 46488229) (lf 46488229)) (node (lf 61709003) (lf 7328538151626760) (lf 61709003) (lf 61709003)) (node (lf 16524545476780) (lf 8386823469955120) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 46473871) (lf 21917368344) (lf 46473871) (lf 46473871)) (node (lf 16655124874386) (lf 8949636793922614) (lf 16655124874386) (lf 16655124874386)) (node (lf 32401366729) (lf 14315164835860) (lf 32401366729) (lf 32401366729)) (lf 6669628066400871474)) (node (node (lf 24872563337) (lf 32263430240) (lf 24872563337) (lf 24872563337)) (node (lf 8471209515) (lf 16521157978176) (lf 8471209515) (lf 8471209515)) (node (lf 56994505) (lf 16789874468902) (lf 56994505) (lf 56994505)) (lf 32828013)) (node (node (lf 10280714512909316) (lf 14039194298392) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740698681) (lf 14522662278152) (lf 8740698681) (lf 8740698681)) (node (lf 100003) (lf 6626778608066596) (lf 100003) (lf 100003)) (lf 210207)))) (node (node (node (node (lf 83589) (lf 208171) (lf 83589) (lf 83589)) (node (lf 48587431) (lf 16513108074520) (lf 48587431) (lf 48587431)) (node (lf 5840189336398889988) (lf 28369305660) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 8597928093448228) (lf 29151847) (lf 29151847))) (node (node (lf 87691) (lf 220075) (lf 87691) (lf 87691)) (node (lf 44912271) (lf 17065548247084) (lf 44912271) (lf 44912271)) (node (lf 8318658068976836) (lf 7330462296989704) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288819919) (lf 8317829383233586) (lf 34288819919) (lf 34288819919))) (node (node (lf 76309) (lf 28496930868) (lf 76309) (lf 76309)) (node (lf 15719492117) (lf 24989696058) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214411523140) (lf 6626776460582932) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33350345940)) (node (node (lf 82587) (lf 11839094151184) (lf 82587) (lf 82587)) (node (lf 8809175004832922) (lf 16519547371592) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 108235) (lf 12943194355762) (lf 108235) (lf 108235)) (lf 33354353))) (node (node (node (lf 9710085) (lf 198969) (lf 9710085) (lf 9710085)) (node (lf 10492234943190562) (lf 8457052359783454) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 60661447) (lf 14523744937002) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 8597928361883686) (lf 28628523) (lf 28628523))) (node (node (lf 14041896522884) (lf 209261) (lf 14041896522884) (lf 14041896522884)) (node (lf 8737020433) (lf 25198644) (lf 8737020433) (lf 8737020433)) (node (lf 7825252091006094) (lf 6273007786403854) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195755089) (lf 7331843665856572) (lf 15195755089) (lf 15195755089))) (node (node (lf 8139287) (lf 26221279290) (lf 8139287) (lf 8139287)) (node (lf 5588619561984085014) (lf 14593526114362) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 60999) (lf 12939153143828) (lf 60999) (lf 60999)) (lf 64868023)) (node (node (lf 10069198377858070) (lf 7191375148781584) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5696917197384345644) (lf 8951426721556558) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 113357) (lf 14318926078012) (lf 113357) (lf 113357)) (lf 197891))) (node (node (node (lf 10231303) (lf 198981) (lf 10231303) (lf 10231303)) (node (lf 14642600485) (lf 16515789252652) (lf 14642600485) (lf 14642600485)) (node (lf 28104298121) (lf 16247773255728) (lf 28104298121) (lf 28104298121)) (node (lf 14656248365) (lf 8317828309491754) (lf 14656248365) (lf 14656248365))) (node (node (lf 54345359) (lf 199555) (lf 54345359) (lf 54345359)) (node (lf 15449483827) (lf 28486707252) (lf 15449483827) (lf 15449483827)) (node (lf 15187876425) (lf 8316450161850382) (lf 15187876425) (lf 15187876425)) (node (lf 32409246385) (lf 16383181639760) (lf 32409246385) (lf 32409246385))) (node (node (lf 9855475836790792) (lf 26894712904) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16255314457) (lf 17481623703616) (lf 16255314457) (lf 16255314457)) (node (lf 102039) (lf 22053703716) (lf 102039) (lf 102039)) (lf 128635)) (node (node (lf 21650550928) (lf 16512034332688) (lf 21650550928) (lf 21650550928)) (node (lf 11197297584796726) (lf 8953901428043860) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 120549) (lf 6274247689784356) (lf 120549) (lf 120549)) (lf 197903))) (node (node (node (lf 9293625257364484) (lf 212309) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 49633957) (lf 23110647852) (lf 49633957) (lf 49633957)) (node (lf 14651005515) (lf 12116138418184) (lf 14651005515) (lf 14651005515)) (node (lf 16524543891628) (lf 8317829114798128) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 42279561) (lf 21917399064) (lf 42279561) (lf 42279561)) (node (lf 7664330261) (lf 17066889347126) (lf 7664330261) (lf 7664330261)) (node (lf 28105347729) (lf 5851895635134484) (lf 28105347729) (lf 28105347729)) (lf 65922739)) (node (node (lf 7610840062175368) (lf 51181664) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5660817894048289818) (lf 32241664064) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56988313) (lf 12942120613930) (lf 56988313) (lf 56988313)) (lf 16807942717)) (node (node (lf 60115589) (lf 20433627160) (lf 60115589) (lf 60115589)) (node (lf 17071673) (lf 29972569102) (lf 17071673) (lf 17071673)) (node (lf 30724709) (lf 8315628480913444) (lf 30724709) (lf 30724709)) (lf 218399))))) (node (node (node (node (node (lf 9733) (lf 207141) (lf 9733) (lf 9733)) (node (lf 20217230544418) (lf 12802248963096) (lf 20217230544418) (lf 20217230544418)) (node (lf 17068593) (lf 14522665423892) (lf 17068593) (lf 17068593)) (node (lf 28625445) (lf 7330603494040612) (lf 28625445) (lf 28625445))) (node (node (lf 38081157) (lf 213335) (lf 38081157) (lf 38081157)) (node (lf 46487207) (lf 13767013339180) (lf 46487207) (lf 46487207)) (node (lf 54893259) (lf 14315161690120) (lf 54893259) (lf 54893259)) (node (lf 17074804303) (lf 6627330242932786) (lf 17074804303) (lf 17074804303))) (node (node (lf 54878865) (lf 21918957598) (lf 54878865) (lf 54878865)) (node (lf 7126927893) (lf 14592989243446) (lf 7126927893) (lf 7126927893)) (node (lf 8458639374389392) (lf 6696320571557908) (lf 8458639374389392) (lf 8458639374389392)) (lf 16808995413)) (node (node (lf 8140307) (lf 32263436400) (lf 8140307) (lf 8140307)) (node (lf 25416263339) (lf 32244817984) (lf 25416263339) (lf 25416263339)) (node (lf 63051) (lf 16240655521834) (lf 63051) (lf 63051)) (lf 34291441343))) (node (node (node (lf 99975) (lf 197939) (lf 99975) (lf 99975)) (node (lf 48581257) (lf 8737565265909790) (lf 48581257) (lf 48581257)) (node (lf 30791801541) (lf 15347303339044) (lf 30791801541) (lf 30791801541)) (node (lf 62770855) (lf 8390120394250276) (lf 62770855) (lf 62770855))) (node (node (lf 53302923) (lf 204131) (lf 53302923) (lf 53302923)) (node (lf 50155151) (lf 24452820020) (lf 50155151) (lf 50155151)) (node (lf 6020685853485732878) (lf 7331286930716680) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291535) (lf 7331293373167672) (lf 34288291535) (lf 34288291535))) (node (node (lf 9716666117399556) (lf 24470388790) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 93751) (lf 7261749530628154) (lf 93751) (lf 93751)) (node (lf 8600134121530564) (lf 7330601346556948) (lf 8600134121530564) (lf 8600134121530564)) (lf 31780407)) (node (node (lf 49627797) (lf 19359885328) (lf 49627797) (lf 49627797)) (node (lf 8740173365) (lf 8953350061613128) (lf 8740173365) (lf 8740173365)) (node (lf 128667) (lf 16241729263666) (lf 128667) (lf 128667)) (lf 33342017))) (node (node (node (lf 43324037) (lf 199997) (lf 43324037) (lf 43324037)) (node (lf 49108619) (lf 21238939678) (lf 49108619) (lf 49108619)) (node (lf 14112034373) (lf 14526160865322) (lf 14112034373) (lf 14112034373)) (node (lf 62248619) (lf 12117472206890) (lf 62248619) (lf 62248619))) (node (node (lf 9505142734590982) (lf 209263) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 10703754299201552) (lf 26868748340) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 10892384841) (lf 12116139991054) (lf 10892384841) (lf 10892384841)) (node (lf 29678185) (lf 14318911397948) (lf 29678185) (lf 29678185))) (node (node (lf 41759383) (lf 28505319488) (lf 41759383) (lf 41759383)) (node (lf 25683650215) (lf 17479744667706) (lf 25683650215) (lf 25683650215)) (node (lf 114393) (lf 8599300335509524) (lf 114393) (lf 114393)) (lf 16271069753)) (node (node (lf 25677872791) (lf 14038125811728) (lf 25677872791) (lf 25677872791)) (node (lf 97855) (lf 16520355831886) (lf 97855) (lf 97855)) (node (lf 114383) (lf 25543364670) (lf 114383) (lf 114383)) (lf 205711))) (node (node (node (lf 52236935) (lf 209221) (lf 52236935) (lf 52236935)) (node (lf 25412589221) (lf 12530055408684) (lf 25412589221) (lf 25412589221)) (node (lf 14870436743304) (lf 16247776401468) (lf 14870436743304) (lf 14870436743304)) (node (lf 6561611424266754092) (lf 7331017421516848) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 10884489743) (lf 210303) (lf 10884489743) (lf 10884489743)) (node (lf 5516420955041973266) (lf 17074673999924) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15192072777) (lf 11703824700436) (lf 15192072777) (lf 15192072777)) (lf 16593399685296)) (node (node (lf 9857679021582344) (lf 27691645006) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33468804761) (lf 14596199980096) (lf 33468804761) (lf 33468804761)) (node (lf 23374409) (lf 12116950016038) (lf 23374409) (lf 23374409)) (lf 66975467)) (node (node (lf 84643) (lf 10878103600152) (lf 84643) (lf 84643)) (node (lf 66944699) (lf 33318563936) (lf 66944699) (lf 66944699)) (node (lf 118467) (lf 6626366291203108) (lf 118467) (lf 118467)) (lf 205077)))) (node (node (node (node (lf 34311) (lf 202023) (lf 34311) (lf 34311)) (node (lf 93863) (lf 20433633304) (lf 93863) (lf 93863)) (node (lf 102083) (lf 29973626916) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 8597653215539236) (lf 64346853) (lf 64346853))) (node (node (lf 52765321) (lf 212315) (lf 52765321) (lf 52765321)) (node (lf 50160295) (lf 14591647066156) (lf 50160295) (lf 50160295)) (node (lf 54893253) (lf 6625950216243208) (lf 54893253) (lf 54893253)) (node (lf 12886153900117070) (lf 8597655094587442) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 75283) (lf 17480961031198) (lf 75283) (lf 75283)) (node (lf 8202250773) (lf 17479207796790) (lf 8202250773) (lf 8202250773)) (node (lf 43603) (lf 6626089265810452) (lf 43603) (lf 43603)) (lf 6705727369736931380)) (node (node (lf 79499) (lf 34134097020) (lf 79499) (lf 79499)) (node (lf 33738290859) (lf 34124396608) (lf 33738290859) (lf 33738290859)) (node (lf 114397) (lf 12942925920304) (lf 114397) (lf 114397)) (lf 17557083503806))) (node (node (node (lf 83603) (lf 211253) (lf 83603) (lf 83603)) (node (lf 23665920136) (lf 21223204894) (lf 23665920136) (lf 23665920136)) (node (lf 8036632797480068) (lf 12941298268196) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12674635349150820) (lf 6627328632320038) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 74373) (lf 201065) (lf 74373) (lf 74373)) (node (lf 13080367549582) (lf 24989692980) (lf 13080367549582) (lf 13080367549582)) (node (lf 32132931275) (lf 8597924335351816) (lf 32132931275) (lf 32132931275)) (node (lf 8953355324476622) (lf 8597930777802808) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 55913107) (lf 17480967322678) (lf 55913107) (lf 55913107)) (node (lf 15988453943) (lf 8950599403475002) (lf 15988453943) (lf 15988453943)) (node (lf 8600133718083732) (lf 6627326216400916) (lf 8600133718083732) (lf 8600133718083732)) (lf 65400563)) (node (node (lf 96917) (lf 13763241607184) (lf 96917) (lf 96917)) (node (lf 16793237045) (lf 14183617829964) (lf 16793237045) (lf 16793237045)) (node (lf 25475661) (lf 13493755480120) (lf 25475661) (lf 25475661)) (lf 32825953))) (node (node (node (lf 100997) (lf 209815) (lf 100997) (lf 100997)) (node (lf 6588487205) (lf 16513913380894) (lf 6588487205) (lf 6588487205)) (node (lf 14116229701) (lf 16383600024618) (lf 14116229701) (lf 14116229701)) (node (lf 65918635) (lf 6627329169190954) (lf 65918635) (lf 65918635))) (node (node (lf 38084231) (lf 200053) (lf 38084231) (lf 38084231)) (node (lf 123569) (lf 27405621300) (lf 123569) (lf 123569)) (node (lf 13040393801) (lf 6626088460504078) (lf 13040393801) (lf 13040393801)) (node (lf 29678129) (lf 16243057807420) (lf 29678129) (lf 29678129))) (node (node (lf 48049811) (lf 32263430208) (lf 48049811) (lf 48049811)) (node (lf 94777) (lf 8953897938382906) (lf 94777) (lf 94777)) (node (lf 108231) (lf 12116681580580) (lf 108231) (lf 108231)) (lf 33484550841)) (node (node (lf 7824008820896918) (lf 14587881629712) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740695583) (lf 17482429036622) (lf 8740695583) (lf 8740695583)) (node (lf 52837) (lf 16244145182788) (lf 52837) (lf 52837)) (lf 215971))) (node (node (node (lf 43855495) (lf 212301) (lf 43855495) (lf 43855495)) (node (lf 31859235499) (lf 12804933317676) (lf 31859235499) (lf 31859235499)) (node (lf 20748875) (lf 7328125834763272) (lf 20748875) (lf 20748875)) (node (lf 32408717997) (lf 7331292299425840) (lf 32408717997) (lf 32408717997))) (node (node (lf 18702447682056) (lf 26210238480) (lf 18702447682056) (lf 18702447682056)) (node (lf 12806297306258) (lf 12806267106358) (lf 12806297306258) (lf 12806297306258)) (node (lf 28105874121) (lf 12940775290900) (lf 28105874121) (lf 28105874121)) (lf 124531)) (node (node (lf 24872563349) (lf 28505339988) (lf 24872563349) (lf 24872563349)) (node (lf 8471737907) (lf 27681397824) (lf 8471737907) (lf 8471737907)) (node (lf 25473561) (lf 13079022697510) (lf 25473561) (lf 25473561)) (lf 17488499299514)) (node (node (lf 84517) (lf 11840183621656) (lf 84517) (lf 84517)) (node (lf 34275683999) (lf 8953905186140272) (lf 34275683999) (lf 34275683999)) (node (lf 120483) (lf 8315216164049956) (lf 120483) (lf 120483)) (lf 213273)))) (node (node (node (node (lf 69253) (lf 199979) (lf 69253) (lf 69253)) (node (lf 46485157) (lf 16513104920600) (lf 46485157) (lf 46485157)) (node (lf 13578312261) (lf 29976772656) (lf 13578312261) (lf 13578312261)) (node (lf 64342693) (lf 12941300627492) (lf 64342693) (lf 64342693))) (node (node (lf 11279883) (lf 215393) (lf 11279883) (lf 11279883)) (node (lf 62750385) (lf 17477865619500) (lf 62750385) (lf 62750385)) (node (lf 58038981) (lf 6626362533106696) (lf 58038981) (lf 58038981)) (node (lf 34288819943) (lf 8316592432643122) (lf 34288819943) (lf 34288819943))) (node (node (lf 47001235) (lf 26217578540) (lf 47001235) (lf 47001235)) (node (lf 15718443541) (lf 13768878751802) (lf 15718443541) (lf 15718443541)) (node (lf 108179) (lf 8596688995374100) (lf 108179) (lf 108179)) (lf 33484564181)) (node (node (lf 49102491) (lf 10464720334864) (lf 49102491) (lf 49102491)) (node (lf 33737762475) (lf 8458432386473032) (lf 33737762475) (lf 33737762475)) (node (lf 114379) (lf 16241460828208) (lf 114379) (lf 114379)) (lf 33356401))) (node (node (node (lf 5509637) (lf 213303) (lf 5509637) (lf 5509637)) (node (lf 87595) (lf 12528167971870) (lf 87595) (lf 87595)) (node (lf 54366919) (lf 15349719791654) (lf 54366919) (lf 54366919)) (node (lf 12674635349149768) (lf 12941569062950) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 88709) (lf 199021) (lf 88709) (lf 88709)) (node (lf 16380783053966) (lf 27400372276) (lf 16380783053966) (lf 16380783053966)) (node (lf 32132404879) (lf 8317823746088968) (lf 32132404879) (lf 32132404879)) (node (lf 15195757137) (lf 13081960807484) (lf 15195757137) (lf 15195757137))) (node (node (lf 55913093) (lf 26221264954) (lf 55913093) (lf 55913093)) (node (lf 5586648824694721558) (lf 14181209250874) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 45591) (lf 6697969839011860) (lf 45591) (lf 45591)) (lf 66973427)) (node (node (lf 15143559836820) (lf 17061789073424) (lf 15143559836820) (lf 15143559836820)) (node (lf 16794286637) (lf 17482160586828) (lf 16794286637) (lf 16794286637)) (node (lf 32815693) (lf 16792290388024) (lf 32815693) (lf 32815693)) (lf 31777345))) (node (node (node (lf 69127) (lf 217409) (lf 69127) (lf 69127)) (node (lf 14641550885) (lf 23102253100) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877872648) (lf 12942908880944) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16806894157) (lf 12942105933866) (lf 16806894157) (lf 16806894157))) (node (node (lf 54337163) (lf 203659) (lf 54337163) (lf 54337163)) (node (lf 63267473) (lf 28479367220) (lf 63267473) (lf 63267473)) (node (lf 13040393745) (lf 6909075267811342) (lf 13040393745) (lf 13040393745)) (node (lf 15194169905) (lf 8601229849581628) (lf 15194169905) (lf 15194169905))) (node (node (lf 6414433838244998) (lf 51181632) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8739122713) (lf 16519547359296) (lf 8739122713) (lf 8739122713)) (node (lf 126687) (lf 13078754262052) (lf 126687) (lf 126687)) (lf 17144231342264)) (node (node (lf 42286745) (lf 19359907856) (lf 42286745) (lf 42286745)) (node (lf 17062196791) (lf 8742245438120020) (lf 17062196791) (lf 17062196791)) (node (lf 58987) (lf 31717382248) (lf 58987) (lf 58987)) (lf 201993))) (node (node (node (lf 9804456457) (lf 215375) (lf 9804456457) (lf 9804456457)) (node (lf 49636013) (lf 14041878659116) (lf 49636013) (lf 49636013)) (node (lf 54367883) (lf 11291504691208) (lf 54367883) (lf 54367883)) (node (lf 8460567284127916) (lf 8597929704060976) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 54862479) (lf 26212335640) (lf 54862479) (lf 54862479)) (node (lf 8527424342803602) (lf 14180660314166) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105872017) (lf 21513687060) (lf 28105872017) (lf 28105872017)) (lf 65923827)) (node (node (lf 29173826201) (lf 33328787552) (lf 29173826201) (lf 29173826201)) (node (lf 5658706694147429402) (lf 17070915889216) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 65385173) (lf 12117486886954) (lf 65385173) (lf 65385173)) (lf 32827965)) (node (node (lf 10280715586651140) (lf 14588952209432) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8740698673) (lf 14527762571272) (lf 8740698673) (lf 8740698673)) (node (lf 8530729332999330) (lf 6697147352768548) (lf 8530729332999330) (lf 8530729332999330)) (lf 213279)))) (node (node (node (node (lf 99973) (lf 198961) (lf 99973) (lf 99973)) (node (lf 46485129) (lf 17475181279256) (lf 46485129) (lf 46485129)) (node (lf 5840189336935760900) (lf 29979918396) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 8316590553594916) (lf 27577895) (lf 27577895))) (node (node (lf 104075) (lf 221537) (lf 104075) (lf 104075)) (node (lf 62740135) (lf 8953896059334700) (lf 62740135) (lf 62740135)) (node (lf 106063) (lf 7330599735944200) (lf 106063) (lf 106063)) (node (lf 66970351) (lf 8599304362041394) (lf 66970351) (lf 66970351))) (node (node (lf 11415071251) (lf 42778676) (lf 11415071251) (lf 11415071251)) (node (lf 15717386773) (lf 16517668307002) (lf 15717386773) (lf 15717386773)) (node (lf 6128138514200037396) (lf 8597101312237588) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 17075377129684)) (node (node (lf 79509) (lf 11839109879824) (lf 79509) (lf 79509)) (node (lf 8809175004828826) (lf 17069305282632) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128723) (lf 13080633310258) (lf 128723) (lf 128723)) (lf 33354337))) (node (node (node (lf 18098693) (lf 205113) (lf 18098693) (lf 18098693)) (node (lf 10492233063875594) (lf 12803061609502) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 54365831) (lf 14524550246442) (lf 54365831) (lf 54365831)) (node (lf 29152811) (lf 6486041923969066) (lf 29152811) (lf 29152811))) (node (node (lf 73231) (lf 197999) (lf 73231) (lf 73231)) (node (lf 15183667757) (lf 32241647668) (lf 15183667757) (lf 15183667757)) (node (lf 8389164252632206) (lf 6624851509913614) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195755057) (lf 13494277670972) (lf 15195755057) (lf 15195755057))) (node (node (lf 14430743) (lf 26894700608) (lf 14430743) (lf 14430743)) (node (lf 25684176563) (lf 8951424037201978) (lf 25684176563) (lf 25684176563)) (node (lf 36375) (lf 8316450967156756) (lf 36375) (lf 36375)) (lf 127609)) (node (node (lf 10069198377858062) (lf 7261743893483536) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 11126791401141292) (lf 16520352677966) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 49759) (lf 25274929212) (lf 49759) (lf 49759)) (lf 199555))) (node (node (node (lf 18632199) (lf 200005) (lf 18632199) (lf 18632199)) (node (lf 14645748269) (lf 17065547163692) (lf 14645748269) (lf 14645748269)) (node (lf 28104297097) (lf 29979889724) (lf 28104297097) (lf 28104297097)) (node (lf 16805829165) (lf 6486180168229936) (lf 16805829165) (lf 16805829165))) (node (node (lf 7258857692533894) (lf 201607) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15450532403) (lf 32241664052) (lf 15450532403) (lf 15450532403)) (node (lf 10891858449) (lf 8386818906552334) (lf 10891858449) (lf 10891858449)) (node (lf 32409232049) (lf 8390126299830352) (lf 32409232049) (lf 32409232049))) (node (node (lf 9857674860046344) (lf 26894727240) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10985779033828404) (lf 27405621312) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 126615) (lf 16239850215460) (lf 126615) (lf 126615)) (lf 32831035)) (node (node (lf 18979) (lf 8953342545420304) (lf 18979) (lf 18979)) (node (lf 11197297584796702) (lf 17483234342996) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 124645) (lf 6626091413294116) (lf 124645) (lf 124645)) (lf 216337))) (node (node (node (lf 20573393543) (lf 217429) (lf 20573393543) (lf 20573393543)) (node (lf 31859235493) (lf 16515789258796) (lf 31859235493) (lf 31859235493)) (node (lf 14651005509) (lf 12253577372680) (lf 14651005509) (lf 14651005509)) (node (lf 122479) (lf 8388197859500080) (lf 122479) (lf 122479))) (node (node (lf 46473865) (lf 26212366360) (lf 46473865) (lf 46473865)) (node (lf 15718443571) (lf 24460165174) (lf 15718443571) (lf 15718443571)) (node (lf 32401365649) (lf 6203739358644244) (lf 32401365649) (lf 32401365649)) (lf 8813030826419378)) (node (node (lf 7612490269928596) (lf 34134096992) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25685227187) (lf 33317503040) (lf 25685227187) (lf 25685227187)) (node (lf 65385113) (lf 13079559568426) (lf 65385113) (lf 65385113)) (lf 6849877879488034876)) (node (node (lf 15691169481860) (lf 12527362665496) (lf 15691169481860) (lf 15691169481860)) (node (lf 17071665) (lf 14522663851022) (lf 17071665) (lf 17071665)) (node (lf 27576901) (lf 8597103459721252) (lf 27576901) (lf 27576901)) (lf 198949))))) (node (node (node (node (node (lf 34309) (lf 208165) (lf 34309) (lf 34309)) (node (lf 20217226609670) (lf 12802256303128) (lf 20217226609670) (lf 20217226609670)) (node (lf 11263474171670576) (lf 22053692964) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 30722629) (lf 8597240898675748) (lf 30722629) (lf 30722629))) (node (node (lf 52761221) (lf 214359) (lf 52761221) (lf 52761221)) (node (lf 50160299) (lf 14041883908140) (lf 50160299) (lf 50160299)) (node (lf 31863445189) (lf 21510541320) (lf 31863445189) (lf 31863445189)) (node (lf 12886153900119142) (lf 7331017689952306) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 28093784713) (lf 26213924894) (lf 28093784713) (lf 28093784713)) (node (lf 15717393957) (lf 16517131452470) (lf 15717393957) (lf 15717393957)) (node (lf 16520780028048) (lf 7329639273875476) (lf 16520780028048) (lf 16520780028048)) (lf 16808995381)) (node (node (lf 15482395) (lf 33328789624) (lf 15482395) (lf 15482395)) (node (lf 25416263323) (lf 17486992433216) (lf 25416263323) (lf 25416263323)) (node (lf 38427) (lf 16790411339818) (lf 38427) (lf 38427)) (lf 34290392767))) (node (node (node (lf 75403) (lf 199987) (lf 75403) (lf 75403)) (node (lf 48587401) (lf 11840988928030) (lf 48587401) (lf 48587401)) (node (lf 7473132551373956) (lf 15348108648484) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16936995753126) (lf 6626366559638566) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 74379) (lf 207203) (lf 74379) (lf 74379)) (node (lf 62750375) (lf 24460160052) (lf 62750375) (lf 62750375)) (node (lf 6020685853485730830) (lf 12937542531080) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66969319) (lf 12943984982072) (lf 66969319) (lf 66969319))) (node (node (lf 9716666118187524) (lf 26220199990) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8470687283) (lf 13768885047354) (lf 8470687283) (lf 8470687283)) (node (lf 7755433910044820) (lf 12251958371348) (lf 7755433910044820) (lf 7755433910044820)) (lf 33353271)) (node (node (lf 96929) (lf 12526288923664) (lf 96929) (lf 96929)) (node (lf 8740173357) (lf 17069306343496) (lf 8740173357) (lf 8740173357)) (node (lf 8811378329097370) (lf 16791485081650) (lf 8811378329097370) (lf 8811378329097370)) (lf 32830065))) (node (node (node (lf 51712645) (lf 203069) (lf 51712645) (lf 51712645)) (node (lf 61699755) (lf 17475986554910) (lf 61699755) (lf 61699755)) (node (lf 9816541705) (lf 14527771484202) (lf 9816541705) (lf 9816541705)) (node (lf 65920747) (lf 8315629286219818) (lf 65920747) (lf 65920747))) (node (node (lf 21378702987) (lf 218023) (lf 21378702987) (lf 21378702987)) (node (lf 90797) (lf 17069305270324) (lf 90797) (lf 90797)) (node (lf 13040393805) (lf 12940773718030) (lf 13040393805) (lf 13040393805)) (node (lf 15195230801) (lf 8317830725410876) (lf 15195230801) (lf 15195230801))) (node (node (lf 40185479) (lf 42778688) (lf 40185479) (lf 40185479)) (node (lf 8668024526163094) (lf 16517671477306) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111303) (lf 8601224480872468) (lf 111303) (lf 111303)) (lf 31773273)) (node (node (lf 25677872783) (lf 8458287431325712) (lf 25677872783) (lf 25677872783)) (node (lf 8740697655) (lf 8953350866919502) (lf 8740697655) (lf 8740697655)) (node (lf 130783) (lf 16793095694398) (lf 130783) (lf 130783)) (lf 206083))) (node (node (node (lf 39657095) (lf 211273) (lf 39657095) (lf 39657095)) (node (lf 45438629) (lf 8738254339730476) (lf 45438629) (lf 45438629)) (node (lf 14871377054856) (lf 16246171031632) (lf 14871377054856) (lf 14871377054856)) (node (lf 32408721101) (lf 8597654826151984) (lf 32408721101) (lf 32408721101))) (node (node (lf 10884489737) (lf 211867) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310408722) (lf 32244817972) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 13040390673) (lf 12116141563924) (lf 13040390673) (lf 13040390673)) (lf 16593399685296)) (node (node (lf 20574972553) (lf 27700033614) (lf 20574972553) (lf 20574972553)) (node (lf 65368729) (lf 27674057792) (lf 65368729) (lf 65368729)) (node (lf 23374361) (lf 12254388970534) (lf 23374361) (lf 23374361)) (lf 66975419)) (node (node (lf 85667) (lf 10878110940184) (lf 85667) (lf 85667)) (node (lf 34275686047) (lf 17488066179168) (lf 34275686047) (lf 34275686047)) (node (lf 118435) (lf 6696735035905060) (lf 118435) (lf 118435)) (lf 206101)))) (node (node (node (node (lf 9739) (lf 204071) (lf 9739) (lf 9739)) (node (lf 85639) (lf 17475181248536) (lf 85639) (lf 85639)) (node (lf 104131) (lf 28364587050) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 6697971986495524) (lf 62245573) (lf 62245573))) (node (node (lf 52769417) (lf 207763) (lf 52769417) (lf 52769417)) (node (lf 46485135) (lf 16515789275180) (lf 46485135) (lf 46485135)) (node (lf 58041037) (lf 7329637663262728) (lf 58041037) (lf 58041037)) (node (lf 34288819947) (lf 6697973865543730) (lf 34288819947) (lf 34288819947))) (node (node (lf 13380115) (lf 23102248995) (lf 13380115) (lf 13380115)) (node (lf 15719494197) (lf 16517134606390) (lf 15719494197) (lf 15719494197)) (node (lf 109267) (lf 8596414117465108) (lf 109267) (lf 109267)) (lf 6705586425683814452)) (node (node (lf 95899) (lf 34142485628) (lf 95899) (lf 95899)) (node (lf 25684698795) (lf 7262026287585352) (lf 25684698795) (lf 25684698795)) (node (lf 113363) (lf 13492681738288) (lf 113363) (lf 113363)) (lf 17556546632894))) (node (node (node (lf 99987) (lf 214325) (lf 99987) (lf 99987)) (node (lf 24739661960) (lf 21231593502) (lf 24739661960) (lf 24739661960)) (node (lf 101959) (lf 15349719267364) (lf 101959) (lf 101959)) (node (lf 12674084653025352) (lf 6697972254930982) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 88721) (lf 202089) (lf 88721) (lf 88721)) (node (lf 16380783056038) (lf 16517668303924) (lf 16380783056038) (lf 16380783056038)) (node (lf 28105870991) (lf 7331424369671176) (lf 28105870991) (lf 28105870991)) (node (lf 123505) (lf 8601229312710712) (lf 123505) (lf 123505))) (node (node (lf 40184453) (lf 25007259706) (lf 40184453) (lf 40184453)) (node (lf 8470160935) (lf 14043770296378) (lf 8470160935) (lf 8470160935)) (node (lf 45651) (lf 7331013663420436) (lf 45651) (lf 45651)) (lf 66974455)) (node (node (lf 113301) (lf 14587878473744) (lf 113301) (lf 113301)) (node (lf 16793237037) (lf 8458432923343948) (lf 16793237037) (lf 16793237037)) (node (lf 32817757) (lf 14318389207096) (lf 32817757) (lf 32817757)) (lf 32825921))) (node (node (node (lf 43330181) (lf 211265) (lf 43330181) (lf 43330181)) (node (lf 8200149547) (lf 8953344424468510) (lf 8200149547) (lf 8200149547)) (node (lf 11964549641) (lf 16795916888106) (lf 11964549641) (lf 11964549641)) (node (lf 61707947) (lf 8597654020845610) (lf 61707947) (lf 61707947))) (node (node (lf 41755279) (lf 205173) (lf 41755279) (lf 41755279)) (node (lf 63267473) (lf 27412961332) (lf 63267473) (lf 63267473)) (node (lf 15187877449) (lf 6626363338413070) (lf 15187877449) (lf 15187877449)) (node (lf 15195218481) (lf 16380497285180) (lf 15195218481) (lf 15195218481))) (node (node (lf 41758343) (lf 33328787520) (lf 41758343) (lf 41758343)) (node (lf 8739122741) (lf 17479744682042) (lf 8739122741) (lf 8739122741)) (node (lf 126675) (lf 12254120535076) (lf 126675) (lf 126675)) (lf 33484826840)) (node (node (lf 7824008820896910) (lf 14587888969744) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17062723127) (lf 16521157984340) (lf 17062723127) (lf 17062723127)) (node (lf 54885) (lf 16793901000772) (lf 54885) (lf 54885)) (lf 222127))) (node (node (node (lf 6977933276680327) (lf 216397) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 62216875) (lf 8738529217639468) (lf 62216875) (lf 62216875)) (node (lf 28089931) (lf 11015016163336) (lf 28089931) (lf 28089931)) (node (lf 32408705709) (lf 12942911240240) (lf 32408705709) (lf 32408705709))) (node (node (lf 38084233) (lf 26210254864) (lf 38084233) (lf 38084233)) (node (lf 16655125669538) (lf 12806275494966) (lf 16655125669538) (lf 16655125669538)) (node (lf 32401366733) (lf 13078214245396) (lf 32401366733) (lf 32401366733)) (lf 31255155)) (node (node (lf 24870464137) (lf 17483252431956) (lf 24870464137) (lf 24870464137)) (node (lf 8471737899) (lf 17482429013056) (lf 8471737899) (lf 8471737899)) (node (lf 31765065) (lf 14315973287974) (lf 31765065) (lf 31765065)) (lf 32831085)) (node (node (lf 10277415978025988) (lf 20417898520) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 66944671) (lf 17486992439408) (lf 66944671) (lf 66944671)) (node (lf 124611) (lf 6274934884556836) (lf 124611) (lf 124611)) (lf 214297)))) (node (node (node (node (lf 71301) (lf 203051) (lf 71301) (lf 71301)) (node (lf 48582309) (lf 20433649688) (lf 48582309) (lf 48582309)) (node (lf 11428727301) (lf 28366684210) (lf 11428727301) (lf 11428727301)) (node (lf 60132005) (lf 8316453114640420) (lf 60132005) (lf 60132005))) (node (node (lf 73355) (lf 217441) (lf 73355) (lf 73355)) (node (lf 62743183) (lf 8742240069410860) (lf 62743183) (lf 62743183)) (node (lf 62233285) (lf 7330049980126216) (lf 62233285) (lf 62233285)) (node (lf 32409243343) (lf 8598067411450930) (lf 32409243343) (lf 32409243343))) (node (node (lf 47003283) (lf 42762292) (lf 47003283) (lf 47003283)) (node (lf 8201194005) (lf 14181197185082) (lf 8201194005) (lf 8201194005)) (node (lf 109141) (lf 6274932737073172) (lf 109141) (lf 109141)) (lf 33484557013)) (node (node (lf 49100435) (lf 8947295231422480) (lf 49100435) (lf 49100435)) (node (lf 6697975103968410) (lf 14183088299080) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128735) (lf 16791216646192) (lf 128735) (lf 128735)) (lf 33356385))) (node (node (node (lf 9703941) (lf 214327) (lf 9703941) (lf 9703941)) (node (lf 14376786475) (lf 8949358694788126) (lf 14376786475) (lf 14376786475)) (node (lf 60658375) (lf 14523476500522) (lf 60658375) (lf 60658375)) (node (lf 120427) (lf 8316453383075878) (lf 120427) (lf 120427))) (node (node (lf 105093) (lf 200045) (lf 105093) (lf 105093)) (node (lf 16380781481102) (lf 27669332020) (lf 16380781481102) (lf 16380781481102)) (node (lf 32132402831) (lf 8388192490790920) (lf 32132402831) (lf 32132402831)) (node (lf 15195757105) (lf 8316593774820412) (lf 15195757105) (lf 15195757105))) (node (node (lf 14588969297028) (lf 17068651507770) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984091174) (lf 8951011720338490) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 42567) (lf 6909076073117716) (lf 42567) (lf 42567)) (lf 66973415)) (node (node (lf 81439) (lf 19359891472) (lf 81439) (lf 81439)) (node (lf 16793233965) (lf 16520087396428) (lf 16793233965) (lf 16793233965)) (node (lf 58043085) (lf 13081975487548) (lf 58043085) (lf 58043085)) (lf 31769153))) (node (node (node (lf 3936775) (lf 219457) (lf 3936775) (lf 3936775)) (node (lf 14645746219) (lf 13766999697452) (lf 14645746219) (lf 14645746219)) (node (lf 28104298181) (lf 15349722413104) (lf 28104298181) (lf 28104298181)) (node (lf 16806894125) (lf 8316453919946794) (lf 16806894125) (lf 16806894125))) (node (node (lf 41754247) (lf 205175) (lf 41754247) (lf 41754247)) (node (lf 91699) (lf 16521157978164) (lf 91699) (lf 91699)) (node (lf 15187877393) (lf 7331287736023054) (lf 15187877393) (lf 15187877393)) (node (lf 29663793) (lf 8601367288536124) (lf 29663793) (lf 29663793))) (node (node (lf 78361) (lf 34134096960) (lf 78361) (lf 78361)) (node (lf 16255315481) (lf 17069305270336) (lf 16255315481) (lf 16255315481)) (node (lf 114327) (lf 13491071125540) (lf 114327) (lf 114327)) (lf 33484812472)) (node (node (lf 42286737) (lf 17474107523088) (lf 42286737) (lf 42286737)) (node (lf 17062196767) (lf 16521161138260) (lf 17062196767) (lf 17062196767)) (node (lf 6381115388755739682) (lf 32791128168) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 206089))) (node (node (node (lf 9290325648739332) (lf 216399) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 31859237549) (lf 14179318136876) (lf 31859237549) (lf 31859237549)) (node (lf 8247326714725514) (lf 11428943645704) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524545464492) (lf 8316592164207664) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 28089589385) (lf 21917384728) (lf 28089589385) (lf 28089589385)) (node (lf 8202250803) (lf 24452825142) (lf 8202250803) (lf 8202250803)) (node (lf 32401366673) (lf 16239310198804) (lf 32401366673) (lf 32401366673)) (lf 64349875)) (node (node (lf 29173822089) (lf 33337176160) (lf 29173822089) (lf 29173822089)) (node (lf 5660817894048293930) (lf 28486707264) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56994457) (lf 12254925841450) (lf 56994457) (lf 56994457)) (lf 32823869)) (node (node (lf 5263726381305709572) (lf 20426287128) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17071677) (lf 14311929716744) (lf 17071677) (lf 17071677)) (node (lf 117349) (lf 7330466055086116) (lf 117349) (lf 117349)) (lf 215327)))) (node (node (node (node (lf 71303) (lf 201009) (lf 71303) (lf 71303)) (node (lf 48582281) (lf 11840970053662) (lf 48582281) (lf 48582281)) (node (lf 28642218693) (lf 31730778220) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 8598065532402724) (lf 29150759) (lf 29150759))) (node (node (lf 40705675) (lf 197987) (lf 40705675) (lf 40705675)) (node (lf 50157199) (lf 17477865633836) (lf 50157199) (lf 50157199)) (node (lf 14919441935) (lf 6627324605788168) (lf 14919441935) (lf 14919441935)) (node (lf 63299279) (lf 8390122273298482) (lf 63299279) (lf 63299279))) (node (node (lf 11422413333) (lf 51167284) (lf 11422413333) (lf 11422413333)) (node (lf 5550549658663143444) (lf 17067426218042) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 6128983214411523092) (lf 6486176410133524) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 32946899156)) (node (node (lf 49624725) (lf 19344156688) (lf 49624725) (lf 49624725)) (node (lf 8809037429298330) (lf 26876100680) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108187) (lf 13492950173746) (lf 108187) (lf 108187)) (lf 33354305))) (node (node (node (lf 18106885) (lf 212283) (lf 18106885) (lf 18106885)) (node (lf 5372024290913567754) (lf 8949633572697118) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60657287) (lf 14525087119402) (lf 60657287) (lf 60657287)) (node (lf 62773995) (lf 6626779413372970) (lf 62773995) (lf 62773995))) (node (node (lf 10611335695) (lf 201071) (lf 10611335695) (lf 10611335695)) (node (lf 15183667729) (lf 33317486644) (lf 15183667729) (lf 15183667729)) (node (lf 8389164252630158) (lf 11291506264078) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 29679185) (lf 8317006091683900) (lf 29679185) (lf 29679185))) (node (node (lf 14433815) (lf 27431573568) (lf 14433815) (lf 14433815)) (node (lf 24878343847) (lf 16517668323386) (lf 24878343847) (lf 24878343847)) (node (lf 60951) (lf 8386819711858708) (lf 60951) (lf 60951)) (lf 31780457)) (node (node (lf 10069198377856014) (lf 13763247902736) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11126790997698604) (lf 27681407054) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 48719) (lf 16243071440956) (lf 48719) (lf 48719)) (lf 199939))) (node (node (node (lf 37556871) (lf 202053) (lf 37556871) (lf 37556871)) (node (lf 14645746213) (lf 23117981740) (lf 14645746213) (lf 14645746213)) (node (lf 14871377054916) (lf 16243057796668) (lf 14871377054916) (lf 14871377054916)) (node (lf 6561611630829422668) (lf 6697286402335792) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 74257) (lf 212349) (lf 74257) (lf 74257)) (node (lf 5514450355327091730) (lf 33317503028) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15192072781) (lf 8597925140658190) (lf 15192072781) (lf 15192072781)) (node (lf 32408707761) (lf 16386939738216) (lf 32408707761) (lf 32408707761))) (node (node (lf 9857679021583380) (lf 27431583820) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 10985779033827352) (lf 16520084232256) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 8670640303869078) (lf 16377289169956) (lf 8670640303869078) (lf 8670640303869078)) (lf 33355323)) (node (node (lf 20003) (lf 17061790150672) (lf 20003) (lf 20003)) (node (lf 25684700831) (lf 17074673999968) (lf 25684700831) (lf 25684700831)) (node (lf 117443) (lf 8596416264948772) (lf 117443) (lf 117443)) (lf 220433))) (node (node (node (lf 27017941639) (lf 218453) (lf 27017941639) (lf 27017941639)) (node (lf 62216869) (lf 17065547169836) (lf 62216869) (lf 62216869)) (node (lf 5984586550283113540) (lf 12665894236168) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 15195756111) (lf 16241447194672) (lf 15195756111) (lf 15195756111))) (node (node (lf 54862473) (lf 17480959458328) (lf 54862473) (lf 54862473)) (node (lf 8201201189) (lf 17479207780406) (lf 8201201189) (lf 8201201189)) (node (lf 32401363601) (lf 6274108103346196) (lf 32401363601) (lf 32401363601)) (lf 125557)) (node (node (lf 7612489329617032) (lf 34142485600) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25685227179) (lf 32555072) (lf 25685227179) (lf 25685227179)) (node (lf 47691) (lf 13491876431914) (lf 47691) (lf 47691)) (lf 130687)) (node (node (lf 85543) (lf 12527371054104) (lf 85543) (lf 85543)) (node (lf 8740172337) (lf 15349713500174) (lf 8740172337) (lf 8740172337)) (node (lf 27576869) (lf 6486178557617188) (lf 27576869) (lf 27576869)) (lf 199973))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6498c3a0fd993a33a99360f28136173996e02583fa2ed8bee3088c2e30a849265a996265c84ba31c8812378994a2eb86fe450995e3e0865e41d45cf125842e64983f664e83ca1518542636995e02d865e10190124058f7a3e090b6455904e4508f8a659842e6498c3a0fd993a33a99362fb8c2230b8c2a65a996265c8d922048de23168bae1738e12329800a20e496f0f285f617e98e665c809e30a83f91dec81a035896e31188810fdccea64d83ca0fd98e602782267bd83fa2ee8c2230a85e6659996a65c8d927b1877a79bc4a212e908b79b992d1dec58240e903e3de8f82409908a7be992e1c2994a3bd87797becc7611d5ec70fd98e60f2809e7bd83fa2ee9dc61928c2a65c82261798cea64d9efa652870a1be992e6579ec61fc99417bec61e1fa994219e995d7bdc3f66398cea64d83ca7bd992e7be994210b9eea64999661929ee630e9dc64098dee3de99724558bf63698c5a39e990a0b686d17bec4fe7be5eff3208c862d35efb7bd992e33a9ee64098f7a40e9efe125993665a9f0265286fa7be5f0365a849633a99361ff8d9a1605ee71259ee57bfdef60fd98e608983ca7a085da65c864a7ba99421879ed57bed9666578d921fc85817bad92e1259ee97bdc3f6639822633a99360f284ca134994a65a84867a085da65c861e3bd994219e995e1fa96417b6d01246d90390fdccea64d83f664b9eba12584ca13483f2652996a1868636650997210b8dee649996630e8bf23649eda1c7995e1fa85824108f864578c5a39e8e317b6cdee0f285de1b18e317aec3ca3f38bb62ee8c2a65c8636652870a179804e1245eb71c29eb90fdccea64d83ca7b683f67a8c4a2798d96a0259ea10fddeb61929eda6598cea64d83ca3f38bba30883f679885e265a88f20138c76364847640981763de81be40e85857bcc3ca30a8dee0fe80321785edb33a993612583f27b6994210b99266598c3a13f996a31d8bf236484764098f7a455916a3169dfa39e8e0e7bbd97237b8e317addeb61259eda6509eeb10b99266598c3a10290163e0902a7b9c4767b8cc767b7c4fe65a5edb1869ed713d99497b4c8863195eb77b1994218a9eb57b1ccea64d83ca10b99266598c3a10290163e0902a02583fa308996a31d84a211d4ceb0f2858e11099427a498e633a862a7b15ecf46e902933ac42a33a5ec765c8c2a3e25ec308785bd1cdc31e1cd5eb765c9eaf30a8fcd797c3ca0fe5077405840933accea65c8c2a1638fcf0f28f8b02583f91aec6ba41291b641d4ceb6498fce659858e7ab993a192844265086566578f8a6528eea33a4f8b0f29e5d33ac4426508e8a2fd9e926398c3a7ad8c622219ec2389919e3e290c23169ec633a5ecb20580a630b885133ac58e33a8d8a65a4ceb3578c2233a8c7e35c996d7b1de9263988f27b19962204807a20e5ec7362892e65a5ec328b8a326589ebf20580a630b88557adc58e11099423a28bf67a498e60f2915a3e0919a7ad8e257aecc8a1244fcf7a498e616383ca3f39eb728c9eb53f3d92616383ca3f39eb765880a630b83f93f3d96630e84426508e8a2fd83be7a498e601e8fce3578c5a455915a3de8f824048fc623480160924fcf7a498e601e996630e858e11099423a283be3f391973de90121024a572ba8a553f3c8122fd90b6455919620e8c5a38988f232a8cee65a4f933e48fcd7acd1b64095eaf110994219483be3789e92639821e171904e3e090167aad96630e84097a9d96a7a8cc220fe5e9f10285c27a6d01646e904d7a5c2026425e930d199097a3cae67a2cb722945e8746a90bd7a0cdee1795e7f45c9e7b46a900179dcc0a01d83ed79ccc9e052849179bc70a6525e6b30a8dee17980320fe5e67639991e78f860a64e870a1e151473e191462eb5e632fb8c2265a8c763648476331902646d9169797c6fa796c5da17780322ee83f933dc50233bccee2ed8cf5795c3c202d840d794c17e5b55e4f4738fe5790de4a5c25e3f647994a18b98e54ded37a7909e3e26d898a4e5537b7939e3e4e089924de5e4f79397262659729793c9c626b971d792cf4e3c98f565c35e470f583160c785e5790c9d226e89a25d75e3f4e1938e267937578ec0b230e840d78dcbea34b8ce9065c19678cc3120e55e0f2e29e0d78bc73e78aced63b48be9789c32601848d330e8411231c8d22a388c5788c8162918c262165e1f3248c8e2d35e1b2bd82fd0c6c3160c68061785d12631ad1c243d4c6731a8b9a31949032368901784daae1109b1d276cb8a21a88e22768975783c86a25f5e0b3b38f19781c8e224d5e030b19dff3f991ce3f543071b28afa0c042f30c18a960bc47331c58146124472f1cc8b4a1cb5dfb31d8cc177dc2960c883a577cc69e1e39def16c86710b0c27a08f82c177acab22a4811e2325ddb1e69dd9779cd7635a9d99778c3120e65ddf1e39d2716c9d25776c27e0dd5dd765b996a35b993504cc13204e8b4d774cbda2ed9dcf02783f9772c3c21b78475771c2261785dc30ee83e5) (ReplayFast.packedGroup 6 0x1a6996630e801e16b802e7c2994a79887ea657867a7b894a279686d61f187ca11d943e530902a09f8e4e3e08672405906e7958f9a3fb837d7b8df0a65286ba372992e6498cea6598c3a00b9f2a3de916a455801e64d83f213f996a3648bf23308c5a3bd8e7a7bb5e631ae8dca64b992633a996630e802e7ca8f7a40e99361608d9265a84fe6598cea64d86ba372992e6498c3a00b9f2a3de903a1608d7a65b8d9265a8c7e3088d5e33943fb369858100bde623729ee264b401f649996630e8dca64b83c264e801e40a8f82405840a795865e636995e7ce993a6498dca64b83c233a996630e801e40a8f82405840a197995e79598da10380aa45f90263de903a00b86ba64d855665b8d7a1618d1206f893a7c681b9007d9266598c3a372992e0f086ba00683ca41d9f361b886e6652995e7cf90123de8fc2798847a001801e025835a0fe98e630b8c2a0929f326585e63372992e0f28c767985f3f649996630e8dca64b83c21ae840e7958012636847a7cec55652d5f370f0847611c8baa004801e1039e9a1725077372992e0f090767b95f3328c99717cac3c24049026103801211e5e9f3bf8d0d3e1cd82160402f7a78f8664e9f2a013802e372992664b83c20f299660fe8c3a2ee840a19285e17cbccea1185ea765b85566365e9f7ca812600b8dca64b83c21ae83ca7a74f877ca812600b8dca64b83c21ae83ca3e19e9f4058f8240a847a31d9ea53e1c1267a79f2a00b8dca33a992664b83c21ae801a64d83ca102840e795864a1978016636995e0698556659996e35e8c7a11e902a40b8f823e1917e4148d0e3bf87e21b585ca37883fa30a99717cac126372992664b83c21ae9e9e13f996a31d812e11e98da7bad02e3e29e557a7d92630e996552dcc7a65b4f773dd8025529ceea1dd4dcb1338dca1ae801a33a9936659846214e996e35e9e9d372c4ce3728c967ba94a53dfcf7e0094dcb6598cea64d996e35e94a61b586ba00683ca13394b63728c2232283fa00b8491557cdee65c54a7529996633a993665b8d7a0069f2a1348486372955d7cad96633a9936529996e35e86ba0069e9f37494b5529de9e64e996610b992630e83be1ae801a33a9936325854663680b610390123de903a150995e13394a61c2994a1fa85823578d9265a9f273088ce57c6c38e6425e9f10b99267a7865e65799661ae801a33a99360f284ce02583fa308996a1508d9237294b57a7de9e10b99260ef801a0f285c27b08de263999720278c2a13383f97a7c42e649996630e904e3e0901679bc3be102840e19780b6657853e63646bb0068cea64d83ca1259f162ed8c2230a996665a997212884ba64b994a04d84921b59e6e1bf993a65783c637886ba650842e6498c3a1979e9d1aeccea64d9f16308996a12e994a128992e2ed84960f2813612486fe6579e6e64e86d630a9972659801a3a29f1a1fc864e1ae5f230ef8656102840630f80b665b85466365f1f35e8c597c6c3c637885c2193865265785326495f171258fcd7c4d1aa45c519b46691ba4565f0f7bf8cf17c2c34e6425f0728b8a326589f032059dcf24b8859468c8123038a3220e49270f29dcd243c9262438b4d3f8d1b64124f9f3e78fe13e4ce220928f924685ed738888f27b55ef7153995d7b5ca2e28c885a6585ebb0358abd79ac8162165dd3204883a388896f43085bb461919d13eccc2160916e0fdd1ba40f401b0fd801a1b583ca13e85ba650896e64e9dd265c862a7b55dd30f29e6916ec4fa0fd801a1b583ca16e8c2a0fe80320279e82639993a18085cf1e1994916ec4fa0fd801a0f2997216e993a7ae994a173863664b9dd263945bb6598bf610b992630e84fa0fd801a0f285ba16c8612639809e0fe8c2230b996a6588812774992e31d840a2eb901646e9141774ddd20fd801a7bac6d60f281361245ed7639809e08983fa2ee85e57aec4fa0fd801a1b58785796c3ca79644fb0fd801a0f284ce64b9eba64e84fa6509ed6173c6d61b7995e19e85de1768dee089997218d98e513edeba64e83f600686d60f285ce65a84fa652861a18798e665c9ec70899e81173c4967ae993a1739ed57aec3f6133801a64b90771b89ed5311cf9645d45cf0fd801a1d286d633a99360f28c4608998e618d861a65c994237b842e1779926659864a1734c470fd801a1d286d633a99360f29e821769972192861e650842e6499966173cc3a364907616045b746d90110fdc3ca0ef83c20f1992664b993a10b99420fd84ca652861a18798e665c82261219e810fdc3be649842e65083c664e83c264b83ca7ae98e602782260fe8bba30a85e665c870a1879949006c3f664e801a65085ee7b5896d006dec61339ec6173996610b992630e83f664e992e7ba9ee616d902a3e09016103801a7bd996a2fc8c457bdc4fe7b1c0960fd993a0f283fa30a997218186127a8d94a454c35a6395077410840a3e2cf864064c477be8c7640d8bae3e59151173ccea64d83ca12585ce7a8992d173c496659842e)) (q (ReplayFast.packedGroup 6 0x639807617385d608b86d600883ba5fa97f2529870a1c4992e7aa863a65c9eb665a9efa40b91aa40083e57adc4ee3068e3238f8e9a2dc8a4e2d3890e3218cf17aac01a64783ba0fb8ffa46d902611d847231e919704a996e14b98d9174d7ea5fc8a2e28c99623079ee5173c5ce006991e0ee9eb6192867e64985d27aa99662ff8c3a0f991963fe5edf0d299097aac3d6006991e01d98e6089835a7a0994a18c9971174deb619f992619285ce0f5801a64783ba1749e8265c8c127aa83e17b5c9122d345d37ad867e649864a173801a64783ba086822617498e601d9ede65c9ed67b8ce3e28b824a3f2918640194a60fb5ed7006991e0ee8bee7b55edf006991e01d83ba3049ed70fb9eab3fe91b6404801a64783ba7aa5eb717380220f5801a64783ba17785da2ee8bde37b8032086822665c98e6304807618e83ee3ff900646e91864568fca092824228b8a320ab99621b4885639e843622199666498c3a31845cf006991e0f58022173992e1299dc77c29949173c496173801a64784be7715e6312984be64b9dc765a8136322915d528c0b610554531b7847611c8ba20048415457c4c21244ddb358915d216c87201843072048a3220d402364d801a64783ba216867e51486d67ad992e126830665294a66599dc63768dee65c9e623fe91b6409913e528802204a8f9665b5e63006991e0ee9e620f85dc7006991e12683d60ee9dc67b598e665b807615483e66368ffa04a91b640984717add9362169452006991e14e85321c2996e657994a12c8d827ad5ed70f5801a64783ba1268c7a11d902e46a90020f9807677198e5798c63a454507704a9075514d936216867e0f5801a64783ba5fc99662ff9e6264b849a17785da3768dee08b822a0899972639807618e83de3fe8ffe46d91ba409913e40f802265b854e154995e0e998da04a94a20fe87921e39451008cc7a30d80210c1c01a647849a0c18ffa46d902641d812a6368552152996e6579dcb31e9dc9798d96664d885a798867e006991e14e853265b995e35e9ed665284b27ad5ed70f585de2f484d61245eb70c187ea3ff83f61605e6319f83d601385d941dc01a64784b20ee847a5288c7a1b79ef665b485b64d801a64783ba21691b63fe830665297ee52990760f95dcf08983d6006991e0ee9dc6179864a1b5870a101992e4059ece11c57ef0f5801a647849612684b664b996a04d9eb5529c01a3de991d469c01a647907701d91510c1c3d6006991e0ee874612c8e2265c8dee41d91a665a8c0a0f883e678f806601f9dc608999623098a4609b8e3a0d18305469c01a64783ba4678f7a0f9519f306801a647806601f807665898e62058a467734e230ee8c1218c83e1216d92664d8e22216515f31c8cc1388d026404801a64783ba192915e1018ba230f801202d996e636919e11e8e21467c01a647849a388c54664b485b64999360f5801a647885a17685e237b9972798801a6478c121b583ba332992e1c7870a657994a1fa86320f8900246a908e5294ccb409901211d84722e88012103485b409992664d83d6006991e0ee804e00c805e086822e08998e601d91a65fb85de2ee8bd23768df637b9972304863a0fa900240191aa46191723f2919e7b79ee21248cca65284da65a885a3b98e21216c01a6478c1228b8a32658885a23c99663648cc5332c01a647863a3049eee65a8ef67b58cc97bbc01a647863a01d97ea5fc824a28b8a326589ee724388597b8c01a64780760ee863a30483ea40191863f29026404993664b9f2a11d847a30f801204a996e10198da7b89ee61419f060925ee7006991e01d83ba18e8c120fa900246a9172140996a3668ee677e5ee3155995e1e394a97b7c01a6478496126849264b57ef006991e5fb9e6312c849a42257ef1b5801a64798e601d83ba11d992e1c7870a657994a78f87ea53083dd469c01a64782266398076409901264999360ee8b9e2e8840a103801202d98da46986d6528992e1c7870a657994a78f84b21fa83ea530d00246a908e1dc54a30ee849a11c51a708998e601399360f585de37d8df237b9972469996a006991e18e801a64783ba31b97f250f992e31e849a65b8472155995e1e387aa3c5958550fc4de12451a731d8c7264b854665b515f006991e0ee864a19f840a64950771a0822a1784f9b3029dc13e0c01a6479dc23decbfe6594dcb2918e4133acbfe77046bb658801a647860a18398e665c84fb0289e21007cdee771401b33a99361ae8dca64b83c2007842e65099660068f8265287fe13e995e1b79ee64098f7a40e85823649edd3e5c55263644fb33a9936007842e6508f8265287fe0069966372992e0f086ba0f284fe65a8c763648bf213e85823bd903a65c8f7a40990767b9993a1b5868a37b85dd3e0c4f60064eb33e591a53a8cea22a48eb1006c01e10b994233a99362028019008c47a0088bad0ccd0420cbd1aa457402f0cc832e018401b1ae801a52a401f372992e0f086ba0068cea64d97ee6499f2e) (ReplayFast.packedGroup 6 0x28919e0f947f3114992e007993a006991e17f84a6008477f007993a006991e13a871f00886bb1829151008c452008992d13ac4961e14453007993a006991e0f4850e150993665b8c3e79b901246d916a3fe845212c84b6652996a1bf870d114d96e007993a006991e0ee83de17f994a1bf822e65a9dd63028c7233183e623c807e1ae422f1368785008c3de3fe91b6006991e1df908e7a9401f008801a007845213a995e08b955e1c783de3fe91b6409801a64783ba14c854e152919664b471f0079936006991e12c97ee65244eb008994200799361fc822e557801a64783d60ee84ea64b853a1c3996a7758c0a12d85820fd83e11c3cc8a04d943d13ac022650801e64d87f208b955e006991e12683de3fe8ffe46d91ba409903e16084ea15498da41d9dc513ad936360996d0fdc3f63ff422f0089942006991e00799361b5822e65787f21c3992e1c2994a18584b253084e91c3c01e64d86d6006991e0ee849a1c7870e65284ea3fe91b64098cca11c992604a8f951c3c22e657801e64d801a647849a00899421fc86d60ee97ea5fc87121c38f860f78ffa3ff91b646e902640f9efa160996a3578eee33d4f870079936006991e126802265083ba5fa97f21888626639997246980a20f98ffa46d90267be847665a8c6e3bb8e23140872b3068cf1028c01a64797ea5fc80a11c7c22e657801e64d801a647849a00899421fc86d60ee996e31e847640a91ba40f8f8513ac022650801a6478616388422f1b58022650801a647801e64d83ba1c786fa64b994a12686163888ffa46d902679d8022650801a647801e64d994a185992e1268e223fe91b60ee854e3329925051c1462d3401f0f5822e0079dca771401f007850e64b9dc608b955e3888ffa46d9026007852a52d801a64783ba149847a04a98d908bc01e0089942006991e1b5871e1be992e65286161298e223fe91b64099ea9007d4d6007801a64797ea5fc831e7c2994a12f84a665a992e1ca8eee7a594d613a8022650801a64783ba1c2813665281761858066026996230587ee08b45cf14285ce64b401f53586d60089942006991e0ee97ea5fc9dce64b801e6498cca46d8ffa0f786221898616639997265291a61c4870e0f980a33058c0a658996a028890e78843df006991e0ee8e220f791a6652401f773992e53586d600899420f5801a64783ba6598bfe106852265b8c7a11d902e46a90020f8862218998e60079971773d4d665784ea0089942006991e1c2994a18587e652a54d765784ea00899420f5955e7c2994a1f99dca3888ffa46d901253586de08b992d772c01a798991d557c022650801a647862218998e665c94530f59ec51dfcc7a1df519765b98da424cc7a3e047770f585d913ac776649851e63684c264b812a1dd99260089942006991e13a994a185851a4244e23006991e0ee8e21424c496006991e0ee995e1b7847240b91aa40083e230284f265a4777130992e1258022650801a647877614998da04a80b64238622189861663999726528dee773508f02d83ba423840e2e68ba20f89ee23e0508f0ee901240591b646e8ffa40a83e22e78f811ddc01a64784960ee995e19584ea65286161dd91b63fe8e230f88e220f78c0a65c919e65a508b46190913e0c12a11e477f30f9f2908bc50a14399267c8995d008df0a08b867e649867a657864a008801a64783ba7a498e678f80761df992e5298516144996e6368c3e02d84161fbd01246d8ffa0fa477f006991e639807665283ba129877646d8ffa3e04777404902651445cf006991e12983ba772919611c447f2e8841508bc5ce006991e77e996a08b84be12a908908bddfa65a801a647822e7b9997230485ce1b580220ee877613a994a5578ef61df9dfa65a80221dd84c264b8c7608b9ee665c84ea652955e006991e30485ce1b583ba001847e40b91aa40083e11ddddfa65a822e7b99972006991e1dd8076639835a652955e3bd94bd1ddc22e7b99972006991e1dd955e18e9ea11ddddfa65a801a647822e7b9997230485ce1b583ba0fb900246a908e7bb992e1c2871e652995e3bd87ee1dd5eef3fe91b64099dfa65a801a64785ce1b583ba7be5ee37ac8ff977ec5ce7b8831e77e5ee70f58dee1785ee308b83d637d85e177ed7ea5fc8eee77e50c744790c577ec02213c9df9557c3d6006991e18c955e1785eb716d8ff97aac01a64783ba14a9e7752d84751dfc3ee40091aa423877d77ec22e0f585e2174cbba2f48cf108bc04e00c822e1749dc612585ce008801a64797ea5fc84a612f992e65a872a3bb81761678ced3bbc91624c8b4d174c01a08998e617385d608b821a01780320f59eaa78f8eee65a85d265c8c1a006991e01d83ba7b845d3006991e01d83ba30483ee40191863f2824a0908a2e28c85d20ab996232086d230788562fa8af221b88cd3bbc2260069eaa78f991e0ee98e679d900246a908e45c994a006991e30285ce1b599663628eee1dd9dfa1fb992e1c7995d7aac01a6478226))) (q (q (ReplayFast.packedGroup 6 0x46f94e93f9c86a3f950e32ad82f542cd13643f4fbf42c8fbd0b2d1ce43842b70b28a6a0ad4a6729a8a6619d58e72878415636cb8e3978f155fcc9e678357ef2e482a20ca83a55fac8e22d3555f09d86b9041c10603e806119cc30e19c506b2879e8d19cc6721bc906a41fd1c241f54d7286882628d54c30208175419d1ce41954b735194a5441d1ce4418a81529ce6a39b8be9528ca1e7a250ef46390ed50fc0ea0b151cb2ac88c946fcd3621a88e225c4e4b39286a677b51a72898b4d467c9ee25f51972099b9145dcad22738b95454cfee19c906f46c906d44cd12a3f7d1b23f750f73988e5a2fa50772a08fd647391053f9cd3625c45c31708fe5415cada2de830e4048375414ceca3b18be9413ca263b18df9295ca1e295504b2878b6e29450332878a5140ac27e1fa50270a88f95292ca1e292501b44d9131176c226176501377f82bd400c2761fa4f970eb9de13e1cb8e1f78d3a3c74f7b3518d4e2fa4dcb3478d2a2fa4ccb2be82f9170d1ce44843272be85c1065c29e065418f0c9818e0e54b9f1ac8b9d1aecace28686b92ead13642b4b9f2868ace09d823e0af8fd63f691ce4708fe643d83762c08a3d2e6caf23ab48d347391c91fcc2c618682b90f7c7c20f7425f0c38eba2e1827e16c87a61bc907e4708fea0dd4253097825201847ef47091bd1facb861e4830e0dd477f16c86451ccc5b21bc46bb28f82be173d0f64708fd9170c2920be45bf2878e2e7878be9144d1363fd450b03881d511fcfe6473909d11dcaea3a944732b68b950f9c07e0f944532b98b7229344172db883e29343df3b38e723c540672fd8e8231640237b98dee0178be9002c01e64e801a64783ba5fa97f200299360198022125849a12d84b264b996a65283d2322870e1cc871a3bb835a6398076182821e52983ea3fe91b641285ca378872a65c4023019801e64e801a64783ba11483de3fe91b64128022172821e7a498e5008c4520029936006991e65983de3ff91ba40f8ffa46d917a412902610599260198022657801e64e83ba2ea8ba611d992e14e996e35e8d0e160879e1fa9ec27a84453007993a006991e17f86ba65243fb1fe83f9105c01a647801e64e8022657865e01983ba0f78ffa46d9012412840600585bd08bcc2637240a32e68b9e3434067008995e007993a1b9992e1b6994a1b584d61e1400b008995e007993a006991e0ee80a265c860e3048de201986e664b85121428516636992665b80b61978c3e105901240591b646e8ffa41385c600283e9019c01e64e80a265c8de2006991e183802265783ba08b992e01999261478452636812a120902e46a9052170864e1df406708b992e007993a0289972378801a647860e008995e0ee865e1709056461901e40c8472636852e65b8c7a30f806511cc12a02d847e120422f007993a0289972378801a647860e008995e0ee85121428516636992665b865e02d8c3e1709e9a10540a3006991e08b8f7a028422f008995e007993a006991e0ee8c6e2e88452649865e08b996e145852e173992e636996a1b980b604a8c1a36d841640591ba40a8472131c496339422f007993a008995e31e8c7264b996a13186d61b6822e65244c7006991e0ee84526498ba2007993a008995e1978c7a64b851263680b6105901646e904e31c996a1318baa17085fe7999ede6524453142852252d992d028c022657801e64e80a2114865e19399261dfc4366504453008995e007993a006991e0ee845265b8516148852e64b992663686e602d812a120902e46a901a101445330d9965028c0a265a85ce114996d173c022657801e64e801a64783ba145852214b992e64998da1df865e02d902e3e28415114c0a265a8022657801e64e801a64783ba17391ba40a877e64b851214298da64980b6197841640691aa46084511dfc3ba1b984aa7be45cf028996a008995e45f84533c08d6634340a3008995e007993a006991e0ee919e3069966028994a13b845264b86e61739926148851e65b98da04a848240a91ba45f871f3c08d7234345cf008995e007993a659919e028994a006991e0ee865e102901246d8ffa1ae83e9114c022657801e64e801a64783ba144850a1458c8a636992665b8ce602d865e35788d20fbd01a3c091aa4608d0d028c022657801e64e801a64783ba17f80a2129992e144850a636992602d865e1fb88d1028c01e64e801a64785fe008995e1b683ba0fb8ffa46d90124098476173992e649851219794a2636406710580121204023006991e0ee8022649851a14c854e152993664b996e636849a31e909240b903646a909a40091763de801e64e801a64783de183997218298e60ee83e6019807e467996265a9dd678888f23314023007993a006991e114992e1fc994a008996a12a871d008c7f2652845264b801a64783ba1df86d6008849a64d852614a98da65b812a31e8c3e7ba8481008c7f2652877e1c187021b5845264b801e64e801a64783ba0088cca182860e46d98e665c8ffa) (ReplayFast.packedGroup 6 0x3728dd13dfc41a1a44e573d494fd377ce8628f46b71ad94a9340c0a630b9e5d33fd96e7a040270099e612ebc8da25049f746b94f127acab23aa48474f4869a1b190fd20bcab23ab465b38b9e5e119441720f88c5061c5ce28e40274f483ae51094f609d8ada061820e19694f20098415196c186084820e4f494f62b68b722ba865a53a8b5a7a0912a3f7882a293818e540869a773482b4f494ea2d69e8244990da44882ca208882a53995023d694fa27b94ee21888da25088fe33e8ca2371482b2ba89fe22b94fa27d9501196c1860c294f5009d3d22b694f22d59e82448912644a8c6a3f7830a53a865a00991b653940270b29e4e28693d209d8b8639e81be489921e22189fe27a8af223294fa53b885e236917a441894202b81823df8a3a28f82be20a882e3778025196d4f24f4882246c430b27e9189009cd023418cfe2eb8e56446865a009830a43441874f494f62b683ae510827606188462dc8aea52a816253a8b5a7a0847244a8fde0ae82361889032293991e38b808e0468851211d3d253d8ada0eb944209d94f2105cb567a0912a3f788460ae41874f494f62b683ae51080e246e85aa06194f22dc8aea05894ea2d69e82449912a4368fde10591762928a4e38b826a0639e5e1a6846545dd4ea2ba8b7216a93d2488922a2089eca240846653b869a06390323098e2a375917637444172ba88ce2ac84162e641874f48ada06151bb46294f5061cb567a091224499e4e0b28c6a06194e605894ea46dc82646cc84628e51af21193d1061c0e24f4827606f922648788862bc9e9223388c653b885e208917a28e81820618f7f01a823a03c8f7e3e951ab21a88bd467c0860238a4d464c0ca2af518f2128a49462d96654051873068c1e3a78ab222f429b0a6806116fce2a16f517b2df9e8d45dcc7e78d41970eb819545bcc0e7744b9f2e18b9d008c3d6008471f30d871d0b0cace0b0516718d9dd53f9c9e63f9515f2e2919d2decb7a45d43e730583e5376cbf2376514f0f4915d3e0c3be3e043c70f19ec10decb860de44070ef8405171c3c617145cb0f185c9103c3be103440b0ef840911ec3c211e44830f0848120cc81220c4837204883520ec81220e43e30ee83e1251cb7e2514a3f2868a3d28dca1a28d43832e183810dccb860dc437f2e1837d3c1cb823c149532df8951253cb7e25349432df8941252cb7e25243eb0ee83e93ead1aa3ea511746e91153dfd1ba3df50bb46e90b93f1d1ba3f14fff46e8ffd452d1ba45b50df46390dd3eed18e3ee510f46c910d417d1b24174de74708de5444d1c244450db47090d92c5d1ce2c5509b4269189447d09a45950cb42690c93ebd11e3eb4e574618e55425d186425507b46190793f2d1863f2513f46d913d3ddd1b63dd514346d91793edd1b63ed4e5746b8e55379d1923794baf4528bad44fd13e2eb511b4538bad445d1422eb4b174458b15444d11a2c54a834448a81443d10e2a0510b4428a817a6cc3a104c3be1045e9709f83772e183757a0cada2e5cb7a2e5468337b822a1a085e178cc3120ea828a0e65ddb2e19dd964dcafa64d43271b28325176c3d617644532878451468c07a46850930f09091782cb9278c5de30f59e8164ecb8e7824857205885537eca2637e423328a8231296ca1e2964a4f2878a4d23bc81e23b484f205884d214c81621449772e28975220c81a22044930f4849125ecb8a25e49732e2897125fcb8a25f49832e289813c8cb8e3c84f132e38f113c6cb8e3c6591f006991d007c01e64e45e70f585e517ac3d617a45e30f585e1177c3d617743a32e483a15fbcb9277843972e483950e6cb920e6439f2e4839d3c5cb8e3c54f1f2e38f1d1efc7be5fb504f39a904d1c3c3d21c35e730f49e7177dcb9277d5e2301882520a182f565bcb5e54043a72e483a53e5cb923e550ff65b82bd294cb8e43f484708f94a9065cb92065814e07780620a59e31105cb72287869a2b6818e294841611494ea20888467a580e222c82c609c82767888abd7a5ce2a27f8b72488922a7a488ce53b8aa621c886e236898e0c685be23f8ca2370418f488922a08d826a09682be09c82765108b920eb81960635e8f0dc8b0e25149f77a494ee23388ca27d88227a394e97a4c86a27a88cd7a3ccaa23688fd7a2c04209b5e77531827a11ccada2de82c644c8471415c2764155e6f2bc8e9d063c18e01850272e387da4095e6726189f2279995e53a592708f9925798d96253f5e3f2dc836a09a825a77f5e232e4944177fc14e0185dfb2e2886a2af5def3cb9505775c62a18e9c11773caea3cb9506772ce5e3ab5dc741f8fe965cce5e3e1418f2e4818d65bc27a53150bf7c490bd471d0b2471596b37f8ea1659cf5a53e59635408f5253d595f24094ed434cb8609d83753fdd1b24344bab3fd8baa203593739986ca3ab592f2e38d363c48ab2068919d28eca1a28e592738486b93e3ce661b28ea5009c0264478f8d46fc2760af513727f8dd10f7cb8e0f750ff26189aa27094ee)) (q (ReplayFast.packedGroup 6 0x64e5f9737b9f933068e3137cc5de37d8df23c55f8f38c8c262935f8b27f88cd7e1c42231348eb23a80617e0c2320185f7f024809a2935e3f0c69e3d789c2960e8839e0a79e25066d4a63c74193064819a0185f470259f457ded05252dcf1652d8f1911cc9ce11c42172798d363744197085815a0655f773179f73447900d78dca962ad88c9404de36404860a1809aa578dd9d26cd862e6a7425f1d6825d77fc15a77f511b78d88310c8c32244642970a597ed7dbcc5e03c90733eb9161392ce4a41c91cd1aec23e1ae5f6b2d08f19042c29e0425f6717f9a457d8c0824705f5f34e8dc5392c27e3925f0b08f9f090c5c31623b8b4d41cc51241c5f137c48381418c3160da501367685fe6704e4b1e98e491aecb661ae4a3f09f90127a5464728f9062191477f418877d72bc49a12d84b272b5f5b12984aa7385e8b08882a900ac02a7a25f570279f5330a9e5d557cb565575f4f09d90124345f4b2798dd111cc0ea11c5f3f2d88a3d38ecc2a38e5f3b3a08c657cddf3e7cd86067ce5f4730884fe7975f3f6e19f3e6d35f432098a397c2cb667c25f3f17f9ac17cec6326a75f376cd860e6a95f33121873942cc09209b506342c90611dfc75a1df5ecf7b3903d7cbc86a27988cd7cac5c27b15f272bc88bd7c2c27a3859f0907bcaca07b5f2306d89817c6cc8a7c95f13441894d7c2c6a21ae5f0708f82bf1a882bd7becd3e7bdc9de25e5eef2078b4d7b8cd3a3c75edf34e99397b1cb562e55ec334d89717aac82675d5ea779391cd7a8cec638f5e934148f117a3cc223f35e773068c7e2fa4e5705f8e562525e671238739798c17e0dc5e37432900d350cd4a3508be9788cc1e2145e07020921d77bceba2c552234888371775cbc638c5dd337a8e31773cece3c85b5f21a897165bc8da2c54dfb3968df9541c09a21355032ae82f953fcc2621554f705f8379009d4f600995023d48f2e53f996254159672188bad658ce5e657cafa1b38ead647c6ce3a858e70e994fb06981ae01854f32dd831a0da54ef2779e0553ace5e3c454e72be86ce0bf54c730b9e6952ac9c22e5544333e8f1d4f4caba0c0533743b912d489d22628f522b28e922731a91262e5522329e8945473c7a60c39e9546ec28e7884e572c38371294c86a2834a47031845527dcab226048471f6839920aca1e2d38a4e026891243f45cf0268851009d502173882a53e94f600989f64cd482b009933627594f5173d3d21738ada53d45cf54091ce53c85ce53d8e562d78b9644a8fde20a93d1173d50253d8e5654091ce53c93d2009933603a94e646e94f62d78b96449912a3f790da2b980e2294823621185ce2918ea1294d5024f480264cd80ea53994f62d78ae6639845253a88227998a51487c12e05d51cf54094f62d98b964498c6a4f494aa20bcb6608f8e1628f482b2ba882a52a882e3ab51c302f812146dc17e45e47cf1f391af3b38f15462cf163c4878a33e837e252910743b8ff133fc23e1ae482f3998cfd173c84620b88c90adc5ce0ad51031f48f7d43fc13205d50fb02181213e7cd5625e4ddf020817600f812125ade1e25a88ed33fd4c60b1c27a1a882c5294c0e223188ce208886a65749f727394e62949ded20ad3d21a686c679d46b72188945196c08e21344173068ce50aec8e62d3429b0a98299009de6254094f62d782ba53b80260c294e626c816253a430b0468af27a442bb4f48ada0098986266898e53994ea0468af223188ce10588222ac94f20ae8a3a4408f9e2118b990aec11a009898610589f507bc82628e88fe43790f9063c3fe116410b0a58061009d96253d94fe04293d21ad8cfe44a8fde2b6802606380e207b8dde0ae418f20a93d22b6830a53c8cfe44a8fde211826a4f494aa2b68cfe44a8fde06386a25318e6619691890c2d3d22b68b564418b964498c6a28f8a3a37f882227a94e620994ea0c286b520ac6b607f882a43f93d22b686b62d58b964498c6a28f8a3a37f882227a94e6209830a53a49eb2bc89ea23250ff441882b20a94f1042d4f608d94fe46b94f22ba90fe042811a46d50ff08d882b2ba8b7229386b6058820a20a4ddf09c827678294411add3d243f8dde1ad94fd377d1c200999e637794f243f93d209a94aa1a894c639991ce38b9e5e6ac86160d69b75473caea1a68ea9196caea16a865a3aa51c34f490fe1ad80264f490fe0ac8236642811a0428dde53c94fe2ba91b72dc8a4e40c8162465cc262144ddf53d93d22b6919646d90fe2d58b964498c6a37751b753d91b653f401f00785f264751b74658b564f48ada43f869a2e5912631a996a28f519728b90fe00993d20ac990a042811a53981624654e43238897138dce422ee8e35465d4ea2139195162ddc20fd858946cc8da25151772c3894543fde6243f94f5446c29608c50ff43f9501441d4aa4f48ada2d5823e2e5913221150ff4f480266d786c6531827a52a8ada488922a2d78b9644a8fde0af823608f94f22dc8aea40c8e2a38b8f5a3cb94fa54185aa) (ReplayFast.packedGroup 6 0x2e18a6d454ce723c44a6f236817e265a0e60dc8a6e4448fe928fc27628f9e9618091516fcd0c620d4baf04688cd2c5c8da0b28b1629b8bad109cb266fc42a701084260a99de21a55dd72ec9dd584fdd5a18b9c1968fda3e7049d0a1829a59384ce0a38497ad029c0a6531613b36c8f1184dcbb62ee8ed984cc3de5a1612f22e919e214612b0ce8b4d1a3ca922a5868d249cc2e24961270c78ece1ce612337a8ed921cc87204088c9840cbb62f48e317e4e1027e4611f309809a79a611b09d9e61352cd4a283611739c8f1d844c4f233b610f2a28b4d842cb8e79c81362d38eca12461073068c1e29661032ee8bd23385def2e19ded83fcc2279760fb04d8175579cb7241a95e583dcb722d360f3121855d83bcb7283adf8e52841b306c8061291ca461195f5b2799f597f6ccd22fa4a472918121734dcd23715b5f32e890556bc9e66d74e0f26396d1088c3125fb839e04b8221294c8ca29488c521ac97a260886a2854e0b3828e0e56b55e77b28a594e0c9b24e0547f2bb9fd951bc79a1e495e5519d46651b947d839c8da05f83724418945649cb6264960e3096826a01860df1d287521d394bd42cd0b20da5c8f6fd922a72360db8368e0e3829571836d58238496ed835c4922ed9e5d834c81a2888abd0c5c04e28a8315833c5221468f21832d0de2bb91967f651bb2a591b9831ca862a882f5830c28608c55032a4950182fc28e03760bb0f583ce1a360b72a78a26179868d75cda6a7588a3275c50e32a390e151bc79251b539327189be264939182cca1a2d891116d7cd3e6d75def0c39ded82bc7d639c82921b08f7d828d212485806103fc28e03f82f57f6c2625285f5b34f9e0d7d0ce7239a85e10a7cb627d042230a78222018546f1e3879651b5c8b0ec9c891aece161ae496b2c889691eac79e1ea571f5c79fd9489cb56489466f18a866d48ac49a7d642c31a882c13f9cb8e82842cf03082cd211c2a2211482f2b3882d25fcb8e3f943e70ee83e523acac62d5922921ec97e25e887a23a43ab0c483aa0da4e6f39b8e6a4148dca3c660ab2878b722d3896b0508969829e0a63d88f524a860a74aa8f6e4c460a3288881a2be8e5e2af5fab72d9cf61279d8d76dcaea7ea50df2dc90dd76cddb273c8d6e76d609f7f09a6617c9a116fccb4a0da411727f81151c8c7222d358cb39c98c953dc7ae53d50df2bb9bf1230d0de44b4117205881a0458af6230609b207881a7b05f27205881a7c958b762d8f723d692aa2fa60972baa07f2dc8a4d7f5caea2935f2b2be8a222068e66632c2922af43777ca837562dcbea4a48f5e4bd58af0aa8abd620d9d218399c1453c13645358737f58ce23208f1146ac9e646a584f33e8dc51bbc7ca46b46eb1bb8b121ba584b613987262084b26125873127a07d613d8ae61384a661c5863632986212c84be62d586361384ba6185f030268c1e7c0609334c8d262fa608f3cb96d9822caaa2a28ead821c3d60f4873d60ed82a60e84b26065c1702d9c1578ec3be78e60837dc8c5981fc49a61758cb63298ae12d985d81ed81a60a849a60842fb2ab8a8a0d382f981dd81a61084b660a60735498f4a54f606f0c390d181ad14245560673eb9009818c93e3ed8189817d7de3d297c1816c93e4e560574aca0534aaa04f3cb9291812c0c602f8561811cf325f360432e38b9249892b21eb92055fdc17e5fd6027809948d80fc7ae576603b31d847980dd3723cb936180ccc72331602f02b80f17addeb680354671e8879e1e594652cccb322cb8b8e2e487e2121873d1eac7b21ea947180ac0b280260271e99645808cf723d18f5e5f4601f3db8f565f4601b2e28b9204b81de7fb5f772ff8d7a30d9f760f8601735ea01330d8c5d803c0b68024de73799109802cc3e103600704b81b9800c0b630e840d7ffd1227b1cac67b15ffb1039ff73179ff344790217fbc0be06e4a7f2be8ead19bc61a1889c3519ac66e29f86690b3c2ce7a25feb01b9dc17f9de7e3315fe37b2885202384657f7cc7a1619ece11e5d0f02d8c3a705c5867b6840d68fdc1668f862e6ff5c1718085fe6805a5f7f79a5e705860a7435fdb7f69726266975d7f7dfde69286227025fdf17c85f6683571f26f89a6272971d7f6c98e26c97297f5cc7e3384d2f34b887625c5fd33068e9d7f3ca6229e8b961708375722c2622dc8aee2939032309815a058814e214811646e82f56fcc2622935bd76f59caa70a849a7375bd76fc849e12c9bd56fcdbf21299c89734cd362818dd5720c88620c5beb7209bea1299cd170edfce7f49c3a12e9c1d7f4c4b212d9d6d7f3dbea73b84be7345fcb3628bf232f52272b192257cacac67ca5fc712a99ed7f0dfc27f19c0e18a99fd7f1c6261889a557f0dd1a68f863a6ff5fbf016805e5295fbb2529fb72bf8b957eccf1a3c78e6e4145faf28189633758962371409f02780a62935fab2dc8a497e9cd3627b8dd17e8c78a33e99397e7cb5e2d6959d2c1cff243b8fee2e1817e218910e2c189457e6cd56)))) (q (q (q (ReplayFast.packedGroup 6 0x5198a7a510894d5a6c50a212963e3d89695395d1b6142884a5a6979626a8e555e5c84a5e54e572129e3e64b91227b189463958f4a34b569b5a68f4a58f594386e8f62650592f05f830e53d992e0de5e3f79394f6860992f1e49715519c30e0dc87ea79448432109051463ce2e2ba918d2d1d46e519496b2d18969461caf24614ac72b1992d0a7caca0a740ff2bd80fd20acb7220a57b70569e3d5cac9d627397295eccc1a7a857532d78b7927dc9f63c7522321d8981251cad2273817e25151b706fa1a9462cdee38f517b26aa2127ff4e575ed883e5d44d2f5ba883e5ab4d233dc93b52c1cece53a450b142884a2c1a1f68828f628734b073848509252cf161e2817e26a894a29a8a624628b0e7c4450b142a2021428f62871485f5ec883e5d3450b87c83b2212850a2c1931a4c793c25f8885e5e68d2264d9625348c9aa05f971a09f879a0dfa2124489ec65ee883e5d58ad2251c8622514b07142a1f22c18d2287f8f4a4aa885e5b64d23142884a6504b07142a1f20ec884a6508f4a4db8b0664d95f92c1c9aa05f8f4a09f8e4e1ec837e86891227b196ee20f97562b48b05142e1f20ec884a2d78f623cb97164ac93724ab885e5b7850a09f993657f485f0c78b7623889de3488d2e4888c26647450b2be817e26a917a5ad89f220f96f27b1912244e9e4e0b28fbe39591b633e885e37488ce15c8509884c9aa860620f5eb8f725bb578b5e28f725b6620b8738f725f562071a8955d880e1c63d28f725f7522708f92252ebcaf22eb8e9d87fd2a63d293195d5d6b23d2975587ec6b21a895f9650d7123d297e1007c01e650517b26a817e2b48b7a218912225182ca45e61f739786ed87cc16286a5dcf1f29dcd87bcd3a53a61eb30a8e3d879ce623ab61e33068e3d85ddf5285d9e5d877ca2a28985e1872e1ca3dc95cf3d895cd872e1ca3d28f6238495d5876ce5e3a761cb872a1d755e8f5a56061d35068f5a50561cf5c48f5a5c161cb384a1c13d0d7163d09705871e1c65c68f5a5c361c73d08f2e5c261c35618f2e56061bf3cb941986ed71686bcf2e5c461ab0db83b5868c9aa79382ca8608f0239557975e58f2e5e4618b862a1a25aa618b272a1a9390caea4124d233b58d2239061830b29e4e05f91770df837a29e9175858c2760df4e432e288e2277a1623905fbb02584cd454cece4545eef2889eed5facd365fa5efb26a96a14d6defa4d689d65aa5fb776a9cb21289ce97e8c7565905efb27389ca4d949e306889e27bdc8e225e592f2d58a35649c8e285889815fac8e27bd54ef2e297e934bcb8a23889de34b94ee3358cce2b541b32389ef906ac1aa06c54ab42e9159395c9aa395533703a81d5251cff279390ee4489fb625152232e28d2e2b5494b3c48f1633e878a7ee837a2c08b0e2e5933625251a726a8b5a2e5912279382ca488484b3db8f663d4884a5c24aff2d694a9212cf3a3db8f5221297192b5cbea78a91a5239cb022e5484b64b83de6498f6e3d48ad639e836e4db83b682995fa09f884a5b08b5a2708b964489fa25b68d36862484b3b38b8e0c78b7621296da238a1627b0484b2dd83de57e827e4a98ece2e3831e26a817e7e891228608b965bb8afe28790de4628b4e21288e57e8c17e79382ca0df9fa23955223236817e48855af23895ad7eecff279390ee4489fb97b0c8e22779ec164bcf6e3d496423d48f3a3db971a64ba14657e61832d59ec62de89aa5ac96da238897d64bcf523db8e4a56059273db8f5264981625b0592786b8f520ec8f6e57e8f3a5c68f665c28e7a506992664b86ee2a48e6a0d1a0ed64bcb5a59091ce793912264b9e81649e1ae3db8f5257e83b250686ae86096ee649958186dc9ee7b048e723994a586cc59e7d7555f08f955d86bcf3a3db8f525c68f6e3d98f52851970964bc9b226396b25b6992e2d0897d868c9ca86861ab26996a1869c8762af4e0f26f8e0d4f4ca924f44e6f39b8f15868c99a5b4619f3079e69821c31e821619b12a9af5865c06e30283e9215cc2e21551974269021293ca4e4659031170c5c281b619309f879a0df546f1e8946d7ddc4b27dd618f0f583d21cb515f0688d3e457618b1f29939264c9925b35e033078c1a292566734e8f112ebcab22a48bad594cbc2339564b59289ca2669665592d64a2699651417d05e4205dc709d9e020dc46f777186f5861c0be018618309d827e500617f01b83e9852d656852965d85ec91a54161772128a5953dc30e53d617304c88ed659c98a659616f1068e721f5869120fc83e437616b00a90f9859c74a5a161632a68b4d857c1721e1515334e9151856c2761ae615727f8dd546cc98e46c603f1eca03d854c11e7cb510705f88da44144cf133a0f9853d19e0bf5c8b437881672251070df91068534c9f32788ed29bc17e2368b6a2e1830e1e48eba0de8a6e3fa8a72444614f26589457b7ca9e3c44e131f29edd382ce1238295cd216c81a216614b2099675851ce721f59ee1850c1520a660e72718cb22414a6f) (ReplayFast.packedGroup 6 0x7e3c10a2af5f6b5718f3257055873cb8f625615f4f56f8f5657055d73d895d57cbd5c27c4cf5655d5b933db95d1587d0f20b2996546bce5e46b49f77da89f5583ce5e1f355f3221882626e95066e4480f38a8e2e3de447f203847e40041d703a943e20281d5332c6b2324c23e7d34253094961d0c0cc9223b425357c8f6258341072bc9df903ecafa053815a0c080fa04182520a18cc90c0d1ba0c05eef37a8b4d7bacaf2233484b2fe8849004cc3e31e80117adc40e7fc8c597a8daea6c684a66a659272e28b766494f231f781b63c88b422d289822ad83a57a5c9b27b14f678738f523d99709794cfe64ac414779c8c8a0518491790c78a7b8545779094621d49455790c74a1d9947978fca2617948470c488454c0d30a3d59301779c7de78c5d272e381722429a6e2d35b5f2da9b5d632cb8e6325d230a391915ead09a11e56eb85c8b4d04fc13e0c481b9594cbb2594488383697125ba8e1655f40cb22d80ca2204c13304a17d572c3ce0f48561382ce0a5f595ca38597a9746de1e25688ed71fcd3653a5bff1fe9b6d48ad22a7799d8a3589d8d48add927678d8e76951674599cae48a9c7d459dbe670b84a26f2483f20f916684f463318c9bfd742c606591539f4e785fa1899c014e7dc121839d094e6c06a2fd88a228c883652a8c610b4c2ea0b48abd088c092088535f4e6935d0aec2ba2fa539b4e78f624e65c0f1a78baa7a55bf33358be969bcece1e15a6716090423e2a00d3e0deea3e05a5b3978f1d2b9e106296903224b8ae6173496f303896d3cae1c65bd97023ca96fd695c8fa225883125bca320c1896e38956b728c830625b8e1d5a8c60a1849ac11b6c6e26db86da1b99af53d0cf625474f373d096a25ad8f663cd97011b8c6da1b89af9680d00a28c9bf165ae0a664bd2924bd8f564bb57eb7ad83e95b3d6a626896cd5f6d92e5f697ea18c85fe695592f64b996a70d8612700596b1808636703592f67f9a061819a115fad7da690860e6a057db18e862e1829d2135bcd6e80c579735aa0315e4d79201d807e69b5793681807a7085777304863a01d83e95a6c0725a680f140dcbfe0fa447b4089036004c40e00484795d5cb4a0e9575334d94a67a4543f2b8943d5cccb5a2709e815cbc3120e9572b08f82b620b56f35b28a5228556d730985cd5b2caf22854f433d096ca3d18f725f356cb5ef8f4a5f656b779096a33cf8f6a3db97c53d0cf425be569b81983e559ecdee17743830c3827e1e98381088c346088566f2fc8c3a2298d8e317565b2fe9e3a20c90ba40548e33058ffe42e88e20fa4a7b6a9849a6bd4a6b29a8a7a22a4c9b3268491591d6467039d221859d19591d64670d85f2756564717b85fe706560326a972957dcb920c49eed519c6b21ae504b2bb8b6e7e390493a9cafa3a94e3338f9fd638c535b02d840d4cdda021849c194b2dac26708a326ab51b7164a0923714f7f37aa13638f4ac72878a2638f49e3273933525ecd3e278437f448837d238c23e20d484b22888310b8c4d283f402b03380d62af82e200a8aea1b4484306f935a5a989d25bd483f6969a6618c9a010dec30e1e48379142d1b6212994264d837246da1c6277850a4b2884a21099422be836e1f8897a47387a63fa8c6a2388e5620f944246a9f2e20882e665a8ac5238c97a2738b7a7b18b5e510947e38a95821779d25210c3724489e4e46d8842519830e47388e23dfa0ae57ad5f23d695f93dfce5e34d97ea3c7817a1e28379238d1b621091227939466238837134bc2923998d2d238d1ce0c3a1c625e829239986ca238497b57f8f2e57e48e323889de34f897a05e837a1e28f7d519d1b6210996251954f758e8f5a590546714292cb5918f2e59048434489e4e0dc850a212963e47395f6210885f39c8d561f58f1d210c84a650437321791b60dc898626a89ce5198f4a3d894f63978afa4b2978a4b3972e2e682e623388c6599886e21054f726a979951bc69e2035467142962e64d95ea55b825e5b64d2f1b2a0b90dcc85e0dc996246d437346d837234b9ec65198f4a5dd883e5e697525cc54675b2883e5b697525a84d2f46d837221791227938d2e47394663d29936580546779391ce64d95e934bc50a0dc962e3d2966d341cd061eb87925b74d0758b87a259b48e75918d0658e437305f91b621783727b188e634b837e2518e5620f94435108f4a3d897b9510d6ee3cb96f1395d7563cb8f625ad4d2f1eb87921e98e5657f48e70dc91b621799367b1817e1428d2e0df8946239883e59e96323cc9675239d65a3cb97550dfc37e0de8a6a239437305f91b62179122793a1821e294420c391ce53d87920dc95fe09c8e661b28f7d510d122860885e46d850a34b8e571b28e661e282923df4d2f51ba03e591485f212885e26a8d2d217c84a2178d2f5b58f625e4485f5a6830e46d884a05f8e56860837a44889467b18d2e3d8885d395d69a39591b621287925c48b5e5109ec62de8d2d510c7921e995f639c878a05f912279382ca)) (q (ReplayFast.packedGroup 6 0x563464f63c88a241a9b0e0d699ca63c9af20bc82b218a93e10f1daea12e9af60d684960869a96025824663c99ca0939afe7b2885624aa175093c06a125821a6a580966ba9f526c38c020f190c243190ca3f291623ec864e6bc82b218a824e45b464f10b9ac66c18c3a2288d9231743c701a84960869a960259f526c38c020c1824f2289b05091c21a6a58ca2125808a6c18bf20919aea36484ba6bd9f526c384321129ac66bc8c3a3a28c5a455915a16d90ba4d6998607780be11b812251f835a23c885667291a26bf424708684466a5421b12d84aa6ba824663c844e086424b30e80b67fe421f23c8831086c3da43384b612a9aea09198f23028ca23ac8cb6125824e387807618883c66c08866086913e23e83ea40290c620c88926c1421b18880760fa90063f28c26188807607e808260883660d0864e05d89122d38dea38f8a2e092821a0879aee1c49de1219c4aa3288c0a12d9aea09198f20f690ce09383c66c08e1e18880763e48de23a28d8e0fa900e4478c5a30e843a6b1468322e867f82b81210f1ce1e07e80826088eb232d84960d98342193817624283c62d3464f0d9982204c83c718880760fa8ffa3f888661e19aee1b587060f1864e6be424f328835a32d424712a8ca232d82463a18c11091cca23788d8a3288de209184aa12d9aea30283da44f88a201b8cb60d68e1e10d9ac630e80b22388c5d091c4aa12d9aea3028ca232d82460ab835a38782b26bc824e6c38c263788d8a19f8e7a3628c0a10d9ac630e80b27ad467f1b4864a10d9ac630e80b27a69022447966e3179b02221891a173424f328824e3628de1093cca232d84b612a835a3879776403911e09182b26bc9aea30284363789ac630e8c5a3288e82378424712a8ca232d8c1212a809a01b84b66ba98223028ca23ac8cb6125824e182863a3a19aee6c388660d9834209181322d380ae24499860798175091c8661a083d6026881603883660d081322d389125b5a11e05d888628b81e603d8fa63f182460869ee677f885a19f80dd219c7121e1424f026806e0fa90064028fca3eb916e221824e28b884e378891a2194e870f690ce188a1964028fae4018fca08d80e20bc82b201d94c645b84aa328807618882b286590063f28f925658e8616e8886541891a6c088a66c155073028ca24f9950632e8a2e3898e8a378559728c824d531d0ce0ac8622865900a3eb90063f284aa3289b0601d916e22188a22298e866c0891a5b5516f03d8016090513f3a19aad433daa212a9af141ac4967ab4fd342e911e20c8cb23174fc36a59aba12b9aa53e4db0e12a9bb13acd81e12a983d3a1db9a12a9afd387dfc66724de36c184aa6ea4853026885241a9e6932dccb612fa19932ddb0a1299b7d238d15a45888e23eb80f5314cc3a7ad4c130d699c92b7c08e7884a7b2f48c1a1e18e3e2dc831e7bf48ab2ac8e9d219c8a66c046e73a78e6639685e1172ccf2100cbd238f4283318907203d412716d9e39039c0e66da8e926eb40e73a18e826d8403f11b84960a0a07a10080e604983660d0803e7c341277a8849e29e403f039836600f40e7609849a604403f0d680e6307803e6ab849a6c740e7673849a670403f3068bee125807a0399b2e6a69b2618e803e63d8c122289a0100fc63a020817600f977628c807a401900a3f290c609383060ab888604840e71258cee3068bee2ee849a6ad9ac204998ea020817643f80e6013861282e9a9d049c07a35788a20c190c64589f39039c4960d6a1063078c1a12692ca4d79ac26ad8cee3578bee2ee8bb605d90fe049812e65f81ca6ac8db26af8e8231e8c360398c5a6a791561c491427a78ed9100c28281e849611b981e6ba9a9612c9af60d683660d099ca01d9efe33c8bee3068c1e6c19b0e6bf863a28c83ea401900a3f290c609383060ab88862288dde63c42837d1846d039cde230388120f0807a0878a32092935e3f08fd27ac8fe23dd913e4328eb212085c60a084023948866468830638786e62b780e626e8c5222a90ce4198e8619d446f1258cb63e4984260f9b0a0f0849e1269b7e6ae835a0d9809667b90fe05d9f520139bb2579916e5319b4a6e6821e37886122048c0e28c807a0928fc23f48fe24328eb217283063879baa11b8c5244f4f9312584ba12d84a26a598226bd981e025835a0d9817667290fe0139f525799b0e300916e6bb8f921848cba3f3959630b8a326bf516f1c48df61794f9367295e66c38f925319afd32dc4966ba9b2a60a982612a84ae6a69b1a025835a0d9817667390fe013a0ca45b8cb66c44f9328c807a3e45b130258fce7d48bba30b9b2e6c78a3201e8f926c4a0bb1c485e53e4c21e37886123e4516f0d699ce025a0ba3f39f522ee8c2e6cb85e66c79b1228c807a378861245b60cb1258cba1e1a0bb0d699ce02587123f39f526c48c2e6cb95e66c7861228c9595332c7920c38cc982be0ca21351772c48f05439d0e63fa9175819caf280cce661b18ead7ffc082048561f587829d) (ReplayFast.packedGroup 6 0x54c953e38487de5388e4a51341e71a681e61b1802608693da81c94d209e94be009878a1f787ca397944e53891ce837830e16c8fea3fb8ff2703907e41b90ee1bc86ea77c866a3ad8ec229d8e525998f123e0953233e8d5636b894e544421b3d78f623cc94b254a94ca54787de384944609794d9079c1e607ed5360098f6e54941e700986d23cc8f561f59539049c0ae22880f241c8c6503bc6fa17740e71c087063bb407b1258ca20868246128807a0398126604981a3f09a9a4339aae0d983420d699c21e180ee1c186fa0879a9e07e816217d98ea0bc82b24f98cba4fd40ef328821a0498fc212587861b5824603984a26a690ce01e9aae0d699c20d08366606981231d824e1c4821e06f81fa07998ea65f80ae0ac806a04a848240b8faa03b424f08681266aa8ca23f084961e180e6433835a67083426a7874217d9a6e1fd8243870957508ecc3a02d9eb5049c0e601e824612881260f19b1e6d684960259f526e7835a678862a6e58e8a11199060bc82b23a893f1049c07a09184ae1258d026dc40e701e824612884ae0868ca212580e63f084426c640e70398fce30b9e11039c0e62fc9a9a6ab809a09381266ac891a05d83660d6813a04b824210d9a9230e9e3a408911e08e888625b423b2138a4e2858a062a38dba260412708e84366a4966e0499155093cbf207e81e60829ab236398ea65f88a609384366a4424f30e8c5e7fc9e55039c0e66ad421f0269ed643f40e71108d026c7407b09184a2086807a0399ab61109b25039c07a0869ab6087807a244835a12580967d49bae6d880e220899ea0bc82b218a8a32039824d087c07a09184a2087990e1119b25087c21a6ad807b2448246128821a08788a20d6807a090c242110844a63d42436a6823b11398e901ec21e2288246128821a01e99c26378446673407b0868246090821e22898ea02088921289a9a08e90ce6ac981a604807a2218912301882212583c216e846e17d9a9e37b86a638d843a4378ddd10eca2e63a88f2412883a04890b610e80be16d8c3a795997d1a9cdee02083660d086a62428b4e1c485e617780420c981211a9c08205d8dde01383267b9446f125889222884a26a6823a63a888631d846e28b8e361a98dde540995d1a9c4a20d09ab22479a9a08e98121a99ec644e8fbe076934a74995851a9c34224795c2749864f55d8f3257145bb3a490cd11bc8a22249a9a08e888a226888611b88922288c064d181da56f8fba44b8b7a2d78b5a7f290be20e446f208846e0d99fd511bda9a10e8c3a08e98ea603981630184964d781da3ef846e29f8d8a3778c5a23c915a42e883911bce465408e662a093ea09e95450f0dac24b283c1090c21e22488a22448c0620882461288ca241a824228c864e63d9b226c581fe3a2862a10c846e6b288f230e91a243090c616e91623898cae316464f090844663f83c33a2862a0f08ea256c43c30d98a59093d3f229593e9090db2e111991508ec1fa0829909087c912091821a087807201e8c5608e84a2111892908ec4a219398f5087c91209184a208684960878ba630e823a6a69aca025842e10c9f526c598f66cb824e18a83c108ec21e30e8ba6244821a125843a08e821a0878c3a30d9a921489abd08ec44210a9ad20259f526b9835a093862a671421f2448246128821a125823a090821e6a6864e6b2809624a842e7d49b166cb8e8a4e683c30d699cd087c23a0908c0612583c210a86ae6608c62025812e079915a05d90ba08743c3086823a090997e1479a9108ec6a62448c0620482460f0821a04a9e5627a9156456916242e8fae20d883223c8c0210e80ae03d8f7608e8c1210a8c570d699c1304c35a6714c0309184a20869a9a6b2803e10c81be80b98f527acc0625bcd8a31746af110842a6b48e8a0259f526b9443b10e98ee10a98e910ec43a1119a911a9cc064058fd2408424321589123018246128821a125892a1938446113896e43388f220c835a42d90c243199c216d8fca458840e1028c6200586ae1a98241193c4966a6808a1129f526c5835a6cb864e673496f111997e02081fa487492b12598ea63d844202598fe7d4835a64598de193ce8a18a864d244c24612884ae0868ca23f09b1a111842a6409b7a219dad6215cc3a2288072301965a78e8cb27fd464f01e8c060c1896e5ad90c632b8ba64588c55093ce8a3018072093883232e8cb2386919a319424f43090c616e91623868cae31942470869a960919af20939af612e84426ba424f0919af21939afe0869a96112844263c824e30442470869a9641a821a6a588566bd84ba6ba9b061938446091869a6c389ea1878ef63a295d1215c64e6bf821a6a5885641a844610a9b0e6c198f26b18e8a30e939a30448570869a961939afe301824622184966ba80967d49b0e6c18d923a28c6645690ba304830701e8305193c21a6a583c71258d01091c21a6a584960918d026bf42470869a9609183c61109b061939af663c88a26bc906a6c3861e3a28ea2))) (q (q (ReplayFast.packedGroup 6 0x3464f233019a553a1c8066ff4c9f28a8e8520ecc1620e412b1288129303c4d27c640ef19e80ed0c1cc0e0c1496b2cd8969052c14a3274ec32db918d3ace09a0454baf27f8bad28fc6a228f41970eb81953a1caa282d41ef2d881ed389c11a7e24e1f1e8a03d20ec07e20e4e1b2ec8bc639886ad378c7fa1604ddf0ac80f536ecb762dc9e69346cc1644683e504ac12a80e4d173228729100cbb61004ccb263939530bcc0a7fa4c131828d192e8c5827b6840918ccd563c8411718c811639e992d18cc11639ea0a5075c2060ed411718c811649a8ba24bf87ca18c811649a81d62e891ae4bf4ba318c929218c8d15142c07a6ca42cb2b499660b2850918cc63207541d344e8fbe07447cf2bc88c918cc63204592623d8927518ce1f60dfc37e4aa8f2e4ac41d74bb811649b92a218c931638481d518ccf4a4a842737299c8612c9bd1075d3023d78f6a4c44117045827204581d63db992d09ce0a64bb41d74a4a0a6045c1d604586322e88c124aa8b5e47a8c2e26a9e824489e4e09c924e473920665c81d62f58bde2f98bca2ef8a3509cc6c685b87ce09c92060c39e61304c1d64a446e36db86e26ce4ba330b81d604586322e8a04e07592a92e8d1fe4bf92464c789aa1b58bd62f78b5e3b69e8244891267938c6a20b92de2dc95f6486830e8464b173049fc217e860e4cd463318c81d647692b205881d64a4927e2d68c2e2e8927a266811647a8b7e4aa8eba33292060c39e824489e4e2c590d233e878a6964ccb2e88e5e4098f86075924e1b5805e2f785ea4aa927e30b929249e899a2f58bbe4a68ce22808caa74d85b248c4ba30758bd62f78be62f28bbe3328a3518cc1d6814450b44882190aad6460aa86324e742ab591861e4e7411714281160758c2e4a491da2e892060aa92a92e8d29226a88160c3827e1e983764379289142c1162be81d61b58c2e288881a015804a4a491da49382926329f2a2e89e52810920606e8ebe5fd8a5e142927d297cb5a23689aa2df830e05f90e64698a5e4444117075811630b4d1b1889b31045d2aa045816249f4a3762d92990aac28a3cb9e51045c8da4a4898e2058bd62f78be62f28bbe437928a3cb98b6794929a0a28116481927a2da8a1a2098aca77b90d643c88fe3b98a35075c1d60aa91f26588d164bf42ab3468f624858dba3d887920c38f4a0aa8dde0dd827209f8fe664d9259377c81643792d936ecf6207591f9346cf62075837e47e828a3f9437f3d88f4a4c741d70df8f4a3d8931e0df8f622f78be62ef8bd62f281d662d8e5e3e193090dfd2f62f78be62ef8bd62f281d662d92e63cc99724bf42ab30b899a2619f264ae41d70df8f62483837e3d88c2e07589867c992b6268898a47781624af41d70df8f5e3d88c2e4b98d1a4bf90023fc8fba3fb8fde3fa830e3ae82ae015804a0aa92be05881ba47783b605f81d666489f24ad42ab3978b8e2df88da82c92d62baa1460aa437f485900279391220c387922f58bde2f98bca2ef98b60ab8c2e015804a4bd930a2b6821a4b0816206e91e205f837d086c98e086437f4bd81be26a91a60df83b64b092ba27c9991346cf4a345cf324bd41d709d817e0754ccb27f9f2532dc6c61f34c2f4a08c2e4b14c570c787e130bcf624b34c137f0a09e17d860a7064c0332d8fc12e8ce662e482a28344a832f78be62ef8bd62f298b5296cb3a2cb8abd295cc723028cc279f9fe927ad3ba527817e5e3496f3458ba2346494725199425f3494f1e49691251e01e5c68f525c0492b3369fd90afc27a0af49032df898a2188a1a2d8882644290da24049132d3890a43f489b2ba94a1222c8d23c147cf0a88e6644046731ac823e46f443b0279f510f0c04601481ba572437f05f8946884837d091ce62396824d009c02609142f32ae9dea04784fa786424f3759e7637441e779f83e5009c88a2268b560bc81e6009843a0938e5e2e6950a1f383c24ce8b7a4489e4e34e867277393da53890023e1944d1f3c1e63a843c337f82f2226802610e824e0f0878a39781e629f93da1f3891253847cf37f8e5e1f3944e2e794bd244c6d600994be83787861ac8b9e6d483ae513489b0bc951a079889a54d8e5e11b489b2228f6e009488b0bc9525212c07221242ab012805e0aaa0d11dfce1608f882e1a8877d1c0ce5e2e646af38f846f2ba8ead0bcc46e07982f219cce5e29f446f11b867210e802519cc6ae19c94451abcd3a1f79a5a0bc467319c82f30bc802519cc36e38493d60798e5e3ab80262b08aea19c46a728a8a1e2cf90b119cd4b253694463329515021c08609b45bb0c39dc5120cace33241fb16c8671079c1e607e95225498f5600941fb07981fa11bcf6200941e700981e610ec43a5498f7254c443b3d78f41079c24607983c334e9a59091c24600942f33d88f56548424f5498f6e54d424781c8f623cc9529087c23e587421b2d68b95079c1e61b386c2009821a3d78f323d5952e54e94ce52e8e121f794de0979449086d53652f94d23da8f3e) (ReplayFast.packedGroup 5 0x30e9e9a03d8c6219282ae39e86d11afd7e61af830662446bf5f9989201b86924028fae19597fa403911e3fe85b62ffa016626855278e9865084c58e084469308484961a49dc10c1ca1e1af40870b78085084c30637f8a9e2a182123a7877320f8fa517ac8a23d042132ce82122a78f12101c52a3c543076278faa0098fce171987d084d86e171987e12c8025005c21261b85c661f84b20f680161418025005d81e2879f021dc97e6624988a0059866031821261b8406171987e12c8bfe0f8900641e808207d8346602830622181220ab85e90c1c21261b8406171987e12c8bfe0f8900a431801661983ce2898a227dd8306626989e3129e751dcc2121a683da0388465084c5c661f8016619851a62187e62cf8b3a1ce8aa214783a65fe8a9a2cd8522260989a2a7a0ce1dc82123c0948d084cd061eb981e24f817e62382124dc477358b9472239817e16793511afc88622888a6622a17a623465702b81c203c45eb3a4880a1af45c70d3981d101c6161888ba661f40171a683fe005840618585f21718c9e61f86fa61d44071a480162138526195840619498760058a261928a2a17a86fa61f86d6401908a1dc484f1958016101865261d8a261928a2a17a86fa61f86d6401908a213877361b87fe12c8771213c656213988a01f97fa5fa989a14a8015101c6563fe85b6005840a1018c3e02d989a15597f92e9d80a0d2981d213d00e447884e6238ba6624484f0268a1e2469892847884e30e989e2218e8a3184ba72879f02625809a30e8d8e3178c5a2218e8a53f989d195c692195401700586932ff9891005c0164058ffe2a7869a2a883fe1a485c6195c3ea01d980a0d1981d005ca9e1a68aa20ff8692171988619580163f88ffa2e99e9a6244ba7000903662445c717ca1de61d4017621865610298861958ba63f9987617180161014fe72a7869a2a883fe1a4a1dd3f4c0822888a2a04ba1853f3c4be12998953f2ca868434fc70d680620d082313f0cc3e80391963444fab3068ac53cec9ce2759725251ca1e83d483f39e894620f8f3a3ea4fb32b294d53e9c83e3e997153eacf265bf4fa786b96f93e4d74e3d897393cfcf3e27189be4df4f3f4dd89d65c84f0f2ac8f0e25c483f2518f4a3cf8f325f2466f26e9b5d187c83e187866e68186266a042ab0aa939e59142ab74282a9187c83e19b86161879a111c9c3e63e69d7d1c8c7261c84f831b185dd3ddcf767408d8a7414f773598d7273f4f4301c9659346c07e)) (q (ReplayFast.packedGroup 4 0x30e8ba1021ca2628a85e661d987e0059846287809603d85ee180860661e980a021989d03dca2628a85e661d987e03d97e601a986e00598467d1989612e98920c1821252b83f22b195923bd989d084ca1e2a68a8623288ce24680a503dc06a61b987e00598467d1989612e989236480f661e87fe10c986630e86522e840f7005844a611408709b86ce38e406b005984613980865f9801661180f67d5980a01a842a110986661e989202c8c3a084988a2288dde3e885b6104864a1949ef261d42130058d0261140f702180166118a9e2a1989e084842a110986661e98923aa8bf63a289266248c3a5f980b22a68a8662288ca01c88a2318915645885b63eb841203d86a256342130059846084844261e421302197e6602806a005984628782b210a986662480b230e8bf63a2939a6229ebe2218281021c0161119845005ca1e28a801661e86be08480866024213005987a1af82125fe807662486923fe85b6800883d084c07662486be005987a077981e0b9821261b8692403911e0208fd247083ce221986636987e520fc43e619408f023a19d1f9cbfe30e8c5d1afd7e662483061af986e62497e601b8692403911e4028fae3fe85b62ff801661e843661980b2) (ReplayFast.packedGroup 1 0x6b2ce9edd005c5c661f8b3e2ce8a2628a80861ce873e178864a1a2867a619806a61b987a1ff80166119f4662584ba6248d92)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,27952979976),(4,10505161318356519),(5,55399466),(6,14315832778760),(7,7331012052806152),(8,8636282449259699),(9,88108),(10,2272956118991088459399),(11,6838640511356036),(15,7189729393057837),(25,24754744513126),(26,66968787),(30,22859012653),(35,16315023723145),(39,15147331832453),(40,25168269336165),(41,28507736741),(50,15833585258121),(57,4277237836005866171),(59,16655798596275),(62,4492423663215260305),(63,13834129844359),(65,8777841881485974),(66,6836922120737924),(69,105667),(73,1108825956158499721732),(74,20493046666767),(76,17209723298955),(79,14177053777542),(81,2310120247737564354731),(82,27702433451),(97,9893142582298644),(99,23665381415),(100,6836920374337156),(101,3753832774570418830),(102,4602061611485199522),(106,7296518382493316),(108,32400841358),(116,24268717169672),(117,28093791384),(121,49007581221),(123,1948551218563944980),(126,295535712162958065968365078),(133,17555867407024),(134,24202298039885),(135,1984579946863159833),(136,13357122403989),(139,33350322837),(140,12252775786643),(142,4229835351150095),(144,66617396),(145,2301077830369205117090),(146,3947878659673615),(147,2264094128735836004514),(148,32260022326),(151,8597867883039),(156,1921854294739407362602),(165,25543392915),(166,6838365632402564),(167,23376050819604),(169,8672217355873927),(170,8597930794108981),(173,23440864323592),(174,310071218169265385156247110810),(175,9857678894707220),(176,9857472736277000),(177,9857678894707208),(178,7572182309449),(179,12528190827145),(180,4439367421650092697),(184,31854512772),(188,8707403610943641),(190,15349858775700),(192,16451657373322),(194,33474581137),(197,4511848055745124499),(198,13353362459780),(200,23932512403),(201,17135753573012),(203,203625),(204,185137),(220,7262089777528337),(221,1750392832935080982),(222,19662509981198),(223,66684513),(224,19661703626254),(229,11016497343630),(230,13078217176214),(231,13078217176206),(232,13078217174158),(233,13078081645710),(234,15143559574164),(240,8388060434480272),(241,51726893),(247,66942647),(248,20079522633765),(249,39209687077),(250,20079522630148),(251,10387101273607231),(253,156453),(254,20904830329388),(256,64345812),(257,17557085609649),(258,39486778407),(259,39486770694),(261,16868546303148),(265,33738014868),(270,8635318493599909),(276,28641167508),(283,33484810936),(284,1750638641696484369),(285,17144231340728),(286,14292153034364455),(287,600638190227451559449),(288,2995146326294041),(292,16105367230090),(305,16524545476653),(307,14041767813252),(314,49640493),(318,32936921749),(322,8315629299851309),(324,219935),(354,1034821363151666421764),(365,199463),(366,1587346799245663240),(367,603204246493442935081223322),(368,24266312269337),(370,8636488335071404),(371,30655221957),(372,32677140652),(374,25012299413),(375,32529542323),(376,32528492178),(378,7225763712521),(391,8597930790430773),(396,34290114207),(401,548644650502140644844564),(403,34124120116),(405,9293628614382084),(406,14595962014345),(410,10911423485731878),(411,5985183653010102801),(412,5047133657292357145),(415,3681987727452343428),(416,3772200457488108676),(419,14936870577318),(425,15146654187672),(427,8777846588295352),(429,11757088458445326),(430,4403895196725782),(438,6697972817491507),(440,3429362633680124987),(441,17143955547794),(442,11052161512006698),(443,66972859),(445,5174429134292276250),(448,34290897592),(451,62223531),(455,25166254494271),(456,4006951489216804523),(457,2697482941874087938564),(458,16868142848172),(459,13081982624938),(460,2898338761752727808538),(461,17205419931314),(476,130296),(477,25012299410),(478,32130567823),(479,4403895599917593),(490,12803062398519),(495,25146769038),(499,17138179475592),(505,12674084645129765),(506,19662509981206),(507,213885),(508,5047132006406958088),(515,4602449396973798562),(522,2309849820167544580240),(523,23381421615641),(524,11406618723912196),(525,11406619797654020),(526,22276404709925),(528,16519539228689),(529,34273575071),(530,22279223282185),(532,16798207543956),(533,3842321375579657),(534,7085755747341444),(535,66952887),(537,889338864683694089591305),(538,4331843775197945998),(540,29043820679),(542,2198916836179791387780),(544,33341631040),(546,14539889451785278),(550,33484286612),(554,33484288199),(560,181069),(561,27970078856),(564,211839),(568,3330936772264372472836),(570,6677218756628),(571,16108059989642),(576,2128801100641636886),(579,4511953607518947994),(580,1182643179880368784875652),(586,4367980190405057186),(592,11759150178276422),(593,17209721459866),(594,2356472131953054465553),(595,2347066505970300780063),(596,11759150042745870),(600,16593123631247),(602,16453804856975),(603,25168269336142),(604,16383207118022),(605,14321487285390),(606,32400841361),(607,17555867407561),(608,16383071587470),(612,7255758857345600),(630,27836912270),(632,4903334301642531342),(634,2347067211861076795407),(637,17555464748174),(653,2236387737540332700736),(654,11969020535539732),(655,558052020760602333688857),(657,3609365743040274564),(658,16797136956100),(659,3970782161138690180),(660,4331069512449335432),(661,2237733707352918537),(662,17281662946454),(663,1127001570016834108945),(665,10913279717174822),(666,11547631627283976),(667,2254584679219609105),(670,4421882509936655020),(671,33484796057),(672,99953),(689,64342227),(693,566865534806481813436712090),(695,16313948932745),(697,16799419706004),(703,24202298038801),(705,34290916539),(709,8597655107217461),(716,7859265676600493),(721,8949636802314815),(734,24202299085329),(741,24202299093072),(742,33484804792),(743,2092665373828857369),(746,10102389892739120),(747,17143962112657),(768,8316453934678061),(771,32274470565),(772,6486178019953173),(779,20080728492553),(785,208749),(788,4229835351150086),(789,17480430468251),(793,24755147166280),(794,213845),(804,813190148403008123929),(806,17273598334602),(813,65367711),(818,2217325329197302061584),(826,20080191621636),(827,32274487468),(829,32274487485),(831,2092913038017704470),(832,51730597),(837,16868134967467),(838,5232362018853),(840,8454161574429200),(843,33468270233),(848,4602202692574348450),(850,4602132324233353360),(859,6561154026617987628),(878,30659676804),(882,4602202831495201954),(886,12815647582245420),(888,20905769853484),(889,295536211217073629822477334),(892,17549016788147),(894,17213353486002),(898,17074698119792),(899,8458418553920064),(900,66970299),(902,33484558008),(903,12806283623967),(904,16868142848189),(905,16590437715089),(908,8636831934548116),(909,65137364),(912,17143954774676),(914,8322989976095),(917,34143781448),(923,4602484304986602658),(929,13081975489073),(936,65398968),(937,17144231325849),(940,34288804035),(944,33480354509),(955,8812409389685402),(961,13449173917031486),(963,8989016565060799),(964,34291182830),(965,34291182782),(966,34291178686),(967,34290130110),(968,11407237869474308),(970,66707520),(973,66711792),(974,4330647011117537297),(975,7191375158485576),(985,33348960832),(989,16386957042224),(990,8988677133927586),(991,17488500074682),(992,17143679251123),(993,34290131615),(994,203559),(995,17143955549849),(996,17069305270337),(997,25543126161),(998,20080728492548),(999,17551438222478),(1002,64346835),(1003,207625),(1004,11970670339856969),(1005,199439),(1006,217873),(1007,221969),(1008,3948291783413263),(1009,1792745170439074548868),(1010,17209454072986),(1012,28362481289),(1015,215833),(1021,215881),(1023,201509),(1024,19662509981209),(1028,6626916073285685),(1030,220001),(1033,34273574545),(1034,19662509993503),(1036,16797136956052),(1043,34289608370),(1044,8989294401258658),(1045,1749582148462719508),(1047,161589),(1048,15143559833747),(1049,211767),(1050,64309805),(1051,215863),(1052,185097),(1053,5066204208534424598),(1055,213819),(1059,1832616787200527),(1060,20493313791503),(1061,204607),(1062,208751),(1068,3970639699745779858),(1070,201541),(1078,213837),(1079,55937177),(1080,13696690890888),(1083,217935),(1085,8777913827689634),(1086,7047339814490758),(1089,1425851497592925201),(1091,7588219999861902358),(1093,7083676930625537058),(1095,208745),(1100,181017),(1101,16593390493841),(1104,199535),(1105,7155734524663464994),(1106,201581),(1107,31455797931),(1108,34288793271),(1111,32400837777),(1113,4258024827678390317),(1117,13449173378038811),(1118,3418735867608593),(1121,17143019446473),(1122,32943220915),(1124,4439367835568378503),(1125,188199),(1127,15147331818117),(1130,16590439289540),(1131,34290891963),(1132,11758256690334734),(1133,4367980121417144994),(1134,1792258147742279864452),(1136,7047339143139972),(1137,195413),(1138,17002754574472),(1139,38401764895),(1160,16386294125710),(1161,4088064381053465),(1162,8390126320280124),(1239,28491950096),(1246,8458432946446417),(1248,2217217242806245169680),(1252,14175569224269),(1268,16998448837256),(1295,9856648229432337),(1296,34146927188),(1300,32932193941),(1301,12803046144542),(1305,4403896404685334),(1307,5766898775895075376),(1311,64072345),(1320,32805857940),(1321,8989020060222626),(1322,185157),(1325,8989225404431522),(1328,14041896522889),(1337,17131724417160),(1338,34291184366),(1339,8811239547181722),(1340,1894292686682090179716),(1341,16517664374842),(1342,6836922119429764),(1344,16998448837268),(1367,2093088959878151705),(1377,34124120628),(1387,32400841417),(1394,31990040206),(1395,16507732263476),(1397,17471683985972),(1401,16796194261652),(1402,16517127503926),(1404,1959109055321635852817),(1408,8458432382542353),(1411,34290890399),(1415,3876132708717076),(1426,4330717391811289658),(1428,32274501292),(1433,34291182833),(1438,32932195507),(1446,1299467442984063494),(1448,8596278272615957),(1458,8777430504675472),(1459,7261737451814929),(1461,32936923333),(1466,2310066204542041168026),(1468,4494043867964842120),(1479,8458432946422353),(1482,4403895196725768),(1483,25543126158),(1484,24202295128593),(1492,2356309588417957430434),(1493,17274131786894),(1501,39222266389),(1506,16520355824206),(1508,6909078241572869),(1509,6561154026619312172),(1514,12919962522900007),(1516,17557219564244),(1517,3843905591751811718),(1526,8597929985124405),(1530,2003120250418372100),(1531,25543392918),(1532,16593392079502),(1550,7859057902829613),(1554,7859057904404525),(1555,32408428655),(1560,8318861535430701),(1564,8988952148429004),(1568,3212344186721561108),(1579,595841864647957296680346758),(1590,34291184318),(1593,1792762621682012202116),(1607,65398937),(1609,8812476094559374),(1613,65367705),(1614,34288008379),(1616,34156376161),(1623,65399961),(1624,66974361),(1625,22967089928777),(1626,127171),(1627,3811453721503374023194),(1628,34290918047),(1679,3393193098364350517),(1686,34290916542),(1687,3753481068554002485),(1689,2021522502998576655),(1691,34291415724),(1764,17059098690100),(1781,6626779440664621),(1786,1755833598076016681005),(1788,2236405857767107429538),(1795,600638189952170999322),(1797,2021204812185214991),(1806,4258096021861596205),(1823,17557086397135),(1824,11413562613336580),(1826,28630921873),(1827,2180108711771348426797),(1835,8316453904472613),(1844,4602167298820759696),(1859,2021310365301481487),(1862,1130697148568806995342474),(1864,4439367835569164935),(1884,2254040297070268808252),(1900,4295744674372833360),(1901,33484286660),(1904,20079520532996),(1906,34290905272),(1907,34290130107),(1908,33753787108),(1909,65137383),(1910,19662508932634),(1911,1921890387707124543029),(1912,32932193938),(1913,66928281),(1915,7444350964144305695),(1916,5588619768545176086),(1917,25543124622),(1918,8670227180917398),(1920,16317309628629),(1921,14041896525449),(1922,21516594318),(1923,16383207117454),(1925,181077),(1927,8425243860378778),(1929,3501489495608204420),(1930,8847113526539938),(1931,1088250721305268557792410),(1932,49888921),(1933,27029221000),(1934,39487557129),(1935,28368791186),(1936,34290131519),(1937,63530651),(1938,34154281593),(1939,211743),(1942,12806297311397),(1943,30646815364),(1945,8812267649988250),(1947,33484826825),(1948,27295045803),(1950,203557),(1952,24202299088921),(1953,203589),(1954,6414433838246534),(1955,62216357),(1956,4602343361617167522),(1957,24202297252425),(1961,55447416351),(1962,1921998826287517700668),(1963,64313509),(1964,199467),(1966,4439367835568381575),(1968,17555867409094),(1969,47270111824),(1970,27432946341),(1971,156459),(1972,24766020903017),(1974,156455),(1976,34290131646),(1978,17139119787144),(1979,4422092722547561626),(1981,16383207119502),(1982,3718009644050841617),(1983,8354875116201114),(1984,62236869),(1985,5047133655950176790),(1986,8601357543961),(1988,16808984628),(1989,59853357),(1991,6489413230045743153),(1992,16383071587487),(1995,31768628),(1996,8809175004830362),(1997,8597929985130549),(1999,11970669802986004),(2000,34290362002),(2001,121509),(2002,16593392079536),(2003,33311195700),(2004,32928516740),(2005,32928516757),(2006,32400839310),(2007,34288818352),(2008,13764334263945),(2009,1755652461492973095444),(2010,34116502068),(2011,529875341137305143610372),(2012,185125),(2014,8987851014896802),(2015,29584632453),(2016,917783781660550981291140),(2017,33080069830),(2019,595841864647958121852769412),(2020,17075376609996),(2021,33350343347),(2022,34279881915),(2023,27405892148),(2024,6552823029590573),(2025,17555867394193),(2026,2180469422367125315629),(2027,2227091426509668294799),(2028,8988400770710690),(2029,2254760801820231104557),(2030,27425327760),(2031,17556679805075),(2035,1750639124755791386),(2036,17144229513944),(2037,17140733544596),(2039,2021521471535063050),(2040,8036082504790192),(2041,5282166917628467244),(2043,7258857692533897),(2047,13764334260870),(2048,39487557135),(2049,14177456430726),(2050,39489129990),(2051,39489129999),(2052,12674085459118152),(2053,12674015933009969),(2054,58531465),(2056,66642497),(2057,4582212389222514231),(2058,39489129993),(2060,65384631),(2061,17474107244560),(2065,8953889749516353),(2066,16378902418055),(2069,66684480),(2070,2217325329199181078543),(2071,17486991908929),(2072,7011512053919388678),(2073,65376951),(2074,188265),(2075,19662107328025),(2077,8318859921670189),(2078,7858232463802413),(2079,29046966420),(2080,10317282419199076),(2081,33603810979),(2082,65388216),(2083,14173283327040),(2084,8531211577296034),(2085,33476151444),(2088,2851421384130754590),(2090,4512023976665494671),(2091,14045668520580),(2095,6977933679333511),(2096,12252776573075),(2097,14521324611720),(2101,6556135953077380),(2104,7507624615810182),(2105,5984762471740103185),(2106,8742383976032916),(2107,17074967653012),(2108,8386962402663078),(2110,14041903603844),(2111,31854774916),(2112,65137387),(2114,4601426637877237402),(2116,32274487473),(2117,34288008375),(2119,32939022533),(2120,17488500085946),(2121,17549017314986),(2122,8811378329097365),(2123,2106899606564699736713),(2124,17548060966970),(2126,8989227832695505),(2128,6838367111687812),(2129,66970295),(2130,3826243864808688186),(2131,2033040465122312136837),(2132,16590439289497),(2133,16593122058385),(2134,4403895196728857),(2135,53836474),(2136,19662099984910),(2137,6552827325610549),(2138,7472851218407561),(2140,2310066204542041168075),(2144,14536653850295825),(2146,8458432382542400),(2147,25550747299),(2148,19662508932622),(2151,16315023723140),(2153,4439684908055109270),(2156,34288818321),(2157,8988604112669841),(2159,10462431576088),(2160,34116763700),(2162,25124176436),(2164,16513100972056),(2165,32237715508),(2166,34290919640),(2167,55405747),(2168,32946903764),(2169,33480880312),(2170,32946890917),(2171,34291184369),(2173,66974395),(2174,12523602733593),(2177,2093088959743933977),(2179,16521161130580),(2180,14537822081400337)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27508,get4 s27508 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27508 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x374407301c8bfa1959072805549b403911e4dd53d323e8d1948cd2323cec9c23ce4ccb332938d4e9cc3a317911e11e530307a9fae285519780a91964c0538307085854ddcd62804523348c89be4e052334e389ca4dd45cf30785cd141c59a8638d160ca848683c8ed234c8fa624a85051aad2321aa93a5310cace19c41130ec81121b393d265740bb31080ba10349032b28901495c7de34e9255141c3f2141547726d9389233c8ce58d516708f8ace7cf494f2be916d1ebce5e5b291651e5c7961eb894e5c34797521949e1e594751ebc7a21eb9639463c7ae1e8964132accaa5f0918e5d948e723996b932bcd922fc8c5132accae5478caa543549701e99ed523c07a6df4cbb0208a4532bccae32e976132cd48e32b8cb25b0548f5c28cba5af544f5aa88265af544b55e8e165b954473d5a1321dc54431dc97c23849685442c3f20094593164910950dcc7a02c8c3e1039196343541f125849a7a39aa54fccf6a4facf565f053e30f78771422c422422530330f8d112c7cb364f8487b40188791a9cb1e1a94f2b49f8f29345c81a4c04ceb01b8ce9136c4da3454f2301c8f2125acb2a25a4d1f34a8d1e34d81162fa41fb1e981f94f9ca2e57c48e301d88e1324cace32440fb0ec80f94f8cb22746424b2ff82494f6c93e3f04b7f1f7819929cde4e2df8a721fa4e772e28e7686953d72578abd262c8da26253032ef8bde4c053cf1f78d3a06792554f0d4a684e53bb206881e446419b06694b523fc79a70348c323088fd4e9c6b2552539f3d8939b3d293c14bbd2ee4eb53732ba8e9d262c98a1ad504f2baa0313ded39a4dc4d233d88d212dbd04e3de42bb2878ec22db9e2a0ae539b3cc94425e8537351097a5095c256830535b4d68f723d8976d4d6d7623d797654d1d0fe5e78f5e5e8533b25d81154cdcf5e57051a7469967d4c5ccde009419304581912dfcb7e65b4af72bda1514c4c92a46d42f33988e5a24a411f2ac811e0bc53033e9881e7c881154bed7aa34345a316880254bbcf324ea52df3d893c14b6d2da3cc8f4a5d952db5da8f625dc52cf05980254b2ca964b1caba3a751ab2bc91a94aec6c63a852b33cc92b14a8d2a23cc8f4a58552b33d2942d4a8d6263d896194a2d43a3d894311e7c79e51b528304b85610cac32a1f19f3149fe0228178f623cc97c549ed5be49dcf6257446333d893a5043c10e11645e377d85e10e8c7de0e882960458ea90e8c7de18c81b62ae83a10e6ca922a5839949bd9da6dc8a326e152633d797c9496c7de15a52573c78f1a2ae9755493c90a2478b4d491d2466d44fe71418fe5491c80a6c651f33d891f148cd3ee1a793fd0e6cf162d28399487cf624f344ef13b80253decd560458f79486d05253a5217163802547fcf5e4ea51a73d79685267d64a59f964a593964a2679661187d1a618751db3dc8f6250d51bf3d7942d469cf723d89499187c61e52551a33dc8f625a3519b0948f723d79615463ccb2009516f39791677f4987144fc86a2834e6f3a88e5a38f4a232888e6d44bccce6fc411f27c811e7ba511b2608115444c3de3cd510b3378dc5440c1b615950ff8838f623d696e517fdc4a76985fe74f414b1c687160528b4d439c0360118afa2bc8121435d4323cc942d434cf4a57550cf507a1be50450cb51096e1431da32733861272e507b4bc92fa3cc928d412c49a72c427309c907a129904941ed07a70950c318e9cc142fc2066a950b702c8c3a7db4bf72fd8e8208e412701c81253e3c81e3e3508b3e9855d41ec2721279bed412dca61269cd940dd02e40d84a612c9ae940dda9a1279a9540bdaa66bd849a6c65007206881e25c81153f9c0264598fe6401849e12e9bd9401dbf612b9bc13f9d16672b84be72348ab2a388a93f8cdc614e84553eccb623ec4fcf3f39c12726849a7314fcf3f39c7a12c9bc53f3c4a61279be13e3c81a3e381153e9cd3e045a0913e8c62a6b04f8f27b89753d0c08a83f4ef701e9b653aad4fa7894e8b673849a6724ddf01e8e3a3779b2938ec07a6c24ddf1269ab9292c08a7d48ea126cc9b26899c9e1849c9126cc9b268a85f672549b318a85fa688443b10e8a4923acc9a2d346f70c386f647346e320989b223a46df12180251b6c6e21b68a9a1b79aed372cb6e2ba8a49074c1d27b1434b0d297ed356caf287647d30a887d26394d2f2a79e1e43d4d0734181ca07398d1341d8f60719989327cac63a74ba72db94ed2e8caea2af4aa30459f7a356412b12881c204a9ece161419b3b18eca3de81992a6c6da6cd4a2b0f383d21574a233b18eca3728199249cd2e49448e732a96f50b6c2da0aa48cf16c95ed20fcaea20f484f3d6963520fce2e3a742db0b697d91ffde0237146bf34b92551a4c5a6009465b3d8945d194cbf231c8c5a81a8d0d187cf5e5244607203a115179caee83a45c73d59611132cc2211644471419166009442b3088c1a187441328a9e3d0c1cafa3e342b322e86590a0c4da00942133b98cc103dc4ca009408730f8409) (ReplayFast.packedGroup 6 0x6549d7e02081fe01f8c161ee83ee1f980c614c8dc60c69c3a2448f021fe8c9a3b3970d1f9d4d6618849604d94d215a97ea1c88c9a12489122ed8bd20ce9e4638c97d91eec44604d84b607f80822469d7e23c83d202f853e14d9c3a53487fa1ee9d9a1f98886470896e11547e7305807e20c94aa1f9496f0b982de4a694f11eec0be27789f206e9e3247046571ad80a3538806e0289da670c951e655808207f87ba66e8dc6767896e71ca0024058ffe195496f031868276083e63ff903e160880a10f9d551eec06e028995607f84465479c32538853671c8dc6285888622e9d9e76087ba1f940a301b80a208181fe64040a301b844602888e3009a0fa020884b64684b665440a3538806e12580a270b991a212999670a8bf22279c1210f9bba8039a6608e90163d5914a376484b0289c2e31c8496538844620dc5366ee8c3e14f9c1e3c08de234387274269045028c496538806e0288dc620d884a66d9c6e766a00e2fd824a4059b7e76a88863ff83465b597921c9484b2378c0a03c86570f98f9a01d884a19588ba28548df30d8c3e71a483712588366549d9a2ff889e10f9d51227cc363a4880a7c78332160488f3ff80f240f8c363789d6920dcc0a05a849620d83e63e68076195884a10f88ba82b8a45212d8e20d1990120dcffe40f80f21608c36202994e10f9d4d195d7920d19b71028c496538844619594ba71b853e75b8f02378904240e9e7a3e2914280280a25274657111806e05a84965388c72302853614f8072208865630f80f23e68002544a00901ccc0a01c47bb7dc83e5195dc6264888ba063e0ae470407301c8c3e03c83e63e69d620008de27b6a00903ccc723fe900e3ff9142311903e543407371894ca717406f03c806e373865605888f26f99ce27399cda35a8c7201c87ba0639ce11eedce27399cda35a99a207183f51edd51e1adc172009465701b844603c817219580250fdd4d67bda05901bc0f223c891a01b9be67389ce67358c0a73788a221243ef2069119063cc7211185360fb9c5101ccc0a7f98c2d01bc0f224688f2063802601b951e0fd9c2a708807266543f712d94d6766807275f418f24688f2125818e7679c3276088a2346406f009951e5388986111806e70b853631c83ee6ee406f009951e538844601b84b663198be75f8c1614d9c6e80a896e40590ba20c888e227a02a407909605e802604d853e0fb9c3a31b88de34287fa12486b61b590ea1ee87b609f8666443418f12594e2111818e70b9c2231c8c06331916a31185b6411a02a4e09bba14d9995063c496538844601b87263fe900e3ff85b6311903e80a9382533818e14d9c6d063cc0a35b40f3111818e00983f648a86567369be67389ce673788a601b8c0a4dd915a45890ba3eb8f22735809a83e81be42d80f253480ae14d99a1195d22a547865670b9c2a7098c722fc8c36229a01645585b6450a02a5348536665893e344465701b84b67639d9a07388a62ffa01642d91625348fae195853653543f737184460fd9be673994da7388c0a01b9cde038a0fa024809a68d9cd622893764568ffe42e977620d9cea28b96f238d43f7009844654788e270a83f66658072708809a42fa0f90fddc2e70a8bf207aa0fa0269c22228a01645585b680a83f5238c02611184b676688e266d807275f809a537a0f901cc8a201c48e32ff84b607aa0fa024809a69e9d7e228a01623880b20fdc536534418f111849629594e206383f67699d9270c8c2e0738ffe40f85850fdd4e212595260fd94fe1258f267639d9a2298bfe33a9f728054f271258c0a30b900e447853671a9c662299375063c49629580e20638f25295dbe67389ce67378f763028a5630b8ee64039cea447937622188a25b59cd53c9c49637194c60fd9d9e66e9c3233a80ae070806e4029b823eb820654280f10fdd4e23c99c2e66d9d9a4e083f633a4f275388c7252f9c2a6658bf230d9382410903a40f832e450914a3168d0e3c98dd952fd4e23028c2e4038ffe447903e4e099b252f937622188a25b599a9531c446531853671c54c7538849654a94c67668bfe30d8cea403911e805806622188a276a96d675f552b53f8445531c4961118c2e3ff903e37894ba531552780a901616d8ffe40e85860739c2630b9d8d548c1ce07099ad547dda612d9c310fbcc3e14fa02a0fb9c39546c3520cd8b4d545c3d278a8c9925bc0261119516769a02a408909a25b853e3c09c39545c4b670c8c724655513405902216d914a426903a543ccc23438f3216054d35349bb9542c88628555070d1997953fc5366ee54e33668d8276954df0819b7d536c2066c654d766884b666d54d371484b671b54cf66a99a266e99b63058d6d532c3e60fd8de1084dce27399cea31c821152fd9b652f8ee666f54c714f9c5d52fd9ba29599b552ec53611154b730a8fa545cc4b6302979645a917216d9e7a80280023e654b31538aa1212c84a52a937552bcbfe30e87e6455915a16d8ffe103949f0009dc141ccc7e)) (q (ReplayFast.packedGroup 6 0x30d847a311911e3768f5631640bb4ed93a23d493b100ac09604b81760fc846212584ce02e834637183ca3ca8b8e06286ce1b18e5e1a9802a06388165bc9005063d4ea3b18e5e414a0e23138e3e2a38e9d062cdc63ca94e2062826202981cd02ec09604b81760fc8dc611884ce02e80a636e88523ca818e1b385e67748e6a3c440bb37194e202e40a30289709073ce363829da271d9daa7619cb22fc8c7622893a502ecf2a3bf818e1b390de38d8e0a02e418f0629a5a53a80f2109418b1b4812b1f5a11503cc38e0ed401364a99566488582410903a3e29eb200440bb71d9dae50d9cb1028ddb65b9944a5139d85021c1c2640407701d93be3db93a901dcf5618c406f4db936a3d49361003c00e000404f0c79e2d003c09613394e20f2842e371800e01b806601c80760098176013887a006937a34088c5006dfaa00699ae04a9ca501dc80a37194e2125807501bd4e204b8176125806e64f9d4e7559d4a75488a60738bf24dd8332161406f37194e220296f64d996be270806e762407701b93665af89c25bd406f5389d8e7648bf2227400f3718096003817604b813a44f400f371842e02584ce53883ca12581520fc800e019806e01cd93e6699d5204a9c9901bc80a3a48582410832e7b48a15019dcaa6539d9a04a99b1003c0d2019854a37194e20038e864a68062089872e2a69639019c346152800f37194e20039d4e7559d527518c7237887261c7400f202957a0038e925c196ca3ab8e660948aba1a894e6505400f4a69d9e75a8f02066970d001c4b67664003111806e0009ce2739993231c8d66001849600380663739cda01c99a27bd893e4f694d210f85327319c3a1fd96d101cc0663739006125800e0209ce27398d666f98c0a31c98a611183d202f8b760c6853e14d80f270e9c523c08c3e34397de460832e7928c5a7374067125800e23c80827389ce63599be630298a611183d207f891a242891e735807e37180660fb87e60318532737831a70e8c3603c8f025f79e4a19440676f9807e2049ce23598c0a31c83ba62898aa111853614f9c5270e8c3e3c08d0e460917e79e8f8a7a1914645283ea02e840a20c883a32f865e19886662b28e06244400f020844683e81f66c6400700080260019cda05c9be67379ce27398d663028c360289cd6003915a019937673a88865b5400f7389ce63598c0a3ff914a3e6821201d84fa68d400701b800264c80827389ce63598c726f981fe00380066688dc673780720319c523f094ae24e8886282407330286822859cd6221949a0f9400f30288f22468cc60799cd5001c06e000993202f81fe0209ce27399be6302868273583e6403911e3718a162219376737400301b844653880864018dce000800601c951e0039856709818a7bd9996072893e0589395003c072547844601b80863738002001900653884b66309d8e062800e05883f5062c49602083d202f8b760c6853e70e8f021fe970e03cd93a84240731ad8001003dd8e07299b5001c84a1ad400301b84460008496238884a07d9aa612d9b7d000c08637394e201b8446009800270b991a057808270c8c72709883666581ca24f93da4e393966ee88fa78380c619f9c21000c08637394e200380720009da676499ba00181f66e040070728c0a4e388fa7609d9e7439c7210f9d563a4880a4ec858a3a8807613e9a7d000c0860038026057807253880060009d8e71b99b630f81ca705400331c8c0a06288de03c8f9a00080760ef8586410903a3e291428028d1224f9999062cc0a71999ae30f80b603c83e63e69d7601d8189001c07202080263739006538844604d83d203180620019d8e66d81ca24f9396121853227d9df61e59d6d001c18e30285322238f9a000800601d822222783be161843e40ea06266943bf0729506663422375a99b21fe81ca4d9418f3029d8a227843e752407337394e211181de01c9da6764853671c82227609d9e0ef81de020818d088c8fa4f4938e273976101cc08211190060778dce53894ba01c82227669c6e52b888606342233028c7223780be07781360f480f23e6800201d818a14f822206e893a34491824508f8a40ea00a3789c5d088c1b6088937a6869a760efc88652b418b7629c6669c8c5213e8e82765407301c9d7e0f98ffe40f8de214f9d6d01cc53e01c400f02194e201b994a654995600398d6072893e161904240e9e7a3ed8f9a0008006062400f01b94e2021994a654995600394ba64840a322493d1003cc0a31c83ba30f917203c88fa3e683e26518002003807680298e240584fa45291166568e02330408702887b6028891e24294e201b8446195849661887ba70b991a02183be14c9c2a70e843e30d8f027048e9219443bf615813615a8722326951a6a940871119c2e2469c22301881231c985a61488f214f853670e9bba3c083be30f8d0e70a918245f86523e291464528e8e39f8e8202180ba32f865e19889133b78de51eed862125891e242891a538844604d83d212d98c2) (ReplayFast.packedGroup 6 0x64881c6666422372984aa70941276ee84aa71340070cd9e1e01d4003049800200183227378f2a3558e5e7388d8a0e182227378e7a2218af23198eae455842e11285b610242230889cda05583fa05781625c78ca9055c84258088122689779049c322000800634f8dd67378d5e0e18e7a738815612493022819eca66881be07f9cd60499931124c652198415705c891a0099eae7358ea210b844a0559c5111dd35a5af44634d696be5b08f5a5ae444759f91a258e43f3395973d05bc16e66843870fc8f2a0fc844614e9c5215199a202d85427389be630281363258e7a1fd91ae355849205c8a0e7368d960e143f3111853a714854666880b67389be63028e7a35783873149cdd0c8c00615a9ce202e8d8a73742232808162284416f08e9c51055c85664c410f07199a101cce2a11d40130f294b5001c00200180120588071040c61e521407305581721ed8f2a87d8d563518492111810e05c8f2a00983fa15d96f652383ca045a1f6055816e0cd83460dc94862df87de32d858a0e198e62ee85de0c84013001800212d80121f9401b0578025004c10e0fc81020578026351814e35588ee14c87f62e38012112842e08881e25468f0a15640130fc81020578d561fd80121188a4a05780260068072202870286296f5118c1de15484610fcc1021fd83ca3978c9687d85423558d4e3c58aa22c98b3a2d283f284248135d18f625cd47f71118c9604d815e87d8491040c1020438e5e0ef83fa2048d5628388320728432112855a3ab8a7e1f587de2ba87f6094483302583ca04b855605d83f206648137ee81010fed3a23489365040c10e111813632583d20efa1f614e85421518d56124849604083f91fdc3b649183ed1f9c0061ed47bb3dc8f650feca0a4de9d8a71999ae75983fa7b6a0011edc10e02e47973d396fd1c8cd5628344cf7629c6675d8bfa31444b70018f29043cd9a3699d99001c00215a810e34e8005019ce1a3a8400737589fa277817205b81563578e7a246800612d802627c89861ed9e5e7ab8bee3b08ea264792ba112842e01984ce16087224d792a21e592ee7c29399133c5760cb90ce13380ea08e99211edc1720098dd627e89de05b81563578e7a246800612d89f2261817a1559e5e7ab8ec264792ba523834613385824d787fa75c44cf15d90ce0cb90ca1ed80ea07444b70f2811639e8d5e325853a1518492150831e1629e5e7ab8bee64783b66b5998e08e9b79001c026111800612d853a1518bfa534823a13347b75bf95ee55d9f0a5b847974d08f624d247273d893251c8d32e4ca8f2e4c9471f0cb8826432467f19f9d791abe08e5b7467f66a9d0e7184667160939e4bb46570d183522b18e3237a9519121d0f62fa8e9e2899eed043c10e375421326e9ea9043c00215a810e12189fe07f82067b2815e0099eae3a8842e0844487000856a043848619586632bc8d027ab8ea23a7844a472465704386530548af234f81163498d3202583ca81983f23e990f62e68e9e1128dea0088e2a8479e3623288722a9885a0c683160d78231121c48600046332e49f8d179c10a78245c30df92fe4bd8f32815410f3758d3e0458446151854214e81360f48d5e1708486040c88611586ce116810e040831a16283b66a9998e6de824a6b545c307f8459162c10a0e9458380d936d12ddc2212d9d7d001c00670a456b0fd800101dc35215a406f01d806d15ae172546453363084a200544cf5359995121cd3e28141cb548994a07298d5021c086663447b6ee999670a8bf670d442732e84650fdcd3a1dc400337180020fd8dc60009ce67388d6602e440b64c9e3a71443f77389ce63598f2a3bf8e7a7378c3619443bf4a681cf4c28f624b9418b1709e8102ec18a0fa97be3d897d5003d2da0734003003800237183be05880b900ac1ba00a9eb90fbd6e6505970a7c2957902ec0ba112842e1b38b7605c9eae0098d023ca94ea3979a5a2d08e9e24d8a8e2bc8a1226080f208440bb538816202e86b50efc00e0008dc60ef43eb3db93f10efd4e20ef43e310890510efc16205c802602e83bb7ab8ea102ec0ba15d818907ec27e07e43b32a38a920e3cc4e7a4433314c9a590cbce565a941e73d88f4a5dc41cf5b096c63cb96b9063dc767188a32686400f00381ce37194e2000844a06341cf0038002112843202584ce37181e60fc81ce3ca82273a894ea3978ec61ab41cf112843202584ce53881cd079d28205d41cf02e818a15d8f2a0628efe2029c9a7559d4e7168c7a30d92f9003c00200381ce05781e6088c02634082136de99026df88666dc41e7073815e05381e20ec83463718f2a11880965389eae57981e653a8ece8358561079c0261b48e0a444a0d67ed41cf37194e210b818f05780267ab8ea2063834606295e62028e0a756418f4918cb25c19d9a3a49d51062cf665bd40130578026081924632c9b7d003c00e004800100ac0ce06e401302584ce1588096133812e05d849600a94e264a9952655994e64880122fc8c76))) (q (q (ReplayFast.packedGroup 6 0x458d321558db631f812e077a01a02084567fb813e1b385060488af221080b62f88eda82a807638f92c65fb40b701884860d48295013c002005805a36d84fe11640170168d3e34c804615185560008db631f804e3d080be0098116000984a005812e07780827fb813e05d9e32335891624c8eee1dc81222bc84862f8a18e3b6404f0009f46000805a36d8459011c0027d1800201184de0168046357800236c81e21dc8e7a02d8d3231f804e33583d21c3891624c831e2b5404f000805a36c87723578c7e0038cf23078c1a461832e76d8386718844675e40470168d3e0008db21dc8db63578c7e05b84963368cde01380520c0815e011411b3cb92a5011cbe2011845a020855a39e80b611586ce1b190e6048884222184d204687c63b68b4e01d8dba0e58ab622f411b0ed9aa66b594ae6de404f000805a36c81e205b8cde0038cda1258db61568d5e1dc8e7a02d8d3234f84561b386c611682f224a847a023804e06f811a0cb838619f9cd5013c082013818d11ecaea38a8e9d013cb720d4835e36e815219485e61f8804e37b926d063c4960168152134830206340b761a985e62e97fe02d8bfe314418f2898b4e0038772000805a31f8b4a37d8dea1218af22ba832e2b7a16a19483865f6818e7289c2242399a905bc0020168db636c8772116845631f802605b8cf224b891611e850e07d902d143c04661280821b390e604888be2ac8e9e195902d11ec0020168db631f8db2009816e33c801661282726f5855a34c845a3e9847a07d816511ec0020168c7e33c8932245892e36d84561dc86c611e8eee134c312315447b000805a36d845636c81e21dc86ce1168d5e31f8b4a37a84863728af2194832e85a8892063844766a8bf6761416f000805a36c8db609c9bd61dc8e7a3578bee3078c1a461816e0cb847a22482d71269ca1078c81a2079339016c05a00081e20b58c0d078c4d201681e215b853e13481e215b878a143805a11a80ba39794ea7738eb616d845611186c601f86f64968101143c05a134859a143856d134cf2a0b5c59a374805a00081e21348c22322892233c41e300081e216682d5078c00207884de01641e316680020168c8a33c81e2016859a116868304d94c116dc5b67398d7273745b73608da6767452702584fe04b82d605d43b325c8f0e21d9e91016c0027d180590bbc15e33b41e313281d307f8dd1059c166074405b01683b215881e205781d340b8025016c05a0bb94ea0008c8207483b2158838e248845611686ce02091c205c9186339438f397916e25398722bc9f6213242ef07480b90b7d4a60e341d301683b2074996211680821589972812812e470821606e41d30ec800207482d72488dd1074c0020ec805a115855e1f7856204b817a01a8b8e01b996a1498cd2336845a03880828128dd206e868226189e625781220bb82de0b590de2af8e367ef9f4252997da48e81d248d452704b817609bc082116405b3ca83b2158812e15780021dc85c21158dd211686ce2488082812a01a1a0812203c81762bc89e622d86a606e83922af82f23a5805a76d865209b926d0ecc59616683b2149853215bda5a02e456b17a9d89130c036016826d0ecc45e15b93ba166800214c87de84489220ec86ce0ed84c114cc59a3ca44c36e09ad66bd84c26dd445f16680b90ecce5e11784e63ab90e60ec451b24887ad005d856629849a00544e73068ea1130cc7a35f93da66344ab3bf8f29103d3623d6936d072dbe664c9cd65a69cd62289cdd043c1ca0439931101c7727ba832d043c10e73640870219b19030c0c246443bb397840653a4213084884901fd19a57a95ed000c00216d84aa05c83ba01f8002148807e16d8002049c51a02e407f12a8172009816223c85b600080ba13081263ca84e614c80b61f9856a21487b630e8d72362891a1039c2e7699d7e405807e35590ba7208a111f9c5b61f944e714b852669644ab12a800216d84e60eec4420ee80b91eee09638f44ab16d80ba12a8002148851b14687976968f2902ec0ba1ee879649896f91e5cf6a1e542130848f5e3dc92f1084d28e3d692a5028c0a24d18212204458f2748f3d12ac5b600084c2216820a2858a0e221858e009812612a856a1ed8c3a10390224478c5e3188d723628e7a7698d563cd485b00085b61308596163802604984aa21487e715a80ba1ed87e512ac0b202d84aa7818531214c8527638d8a76248533658da2766484b4c192e23d89295130c51613081361438f2a3c6993a32643f33a887710cbc3f20cb48432a78c9d20ecf923db8f565cf4837424999520cc83275e88a66514833224889665347f73d292891f9ce7a31447b72fc8bfe70b456b15a9d9912ad91a65484aa64a471f1989c0217d9a05198c5f21889a41088c22276346533de90c912dcc3612d45b71668001049c12671b456b70a84aa72a453314c99b50fcce560fc8f325d0453366584aa66744b72ffa08233a44932878ba1102c9821f38a050e1c71e2098f790c8dc66) (ReplayFast.packedGroup 6 0x14ac07238b9311149ce622e6452317690621dd41fb3af8e4e07e451f375891a30c451b707860a747450f6a785f66a845077a59e163ec44ff18999c1047d95e047991d133ce2e3e944cb613961d12dc5a685544873589cf911fca1e2e942bb2ba807287982b9102cf2e57f411b04692ad0acca9e10241e384b82b1065c1e206541bf06f858d11ec61619844772ca8b1d111ce5a11e4073396807110ccbe6345442b0c38a71103c7d6181440b2a18c9d101caaa34b43fb3ea8a790fdc8f24f9411f1b3811d0f9ce1a77543e306d811653e438f3b59e650e1c59e0cdc9fa374432343f96e10bbc7a61bd417705d885e04542eb87d87850b6d7b237142d71e4847d091c7ca7e6422b0c38731082c7be17842071e08025061cae206141f73be91c620b41872d8823e209818619c41d309e8cfd072c30e32441771f58199026cb4602641733549f8505bc6d26d541571408935051d58287e941904fd6a26d3863a6a7413b4cc935e4c8933e856936d026c09a80995fd02bc0ae5c6410f52287b257e40af4639489026ce1e02640ab0a58ea9026c7aa51a402326ba181005c6861b4400300580221478001013c20a003400300880160f38002154854a10880aa013843210f808204b809a02b8dd2248877265a81763368199026da5a3ca810e3748e5a24885c224a8175013c016008854a15485360f3800202680ae05b842e1dc996a3c7819a2a48ab23078c1a33688ca0099bd601381d220e8e825ab41271dc996a288409b02a80161088022152855214d8002696813a10b85b604b8126374892204f802605d809a024a096013832e2bc88ca2ac80461728e9d04fda5a000892200385c2008812e39e801603483ce1258cda33482f224a847a1949f0207288260cb8af227988ca78d8e9e06e88ee2a986565fb413b11980aa0088016154800214981270058022154854a1e540ab0058022152855202a81ea37480af15b8f3502ac016008854a1549a5a3ca81ea37440a3054831a0d19f81021cbb202a406b0c78739008c02216680160088522049402300880a200583ce000841a65a80ba1dc83f63748b8e384925601a808610c843e02089221c380ae00981766f58fce04e8e9200f834654683e210a927a55f40af3368cd204f40871dc806a2e380ba37480a201b996a005800202189221c383b60d483367bf80ae11982ea04f8bba3068cda1ff85de00982da6f581d23a0927a220413f0f383e24f040af30884fe33c405b13990f62e6404f02b9bd62288155008c0a200583ce000802210c843e139804e01693ba374892204f810e2a78aaa0bc90f60098c86320951a00f410f6578b9a109405b10f8ea210783ce36c81e2091995e2e69ffd013c016008843e00084220f3804e4ee805a3ca404f139804d008c01610880a20f3800207d810e3748922081800e05c80860088bb63078c223068cda01192ca647802610283b60d49db62cd8b2a2d0813a23b972e1f181465fc8156082c3860cb4023005842207d810e00083ce0288dd2248820605c80860088cf20d183520cd8c863208fca2109efe2e48aae53983b5008c016107841a10881f604380020f380a237489220818172021800e4ee8d5e39e849633484fe137892a0bc8566657847a0ed86527c083460cd815205a838a072806220982320cb802279b42074eea1ee4868b423078046102410f07d80a20008db234e810e19941f702880023ca818e146810d05cc0a2199416733293a1013cc7e01340af059993102acbc233c404f0138f29028c59600583ce000820a3e380a205c8dd227e89fe02a820617380ae1c3841e384800e0cb9b725ed8385074dcea4129c3502bc02610b902d02ac20a028801605c8dd227f89fa10f842e35781be000849613785ce02b80a9072dd827089d7a12d994505cc0a208281d205bc0027d18465059d92a1269919055dc220b59cd502bd04240e9e7a7ac80ae0f99d8266a909272840af70c88366f240a30828d3a028877102ac586668993202b81c9028c20a0008c7e0058db2028842e10f8d3a14e815e009827202a8002307804620c840502ac16233c40a3000820a0058c7e14e83f61399f4611981f6059815e33c405b1399219013cc4a0f38d5652c40472a38ab27f44017005805a34e8016000805a31f80ba397804e14584f2844816e33984e64619fd211386ce1b18a96165818e14b8d5614aa1f60118df25cb899e0ed86d9013c0ba00580020168c7e082851a013838e05c8ce613284e646180821b391c1013c00200580ba082851a013818e3978e7a0168c7e0438082028891624b817233984e64619fd21b38a8e048897602a815613340a3000801602e820a146804e063805a31f8ce245b84763078c1a4618aea028420b00081df05882ed063c3fa1038d2247f416f08289221c8413f137868102dc22a1dd404f0138dae3689cdd013dcda3699d89011c8f224b892275d994a15a8321005cf2a000801613f804601380be01680020058cde25a87723368d3e)) (q (ReplayFast.packedGroup 6 0x3d49581165d45a1969461163cc221314487121858e36485951aadf5e1dc42c3393827a41d82c1193c64e57045d31aa9575125c3724769415054c496054456f12585d10dfc4960df40531258051009c56e009443b125843914ac52a00944b712d8025021c49602141570558025028c0a200947eb1258ca91cac4961ca459316480250bcc2f2009432b0ca80251f9c496292467f19f80250fec4960fe47d31259a6d1efc496326466319880251eec4967d4441712584151edc49683f47b3125a0f91ebc49684247ab2cc80251e5c4967d547871259e59138c4e20094503140802513dc4f600944d7135802513cc4f200944df137802505ac16a009478333480251d5c49633b47531258cf112accda009449b128849a75b9f46707440f2ba840e528437312a97c61d494920dc9de650a43735bd8752524837200997c20158766000878259f84aa5f180ba39792e21c7883e5e7877e32d82511d4d7c20dc80265bd80561d980021e0967e12a97c602e8e5e4b8825e094993650a84825e7817720f81751b2c752000447f1d8946d0dcd6f60dc93ea5ef437301596f61d880020c9c4961e182ff87d8f290a4c7922ea87e9068cafa1b282920bf83263978b8e2878b7251f81a20599d2238b83720c68e7613f847d1cec7561db968d188cef601e9aba188949516dc35e84a43373b08e4238a8fa60cd403b00e85b515bc03a15b452b00e852906ac03a06a42bb00e82b902ac03a02a40a300e80a10b7c03a0b7405b00e80590ecc03a0ec473300e9fb11cac03a545463300e8631179c03a179458b00e85891c8c03a486471f00e8b7d0bcc03a0bc46f700e912d1afc03a43d468f00e87d1101c03a101468700e8fc51a0c03a288419b00e8199103c03a103467f00e8929093c03a093467300e880d042c03a042466300e91b5189c03a5d4461b00e8ad5185c03a46e45f300ea0e10a6c03a0a6402f00e802d178c03a5ed45cf00e9e2516fc03a35045bb00e85bd143c03a52944ff00e90510c6c03a0c644c300e9e29124c03a78b447b00e8be9018c03a01843d30f4847a1888fa111edb6a18e9aa110cc432304850d10cd9d267585f267043d313f99f10f0cc1a46243bf00e810a5fb437f00e96523398bda31f92190bacbd21eea101073c1ce0ba9d121849d5d0bac1ce18a85f675041cf6a39a5217e9a61059caea8258a4e22c8491057cb4e3f289462a78eae38d415379c81360d0836623a411b054811a057899626a9761057c166054d39205489a626b9389054d3924e189d65d6411b5de8cca270975d014c3fa1ca40370df8036054929e01492020849972046405300d815e479837e054929e48b80521308aea014811a0ba925e0d681cd0bac3be4a9405309d92a60ba86ba4a18aea084811a014925e0efc25e80c9249014ce5e2e38aea2f680520c79dce3b381ce34d89461e088ee05888290bac3ce0f5869a1a8924a1a3a031057c2121668036054929e0f283ce1b38455054c0360df8f524a94037084837e05485ee3db8f4a3d880364c682ea4c34037054837e15c8f6e3d28f620f280360f3931a4c3815e65c8d3a572996211683c27d291c1054c37e3d28f62054931a0848e1249c41530df8f6e3d28f624c682124c399721b5837e3db8f62490930e484874a054830e23f86bd0e4cb561a781d10dfd07a4a3923a4bc837e4828f564ba9972084437f0df92663b383d20f5831e1f287410dfd2f23d592ea097925224991ee120904e4b441cf3b3a085054d1f649c86b21d282d5045c47a1c740fb3d68055017c152009405756e95ce55e404b00e958249095c23db95d21b380f900ed96a00e8bd62f78be62f28bbe28d803a2a081cd00ec81a045915e0ef85e2017861601592920ef86264ad8ae203a85ce00e804a04881162e288162f78be62068bbe4af84320df92fe3979c7e3478ece4ee9a5a49a817a03c990620992d648f84921ac839216e920d10cc0564bd437f0158f324a4405f47780570df80562d783be1858bde2f98bbe3ac8d1e26193ba696817a1e29e824489e4e8588f6210c9205015d1e20ef861a19886162b6803a2f7805e2f980562ef804a4c792c23478afe4ee9a5a448817a1e29e4e85884328284663045881a7b0931d189c11620591a9186cf4a4aa461717391fa17391f247a43bf2a083bd181c74e000450b142948d17bc80600045e304589de34f9005176dbde6fe861267e45cf20590de2f78bbe38f991d172c07a6df9af65079b19170c23622645b72dc85be52845a709e9f05163c57216385950eac2620ea44871219cf273f8d6a74044871218d8e35d9d05121c48673d459776c8d863679dbd163cd7a36a9db9161cd823669dbd13fc4fe675450b142849e38e44bb12e84b212f9b2912eda9a12e9ab9099e07a09941a32bb81a110ecd0210e42673bb803d068c2668534193068819106fc1be48c937e51d93a111eda3e11e861a17b99fd06fcf3a06f973626e976115bc16a8504143050894515ad1c2156453739b8ead) (ReplayFast.packedGroup 6 0x79825e50b41e7013811239781b20c380fa16c869e09f879a1d1825e40082d63fa8fee3fc8d8236b907e41b90ee1bc9df22c28eb629d89423c48d565df411306c80fa0978111076c0221a481b20c380fa16c804e1a7879a1d18e5e5998eb61bc9082421906e144866a0e083fe05e8d3a86c828215841b3008820603e968605b940a1a7827e1ae96723d5968201382ee061caea3978036876883e38a8502198416f0138022081816e5a18f56658968105bc0fa09780fa0449962013411339297c9013c02208180fa1a7874601381fa3d28f325a1404f008820603e804e5a2825e5f4404f0db864a00882061f880fa1a7827e1e6874649f8f625a785b20c3829247385723fa8fee3fc907e41b90ee1ba86f277c866a11a8b0a29d83fe156855e05e8cfa34f89525e640230088186044816d008c0fa0088f4a13a818605b81da2b681b23d88f7228b8b56310823e8818fda37f8c6a28ea1f65f78bae058804d076c4ea061a1f61fd802106cc4ea06180223d28f623dc81b2076a1f65f741db06180223d88f4a13a816e0c78b7207181e60769799079c18600884ea0c78b720718f623d28ada05b81e61678b7200d835a3718dd27f58336328898620897722d6821a23688c1079c0360618aea2dc835a11184ce40c41c72ba80362e387d253aa1da34a85b906cc02213a90fe3848651061c1820088f6e650418302e8e1213a416f0088f6e03e879a060847e427816e0618f7288484ea06c8e12091978506cc57a05b418706c816f0088f4a4b7816e008879a03e818211f909e42b901a1d188fe2c08f4a8848b7a071818649f41c73d89799061caf60cb416f008879a03e818211f909e793a19205e90ae40690a63f7874623f8b023d2816e061939e8848b7a07194267d69421061c16e008879a03e818211f909e793a19205e90ae406874623f8b023d2836e0618f722de89ea125974a2769732079416f008879a03e818211f909e793a19242b901a4298fde1d188fe2c0869e192836e06c8f7205b8496071cada7a081c60b1416f1f483b687b816e1f284e906cc7d2061a1ee01b41873488021060c02215d939e348857601b87d287b40230608186008879a03e87463d78f320dc93ae15d847e23f909e4288b0e79390da864817a05f978206c9f5a5da866e5d04187008827e03e869e13b81821678f320ab94321ae97a60618aea0d694a238a803638b8fa62dc815a0589136293457b87d84e913bc0220bbcf5e0dc42af04481870088f56811818300884ea3d78e120dc4023060879a5f484ea1f487ca061837215e80221d587ea3da9cee0ee97c9008c02205893a9008c1860dc857a06097d21f484ea0c7879a03e874611f88fe42790a22c08b0e7938022436a0e6864977e5d9817a3559925061c4ea1b581825f487d2357a1ee510418306093aa3bf87723d18372167818627fa156374918634981621d44187393827e3d183723bf877206093aa167879a2e180360cb82ae06189fa25e8dd2375977e33e8d321bd886211197a2286910e3fb91d245d9dd9061c1824ea8efe393827e03e832e3d183721dc800e076977e0bb942e06197a22ba8b72056835a29342ef00d9c8a24097a10abc0362b28ae25e89c8a50b41db16789ee34f8dd1060ce4e1d1827e03e869e3d183723bf879a15d879e23f909e42890aa2c08b0e2c49e4e41988d24368fba86486763c1817a05f977e7d681b20cb800e26e81da2418ca646540fb03e81824fb87fe658864d060c0fa55d84ee165818213aa1f61ff418303e95c20ab8816174954a55d880651787fe1d1820655690023ae82d63fa864e0bb85721fb8182562821635695a237f881a8579599206ceba03e880651795761d18b6a29b8efa4d08ca285541830ab80fa20585d2201945e55d8746081955a4008fee3f78ff243b82d615c8d5e09d943e4d09fa64b395a2566898a65981827f7481703e8806517957619383de55684ea4008fea31a87fe03ea06680c92ba5628aea37f95aa3ec86b656647ff03e87fd202c97e2d09c7d201c0fa57080fa55d88063d78055201c0fa16595c2201997256f480703e9f111ffdf2e56f465b4cd9575165c0fa19344ef4cd805503ec7fe560958603e87fe5608f5287d957d03ec7fe03e84b7196957d03ec7fe56095861ff80fa65893dd03ec80603e87fe16595424739e4e44887fe56084ea2d78f5a7a0805626184b655b8d3637084ee37444b726a899a263933e559956a4c584b5165e14687540fb1ff958203e87fe165958265c9585201d5521ffc7fe20190d287d8815201cf621b584ea206857220787fe201859600d90d23dc880a015a1ee8518d3a3b2954e4738dd21648dc63fb9e4e2619f9e12a906e4489ec62e59e8229995b62b493f60ff959243788ae0b7481b20686d613a88061658f621ff87464348f72015a1461688d3a553827e371829212a869a089482708c8061207c8061658792206e1ca205cf62558480f0d38ddd201c7fe4348f7265c80551ffcf6e49d465b)))) (q (q (q (ReplayFast.packedGroup 6 0x93449f5f680490dbc36e172442b10a86da55689a6555449b04d8c0110adb026dd84a66ac4223088842a12b84be6f4442b72d84a6710436f142836e12c849e7d19a950dbdaea1299f466a6424312684b26f34217306892e0db404b0129576012842a516958203e8002090804a2d795863b88e1234ea14655495421d791ce1e985a21649e4e55a91222978b7a55b8216559442b01295825618f5265c957d090c04a10a84b651693ce09044b7012957612d804a55d842a00d859e55b89ee011a1c1167c04a176859e55a45db0588429167c04a55d95825618e5e03e80023bc842a00d898e1679572722883e4f786827a0878a4488e12793a06e554459f03e80023ba804a55d958610a85061678d3a44d9565174cfa6371442b012933d0dec576130404b0de80490eccb722cb86b603081e2825805e17c404b0129f690ded0d2012c37a0129f4d0dec04a570804a87d80fa1b29559086c76a1d39561012cf6201299726e441a309881a1012cf62012417f15282dd012d46201295a66e48d3600d880a2c195925588ad205f934a01189de5678afe448885e793902a553404771f8b4234d8dc2011897105fdc7e2d08d3627ba1b6370804701183b1012c04a5679b9234e80fa87d95621818591012cb5a263821a05f934a3db804a57493f687ba1f67a08eb6558842a448421b086837a8649562454954d171c80200044cf3b284cd126c49e126415305484d516ecbb60ba45772f38575014c05214045a711287e50fec3fa14040d30f380d10eacb720ea459710585010f5c3d637b8479001c35200140a305a80a10ecc3b21cc457b1b7856115dcbc62ec859a42241c33419b2266481c264240d304b80d2018402f00b873d11dcdd611d8dc515cce121dc45132568301143c71a1ef421b79391223fc90ee0868a6246c44ef3d69489133cb8e78794e9120c6ce3a940b70a880b511fcdf63b6446b3a68a4238d440b57e840a57b422b03e874608a42ef0bb9ab10abc5da0ab9a2e1839a390abc60a43042930ab829104fc13e62099f1104ca863ea8e9d103c9b65a943ff21f8abe03684590facb5650696b2272838107dc0fa1d18e162d981f50e0de8244c85a50dbcdee38c43371be87e10bdca8a2ab82f50b9c2e608383b5089c0361438f120899dd10bbd9e61829b410b6df923a6916d0b5c1f20ed42d339c86950abc2ae70f861270142af18e860a74b42936919a0a1839a850a0d8da3ca41fb07e9c46702861268341fb07e9d3a1829a89094c4964768f5a506424734f9101076c1da5bf41fb183863a69241e72cea1de1d041db03e963650495ee1df96e1071c1c64d889c60dc41c727089be4d9419f0b483b5065c19e06541b3008861d061c41205dd812600860a60b416f60698061829831013dbbe67d86126ed402305d804e1b584ea05b81c6008818505dc16e07181b205d804e1b5802203e84ea58284825008f4a2be962601f8d3a87b85a20b6a1d905bc16e071c1da07981c605d80fa1ac804e1e4905608d8f7212081b207e8036851840e5eb41fb07981c603e804e120904e19441e764d81d9071c1764768f4a851928906ccf6205dc1c60798e6601380fa00d81fa06c848249f81764d141b307e837206c91bd07ec1b201380fa07e824612090d685181e5091c1e6851865107ec1c62baa032079c1b2071804e1b5802203e93fe120960613a818701f81864a841b307186ce0718afa77281b264d81c70718f5600896160faa1461dc41db0558771071c7720089612055e14602e404f05581c60f787720139936071c16e06c996201341b300892a105bc02205b85c6585416f0088f623db9621055c16e013996206c81563db969506ccf62055416f055816e3d8969d05bcf4a055d6860558f325a2415700895de01399625119681013c02203e804e055940a57782765a18f5651996824139671055cf623db8f4a013802203e940e57891a25a7969639c9e4280c92ba2ba8dfe2e79675013c022055816e3db8f6201392a24138771013c3de01f804e588416f055802205b83de585807e01385c505bc0224a88772413815703e81b205b83de05587a23cc86521dc942e2e78dfe4ae41b30088f7206c82520088e124a841b30088f4a3d881b23db80fa0f7943a1ac955e37f92ba5f841b358283de5ee416f00880fa4ff960609d9466585415703e94325e9827651997d1044defe3078751013cb720c781c6081402307681b205b81123db804e008820603e8f625a5940e3978ada5998b262d0818659d8b56310823e8818fda3f78dfe31a912a3568a3a7a08822852898605541db05b81123db804e00882063d899625a541b305b81120088206468416f044804e00880fa1a7827e1e6874616c830e40a825e0a48fea3fb8ff23dc907e41b90ee1bc9df219a8b0a3ad8e4629d8e525998f1233e8d565e2894a7058951044c04e03e869e09f879a1d181b216c830e044816e097829247393aa15f8fea0dc907e87b8eb61bc416f04481b203e816e0768372) (ReplayFast.packedGroup 6 0xc382760dd87a61b195f905ec9ca2a58b560e683a60eb817a7b1818e44a913a11c80ea3fd8fbe29a8da6278417f397937103dce5e0e68e9d02dd1ae0bd84ea1ad82fe0bd91ae13a98da3b18eb6397817e02d93723568e9e0be8a960d28f965b281be3e080fa03d81f905fd1ae028993678c8df201f81b258d96fe520823223987a674a40b708480b6309819902dc2fe3a682f602d835a81f40b70bf8e9a0bd91ae13a98da3ad8b3a3979a5a2e382fa006818e02d8a521b180fa0768df201f828e15f878e11385b272f40b703e8a1606f817e02d82a2076807e777828d05fc17e2af42ff0bd91ae13a98da3ad8e5e11b8a7e3ab86b60be834e0e642fb06c81925bf96e223981f50bdd1ae000865a0b682d25bf42db1d2828d0b1c28e1d280550a3d1a246940a30b182120288c2206640a30a384f202842d31d6884d070d63a033d70a1d68055028c28e0b182126368ec66968c8e46b870e03381de05a8ce245b96ca06384e64618a962be8f82028856a11640a3107855210f80a207042c70a398da3b19a5a00d82c50a3d1ae63687d200086ae6369a5a323858e0a342c734a867d0a9c61e554875e560429b5608f5a55d428f1d580cf3ca98da1ad87d20008f2a46b870e24898da3b18b426968c7e39784c610584e67f481622a58f820a384a614b866e0338f9e7cd84290a3c73a015428760e85b6604982612c983509bdc8612b9cd9073dbaa6e6991217a9ae1042c10a07341f338a8899022c08a1ed41bb06e99ea67198de21599e106ec1f209b86126b981ba645426f63e9ace2159b3d09adb4a67b86126ec425b2e293d5085d9de18e9b8d04ec4ea03e84320f483661c2813a81e8216014424b243811103dd21600d910a10b80f612d423323380f9079cb3e079422f26f840d07cdbae1849b45042c10a12889b106ec8566e741af0bd844a0be41a703e84f60d6834e10c413f03e835a04f419350480224f2410b04290c505fc77a5cb4057012805504ec4ea1c2880d04ac28202e410b042862a17d9cc1042da3a17e9a2d03cc3fa16540d73caa1f602e40cf12083b502cc32602e409300d80d63ca82fe0d88eca37a810a02480f22ad80ce30a83ca02c817d042c53e1519a5903cc0d63ca836237a8eca2ce82fe00d8e9a3a580923f98ab603384ea04b802602c816a18c807e69681b215282860b78e2e13640d700d8e9a3a58dd6371896215480d61b380f2116812e07a91c222d9fee3f4863103ccdc615580d63498d3200d8c2a1ee83d603c81a606b83e204280a20a540f337f804a0359f5e3758dc615585461b186ce30a87ba34c8d260f5801238a86520b584f6000872e1b685da026859e2e7864d035cdc6154809609b40933a68e963ca82fe0d88dea29680d602c86ce02440b300d8672355a1ea3f984ea0d3812e006816a0e881b9024ce963a68f2a0d88a5a0358b4a2c9800a0bf803605e869a37f812a696807e59e878a1f7854a08c828e0dc810212580562b6a1625578fee43f8fde0b180e2116809e10e805e018400b0d6803608b813a0028e361b4826a0968e721f5841a1a380921b2855e15682a63558192801409308b800a1b48e3609a841a04d829900ac1f203c400b1b1a1f63a58e7a04e822e11a835a00d80920d1833a0d786a60e882d201786b600684fa0db82da0ec802a112842e29481be0029b226e99ba202c9add00ac6c62e38fe600a845a14e833100ac43e0b380c27ff888677e802a04699926c89ab26e89ade36982490ecd6f22838a160b381050dbc35a08b813a87d83460ce835e1a9803613382d20178e9611a8b8e87b8d3a7d78dd237a8c1a7d1a1e211e85f20ec83fd0b4c7ae0db413b166921611082d287d83ba3b284160d1914e04e42d308b86d238d826a1669216840841610d84420d68346126829b1f58e7200d829a1bb945108bc6ce08b429b0a682d1142c59a17444db0a383ed0d8d4ea15598d908bce3608b90dd0d5cc8a140875203e84da1c28c220d5836204f425f2aa86b904ec35a300921501bd36e4d393621bc850a1a8806e4cc825e3d4813a4d4936a1608e5e475818e773883e1118d1d01bc5821b59352583806d1b5d34e1bc850a4db93621b58f521df875a4da935e2ba858239791d6063800220fa1da13a850238a85a23478dc51c9e1e611e46f31bc936a65885811bcce7a01b46eb0da9f7e0c6468f0c4868d1b2c7ca84940770d49efe3bb80751aedfd21dc410f04397191abc04a1a7c762187469727389aa270832e1ab95ae00346935b389ce7be46771be84e919bc7de3c78f1614b975519acbba83b43cb0f28c2a06641cb5bb9642072948917fcd8a35c85fd193d6325909f0a576461f1db9fa1045c11668f45871108ead0a3cf7636985850a1c28e0a1928201845db17685cb1d985c9181c6065ac875a58a46071d9874a59545db50693c64fe825e50145cb1d2940d167d45651c450b4c887264ca40bf02f806112fcc2a2b140b302c8cad12dcb6e1f7855d129c2723689bd5093c1e2)) (q (ReplayFast.packedGroup 6 0x3d8c1a388856e0218f2a09382e903dc01e11380e9024c1de41c8e21005c0261dc834e009801e03e817a226809203d82060058126194823e1b1829903dc01e113834e039889a02fc026013812a3a299c1005c01e0c480be0e783964b2801502fc502009803602f8296155823903cc026007867a0cd40e70098771024c44e007402702480e600985a202e40270d680e6140809200780f208183660d3834205a86b6017815602e80361b48026830806203f9cd103cc01a039c182024c04e03d80e62038091039c09213a8b8e0398e1203c40e7397809202887d253a84120c78b8e3a780e60d98fca33d813271f8301024c50203d835a0d383420d9805e1ad801a081801e02881860468d5653a8ec604b80ee024813d04bcd5653a8b4201c8869046c4ce03d80a22e3801e03e88ee2d38ec63c280ee3718a0e04682ed041c7d602840f748587d20ee40272e3803617787762ee8bc62f48df61898315007c0263a8801e1408149009c01e006801e009850203d815202e8e361688aee4378b72375846619a891a07840f7007802614080ba38d85a2375846610988ba0d6845101cc59a7d740270079216009404327189c20dc402782283420d980262cd8b3a0574027007816a006820605e80421008026848870229140430d0835a0d986b600da09601c8e2e5b5852611e84ce0b0402700785020d08366057805e1ad816a006820605e803610081a623b967a77880263998042041812211d80f61a2845903ac04e203401f007835a0d38139007c01e0d3835a013862203e401f00780ba3ca84e60df401f13a803616a8dbe36d817630683e613081ba1dca08a199877205e81263ea831e00d80fa01483fa04b8b7653b82ba01686520cb80ea076801e85a9a5d076c0fa03a869226889ce1ac972a5df41bb3068b8e0fe822505dcdb613a8ea21dc993a1be80fa0d68b15005c28a005412f0fe8c1a05d40bf020812e02f41777e581ba462416f03d80b9008c07e03e81b2076816e3d6802205181c905bc1b20fb404f01384d5054c26205e8e35013c4ea1bf804e145993a14c412b03e817a194823e049d0ce4ac9289013c12601384e9049c35a049834e1c3906a81d81260d3906a0618151049c12a04986fe04d850e0a08e3504ac12641a813614380fa13a84020c7834e1c2812a3888faa05b8eed04ac13614384ea1c2834e0d9831e41a80fa3718dd614e845a02081fe1ec890a81d81762d3412704a835a287906a04d850e03e84ea0c783660d3870a09781267f58e2a05b831e14380360928509049c4ea1bf8125097cc1a38b866a3718dd63f2890a144412b04d850e13a86fe04a41bb00d80722ba8725013c2c63a881ba1b1804d06ec2c61c2871a37e8206097834e06e425f00d8c8a308858e22a82c906ec2c6081870a0f185a603e8ea210b835a06e826908ecdc63ca414b11786aa02e404f01382c5049c03604980b9013c6fe03d870a1c68dfa00d88aa013848e0b2404f1bf91ae03d817a1c687161c280fa013859a0d68dc6374889a0a482ae33586521fe835643382fa08f8e9e0978a9e2d3814a23589e60bd832d013cbee1bf80f616686fe151853a03d8d5e46b82a205e8e7a1c280fa0d6889a0a482ae01386521fe865e433823e693823a65d42fb12280fa1bf91ae226865205e870a0ab82921fe90ce08f80f61c687162bc8fca0cb88d60bd8d3e0c08cd614742f73718dd23288cd626181ee00342cb3e986be7e184790b1c57202e42c31408a1e00d8f2a1dc84462ba8b7208182c23a7889a2aa85a20cf8dd63719e1e1018eda3b0894604c85110b0c7721408f2a00d844638b86610a8d2a2102429b02687e2677405701582770a68f721964243560971a50696b25b696ee57e8b8203a8ae22188a1a0b042170909be9080c7621db96da5b084ca5ac41fb1d8876e5bb41f714d8c2a3a841bf01785f21ba419b3068c8a131418706180f9008c022506404f013819a18e860a715419b687860e685417f0859aa905ed95e0d686ce0d3950103dc0a23ca40b75b696c25bf82ca5ac4023008921e06440a33979ee2028837246b80b605f90fe03d963a5c2817a0c18df201f805616c9e323859d2e1e9948505ec0a203d970a46b963a0dc80b605f90fe1258ea201586c61df807d03dc0a246b80f606c817903dc0a246b80f605ec2c600040f702d834e03d40b70849a5a19c80a20dc90fe37f80a20dc91ae01580b60b68f6200084ea06c86b678c84624768392489919a27090264ed40b702880566368dfe3ad8e5e46b963a5c281c200084ea1ad846202d948665783722d58a1a125882e07d922643c88f677b40b75c2837278c849620b877e31a95ea44990265cc818d028da5a084817a19c80b643f817a02881be0668d9636889d636b9cfe6ea820206341bf02d8f5a3dc90fe06f96b21b3870106fc17a02d8e5e272995e066cdfe3dc8f5a50692260a6417b46b80b63dc8f5a59098da2d28e5e05f90fe3a88d5a3a7869a5ac8afa272941a05e948a) (ReplayFast.packedGroup 6 0x11880ce3838991000c0d6025816e1e2846204281165bf941a2d680d659080020629489000c05604584625bf8b5a042941a3ca80ba0548b8e05b82121f6831201f802a000a1e600e400300a8f2a05b87da01f8312015846204596fe2d6810a50681522e380ba084800200583ae352803900ac05604580d65908f2a05b87da01f85b204281465bf80ce02e815245b94ea2d08ec6177812a000801600a83ae44f412b7448d66745403b7a0912a3f78ada0e082be43f823600e411703580ce055801d025c09600740173ca80ba054916e397801e00594ea7738ec63aba0323e0807e01582da03384860b48586590814a16c9d31005cf2a02e815245b8016058812a48580d9025c2da01540173ca816e3c280ba054916e3978b8e08485860458162025812e005815e6338d5600140170d49cf662c8016546800604c801a25986320ed412f3ca80ba054916e04b4163150816d04bdba60579b21045c0ba04286ce045812e732415f0458d9a03341533ca846205783de01f805602e8aea2bc8afa2b0801e05493461d9816208f82be3f68c6a0a7973e3dc8811058d1da50b415f01580ba2ba8af200782da07082d2181832205696fd054c0ba2ba8af22be8ac205480cd042c0ce00780d604281570b48275042c0d63ca816e042832203384625bf89be05596420c396fe02e816e1e2837609f993601f410b03580ce05b878a11880ba3ca821200780560a982d20429c8a098947e5bf9642522818e07181f22d6830e06885de7f3807e09f867244194ea5b68b422d2886a095816a06a40cf03380d658e40cf033801d056c50618d86e1000c0ba0008e9a05690fe00780ba1118e2e2878e5e2e380362dc81621d882da1ad8ece773831e057416300d8b7202e8e2e287801e03582a605381623978b8e0148721058c67202e415f13385be5ba415b02e86ce0008b5637f869a0948a2e05b878a00781d201f87c221182da07082d207241571f79489054c3220548f5a7c29411054c3ea5bf400302e8d5a397937200780021ad801a118818e285805603582da18183f60c84017005826d053c01606f414b00585fd04fc016127413b005873504bc016171412b005822100bc01600b411b005832901ac01601a411700585ed042c0160ea41070058521040c0160e340ff005827103ec01642c40f7005984903cc0161ea40ef005901103ac01617840e70059f35037c01612440db0058fe5034c0160da40bf005872d02cc01604580220aa40af21d8171024c2960f380d2173407b005807a1469a6901ec07a6828602701407b18b9f65014c87e2af80da313404f34e859a37340231e580223068c8a066875224889160138d32374404f005834604d87961ca828500fcdb24888a05009c01608540230d18021000c01600080d60a98016000874e0a340230059035007c002005c01e3ca801e009803e05e80a21e2820601381b201494825bf96363ae807a024802201f823208a905e0054093041803d01ec01e013805200f817a06480a203e86a201e40530078026013820600f80a21e2805201ec7d601f405305e801e06c8052024807a03e864a1a885b200880167a99059024c01e06c84ee040407b00794f5014c01e874404f00f87de028401700583da03e8746190863e37f85c100fc01e02e402702c801f0059f4600584f6014801e013834e00f807a0078026375814e07a80921b493e213a40930059f162ee842e025844a007906a01380364b288aa037868603b855901ec35a0d983420d380520059f162ed802610b80960078dd6112803606ba0c61b090e201e814e27b81ea18596ea82f86861c4878501ec34e007804e00f4053009801610b844a23c834e00583c6013807a0734027009801641a83f1009c01e005906a01380fa2e387d20d6810a7c583423758dc62ed8d360d984ea0f786fa079924e5ba401f1668f2a005859a13887d20ee80b9005c0fe005801a013880e005815a0d981620d6802600781de1dc805202b83c23a6809227f8a4d02bc02600587720d9801a0d3835a2b980bd014c34e04f802600581621dc81de006856e05683660d6801e014a1e23a68aa63898a4d005c0e605e834e0d6802603e80ea14082063ca812603d83420d986b6017818600582c211d86523df823e6018b4d005c0e605e801603a802614080f61ad800e04982060d3835a007869a03e8746226811a19485ae03c8ace08f8b6205f99ee67386463b987fa02b401703a80f6017816a0d3801600d83be179854a11640f700980f603ac4ea03a812a0d3802601380360c78f2a03f803e81e8b763338cd6245857618640eb0098f2a16680e904ac0fe0d3804e03a86760468faa13a831e1c18265046c34e04f40ff009853103dc5a23ca40170d680261dc801e005817a37f80e2009869a03e80f61ad82c2049800e194823e0ad916503dc01e113834e0138dde03d801e11383420d9834e005804e00d8c1a245892e13a85ba38c8bc681e861903dc01e11383660058e9a0098036))) (q (ReplayFast.packedGroup 6 0x3848005002c0160008d3a384801e1f78a2a1c7800e0048001001e1460018002012800a006971252295fa3929641006c00a000804a007875a58d8f5258f400b0058002002804a007874a1d980020068f6e3849695006c74a1d98d5e51040170018771004c4aa371400f0a9869e0864007000801200d801634c800a00886c61b3802619f84464c5802e023844a10f84aa0ac8d3e349859a012800e006805e0d183b60c08b9200a8656001847e04f400f33e80361378082006805e003855602a9fed003c44600d855a17984d21f880de1758dee1b98af2003402f009931636c8d3e33e804a7c088c6003c1260a8800e194832e08f9f0a1b88045009c02e7d1859a012845a007854e154853a1db87621a7806a02f80263b4820a043402f36c808a012801e1d8876e0388cfa16680361a796fe0c7802e06587c601b869603f854604d8082162402f049801e1db87625bf8ada0a8971a393827a522810e1fc8a3e3f58b12222401300886c60058d3e16680363758012036853a1518136150845a020803a00b82e612e801d00bc1fe0028d5e1ad86de0268a060b988866b69aaa52b9b89004c59a37580360058d2634f801200b910a1af80323a7402f00488aa008844a1668dd600586ce1b18d3e002804a0f19db600787ce1db876207e941a090823e16089fa080401341a80160048e2a37a8d2634c8c2a0f5802212f8e9a112859a3758d3e00d816a006805e1ad8a06029887278d88ca0c6802e2a9835e5ba403b0c4858900bc31a2094023005859a008802e115853a036402f0058d3200d8ea2008802e14a859a3758d3e07d80332bc801a1ad8a0500bcea2166906a3f880d9008c0360058d323498ea2166804a139805a00b83d6008906a02c40231669f460068425005c59a3718016008802f01984e600d8afa047995e14d8e5a43786f67f84023005859a3718dd23a880367d18466115808207f80c6291831a2e6805a2aa8e5a3208c86251a1e1005c59a3748dc6002804a00d86c61b380220058a8e2ba8af23a69f8600b859219f80322c88b2637e9f46006816a0d78352281898206d81aa175809a1f8817d00cc0361668dc637486c61b380220058a8e7e1800a2a18a8a2ba8af200b867e12a80320c786de00a80de17580fa006819d00cc59a371800a37486c61b380220058aea2bc802e006859a3718dd21b186ce00880162bc8aea0028e9a2a3802e1648986328804a2819f4600c89822358126194823e00f403306d82d604180e500bc922012801e0038126194832e1db876208f86e25bf4023261800a01280362a78aaa3968e623a582f21bd801e00381260a8869e1db87625bf8ada2d6831e0e086522dc811276d40171b386c61668dc600280363a79fd237f801600887820ac802a848803a00b859a3748592371878200c83122e48b4e2d4869a012812619481d20a840330c48b922c896ea2c883122e48036017895618c8abe00c838a03e402f3a7859a3719fd200580221e0800a00d802a84882b2137802d00fc00e19481ee0cb402f0c48b92166855e091816a01d809100ac7c61b7837a04640230c4859a3748dc6248802a1d487c6040401716686ce005802e3718e9e0089fd237482b200a831e248856e1d4a1e216e8c8a2dc843a03d824900bc16a1668dc63a786ce005803a8788bc67f4918a0ac85921b18dd2002804a00da19e00f842e10784de166801a00b809a1f8807a1599e8a096a00500fc6c6166800a00d803e0b8855e13480de1f8403f1b386c6166804a116803e2c680c20b980ee0b38abe03288b627b812100fc59a00f8042030403f1e0859a010803e46a89ee7ff403f032803d010c0f204e870e157403f0c598ad00ec59a37187821649fd237480362dc844611e82ca02b887e1088ab62a9886e053831600e845a08390fa467816500ecb7200d809e0b8831a018814215840171668dc67f48e9e374800a00d8b262ce8b2e37a8c82878847a3b682ca01480ae108886e0059ffe116843a1648a05005c59a0e180ea02182d615e400b397801616699623a78eae3e18d3a87b800a3748b262d281d6034402b1ab801d005c016012803a010802a0058af22be8aea012803e33e80461d9801d011d7665cf942e5e8821e5df403f00a80160128b0600f404300a80160129c7e3b3803f0078766859402b0058af22ba804a87b8ece00a803b00787621ad402b012801e1d9874a59d86061d9874a056965d005e1f600582a60074017006802a00593160134017006801600ac0362bc8a8e397807212a931684e8db21e0868213f82de2d0854a00f40172ba85a28518af20128a8e2b08afa028801600d80460078dd233e80b61d6864e50140171e2801e18187661d285ca00596765a18b561b8965e7b092ce59a935645e89aa51e83821f695e1005c7661d2967608f85c9000c0ba0008f2a00780561d8a1f618740031ad80ba1188002010818e005802a033830a08b402b015801e1d88019005c0563ca80ba007801687d82d9005c002) (ReplayFast.packedGroup 1 0x2166800a0058002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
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
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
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
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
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
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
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
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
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
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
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
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  intro h16 h64 h70 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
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
  have good : Claims4 f s27508 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z956,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z956,Z956⟩,⟨(R u64 Z1638 64),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 41 5 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u70 Z1141 70),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1965 u6 6),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2793,(R (zp false [23,51,54] [] 0 0 (by decide)) u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u70 Z393 70),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1313,(zp true [26,38,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R Z2096 u112 112),(zp false [9,17,27] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨Z616,(zp true [55,59] [32] 0 1 (by decide)),Z616,Z616⟩,⟨Z1495,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),Z1495,Z1495⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1026 84),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1769,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1769,Z1769⟩,⟨bk49.2.1.1.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u87 Z1189 87),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2017,(zp false [3,27,39] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2827,(zp false [24,53,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1329,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1329,Z1329⟩,⟨Z2197,(zp false [9,24,29] [] 0 0 (by decide)),Z2197,Z2197⟩,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1518,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1518,Z1518⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 28 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R Z1068 u23 23),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1833,(zp false [20,29] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z315,(zb 54 2 (by decide)),Z315,Z315⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2048,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,⟨(R u64 Z2849 64),(zp false [29,33,54] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1389,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1389,Z1389⟩,⟨(R u43 Z2225 43),(zp false [9,29,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z750,(zp true [7,35,55] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u78 Z1553 78),(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u70 Z1124 70),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1885,(zp false [29,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2756,(zp false [23,24,57] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z359,(m.conC 7 (by decide)),Z359,Z359⟩,⟨Z1276,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1276,Z1276⟩,⟨Z2064,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2064,Z2064⟩,(R (R (zl 55 1 [54,53,51,63,39] (by decide)) u116 116) u128 128)⟩,⟨⟨Z589,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z589,Z589⟩,⟨(R u84 Z1447 84),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2242,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1611,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1611,Z1611⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z960 u20 20),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 42 5 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1177 87),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u70 Z1976 70),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2810 u23 23),(zp false [24,27,53] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z399,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z399,Z399⟩,⟨Z1317,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1317,Z1317⟩,⟨(R Z2100 u112 112),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1499,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1499,Z1499⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 24 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1036 84),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1780,(zp false [17,29] [40] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2636,(zp false [18,23,29] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 48 5 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1193 87),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2022,(zp false [3,29,53] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u87 Z2832 87),(zp false [27,29,53] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1362,(zp true [28,35,55] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2204,(zp false [9,24,53] [] 0 0 (by decide)),Z2204,Z2204⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1523,(zp true [35,59,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨Z2329,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 29 3 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1093,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1093,Z1093⟩,⟨Z1849,(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,24,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z329 87),(zb 56 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1231 87),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2052,Z2052⟩,⟨Z2853,(zp false [29,39,54] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1411,(zp true [28,55,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z767,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z767,Z767⟩,⟨Z1575,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1128,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨(R Z1889 u116 116),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2764,(zp false [23,29,30] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 62 2 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1296,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),Z1296,Z1296⟩,⟨Z2068,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2068,Z2068⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u116 116) u128 128)⟩,⟨⟨Z597,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z597,Z597⟩,⟨(R (R Z1462 u90 90) u96 96),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1615 87),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 18 5 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u87 (R u84 Z969 84) 87),(zp true [11,35,62] [] 0 0 (by decide)),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1731,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z189,(zb 47 0 (by decide)),Z189,Z189⟩,⟨(R u87 Z1181 87),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1985 70),(zp false [3,18,29] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2816,(zp false [24,29,57] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1321,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,20,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1506,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1506,Z1506⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 25 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2652 u20 20),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 51 4 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1197 87),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,(zp false [3,33,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2841,(zp false [29,30,33] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1377,(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),Z1377,Z1377⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,27,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1530,Z1530⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u116 116),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1099,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1099,Z1099⟩,⟨Z1853,(zp false [23,29] [40] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2734,(zp false [20,29,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z336 87),(zb 57 4 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u84 Z1240 84),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2056,(zp false [6,23,29] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 Z2857 64),(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1416,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1416,Z1416⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u116 116) u128 128)⟩,⟨⟨Z775,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z775,Z775⟩,⟨Z1582,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u116 116),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 38 0 (by decide)),Z141,Z141⟩,⟨Z1132,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1132,Z1132⟩,⟨bk109.1.1.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2781 u126 126),(zp false [23,29,53] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u70 Z381 70),(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1304 u90 90),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2079,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,bk49.2.2.2.1.1⟩,⟨⟨Z607,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z607,Z607⟩,⟨Z1471,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u64 (zu 61 0 [60,63,29] (by decide)) 64)⟩,⟨⟨(R Z905 u20 20),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1621 u96 96),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1018 84),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1754,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1754,Z1754⟩,⟨(R Z2574 u116 116),(zp false [17,29,54] [] 0 0 (by decide)),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 47 4 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u87 Z1185 87),(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1989 70),(zp false [3,23,29] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u87 Z2820 87),(R (zp false [24,39,51] [] 0 0 (by decide)) u116 116),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),Z455,Z455⟩,⟨Z1325,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1325,Z1325⟩,⟨Z2175,(zp false [9,23,27] [] 0 0 (by decide)),Z2175,Z2175⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u126 126)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1514,(zp true [35,38,62] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.1.2,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1063 u23 23),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk107.1.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 53 2 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1201,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1201,Z1201⟩,⟨Z2043,(zp false [3,39,57] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u64 Z2845 64),(zp false [29,30,57] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z512,Z512⟩,⟨Z1383,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1383,Z1383⟩,⟨bk43.1.2.2.1.1,(zp false [9,29,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1540 u14 14),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 11 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1106,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1106,Z1106⟩,⟨Z1867,(zp false [23,39] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨Z2750,(zp false [20,29,57] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z345 87),(m.conC 8 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1255,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z2060,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),Z2060,Z2060⟩,⟨Z2869,(R (zp false [39,51,53] [] 0 0 (by decide)) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z579,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z579,Z579⟩,⟨Z1425,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1425,Z1425⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u116 116) u128 128)⟩,⟨⟨(R u78 Z814 78),(zp true [7,55,59] [] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1591,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 41 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u70 Z1137 70),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1943,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R (zp false [23,39,51] [] 0 0 (by decide)) u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z388,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z388,Z388⟩,⟨Z1309,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1309,Z1309⟩,⟨Z2087,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2087,Z2087⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z612,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z612,Z612⟩,⟨Z1489,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1489,Z1489⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩,⟨⟨(R u84 Z922 84),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1630,(zp false [3,39] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u116 116),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R (R Z957 u20 20) u23 23),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u64 Z1640 64),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z178,(zb 42 0 (by decide)),Z178,Z178⟩,⟨Z1143,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1143,Z1143⟩,⟨(R Z1967 u6 6),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2795,(zp false [23,53,54] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u70 Z394 70),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1314,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1314,Z1314⟩,⟨(R Z2097 u112 112),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨Z617,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z617,Z617⟩,⟨Z1496,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z1496,Z1496⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 23 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1027 84),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1772,(zp false [17,20] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1190 87),(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2018,(zp false [3,29,33] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(zp false [27,29,30] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z481 u14 14),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1330,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1330,Z1330⟩,⟨Z2201,(zp false [9,24,30] [] 0 0 (by decide)),Z2201,Z2201⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1519,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [15,24,51] [] 0 0 (by decide)) u16 16) u116 116),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1070 87),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1837,(zp false [20,30] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z318,(m.conC 3 (by decide)),Z318,Z318⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2049,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,⟨Z2850,(zp false [29,33,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1392,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1392,Z1392⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z755,(zp true [7,37,38] [] 0 0 (by decide)),Z755,Z755⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(zp true [38,55,59] [] 0 0 (by decide)),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1125,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1125,Z1125⟩,⟨(R Z1886 u116 116),(zp false [29,53] [46] 0 0 (by decide)),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2757,(zp false [23,27,29] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z360,(zb 61 4 (by decide)),Z360,Z360⟩,⟨Z1278,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z1278,Z1278⟩,⟨Z2065,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2065,Z2065⟩,(R (R (zl 55 1 [54,53,51,63,23] (by decide)) u116 116) u128 128)⟩,⟨⟨(R Z590 u16 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1448 84),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1612 87),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z962 u23 23),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z185,(zb 44 0 (by decide)),Z185,Z185⟩,⟨(R u87 Z1178 87),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u70 Z1979 70),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2811 u23 23),(zp false [24,27,54] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z404,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z404,Z404⟩,⟨Z1318,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1318,Z1318⟩,⟨(R Z2101 u112 112),(zp false [9,18,24] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [59,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1500,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 24 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R u84 Z1037 84) u116 116),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1781,(zp false [17,29] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨Z2649,(zp false [18,24,57] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 51 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1194 87),(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2023,(zp false [3,29,54] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R u87 Z2833 87),(zp false [27,29,54] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z489,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z489,Z489⟩,⟨Z1365,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1365,Z1365⟩,⟨Z2205,(zp false [9,24,57] [] 0 0 (by decide)),Z2205,Z2205⟩,(zl 58 0 [59,56,62,50,26] (by decide))⟩,⟨⟨(R u78 Z713 78),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1524,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1524,Z1524⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 30 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1095,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1095,Z1095⟩,⟨Z1850,(zp false [20,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z331,(zb 57 0 (by decide)),Z331,Z331⟩,⟨(R u87 (R u84 Z1233 84) 87),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2053,(zp false [6,17,29] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u64 Z2854 64),(zp false [29,39,57] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1412,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 59 1 [58,57,27] (by decide))⟩,⟨⟨Z772,(zp true [7,38,55] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1576,(zp true [38,59,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R Z2457 u16 16),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u70 Z1129 70),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1890,(zp false [3,6,29] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2772,(zp false [23,29,33] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1299,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1299,Z1299⟩,⟨Z2069,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2069,Z2069⟩,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u116 116) u128 128)⟩,⟨⟨Z599,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z599,Z599⟩,⟨Z1466,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1616 87),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,20,51] [] 0 0 (by decide)) u116 116),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),(zp true [11,38,62] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1742,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z194,(zb 47 1 (by decide)),Z194,Z194⟩,⟨(R u87 Z1182 87),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1986,(zp false [3,18,39] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u87 Z2817 87),(zp false [24,30,39] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1322,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,20,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1507,(zp true [35,37,55] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u116 116),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩,⟨⟨⟨Z35,(zb 26 0 (by decide)),Z35,Z35⟩,⟨(R (R u84 Z1041 84) u116 116),(zp true [14,26,28] [] 0 0 (by decide)),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨bk43.1.2.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨(R Z2653 u20 20),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u70 Z289 70),(zb 51 5 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1198 87),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2034,(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),Z2034,Z2034⟩,⟨(R u64 Z2842 64),(zp false [29,30,39] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z500,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),Z500,Z500⟩,⟨Z1378,(zp true [28,38,55] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk43.2.1.1.1.1,(zp false [9,27,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1532,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1532,Z1532⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1100,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨Z1856,(zp false [23,29] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2744,(zp false [20,29,39] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨(R u87 Z340 87),(zb 57 5 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1243,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1243,Z1243⟩,⟨Z2057,(zp false [6,27,29] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R u64 Z2858 64),(zp false [29,53,54] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1417,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1417,Z1417⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨Z776,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z776,Z776⟩,⟨Z1584,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 38 1 (by decide)),Z148,Z148⟩,⟨(R u70 Z1133 70),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨bk109.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2782 u126 126),(zp false [23,29,54] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u70 Z382 70),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1305 u90 90),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2081,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2081,Z2081⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨Z608,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z608,Z608⟩,⟨Z1477,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨(R Z906 u20 20),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1626,(zp false [3,20] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z1020 84),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(m.conC 10 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u87 Z1186 87),(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1990,(zp false [3,23,39] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2821,(zp false [24,39,53] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z459,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),Z459,Z459⟩,⟨Z1326,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1326,Z1326⟩,⟨Z2176,(zp false [9,23,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1515,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1515,Z1515⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 27 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1064 u23 23),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z296 70),(zb 53 5 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1215,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1215,Z1215⟩,⟨Z2044,(zp false [6,9,24] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2846,(zp false [29,33,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1385,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,29,51] [] 0 0 (by decide)) u116 116),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z747 u16 16),(zp true [7,35,37] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1541,(zp true [38,41,62] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1108,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨Z1870,(zp false [23,53] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨Z2753,(zp false [20,39,53] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨(R u87 Z346 87),(m.conC 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1258,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1258,Z1258⟩,⟨Z2061,(zp false [6,29,53] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2870,(R (zp false [39,51,54] [] 0 0 (by decide)) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1429,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1429,Z1429⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R Z1594 u23 23),(zp true [41,59,62] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 41 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u70 Z1138 70),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1946,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1946,Z1946⟩,⟨(R Z2786 u126 126),(zp false [23,39,53] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u70 Z390 70),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1310,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1310,Z1310⟩,⟨Z2088,(zp false [9,17,18] [] 0 0 (by decide)),Z2088,Z2088⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z613,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z613,Z613⟩,⟨Z1490,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1490,Z1490⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u84 Z925 84),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u64 Z1632 64),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.1.1,(zp false [17,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R (R Z958 u20 20) u23 23),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u64 Z1643 64),(zp false [9,20] [40] 1 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 42 1 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1175 87),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1973 70),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2801,(zp false [24,27,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u70 Z395 70),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1315,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1315,Z1315⟩,⟨Z2098,(zp false [9,17,30] [] 0 0 (by decide)),Z2098,Z2098⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1497,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1497,Z1497⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 24 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z1029 84),(zp true [14,21,59] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1774,(zp false [17,20] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1191 87),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2020,(zp false [3,29,39] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2830,(zp false [27,29,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1360,(zp true [28,35,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2202,(zp false [9,24,39] [] 0 0 (by decide)),Z2202,Z2202⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u78 Z709 78),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1520,(zp true [35,55,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 29 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1082 87),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1840,(zp false [20,33] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u116 116),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 54 5 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1227 u20 20),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2050,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,⟨(R u64 Z2851 64),(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1397,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1397,Z1397⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z756,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z756,Z756⟩,⟨Z1572,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u116 116),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1126,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨(R Z1887 u116 116),(zp false [29,53] [46] 0 1 (by decide)),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2759,(zp false [23,27,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z363,(zb 62 0 (by decide)),Z363,Z363⟩,⟨Z1279,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z1279,Z1279⟩,⟨Z2066,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2066,Z2066⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u116 116)⟩,⟨⟨(R Z591 u16 16),(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1449,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1449,Z1449⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u87 Z1613 87),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 18 2 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u87 (R u84 Z967 84) 87),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 44 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1179 87),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u70 Z1982 70),(zp false [3,17,29] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2812 u23 23),(zp false [24,27,57] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z406,(zp true [14,62] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1319,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1319,Z1319⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,18,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1501,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1501,Z1501⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 25 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1782,(zp false [17,29] [46] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R Z2650 u20 20),(zp false [18,27,29] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 51 1 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1195 87),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2025,(zp false [3,29,57] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2834,(zp false [27,29,57] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z492 78),(zp true [26,62] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1367,(zp true [28,35,62] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨Z2206,(zp false [9,27,29] [] 0 0 (by decide)),Z2206,Z2206⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1526,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1526,Z1526⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u64 (zu 63 0 [61,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1096,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1096,Z1096⟩,⟨Z1851,(zp false [20,54] [40] 1 0 (by decide)),Z1851,Z1851⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,27,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z332 87),(zb 57 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2054,(zp false [6,18,29] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u64 Z2855 64),(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1413,(zp true [28,59,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 59 1 [57,43,27] (by decide))⟩,⟨⟨Z773,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z773,Z773⟩,⟨Z1578,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1130,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨bk45.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2773,(zp false [23,29,39] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1301 u90 90),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2076,Z2076⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z603,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z603,Z603⟩,⟨Z1467,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1467,Z1467⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z883,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z883,Z883⟩,⟨Z1617,(zp true [55,59,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1016 84),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1748,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1748,Z1748⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1183 87),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u70 Z1987 70),(zp false [3,20,29] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2818,(zp false [24,30,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1323,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,20,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1510,(zp true [35,38,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u64 (zu 63 0 [62,61,55] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1042,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2654 u20 20),(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 53 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1199 87),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2038,(zp false [3,39,53] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2843,(R (zp false [29,30,51] [] 0 0 (by decide)) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1381,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1381,Z1381⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u78 Z720 78),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1534,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1534,Z1534⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z88,(zb 31 3 (by decide)),Z88,Z88⟩,⟨Z1102,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1102,Z1102⟩,⟨Z1862,(zp false [23,29] [46] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2748,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z342 87),(m.conC 2 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u84 Z1246 84),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2058,(zp false [6,29,33] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2859,(zp false [29,53,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z559,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z559,Z559⟩,⟨Z1419,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u116 116)⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1585,(zp true [41,55,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u116 116),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 2 (by decide)),Z159,Z159⟩,⟨(R u70 Z1135 70),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2783,(zp false [23,29,57] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1306,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1306,Z1306⟩,⟨Z2082,(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z2082,Z2082⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z610,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z610,Z610⟩,⟨Z1487,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1487,Z1487⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨(R Z907 u20 20),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1627,(zp false [3,39] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨(R u113 Z2521 113),(zp false [17,23,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1021 84),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 47 5 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u87 Z1187 87),(zp true [21,59,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1996,(zp false [3,24,39] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u87 Z2822 87),(zp false [24,39,57] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z463,(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),Z463,Z463⟩,⟨Z1327,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),Z1327,Z1327⟩,⟨Z2177,(zp false [9,23,57] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1516,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1516,Z1516⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1065 u23 23),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z300,(zb 54 0 (by decide)),Z300,Z300⟩,⟨Z1216,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1216,Z1216⟩,⟨Z2046,(zp false [6,9,29] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2847,(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),Z2847,Z2847⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1387,(zp true [28,41,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [7,35,38] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1543 u14 14),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 33 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1110,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨Z1876,(R (zp false [29,51] [46] 0 1 (by decide)) u116 116),Z1876,Z1876⟩,⟨Z2754,(zp false [23,24,27] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z348,(m.conC 1 (by decide)),Z348,Z348⟩,⟨Z1261,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1261,Z1261⟩,⟨Z2062,(zp false [6,29,54] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2876,(zp false [39,53,54] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1435 u20 20),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,55,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1596 u23 23),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 41 3 (by decide)),Z172,Z172⟩,⟨Z1139,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z1955,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨Z2787,(zp false [23,39,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z391 70),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1311,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1311,Z1311⟩,⟨Z2091,(zp false [9,17,23] [] 0 0 (by decide)),Z2091,Z2091⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z614,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z614,Z614⟩,⟨Z1493,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1493,Z1493⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u64 Z1634 64),(zp false [6,20] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 17 5 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R (R Z959 u20 20) u23 23),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1646 u16 16),(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u84 Z183 84),(zb 42 2 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1176 87),(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z1975,Z1975⟩,⟨(R Z2809 u23 23),(zp false [24,27,39] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z397,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z397,Z397⟩,⟨Z1316,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨(R Z2099 u112 112),(zp false [9,17,39] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1498,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1498,Z1498⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 24 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1032 84),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1779,(zp false [17,23] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨(R Z2626 u116 116),(zp false [18,20,29] [] 0 0 (by decide)),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 48 4 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1192 87),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2021,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R (zp false [27,29,51] [] 0 0 (by decide)) u116 116),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1361,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1361,Z1361⟩,⟨Z2203,(R (zp false [9,24,51] [] 0 0 (by decide)) u116 116),Z2203,Z2203⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1521,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1521,Z1521⟩,⟨(R u109 Z2328 109),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (zu 63 0 [61,59,55] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1083 87),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1841,(zp false [20,39] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.2.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z328,(m.conC 9 (by decide)),Z328,Z328⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2051,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,⟨Z2852,(zp false [29,39,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1410,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1410,Z1410⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,53,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (zu 59 0 [63,51,43] (by decide)) 64)⟩,⟨⟨Z758,(zp true [7,37,55] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1573,(zp true [38,55,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u70 Z1127 70),(zp true [21,26,59] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1888 u116 116),(zp false [39,53] [40] 1 0 (by decide)),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2763,(zp false [23,27,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z372,(m.conC 6 (by decide)),Z372,Z372⟩,⟨Z1280,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1280,Z1280⟩,⟨Z2067,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2067,Z2067⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u128 128)⟩,⟨⟨Z593,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z593,Z593⟩,⟨(R u84 Z1459 84),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1614,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1614,Z1614⟩,⟨bk113.1.1.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 3 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u87 (R u84 Z968 84) 87),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z187 84),(m.conC 4 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1180 87),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1984 70),(zp false [3,17,39] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2815,(zp false [24,29,30] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1320,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,18,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(zp true [35,37,38] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 25 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1784,(zp false [17,29] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨(R Z2651 u20 20),(zp false [18,29,30] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 51 2 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1196 87),(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2029,(zp false [3,30,39] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2840,(zp false [27,53,57] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1528,(zp true [37,38,55] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u64 (zu 63 0 [61,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1097,(zp true [14,55,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1852,(zp false [20,57] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,27,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 57 3 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1237 87),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2055,(zp false [6,20,29] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2856,(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1414,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1414,Z1414⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116) u128 128)⟩,⟨⟨Z774,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z774,Z774⟩,⟨Z1579,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1579,Z1579⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 37 3 (by decide)),Z139,Z139⟩,⟨(R u70 Z1131 70),(zp true [21,28,59] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2776,(R (zp false [23,29,51] [] 0 0 (by decide)) u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1302 u90 90),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2078,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2078,Z2078⟩,bk49.2.2.2.1.2.1⟩,⟨⟨Z605,(zp true [41,62] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1468,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u64 (zu 61 0 [60,63,53] (by decide)) 64)⟩,⟨⟨(R Z904 u20 20),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u87 Z1618 87),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u84 Z1017 84),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1749,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1749,Z1749⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 47 3 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u87 Z1184 87),(zp true [21,55,59] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u70 Z1988 70),(zp false [3,20,39] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2819,(zp false [24,30,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1324,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1324,Z1324⟩,⟨Z2155,(zp false [9,23,24] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,11,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1513,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1513,Z1513⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1051,(zp true [14,26,62] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨bk107.1.1.2.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2681,(zp false [18,29,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 53 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1200 87),(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2041,(zp false [3,39,54] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2844,(zp false [29,30,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R Z509 u90 90),(zp true [28,59] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1382,(zp true [28,38,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z724,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z724,Z724⟩,⟨Z1537,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1537,Z1537⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1104,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1104,Z1104⟩,⟨Z1864,(zp false [23,29] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨Z2749,(zp false [20,29,53] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R u87 Z343 87),(zb 58 3 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1254,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1254,Z1254⟩,⟨Z2059,(zp false [6,29,39] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨(R u64 Z2860 64),(zp false [29,54,57] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z565,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z565,Z565⟩,⟨Z1423,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1423,Z1423⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u116 116) u128 128)⟩,⟨⟨(R u78 Z805 78),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1588,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 38 3 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1136,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1136,Z1136⟩,⟨Z1939,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1939,Z1939⟩,⟨(R Z2784 u126 126),(zp false [23,30,53] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z386,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),Z386,Z386⟩,⟨Z1308,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1308,Z1308⟩,⟨Z2085,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2085,Z2085⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z611,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z611,Z611⟩,⟨Z1488,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1488,Z1488⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨Z908,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z908,Z908⟩,⟨(R u64 Z1629 64),(zp false [3,39] [46] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,(zp false [17,23,39] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1023 84),(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1768,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1188 87),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,(zp false [3,27,29] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u87 Z2823 87),(zp false [24,53,54] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z475,(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),Z475,Z475⟩,⟨Z1328,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1328,Z1328⟩,⟨Z2178,(zp false [9,24,27] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1517,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1067,(zp true [14,28,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨bk107.1.2.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z309,(zb 54 1 (by decide)),Z309,Z309⟩,⟨Z1221,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),Z1221,Z1221⟩,⟨Z2047,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,⟨(R u64 Z2848 64),(zp false [29,33,53] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1388,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1388,Z1388⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,29,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1544 u14 14),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1113,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1113,Z1113⟩,⟨(R Z1884 u116 116),(zp false [29,53] [40] 0 0 (by decide)),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2755,(zp false [23,24,30] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨Z353,(zb 61 1 (by decide)),Z353,Z353⟩,⟨Z1275,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z1275,Z1275⟩,⟨Z2063,(zp false [6,29,57] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2882,(R (zp false [51,53,54] [] 0 0 (by decide)) u116 116),Z2882,Z2882⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1439 u20 20),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u107 Z2241 107),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1610,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 41 4 (by decide)),Z176,Z176⟩,⟨(R u70 Z1140 70),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1964,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨Z2790,(R (zp false [23,51,53] [] 0 0 (by decide)) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u70 Z392 70),(zp true [11,62] [32] 0 1 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1312,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1312,Z1312⟩,⟨Z2094,(zp false [9,17,24] [] 0 0 (by decide)),Z2094,Z2094⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z615,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z615,Z615⟩,⟨Z1494,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1494,Z1494⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z936,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1636,(zp false [6,29] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.1.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
