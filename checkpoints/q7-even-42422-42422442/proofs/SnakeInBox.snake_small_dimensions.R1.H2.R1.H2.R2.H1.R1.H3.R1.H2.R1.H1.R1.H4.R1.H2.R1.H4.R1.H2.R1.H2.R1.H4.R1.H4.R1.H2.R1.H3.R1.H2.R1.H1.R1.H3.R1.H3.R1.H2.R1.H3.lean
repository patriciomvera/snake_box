import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1071950180540858410) (lf 57349)) (node (lf 123708011454617) (lf 79167924437008) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592305) (lf 7822284265248361283614) (lf 4362592305) (lf 4362592305)) (node (lf 1099005867796758692) (lf 14161362986) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 92919001325701) (lf 878288798956634136) (lf 134151425392676) (lf 92919001325701)) (node (lf 1044931881915941000) (lf 9150485859658302554128) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1925323) (lf 7379517379178834346028) (lf 1925323) (lf 1925323)) (node (lf 15638077617) (lf 103363220307976) (lf 15638077617) (lf 15638077617))) (node (node (lf 26939175837705) (lf 92369915854888) (lf 8781505956480817807402) (lf 26939175837705)) (node (lf 34637770743823) (lf 7822284261949826400280) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762089264516544363790356) (lf 1117009263874179118) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089087) (lf 7010609501709550452748) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 113262784528442) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 1144014369366392860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 9372062987713613070400) (lf 1827019) (lf 1827019)) (node (lf 3309867) (lf 6493992585651732906004) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3342701) (lf 13959954512) (lf 1597587)) (node (lf 3020234789) (lf 9150296708473952649232) (lf 3020234789) (lf 3020234789)) (node (lf 55531042054213) (lf 774711498777133096) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 15570985064) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 1116982327987077144) (lf 96768163708966) (lf 11476770955)) (node (lf 33538393350187) (lf 900803493189877784) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028197556239) (lf 8265006130714777223212) (lf 61028197556239) (lf 61028197556239)) (node (lf 7852679253) (lf 6493920523659648335884) (lf 7852679253) (lf 7852679253))) (node (node (lf 97317584773263) (lf 878307491996762156) (lf 7231970450385677025328) (lf 97317584773263)) (node (lf 35737416605737) (lf 9372062965723380514840) (lf 35737416605737) (lf 35737416605737)) (node (lf 974871) (lf 9371810780636921724982) (lf 974871) (lf 974871)) (node (lf 3227907) (lf 846764700405825550) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394325) (lf 927848738507571264) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665770) (lf 1008916274136809500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 9372063005305799114848) (lf 1843423) (lf 1843423)) (node (lf 3506487) (lf 7674611227969055965204) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 6936723459416915230756) (lf 13221601413)) (node (lf 127005875314855) (lf 7822194185559232315408) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 8264961092519480180776) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 720657313366704136) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731940485) (lf 107215269134364) (lf 8560136018197622521894) (lf 9731940485)) (node (lf 59927477723173) (lf 8264898033328603856920) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523123217) (lf 9371954890327439704108) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130743) (lf 6493992581253686394892) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 13086703662) (lf 7010609522600271380530) (lf 7674638256168252833928)) (node (lf 864788446778294416) (lf 92362869375004) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798002143725928598) (lf 954868679756480570) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3440913) (lf 96766553096206) (lf 3440913) (lf 3440913))) (node (node (lf 10671579275) (lf 954876383787122766) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 14161133582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 130851816718356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 96768029491236) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 9371765723749927010320) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 9150539916047970631720) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639370194860933164) (lf 90169080578056) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113809185431687) (lf 878301993499017246) (lf 801734199408476202) (lf 113809185431687)) (node (lf 846773498580123788) (lf 1116976278525034520) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027399313) (lf 139646432919598) (lf 14027399313) (lf 14027399313)) (node (lf 136905708339416) (lf 96766418878476) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 954846693886673028) (lf 864791194952532022) (lf 134155988795496) (lf 954846693886673028)) (node (lf 7852154901) (lf 1144008871808172060) (lf 7852154901) (lf 7852154901)) (node (lf 15101272265) (lf 1144037459110920250) (lf 15101272265) (lf 15101272265)) (node (lf 3408159) (lf 846754802519474190) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282395) (lf 1144050655733727352) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 1008893184392413214) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 14161281132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342673) (lf 846766900637040676) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 936845490254381104) (lf 1138821)) (node (lf 1008911880453079192) (lf 900799095143366672) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 7822320294045380313118) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927719) (lf 14161412144) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 107212584632344) (lf 8560136017098110894116) (lf 110512261243017)) (node (lf 32438747488267) (lf 9150539902853831098384) (lf 32438747488267) (lf 32438747488267)) (node (lf 15772246155) (lf 9150404810258172526636) (lf 15772246155) (lf 15772246155)) (node (lf 15973613744) (lf 9127690248) (lf 15973613744) (lf 15973613744))) (node (node (lf 10035244958226898321416) (lf 878307491728326696) (lf 97868346441776) (lf 10035244958226898321416)) (node (lf 61027123585063) (lf 7822320290746845429784) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704470204565) (lf 1144050653250650158) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310388927) (lf 1098955282677858316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6715326495144419672198) (lf 123156241842234) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 116553870163996) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 9371900862525073948744) (lf 2056403) (lf 2056403)) (node (lf 3457327) (lf 738671709997269012) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 16375873652) (lf 2483101701)) (node (lf 125905424130181) (lf 7084306408210998558736) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 7822194198753371848744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757367775272) (lf 116011094081596) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624270987) (lf 107212987154460) (lf 97867675353126) (lf 13624270987)) (node (lf 24741897609229) (lf 1116976278524887064) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 7822320301741961707564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114405) (lf 666609717912698892) (lf 16712114405) (lf 16712114405))) (node (node (lf 114908697043081) (lf 927848737165393964) (lf 8781496952580097933360) (lf 114908697043081)) (node (lf 11215908654132681343016) (lf 819741997224149020) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1777863) (lf 9371846809433940754486) (lf 1777863) (lf 1777863)) (node (lf 3350935) (lf 6125057700878335901710) (lf 3350935) (lf 3350935))) (node (node (lf 7969714099905612644488) (lf 1008911876090257472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575931) (lf 1117005965339246620) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 9127583752) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 6567833605142233874452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 6494019616045590200356) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 819734300642885648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165191) (lf 954855485616898088) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 6936642379230459625480) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 116559171977244) (lf 8781505954281794551846) (lf 1171471)) (node (lf 97318390292645) (lf 7084324427007554584600) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513262256791027728) (lf 900819985864507438) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114783927) (lf 7010501415318493364236) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 113260637044782) (lf 12617351228) (lf 12013723795)) (node (lf 7717969971) (lf 1008898681950502940) (lf 7717969971) (lf 7717969971)) (node (lf 8120901717) (lf 927851479636181050) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 7010564466812788293646) (lf 3408153) (lf 3408153))) (node (node (lf 10478164980977407000588) (lf 1144027568137027662) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 774706001218994206) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 116009215361044) (lf 1876163) (lf 1876163)) (node (lf 3375433) (lf 7674701299961603538964) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40133852274697) (lf 864780748316999696) (lf 792723701618835492) (lf 40133852274697)) (node (lf 128104447402149) (lf 954842291477364752) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 9372062974519473537064) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503584176538450182190) (lf 8781388844198808289288) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7600770206283894702214) (lf 900827138461597726) (lf 114360618450986) (lf 7600770206283894702214)) (node (lf 34637904994347) (lf 7379517368183718068248) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206729) (lf 1008911876090232878) (lf 15101206729) (lf 15101206729)) (node (lf 8255266875) (lf 792710507479302156) (lf 8255266875) (lf 8255266875))) (node (node (lf 116558434312324) (lf 954863187500105782) (lf 8781505966376422457404) (lf 116558434312324)) (node (lf 7852040213) (lf 109955994992668) (lf 7852040213) (lf 7852040213)) (node (lf 14564270233) (lf 8265042170506912530496) (lf 14564270233) (lf 14564270233)) (node (lf 3522847) (lf 747685509006147604) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104918) (lf 6346364587667236257808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216607263) (lf 7084369466302363254814) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 1004399484933111844) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 90170691780644) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 11946688562) (lf 1138823)) (node (lf 303139) (lf 1116971880478375952) (lf 303139) (lf 303139)) (node (lf 106115624304800) (lf 8265096195010743402526) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 1004407182319927344) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793297612932) (lf 107212584730648) (lf 855774096402137124) (lf 7379454317793297612932)) (node (lf 90068884532266470469812234) (lf 9372062961325334003728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13960298692) (lf 927836086473277484) (lf 13960298692) (lf 13960298692)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605734408) (lf 1116985077504344104) (lf 103365904662576) (lf 10035389090457605734408)) (node (lf 91277957943850287122137102) (lf 7822347312344609701912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 954863182198292534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148553160883421374) (lf 6567707501054132387854) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1261056275853262868) (lf 136352529055802) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1107986125593821334) (lf 900825483422728220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126021966727823514) (lf 9150539936938691559502) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375413) (lf 91269397528596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 936853186835775550) (lf 4630683653)) (node (lf 1026913085091496068) (lf 9150341744470226436112) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377215173) (lf 819747494782418984) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257833) (lf 6051162634893771505672) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 107213926793244) (lf 114360350015526) (lf 1155085)) (node (lf 59926403964941) (lf 711652307900809240) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 7822347323339725979692) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117027414004498644) (lf 792721504743063564) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 97317584773257) (lf 1008913530458210348) (lf 1098975073887158320) (lf 97317584773257)) (node (lf 11879686313) (lf 927828389891653660) (lf 11879686313) (lf 11879686313)) (node (lf 2023635) (lf 8265096208204882935862) (lf 2023635) (lf 2023635)) (node (lf 3326217) (lf 8781388847497343172622) (lf 3326217) (lf 3326217))) (node (node (lf 972865490711117960) (lf 1144019869408149568) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124061) (lf 1144030862041055260) (lf 4094124061) (lf 4094124061)) (node (lf 123709958062288) (lf 1004392886252634124) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375425) (lf 97866467393556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 89619861569552) (lf 7010528450110397169700) (lf 4764852231)) (node (lf 26940786663461) (lf 1008885487811018768) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 7379562412976084877352) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 747685508200841224) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 136350381572124) (lf 7010555475006696325162) (lf 25840603750411)) (node (lf 95119232770189) (lf 8264916047727113371672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 1116992771199516718) (lf 14027448465) (lf 14027448465)) (node (lf 8121131113) (lf 6567806579146423091212) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946361877) (lf 123156241842222) (lf 127556100358206) (lf 1946361877)) (node (lf 1089971177395601554) (lf 819749693805658140) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288921) (lf 1144024264971190330) (lf 6510288921) (lf 6510288921)) (node (lf 3522841) (lf 103363622961166) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038557708) (lf 1144030864524427348) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738356146207) (lf 8264916051025648255006) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892547) (lf 122606553661476) (lf 1892547) (lf 1892547)) (node (lf 3539273) (lf 8781587009179482718228) (lf 3539273) (lf 3539273)))) (node (node (node (lf 79791760533807327459983364) (lf 954870333050617872) (lf 801730900873592868) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 7379562399781945344016) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 900814488306303020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718439) (lf 8560036922513145774088) (lf 17114718439) (lf 17114718439))) (node (node (lf 927828394254614662) (lf 1008895937332641822) (lf 134151828045866) (lf 927828394254614662)) (node (lf 26941189316623) (lf 9371765728147973521432) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 1008916274136809518) (lf 696403) (lf 696403)) (node (lf 17114816755) (lf 7010564465713276665868) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080563219) (lf 1116992774085738550) (lf 1044938474891575356) (lf 2080563219)) (node (lf 11363716799950563344404) (lf 136347495284764) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1007709) (lf 8265069192104676802624) (lf 1007709) (lf 1007709)) (node (lf 3309861) (lf 10738630676) (lf 3309861) (lf 3309861))) (node (node (lf 88521357598865) (lf 7084234350616960499728) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551833759) (lf 9371765731446508404766) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 1004406082002976804) (lf 7852564549) (lf 7852564549)) (node (lf 3539287) (lf 91270203408422) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1071954578587369522) (lf 1204363)) (node (lf 1368227) (lf 711647909854298128) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9371954882630858309662) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1071979318672736304) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 954852741401444376) (lf 1071946878650515492) (lf 2885787659)) (node (lf 1053936882281627786) (lf 83565970948120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13960249484) (lf 1144008871808286764) (lf 13960249484) (lf 13960249484)) (node (lf 16846315699) (lf 6936615359831718608908) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 878301994438541356) (lf 11812044848) (lf 114908697059469)) (node (lf 26941189365777) (lf 9150539907251877609496) (lf 26941189365777) (lf 26941189365777)) (node (lf 729111) (lf 7379562420672666271798) (lf 729111) (lf 729111)) (node (lf 8523620417) (lf 747685508603494414) (lf 8523620417) (lf 8523620417))) (node (node (lf 88520954929301) (lf 139651063988282) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638710399019) (lf 1116998268757737500) (lf 34638710399019) (lf 34638710399019)) (node (lf 794719) (lf 9372062995410194464846) (lf 794719) (lf 794719)) (node (lf 3522869) (lf 6567806583544469602324) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1044949473497514064) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 774698304637599760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543813) (lf 1008898681950552104) (lf 15369543813) (lf 15369543813)) (node (lf 15638241449) (lf 630578721870413832) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 107214597963804) (lf 134151559610406) (lf 95117487743115)) (node (lf 33538393350157) (lf 9150296712871999160344) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 8265096202707324796972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 855771899526365196) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674566190327676371080) (lf 1144021519279570988) (lf 127555295051826) (lf 7674566190327676371080)) (node (lf 106114751733905) (lf 1144001175226662940) (lf 106114751733905) (lf 106114751733905)) (node (lf 1826967) (lf 9371954895824997842998) (lf 1826967) (lf 1826967)) (node (lf 3162383) (lf 8781397854696597929998) (lf 3162383) (lf 3162383))) (node (node (lf 1946378251) (lf 1008916280780783688) (lf 1946378251) (lf 1946378251)) (node (lf 35738221912093) (lf 6346436652957855711262) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976446263456) (lf 122604942622732) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506497) (lf 103364025614356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 774708755769425936) (lf 765702103854563364) (lf 13355786375)) (node (lf 57727649128487) (lf 7084369458605781860368) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527523827993837576) (lf 9371810772940340330536) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1126030764498567338) (lf 1044923083607834632) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 81605370723237347941498886) (lf 774708756708950046) (lf 9002803834970951778346) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 83566776401944) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573265) (lf 113254932627502) (lf 123709085573265) (lf 123709085573265)) (node (lf 1121531563521933528) (lf 7231889365801174908940) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5704491029) (lf 139648916504622) (lf 127557308317776) (lf 5704491029)) (node (lf 4094058517) (lf 927836086473162780) (lf 4094058517) (lf 4094058517)) (node (lf 15101272277) (lf 1008922871206674490) (lf 15101272277) (lf 15101272277)) (node (lf 3473693) (lf 130851414065166) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399822) (lf 1144037459110920227) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 86865311285278) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 116011094507580) (lf 1925283) (lf 1925283)) (node (lf 3457359) (lf 765702107344224292) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110511187370119) (lf 1116999919636250640) (lf 114360215797796) (lf 110511187370119)) (node (lf 792726454291169416) (lf 9150449830861283524624) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443769480) (lf 1116987273641312300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983758) (lf 6936768480020026228744) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361898509) (lf 1144003926154002462) (lf 8560136020396645777450) (lf 44531361898509)) (node (lf 61026184060943) (lf 1008889885857628184) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728659) (lf 1008919572671741998) (lf 1728659) (lf 1728659)) (node (lf 16779215036) (lf 107761535320076) (lf 16779215036) (lf 16779215036))) (node (node (lf 10671562903) (lf 105564055535674) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680279) (lf 927841584031383580) (lf 34638307680279) (lf 34638307680279)) (node (lf 1007691) (lf 9150539929242110165056) (lf 1007691) (lf 1007691)) (node (lf 3227943) (lf 1044923084413141012) (lf 3227943) (lf 3227943))) (node (node (lf 123705863954577) (lf 9371630615761105649680) (lf 123705863954577) (lf 123705863954577)) (node (lf 139650863194270) (lf 1116979577060016158) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241445) (lf 1004399485067329574) (lf 15638241445) (lf 15638241445)) (node (lf 3490139) (lf 846770199171924010) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 801737501433020464) (lf 90119)) (node (lf 123708011454609) (lf 819734300642738192) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362575921) (lf 8265006123018195828766) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 1004406082405629994) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 774708756306296856) (lf 7010609514903689986084) (lf 92919001391241)) (node (lf 1400875) (lf 8265069165716397735952) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 7600878308063751618604) (lf 1663115) (lf 1663115)) (node (lf 15973810384) (lf 104462731952136) (lf 15973810384) (lf 15973810384))) (node (node (lf 44531361882121) (lf 92369915953192) (lf 882798992701292586) (lf 44531361882121)) (node (lf 61027123585067) (lf 8265006119719660945432) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762974726248130400632852) (lf 1144030862041055278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735103) (lf 7674692288364302270476) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671546503) (lf 116559171977274) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730988573316399126) (lf 105557411708956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 9150512912042392404040) (lf 2056415) (lf 2056415)) (node (lf 3326251) (lf 6567779561946705330196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 15570567272) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 9371657637358869921808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910847266882) (lf 7084324435803647606824) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282196222757368004648) (lf 15571083368) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 1116999920173121560) (lf 6936768496512700645414) (lf 13624254603)) (node (lf 26941055131661) (lf 927825091356753944) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 9150449846254446313516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131093) (lf 6567707499954620760076) (lf 8121131093) (lf 8121131093))) (node (node (lf 114909770817679) (lf 900814494413422636) (lf 7674692308155511570480) (lf 114909770817679)) (node (lf 26941055115281) (lf 756691601501437980) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038938879508502) (lf 7822320307239519846454) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3252619) (lf 855771899660582926) (lf 3252619) (lf 3252619))) (node (node (lf 119307280490633) (lf 954868685058244672) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 1117002666804314140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1004392885984198664) (lf 1827023) (lf 1827023)) (node (lf 3359035) (lf 8560054943508725055508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 7674593222366639472676) (lf 11074183301)) (node (lf 127005875298439) (lf 8264916043329066860560) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 9150404808059149271080) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 6124985639985762959368) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11611021453) (lf 109964249595932) (lf 846767996659007526) (lf 11611021453)) (node (lf 59926403915789) (lf 774702701878804504) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 9372062976718496792620) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783987) (lf 6567779557548658819084) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 105564055535662) (lf 9002857882564526833714) (lf 10134659219)) (node (lf 1466419) (lf 864783491727163420) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1008911876090232890) (lf 1777753) (lf 1777753)) (node (lf 3457297) (lf 6936768483318561112078) (lf 3457297) (lf 3457297))) (node (node (lf 86871821664394) (lf 1008919579315667022) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244535) (lf 9371702681051725103134) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892581) (lf 1004407180038225934) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 134150351650836) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 6936768495413189017636) (lf 1122313)) (node (lf 57727649128457) (lf 864770297587777552) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 9371900844932887904296) (lf 114912455614601) (lf 114912455614601)) (node (lf 200118431940652) (lf 6936714436824497684488) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 113810124972175) (lf 107212987383838) (lf 103365502009386) (lf 113810124972175)) (node (lf 846771849111306380) (lf 1143997876691910680) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843409) (lf 900825483422728238) (lf 1843409) (lf 1843409)) (node (lf 136905574121688) (lf 6936768482219049484300) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 116558434312338) (lf 878307492667850806) (lf 16375513196) (lf 116558434312338)) (node (lf 4093943829) (lf 100059182383132) (lf 4093943829) (lf 4093943829)) (node (lf 16711950553) (lf 1144050653250650170) (lf 16711950553) (lf 16711950553)) (node (lf 3440927) (lf 8781496933888400261134) (lf 3440927) (lf 3440927))) (node (node (lf 105014166282391) (lf 1144050657881211000) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638307647519) (lf 1116979577059917854) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 14966587500) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 855774099891798052) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1044931881311469616) (lf 1204357)) (node (lf 1008911880453079184) (lf 927820693310242832) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 8265042151815214858270) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040927463) (lf 14966718512) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 819744752580083736) (lf 846766897147379748) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 9371900831738748370960) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027415693) (lf 9371765739143089799212) (lf 14027415693) (lf 14027415693)) (node (lf 130857454665904) (lf 134149546344456) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10035389073414974177288) (lf 954855490918711336) (lf 7010564485504485965872) (lf 10035389073414974177288)) (node (lf 61026049777679) (lf 8265042148516679974936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098997070630109380) (lf 864791188308705334) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1148555360443678942) (lf 720657313769357326) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1253401) (lf 123151745310778) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 123151745237020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056395) (lf 9150593976835685220424) (lf 2056395) (lf 2056395)) (node (lf 3178801) (lf 9002749779680795328532) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 855787294031331388) (lf 4630585349)) (node (lf 774711505958748292) (lf 7379454313390888255504) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14295834821) (lf 8264916056523206393896) (lf 14295834821) (lf 14295834821)) (node (lf 13282196222757233557544) (lf 122608163848252) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476885643) (lf 92369915805724) (lf 8781451911086266007590) (lf 11476885643)) (node (lf 59926403964965) (lf 1143997876691763224) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 8265042159511796252716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114389) (lf 738678309214519308) (lf 16712114389) (lf 16712114389))) (node (node (lf 97317584773261) (lf 954857689941966892) (lf 855780693471903792) (lf 97317584773261)) (node (lf 11215841098488869093392) (lf 86865311154204) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023641) (lf 7822347328837284118582) (lf 2023641) (lf 2023641)) (node (lf 3514795) (lf 6272631653468280750094) (lf 3514795) (lf 3514795))) (node (node (lf 972865490711134356) (lf 1008913531800387648) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738222026797) (lf 1144027563506122780) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288977) (lf 14966390792) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 96766955749396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3211649) (lf 6567806592340562624548) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 79168729890832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 1008898681950650408) (lf 15503777927) (lf 15503777927)) (node (lf 7449960523) (lf 7674512142180183867400) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603766799) (lf 116561319460892) (lf 6567833617236861780010) (lf 25840603766799)) (node (lf 103915728511147) (lf 7379472332187444281368) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448521) (lf 927841584031383598) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 738667311950757900) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 113262784528430) (lf 130854501072956) (lf 12013756563)) (node (lf 7718002739) (lf 1116985074618007580) (lf 7718002739) (lf 7718002739)) (node (lf 5973385241) (lf 954873077803057210) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 7674647253467540111374) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020038606868) (lf 1008922875703066708) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356211759) (lf 7084324430306089467934) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876131) (lf 950357387842568212) (lf 1876131) (lf 1876131)) (node (lf 3408201) (lf 8781505944386189901844) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40134926016521) (lf 878307490117713936) (lf 9002803831672416895012) (lf 40134926016521)) (node (lf 97318121824393) (lf 1008885487811117072) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 819749693805674540) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927820697673220230) (lf 927848736225869854) (lf 127554758180906) (lf 927820697673220230)) (node (lf 26941189349391) (lf 7822239225953552613400) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085524113) (lf 1116998268757737518) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089211) (lf 9002803818478277361676) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 954870335600754742) (lf 882808888305942588) (lf 1237015)) (node (lf 1387141673934684180) (lf 113254932529180) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 16711884953) (lf 9150485886046581620800) (lf 16711884953) (lf 16711884953)) (node (lf 3178789) (lf 765699907515662356) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104910) (lf 684626311284719632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691372703) (lf 7822239229252087496734) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 14161313828) (lf 7852630117) (lf 7852630117)) (node (lf 3539285) (lf 11141382182) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 846774597218435122) (lf 1204359)) (node (lf 319523) (lf 1143993478645252112) (lf 319523) (lf 319523)) (node (lf 106115624206496) (lf 9150539910550412492830) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577847527) (lf 1044957720908464176) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793767399558) (lf 864780748853870616) (lf 8781532974780047196196) (lf 7379454317793767399558)) (node (lf 94569476931722) (lf 711652306021744664) (lf 94569476931722) (lf 94569476931722)) (node (lf 114362766885004) (lf 954857684640153644) (lf 114362766885004) (lf 114362766885004)) (node (lf 16443662515) (lf 846751503984590856) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 1144006675268616232) (lf 104465416306736) (lf 79724190736521)) (node (lf 1450033) (lf 8265069170114444247064) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1008906378532044854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9408965512754617893054) (lf 81373390077966) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10330573011789929414664) (lf 139646432919587) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220062870) (lf 927847081589604380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 9371900865823608832078) (lf 6510321749) (lf 6510321749)) (node (lf 3391797) (lf 7674593213570546450452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 104464342941758) (lf 4630814725)) (node (lf 1026915284114751620) (lf 9371702673355143708688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 92362869424168) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915945) (lf 6493884492663606050824) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 24740957921293) (lf 10939121692) (lf 127554489745446) (lf 24740957921293)) (node (lf 33538393350181) (lf 7084261376612771282968) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 8265069181109560524844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 801728703997820940) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 1116987276527599660) (lf 103366038880306) (lf 114909770817673)) (node (lf 106114751766673) (lf 954849988058529820) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728663) (lf 9150539923744552026166) (lf 1728663) (lf 1728663)) (node (lf 3178765) (lf 6567788565847425204238) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1117015860944044060) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976446263456) (lf 14161117196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408193) (lf 6936777493816350752788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 107212047613968) (lf 7231889378995314442276) (lf 9597689991)) (node (lf 22542605918217) (lf 1116971880478523408) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7822284270745919422504) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 792721504474628104) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 136352529055772) (lf 7231916403891613597738) (lf 25840603750407)) (node (lf 103915460059277) (lf 9150359763266782461976) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448521) (lf 1144014369366392878) (lf 14027448521) (lf 14027448521)) (node (lf 13872496543863466164312) (lf 93467883945996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190542357) (lf 123158389325870) (lf 12751568958) (lf 46731190542357)) (node (lf 133052920774802) (lf 94561892663324) (lf 133052920774802) (lf 133052920774802)) (node (lf 8120901705) (lf 954876376337989690) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 104463134605326) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 9150359766565317345310) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892515) (lf 116010423418930) (lf 1892515) (lf 1892515)) (node (lf 3359055) (lf 8781695095570539806740) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432583) (lf 1008895936393117712) (lf 9002812838871671652388) (lf 84122371432583)) (node (lf 128104984289445) (lf 7600923328666862616592) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 927836086473179180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 7010609518202224869418) (lf 1187857)) (node (lf 61026184060967) (lf 864774695634288664) (lf 61026184060967) (lf 61026184060967)) (node (lf 1745107) (lf 1117002666804314158) (lf 1745107) (lf 1745107)) (node (lf 17114816747) (lf 801717706734059532) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080563207) (lf 1116999922186387510) (lf 8781695117560772362300) (lf 2080563207)) (node (lf 1387172460931350548) (lf 139646432821276) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 761883) (lf 9150512907644345892928) (lf 761883) (lf 761883)) (node (lf 3326245) (lf 846764700808478740) (lf 3326245) (lf 3326245))) (node (node (lf 106113677910169) (lf 7822104113566684741648) (lf 106113677910169) (lf 106113677910169)) (node (lf 105565935550622) (lf 864777994169171998) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 1044957720103157796) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 792727003643379754) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 12617777212) (lf 1335435)) (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 9372062969021915398174) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 14161428530) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 954870333587488792) (lf 1098968476817391652) (lf 2885804043)) (node (lf 128654337392778) (lf 819738698689249304) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523106831) (lf 7379562415175108132908) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 720657313635139596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417992841) (lf 94568939208748) (lf 130853695766576) (lf 88520417992841)) (node (lf 35737416622121) (lf 9371900836136794882072) (lf 35737416622121) (lf 35737416622121)) (node (lf 680007) (lf 7822284278442500816950) (lf 680007) (lf 680007)) (node (lf 8120967233) (lf 765699907113009166) (lf 8120967233) (lf 8120967233))) (node (node (lf 84122774184073) (lf 900825489529700416) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 1144019866924613660) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 9150593983432754987092) (lf 778319) (lf 778319)) (node (lf 3359031) (lf 93468420816916) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 6272640672762163413028) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 7084324422609508073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1144006672784932904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 720654014831771656) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731940491) (lf 10939219996) (lf 7010609516003201613862) (lf 9731940491)) (node (lf 59927477755949) (lf 9371657641756916432920) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092016033906830) (lf 9150539918246993887276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 87970326347788) (lf 16712130803) (lf 16712130803))) (node (node (lf 7674638247921714299016) (lf 100066497314862) (lf 11946262578) (lf 7674638247921714299016)) (node (lf 12953460905) (lf 774711497837576220) (lf 12953460905) (lf 12953460905)) (node (lf 2023623) (lf 9372062982216054931510) (lf 2023623) (lf 2023623)) (node (lf 3293455) (lf 93468018163726) (lf 3293455) (lf 3293455))) (node (node (lf 3959660571) (lf 1117002671837872200) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 756691601904173086) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 122606285078542) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 104463537258516) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 878296495001272336) (lf 8781415881189735350308) (lf 11208351879)) (node (lf 57727112241161) (lf 7822239221555506102288) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 7600959370658021179432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639370194860933164) (lf 6125057697579801018376) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 87420906365067) (lf 878296495940796446) (lf 97867943788586) (lf 87420906365067)) (node (lf 103915460010125) (lf 864774695634190360) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448465) (lf 116553870164014) (lf 14027448465) (lf 14027448465)) (node (lf 136905708437736) (lf 765688909715030028) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117108257235091) (lf 139651063988270) (lf 13959528528) (lf 117108257235091)) (node (lf 7852236851) (lf 954857684640038940) (lf 7852236851) (lf 7852236851)) (node (lf 14564368585) (lf 1117009263874179130) (lf 14564368585) (lf 14564368585)) (node (lf 3490077) (lf 7010609502809062080526) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777367054) (lf 1144037461594194016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 864777994169073694) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 122608164274236) (lf 1990851) (lf 1990851)) (node (lf 3490127) (lf 792723705108496420) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110512261111943) (lf 1144021517400522768) (lf 127554355527716) (lf 110512261111943)) (node (lf 1044931881915957412) (lf 9371810759746200797200) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443753096) (lf 1144008871808188460) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927441) (lf 8560081958509419560968) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175854089) (lf 1144021518340046878) (lf 846770195682263082) (lf 26939175854089)) (node (lf 34637770743847) (lf 1116976278525132824) (lf 34637770743847) (lf 34637770743847)) (node (lf 1744981) (lf 1117005965339246638) (lf 1744981) (lf 1744981)) (node (lf 2048188) (lf 127552744914956) (lf 2048188) (lf 2048188))) (node (node (lf 10268893319) (lf 107215269134394) (lf 10268893319) (lf 10268893319)) (node (lf 11437260579116744491030) (lf 954863182198259740) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 614427) (lf 9371900858127027437632) (lf 614427) (lf 614427)) (node (lf 3326247) (lf 87970863218708) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454623) (lf 711647907975233552) (lf 123708011454623) (lf 123708011454623)) (node (lf 139650796011678) (lf 1144001175226892318) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443547845) (lf 14161330214) (lf 16443547845) (lf 16443547845)) (node (lf 3539291) (lf 855777398426681386) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 11812470832) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 79168729743376) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1441187619047702576) (lf 9150449838557864919070) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 116009886122026) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 7231970443788607258660) (lf 110511187435657)) (node (lf 32438747504683) (lf 9150512881256066826256) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772278987) (lf 7822239236948668891180) (lf 15772278987) (lf 15772278987)) (node (lf 15973810352) (lf 114358336749576) (lf 15973810352) (lf 15973810352))) (node (node (lf 44533509398541) (lf 107213658472488) (lf 8781587021274110623786) (lf 44533509398541)) (node (lf 61026049810447) (lf 9150449835259330035736) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771141) (lf 1117015860944044078) (lf 134704738771141) (lf 134704738771141)) (node (lf 115457101795695841518534718) (lf 846753703007846412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282224791) (lf 116561319460922) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 109955995090972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 8265096218100487585864) (lf 1826971) (lf 1826971)) (node (lf 3457325) (lf 90169885884436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1310828) (lf 1089541)) (node (lf 95119098552453) (lf 6346436645261274316816) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940559313576148996) (lf 7379472340983537303592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 1826924) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403045515) (lf 1144003925751349272) (lf 8560081975002093977638) (lf 10403045515)) (node (lf 59926672416811) (lf 954846689523630104) (lf 59926672416811) (lf 59926672416811)) (node (lf 100948774286038799349235726) (lf 9371810775139363586092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712114419) (lf 81373255860236) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 900827139401121836) (lf 8560136023695180660784) (lf 88520417976457)) (node (lf 35737416572945) (lf 774706000279355420) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777875) (lf 8265042165009354391606) (lf 1777875) (lf 1777875)) (node (lf 3293443) (lf 87970460565518) (lf 3293443) (lf 3293443))) (node (node (lf 119307817394313) (lf 954870336271843392) (lf 119307817394313) (lf 119307817394313)) (node (lf 94905178124558541550600218) (lf 1144024264971190300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2089183) (lf 1004399483054063624) (lf 2089183) (lf 2089183)) (node (lf 3391803) (lf 765693307761541140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 819747502366670982) (lf 9150359758868735950864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512007) (lf 9371765736944066543656) (lf 13490512007) (lf 13490512007)) (node (lf 9150634525732254580904) (lf 6272559592575707807752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11610988677) (lf 113260637044764) (lf 8781496947082539794470) (lf 11610988677)) (node (lf 59927477723149) (lf 6715389545532692463640) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750363153) (lf 100059450884142) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 90169349013516) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 109962102112302) (lf 104466221613116) (lf 10403094675)) (node (lf 3959873587) (lf 900812289282998300) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 1116998268757737530) (lf 6510288981) (lf 6510288981)) (node (lf 3522833) (lf 8781442890692871716878) (lf 3522833) (lf 3522833))) (node (node (lf 33537050976269) (lf 1117005968225271886) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356244527) (lf 774706000413687838) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925349) (lf 122605076840462) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 7010609506107596963860) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666164743) (lf 89619861815312) (lf 7010555471708161441828) (lf 22541666164743)) (node (lf 97318121824421) (lf 900799095143612432) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 9150593959243499175976) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 864780749256523806) (lf 104465013653546) (lf 113810124955787)) (node (lf 846773498580074636) (lf 819738698957897752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206673) (lf 927847081589604398) (lf 15101206673) (lf 15101206673)) (node (lf 2056315) (lf 7010555458514021908492) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 900827140072210486) (lf 134156391448686) (lf 954846693886673028)) (node (lf 7852236837) (lf 3892690972) (lf 7852236837) (lf 7852236837)) (node (lf 15101272217) (lf 7600959383852160712768) (lf 15101272217) (lf 15101272217)) (node (lf 3473695) (lf 8781505941087655018510) (lf 3473695) (lf 3473695))) (node (node (lf 105014166282383) (lf 684626310076760080) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 1144001175226794014) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 950352990869733412) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 936838893184614436) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 96767761547312) (lf 1335429)) (node (lf 1008911880453030032) (lf 954842291477118992) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115557105825) (lf 9150485867354883948574) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577798375) (lf 950362887279837232) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 878301993096364056) (lf 8781496945983028166692) (lf 7379382255801213173892)) (node (lf 90068884532267570048622626) (lf 9150593946049359642640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13624713357) (lf 864785690750566444) (lf 13624713357) (lf 13624713357)) (node (lf 15570960560) (lf 7231970428395444469768) (lf 15570960560) (lf 15570960560))) (node (node (lf 10035389090457605750796) (lf 1008898686447255592) (lf 801737497943359536) (lf 10035389090457605750796)) (node (lf 61027123585039) (lf 9150485864056349065240) (lf 61027123585039) (lf 61027123585039)) (node (lf 972894631594852500) (lf 900819985864540214) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1148555360443547838) (lf 6124985643284297842702) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1261021641035644936) (lf 123158389325882) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1107989974220161190) (lf 136347495383068) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 9371954905720602493000) (lf 1663131) (lf 1663131)) (node (lf 3211569) (lf 6272640663966070390804) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 103364831313980) (lf 2483134469)) (node (lf 1026915284316102818) (lf 7822176171160722800656) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15369576645) (lf 9150359772062875484200) (lf 15369576645) (lf 15369576645)) (node (lf 16712016103) (lf 1071979319612260414) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 107213658325020) (lf 103365233573926) (lf 13624500363)) (node (lf 33538124898317) (lf 6346391613663047041048) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 9150485875051465343020) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641205973) (lf 747685508469276684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114909770817677) (lf 954870334929666092) (lf 8781505959779352690736) (lf 114909770817677)) (node (lf 11215908654132547092496) (lf 864777994168942620) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777815) (lf 8265069186607118663734) (lf 1777815) (lf 1777815)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 1116998271643877440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026781) (lf 1008922871206674460) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600517712) (lf 1044957718224109576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 7010555462912068419604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 105564055560256) (lf 93469494558756) (lf 2617319431)) (node (lf 1035927981061849222) (lf 864770297587679248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1116985074618155048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 8781316786604770230280) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789811215) (lf 123156241842204) (lf 96768432144426) (lf 43432789811215)) (node (lf 97318390292621) (lf 7600833261072361553944) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 954863182198259758) (lf 15101206735) (lf 15101206735)) (node (lf 9372063017957968363702) (lf 91268860657676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7748434236364146507923) (lf 116559171977262) (lf 134153036005436) (lf 7748434236364146507923)) (node (lf 100067571941522) (lf 1144006672784883740) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288969) (lf 1008916274136809530) (lf 6510288969) (lf 6510288969)) (node (lf 3473689) (lf 801718806245687310) (lf 3473689) (lf 3473689))) (node (node (lf 10478164998020038606860) (lf 1008922877850550356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356211743) (lf 7379472335485979164702) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 14161182740) (lf 1925351) (lf 1925351)) (node (lf 3424585) (lf 8781532965983954173972) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926082057) (lf 900827137522073616) (lf 97867541135396) (lf 40134926082057)) (node (lf 128104984289447) (lf 1116971880478621712) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013001) (lf 94561892679724) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718443) (lf 91268592222216) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394321764490) (lf 954852741804097566) (lf 11409391658) (lf 927828394321764490)) (node (lf 61026184060971) (lf 8264961083723387158552) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027399313) (lf 1144019866924613678) (lf 14027399313) (lf 14027399313)) (node (lf 2056435) (lf 97865930522636) (lf 2056435) (lf 2056435))) (node (node (lf 2080579607) (lf 1008906383028650038) (lf 8781532987974186729532) (lf 2080579607)) (node (lf 1387172460931465252) (lf 116553870065692) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 761939) (lf 9371846814931498893376) (lf 761939) (lf 761939)) (node (lf 3195173) (lf 792721505279934484) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843072142) (lf 6715299469142098378768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117047) (lf 8264961087021922041886) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 14966620196) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 846768000148668454) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 855781796473192498) (lf 1335431)) (node (lf 352291) (lf 6346391609265000529936) (lf 352291) (lf 352291)) (node (lf 106115489988768) (lf 9371900839435329765406) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040911047) (lf 116010288775216) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399556) (lf 878307490654584856) (lf 8781587017975575740452) (lf 7379454317793767399556)) (node (lf 128654404575394) (lf 756688302966538264) (lf 128654404575394) (lf 128654404575394)) (node (lf 13960298636) (lf 1008900880973905964) (lf 13960298636) (lf 13960298636)) (node (lf 16846348531) (lf 8781496930589865377800) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520417992845) (lf 94568939110444) (lf 114361021104176) (lf 88520417992845)) (node (lf 26941189365801) (lf 9150512885654113337368) (lf 26941189365801) (lf 26941189365801)) (node (lf 729159) (lf 1116992771199549494) (lf 729159) (lf 729159)) (node (lf 8523817057) (lf 7674512145478718750734) (lf 8523817057) (lf 8523817057))) (node (node (lf 1261056275853262856) (lf 139648916504634) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9076653868811560468630) (lf 954868679756480540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 9150593980134220103758) (lf 6510321693) (lf 6510321693)) (node (lf 3424565) (lf 8781397857995132813332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 1071961175657136190) (lf 9463472261)) (node (lf 1368103) (lf 774698303832293392) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 864783491727212584) (lf 15369674949) (lf 15369674949)) (node (lf 16712016101) (lf 76974940848136) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887580933094851559428) (lf 13086605340) (lf 11140956198) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 7822131139562495524888) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 9150512896649229615148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523817079) (lf 10738565132) (lf 8523817079) (lf 8523817079))) (node (node (lf 114910844559497) (lf 1116999921515298860) (lf 104465550524466) (lf 114910844559497)) (node (lf 12953460909) (lf 1008893184392282140) (lf 12953460909) (lf 12953460909)) (node (lf 1827015) (lf 9371900852629469298742) (lf 1827015) (lf 1827015)) (node (lf 3195149) (lf 91268994875406) (lf 3195149) (lf 3195149))) (node (node (lf 2080612379) (lf 954873083104755784) (lf 2080612379) (lf 2080612379)) (node (lf 4362575917) (lf 1144037459110920220) (lf 4362575917) (lf 4362575917)) (node (lf 123709958062240) (lf 1004406080392364044) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440961) (lf 801722104780570644) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 7674611236765148987428) (lf 10134560903)) (node (lf 57727112241189) (lf 1143993478645399568) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 8265006128515753967656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 10738532360) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 139648916504604) (lf 8560081977201117233194) (lf 43433863667727)) (node (lf 103915728511141) (lf 9371720692151699734552) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858284177) (lf 105557411708974) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905775554793) (lf 6936741460621285212172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5704458261) (lf 136350381572142) (lf 134153170223166) (lf 5704458261)) (node (lf 1089971177395601554) (lf 864785690750451740) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 1117005965339246650) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 114358739402766) (lf 3391773) (lf 3391773))) (node (node (lf 10551960965571011592206) (lf 1117015863829921888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 9371720695450234617886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 1728672) (lf 1990891) (lf 1990891)) (node (lf 3408207) (lf 1071938082557493268) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92918464454791) (lf 1008913528579162128) (lf 103365099356196) (lf 92918464454791)) (node (lf 128104447385737) (lf 7822284257551779889168) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 954857684640055340) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718415) (lf 6936741458422261956616) (lf 17114718415) (lf 17114718415))) (node (node (lf 9346855575561) (lf 1116982328389730334) (lf 7231970447087142141994) (lf 9346855575561)) (node (lf 34637904994319) (lf 927825091356999704) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 1144024264971190318) (lf 1728707) (lf 1728707)) (node (lf 16846332093) (lf 103363488743436) (lf 16846332093) (lf 16846332093))) (node (node (lf 3691241495) (lf 1144014371850010678) (lf 1071960072790048828) (lf 3691241495)) (node (lf 1499191) (lf 100059450884124) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 9371873836529263165504) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 855771900063236116) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954585) (lf 8264825971336519286800) (lf 123705863954585) (lf 123705863954585)) (node (lf 139650863194294) (lf 954849988058759198) (lf 139650863194294) (lf 139650863194294)) (node (lf 16443580645) (lf 116009483468836) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 801734202898137130) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 12751994942) (lf 1597579)) (node (lf 1466531) (lf 7822131135164449013776) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 774711497971826728) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 14966734898) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 93469628776486) (lf 9597722763)) (node (lf 1417261) (lf 83566776254488) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 7600923344060025405484) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015049) (lf 107213926907948) (lf 134152230699056) (lf 97316511015049)) (node (lf 26941189333009) (lf 9150593950447406153752) (lf 26941189333009) (lf 26941189333009)) (node (lf 679959) (lf 8265006136212335362102) (lf 679959) (lf 679959)) (node (lf 211114689232960) (lf 792721504877281294) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 88520954929289) (lf 900827140743299136) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115755) (lf 927851479636181020) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 9371954912317672259668) (lf 1040479) (lf 1040479)) (node (lf 3408183) (lf 7010528441314304147476) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 6494001601647080685604) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7379472327789397770256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 819747495050919976) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 78074452492296) (lf 16712016073) (lf 16712016073))) (node (node (lf 11610988683) (lf 13086703644) (lf 7231970444888118886438) (lf 11610988683)) (node (lf 59926672416781) (lf 6346436649659320827928) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 9371900847131911159852) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 1071944681640542220) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638256168252850316) (lf 107214597963822) (lf 130853829984306) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 92362064068636) (lf 11879653521) (lf 11879653521)) (node (lf 1630359) (lf 900825483422728250) (lf 1630359) (lf 1630359)) (node (lf 3375377) (lf 6936741461720796839950) (lf 3375377) (lf 3375377))) (node (node (lf 3959676955) (lf 1144024269602144328) (lf 3959676955) (lf 3959676955)) (node (lf 12953559213) (lf 756691602709479454) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1004392886386851854) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 114359142055956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 89619861717008) (lf 9002776810074652622884) (lf 11208417415)) (node (lf 26940786647049) (lf 8264961079325340647440) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 7822320299542938452008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639370194860933164) (lf 6272631650169745866760) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113809185431691) (lf 107212987285534) (lf 6936777505910978658346) (lf 113809185431691)) (node (lf 846773498580123812) (lf 954846689523777560) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206729) (lf 123151745237038) (lf 15101206729) (lf 15101206729)) (node (lf 136905708437720) (lf 9002776796880513089548) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117108257235077) (lf 100066497347638) (lf 15570141288) (lf 117108257235077)) (node (lf 3422855189) (lf 1008900880973791260) (lf 3422855189) (lf 3422855189)) (node (lf 16711885013) (lf 1144030862041055290) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 7674692289463813898254) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572064459407374) (lf 1144037459110920259) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 900806791724908574) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 104464342736958) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 801730904363253796) (lf 3539279) (lf 3539279)))) (node (node (node (lf 84122371432581) (lf 107212584484888) (lf 11006738468) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 7822320286348798918672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 819749694074175532) (lf 1663051) (lf 1663051)) (node (lf 16040927409) (lf 97865662087176) (lf 16040927409) (lf 16040927409))) (node (node (lf 44531361898505) (lf 774711505823563816) (lf 8781496949281563050026) (lf 44531361898505)) (node (lf 25841409253391) (lf 1143997876692008984) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1144027563506122798) (lf 64327135043605) (lf 64327135043605)) (node (lf 16779215036) (lf 9396125708) (lf 16779215036) (lf 16779215036))) (node (node (lf 12282175639) (lf 109962102112314) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 1008906378532012060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007643) (lf 9150593972437638709312) (lf 1007643) (lf 1007643)) (node (lf 3162411) (lf 1071944682177413140) (lf 3162411) (lf 3162411))) (node (node (lf 106113677861009) (lf 756683904920027152) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 14966636582) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 936842191719497770) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 846773497706807344) (lf 1106053)) (node (lf 1008894837821472912) (lf 864770297587531792) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691421873) (lf 9371810767442782191646) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 122606955888682) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 89620398587928) (lf 7674692301558441803812) (lf 110512261177481)) (node (lf 58827026571307) (lf 8265096187314162008080) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893197963) (lf 8264961094718503436332) (lf 13893197963) (lf 13893197963)) (node (lf 130857454665904) (lf 127552476479496) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 44533509398537) (lf 864783498371137576) (lf 1098971775352274986) (lf 44533509398537)) (node (lf 34637770711055) (lf 9371810764144247308312) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704738771093) (lf 1144037459110920238) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204578824383) (lf 8781496932788888633356) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12282159239) (lf 123151745237027) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 113254932627484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 9150539933640156676168) (lf 1728715) (lf 1728715)) (node (lf 3359023) (lf 6936714443421567451156) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3252619) (lf 15973220462) (lf 872488965)) (node (lf 125905692598437) (lf 756683905322778640) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 7600833269868454576168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 16376291444) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 8781442903887011250214) (lf 11476787339)) (node (lf 33538124898341) (lf 1008889885857382424) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 7600959372857044434988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662549) (lf 6936642381429482881036) (lf 16443662549) (lf 16443662549))) (node (node (lf 97316510998665) (lf 927836092177694764) (lf 846773494217146416) (lf 97316510998665)) (node (lf 91880723694654925561987088) (lf 86864505847836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1827033) (lf 9150485880549023481910) (lf 1827033) (lf 1827033)) (node (lf 3326211) (lf 1071944681774759950) (lf 3326211) (lf 3326211))) (node (node (lf 720660063086346376) (lf 1008911880586788928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 1008919572671741980) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 9127485448) (lf 1826975) (lf 1826975)) (node (lf 3440955) (lf 8781415872393642328084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 8781397866791225835556) (lf 13221798021)) (node (lf 1035927981128999074) (lf 9371720687753653223440) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503843527) (lf 864783491727310888) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 113262784528412) (lf 7674701309857208188966) (lf 774698310208405636)) (node (lf 90671650296583557193433100) (lf 774702702684110872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1513262256791076880) (lf 864791188308672558) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17114783975) (lf 6936714439023520940044) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 109964249595950) (lf 127555966140476) (lf 12013707411)) (node (lf 3691405331) (lf 954855485616750620) (lf 3691405331) (lf 3691405331)) (node (lf 5973385289) (lf 1144019866924613690) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 97866064740366) (lf 3375385) (lf 3375385))) (node (node (lf 10478020865789331144716) (lf 1117005970372755534) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356244511) (lf 6715389548831227346974) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 1071979316391034894) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 9002857866071852417044) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 107212047859728) (lf 8560081973902582349860) (lf 22541666230281)) (node (lf 92919941079177) (lf 927820693310488592) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 9371954888128416448552) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 738665112927502344) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 711647915559436422) (lf 878307491057238046) (lf 107763548586026) (lf 711647915559436422)) (node (lf 26941189349415) (lf 7084369463003828371480) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712273) (lf 954868679756480558) (lf 1712273) (lf 1712273)) (node (lf 8523833403) (lf 7231916387398939181068) (lf 8523833403) (lf 8523833403))) (node (node (lf 116558232961156) (lf 927848737836482614) (lf 855787290541670460) (lf 116558232961156)) (node (lf 7852236821) (lf 105557411610652) (lf 7852236821) (lf 7852236821)) (node (lf 16711885001) (lf 7822320312737077985344) (lf 16711885001) (lf 16711885001)) (node (lf 3490079) (lf 738678309751390228) (lf 3490079) (lf 3490079))) (node (node (lf 8191075032088930599054) (lf 5829855753602429288464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 819741997492781086) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 950356289404665892) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 1044925284241702948) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1071953479075741744) (lf 1597573)) (node (lf 1335331) (lf 1008885487810871312) (lf 1335331) (lf 1335331)) (node (lf 106115624304816) (lf 9371846796239801221150) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257863) (lf 1004406082808283184) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454313395251101828) (lf 89620398686232) (lf 9002857874867945439268) (lf 7379454313395251101828)) (node (lf 90068884478223274941366282) (lf 9371954874934276915216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027366541) (lf 900814488306401324) (lf 14027366541) (lf 14027366541)) (node (lf 16577896691) (lf 7674692286165279014920) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750792) (lf 1008913530189774888) (lf 8781451916583824146480) (lf 10035389090457605750792)) (node (lf 91277957943850287122169870) (lf 9371846792941266337816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109332) (lf 927841584031416374) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1148555359906676926) (lf 6272559595874242691086) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10330573011789929414664) (lf 136350381572154) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 139646432919580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056347) (lf 9372062992111659581512) (lf 2056347) (lf 2056347)) (node (lf 3244337) (lf 6567788569145960087572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1071960076145508412) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 8264898028930557345808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 9371720700947792756776) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 720652915320127496) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 94568939094044) (lf 104464745218086) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 6715326495137909162008) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967695) (lf 9371846803936382615596) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 765699906978791436) (lf 16443547861) (lf 16443547861))) (node (node (lf 114910844559501) (lf 1008900885470511148) (lf 882802291236175920) (lf 114910844559501)) (node (lf 97318390276241) (lf 900806791724777500) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728711) (lf 9150512902146787754038) (lf 1728711) (lf 1728711)) (node (lf 3293449) (lf 6936714440123032567822) (lf 3293449) (lf 3293449))) (node (node (lf 972865490711134344) (lf 1116999922857476160) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124077) (lf 1117009263874179100) (lf 4094124077) (lf 4094124077)) (node (lf 123709622460577) (lf 950349690724188172) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 792714905525813268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 878285499884830736) (lf 6936741473815424745508) (lf 2617368583)) (node (lf 1384489) (lf 954842291477266448) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1144006672785031208) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 738678308946083848) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863553039) (lf 123158389325852) (lf 6936768498711723900970) (lf 43433863553039)) (node (lf 103915460059301) (lf 7822194189957278826520) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712335) (lf 1008906378532012078) (lf 1712335) (lf 1712335)) (node (lf 2039929) (lf 6494019602851450667020) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 116561319460910) (lf 114361960628286) (lf 1220629)) (node (lf 133053122240674) (lf 94561087356956) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120967257) (lf 1117002666804314170) (lf 8120967257) (lf 8120967257)) (node (lf 3490073) (lf 8781451897892126474254) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663780156267462668) (lf 1117009268907638868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823350956087) (lf 7822194193255813709854) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 116009483894820) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 936830093601931284) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79790579942186610048679940) (lf 954852740864573456) (lf 6936777502612443775012) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 1143993478645497872) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 864785690750468140) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943823) (lf 6936723444023752441864) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394321764486) (lf 954870333990141982) (lf 130853293113386) (lf 927828394321764486)) (node (lf 34637904994343) (lf 9150404799263056248856) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206673) (lf 954873077803057198) (lf 15101206673) (lf 15101206673)) (node (lf 2056427) (lf 6936777489418304241676) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 936852083834486844) (lf 3691192343)) (node (lf 1387172460931465236) (lf 123151745138716) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 761931) (lf 7822347334334842257472) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 801728704534691860) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140077751713934) (lf 684626312090026000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 9150404802561591132190) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 950362886474530852) (lf 7315693605) (lf 7315693605)) (node (lf 3424599) (lf 936839992696242214) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 97867273175090) (lf 1597575)) (node (lf 1351843) (lf 711647909048991760) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 122607358541872) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 927848735823216664) (lf 8781695104366632828964) (lf 1006739467)) (node (lf 1053936882281627786) (lf 774702701744455704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13557596300) (lf 1116987273641410604) (lf 13557596300) (lf 13557596300)) (node (lf 16577880243) (lf 720654015100207116) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015053) (lf 819749701120606252) (lf 127555160834096) (lf 97316511015053)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 974937) (lf 1144014369366425654) (lf 974937) (lf 974937)) (node (lf 8523817025) (lf 738678309348737038) (lf 8523817025) (lf 8523817025))) (node (node (lf 1261056275853246472) (lf 139646432993338) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638710399027) (lf 1008911876090232860) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820701) (lf 9371954909019137376334) (lf 6241820701) (lf 6241820701)) (node (lf 3506485) (lf 6494019607249497178132) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 1098982773421408318) (lf 10000343173)) (node (lf 30239724216359) (lf 6715389541134645952528) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295801989) (lf 900812289283047464) (lf 14295801989) (lf 14295801989)) (node (lf 15638241481) (lf 6936606350433440595976) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 100066497314844) (lf 130853024677926) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 9371873825534146887724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 846764700271607820) (lf 8121147447) (lf 8121147447))) (node (node (lf 6493974569610265067656) (lf 1144008874291871788) (lf 114361155321906) (lf 6493974569610265067656)) (node (lf 11879686289) (lf 1116979577059786780) (lf 11879686289) (lf 11879686289)) (node (lf 2023647) (lf 9150593966940080570422) (lf 2023647) (lf 2023647)) (node (lf 3244301) (lf 6936723447322287325198) (lf 3244301) (lf 3244301))) (node (node (lf 1946378259) (lf 954873085252239432) (lf 1946378259) (lf 1946378259)) (node (lf 4362575901) (lf 1144050653250650140) (lf 4362575901) (lf 4362575901)) (node (lf 123709957996704) (lf 116007872856076) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473729) (lf 9002812830075578630164) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 878294295977984016) (lf 8560054952304818077732) (lf 11208302727)) (node (lf 26940786663433) (lf 819734300911386640) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 9150449844055423057960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 846764700003172360) (lf 15772246187) (lf 15772246187))) (node (node (lf 81604190059559036492267526) (lf 139651063988252) (lf 792727000153718826) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 819738698689396760) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 109955995090990) (lf 15101206735) (lf 15101206735)) (node (lf 136905641238745) (lf 7010528436916257636364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46731190509573) (lf 136352529055790) (lf 13154222148) (lf 46731190509573)) (node (lf 4094058533) (lf 900814488306286620) (lf 4094058533) (lf 4094058533)) (node (lf 8120901657) (lf 1144027563506122810) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 127552879132686) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 1117015865977405536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148527) (lf 819741997224280094) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925315) (lf 1826976) (lf 1925315) (lf 1925315)) (node (lf 3440975) (lf 747687708834709540) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92919001325703) (lf 1116982327450206224) (lf 104464611000356) (lf 92919001325703)) (node (lf 128104984289417) (lf 8265006115321614434320) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 1008900880973807660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773485263) (lf 96766150443016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 1116999920575774750) (lf 7674692304856976687146) (lf 26939175854093)) (node (lf 61027123601455) (lf 954846689523875864) (lf 61027123601455) (lf 61027123601455)) (node (lf 1990867) (lf 954876376337989678) (lf 1990867) (lf 1990867)) (node (lf 2048244) (lf 104463000387596) (lf 2048244) (lf 2048244))) (node (node (lf 10268893331) (lf 1144021519950659638) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 864791188308672540) (lf 34638307680295) (lf 34638307680295)) (node (lf 679963) (lf 8265096213702441074752) (lf 679963) (lf 679963)) (node (lf 3211559) (lf 882793497827508244) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910161) (lf 9150269686876188377104) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019871287656606) (lf 1008893184392511518) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241477) (lf 122606553235492) (lf 15638241477) (lf 15638241477)) (node (lf 3440987) (lf 11409817642) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 13154648132) (lf 1335443)) (node (lf 1351717) (lf 8264852992934283558928) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 6715389554328785485864) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 14966833214) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 1008913529116033048) (lf 6936741474914936373286) (lf 10403029131)) (node (lf 26941055131685) (lf 864774695634042904) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556295) (lf 7822284272944942678060) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121131123) (lf 6272559594774731063308) (lf 8121131123) (lf 8121131123))) (node (node (lf 114908697059465) (lf 864785697394393132) (lf 7010609521500759752752) (lf 114908697059465)) (node (lf 35737416622097) (lf 9371954879332323426328) (lf 35737416622097) (lf 35737416622097)) (node (lf 581655) (lf 9150449851752004452406) (lf 581655) (lf 581655)) (node (lf 211114286383168) (lf 10738581518) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 88520954912905) (lf 927847087293972544) (lf 88520954912905) (lf 88520954912905)) (node (lf 94902964506261946789871642) (lf 954873077803057180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778271) (lf 9372062998708729348180) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 7231889370199221420052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 91270471270436) (lf 11074117765)) (node (lf 100616656707719) (lf 7600833256674315042832) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 7822239234749645635624) (lf 5302198343) (lf 5302198343)) (node (lf 16712016041) (lf 6936615357632695353352) (lf 16712016041) (lf 16712016041))) (node (node (lf 95117487743109) (lf 105564055535644) (lf 7674692302657953431590) (lf 95117487743109)) (node (lf 33538124849165) (lf 7084306412609045069848) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 9150593961442522431532) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252850312) (lf 10939220014) (lf 134152364916786) (lf 7674638256168252850312)) (node (lf 12953460881) (lf 819747494782369820) (lf 12953460881) (lf 12953460881)) (node (lf 2023575) (lf 927847081589604410) (lf 2023575) (lf 2023575)) (node (lf 3408145) (lf 8781415869095107444750) (lf 3408145) (lf 3408145))) (node (node (lf 10671579283) (lf 954876381639639118) (lf 10671579283) (lf 10671579283)) (node (lf 12886450348) (lf 7084306415907579953182) (lf 12886450348) (lf 12886450348)) (node (lf 876647) (lf 1004399483456716814) (lf 876647) (lf 876647)) (node (lf 3178821) (lf 9932996628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 107212047761424) (lf 6567833613938326896676) (lf 13356032135)) (node (lf 57727649128485) (lf 9150404794865009737744) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 8265096200508301541416) (lf 128106595147973) (lf 128106595147973)) (node (lf 200118431989804) (lf 6493992579054663139336) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 87420906365063) (lf 819744752982736926) (lf 7010564482205951082538) (lf 87420906365063)) (node (lf 792728653582860428) (lf 1008889885857529880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712329) (lf 136347495383086) (lf 1712329) (lf 1712329)) (node (lf 1121531563521933528) (lf 6567833600744187363340) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 83572884127876) (lf 107214597996598) (lf 130857453863016) (lf 83572884127876)) (node (lf 7852154917) (lf 1116987273641295900) (lf 7852154917) (lf 7852154917)) (node (lf 14564368537) (lf 1117015860944044090) (lf 14564368537) (lf 14564368537)) (node (lf 3359007) (lf 8560136005003482988558) (lf 3359007) (lf 3359007))) (node (node (lf 88521357615247) (lf 1144037463741677664) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 954849988058660894) (lf 69823216705583) (lf 69823216705583)) (node (lf 1597603) (lf 122608298491966) (lf 1597603) (lf 1597603)) (node (lf 3211601) (lf 11007164452) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92918464454789) (lf 734173610880778264) (lf 130852890460196) (lf 92918464454789)) (node (lf 1044931881915957384) (lf 8265042144118633463824) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695947) (lf 7084369473998944649260) (lf 1695947) (lf 1695947)) (node (lf 16040730801) (lf 6936777487219280986120) (lf 16040730801) (lf 16040730801))) (node (node (lf 44533509398543) (lf 878296496611885096) (lf 855777394937020458) (lf 44533509398543)) (node (lf 61026049810471) (lf 7379562404179991855128) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632900) (lf 1008922871206674478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1999036) (lf 134149814779916) (lf 1999036) (lf 1999036))) (node (node (lf 10671546515) (lf 109964249595962) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 1116992771199516700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608356753915930) (lf 9371954901322555981888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195179) (lf 6272631656766815633428) (lf 3195179) (lf 3195179))) (node (node (lf 123705863905425) (lf 774698303697944592) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592317) (lf 7600923336363444011038) (lf 4362592317) (lf 4362592317)) (node (lf 15369543845) (lf 1004407181648838694) (lf 15369543845) (lf 15369543845)) (node (lf 3375457) (lf 93469226663978) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467c61786bd0b4a23f447f92a98d4a1aa437592a8a5730fbc95552b782b249e295ac15324f313c493c52b3868a4ac63b381b110121eaa957c6bd255b1694955c6eb0e194aa638592998cda19c42f052978ad606aa949c83f0ffd49f63af81d6a4ef169c1f5818503d149be2b5926ea33f2cec93e919f157a30840dd869d0d5630a427881590a96140c1d89276a4fb165c94b519f967630842b583b1233e308c3558c2924fa1c645dc8c2b0b4e07d42da519fa33e4a5a945c5a1253146fe0e080db03cd467e6108b3b076215ac37391bf0d3a165c0ac919f10121eac9458bb903e610441e083eb03620d1460f528b9676165c278869d252630ac2a2928b0a054a4e2d09292a33f13c43f485030a8a151c615919f18494a062a584f125014a9e40392a590121ee2951c4f10a9605b40aa81910e8e1d2441f883b0ebe1f940eb85730a054a86360929f8ace18f4370483d907e20f294ec63d0d194a6e07a81c8a37f46fc94b52998aba16d294bc6ab18514a562208478a51b167c1e381bd03ad4a161a2836ea37f0e9c34e83bf250a4a346159293177207ec8df529396764a4c2cb84f1036a49dc281854b157a08048df52938ac6054c55e82010b691f2e3f2883b0f954a3659d859709e21a742a2928d25230564281528d877e2cec2cb83a70fce20bc3ab928b17724a341d381cb03763082947c34507454a360a78153157a49d62b59274a5171f9c41787570b2e06d4944c15903954a1659d859709e20e9c34e85a70b422ee461581b50a8a4a1493c5287905e1f9a942c159167549f61ea927ca50720ec42052818a06064493fc7e510761d2293ec59d0b2e13c434e81b502b2072c3aa8757107620bc3b087e703ae1464281527b8fca20ec3b052798a0649de3f3882f0eae072a93ac1f302f206aa939c60b0e1549c635e85a50c5a1784379866d0e1549be0be81aaa4db169437586bd0e1619c433686dd24d71a9435485e0a4d320243b35267a34a072a932c83b0ea9498e3af883f0f6149860da918b24bf072c92ec75f107e1d4a92dc55d0db949662a885aca4af07040f442238066088a92ac42b0a19476e05091daa4a7186c30c8540a4a31b2438643538baa17640a58352a49f17642e680570491493610d87df239a0a5a925c8090e9d492605080c6a40f17dc22f86448edf1dbc413881f0cb50a6610d80a105a60a623b6d2070ed948663089218a48f02ac2c85223843a488a922c56b035947be30b865323de0932921c6990ded4906326830501360a3a91fc21d06a948f6308826d241148ee3499220a47314a429585aea46f051c1a6c21d069948d637586f8a467026c17e828ea463175490f522f83ca0fca916c0a7052d10a620b84288f8b1ff43e2522b807a057a914c2cd053111162228022a44f105c27e8426a44b08742e685d5049a004c1aa52238022006412685cf06a948860a3921f843a0d4a90ec6470cb5486e2ad85408dc7011428481668db71b6c29586e2902b209c40a521980b6093239ac8390e69485e41f8828a42b19542c8517b904e207a3a8c21722f51cb63968750a427162c24a52118c8e1814907c65b0b82206c41b880ca41b017c2a0520b842e00fc16d822aa3b3192410a809923b1482602d8248a40f20e43c65205848a091c00885cd0535480e2fe9201842e08b28ecd1d9051d208600981668e531ca44104775906e1dd23bcc217008e17fc11847238e461de28ffc775106e1e2a8fec41d0b210d462f080230486178401186cb030e0e4a119c2170bfa1a4c119800b06a1477610b91dc8eff20e43bf51f184ca085c8fe822f0b8617148f851fd800e002412485cd052d47ee10b8009046547e62fe91f5842e47d28fbc217046547d601f8232a3ab085c8ea51f38832011c2ff843a8efb20dc3be51f1849247be0088296a3db120c24a51eb8e6e47a641387c2a3cf085c02385ff045d479640f91e3904e1dba8f0c657015a0a628efc69306a547762fe869306a6002c11951db8ca60a5a8ecc65d23af1df441b881aa3ab0d341a7800b0b8e08ca8e9c215009e0bf411c40ef907e1d7a076c0ed002203ba8e8c6930d61457e368915ea39f01343038238a39b02b42c840a98a4e149405280a90b2116be2d085af0e16162c25951cb9586055463a51c9904a1f3a8e3c5a10ac213ac2d951c5802e001c2fd843aa387168427985590a81399612c82511cc947062d091bf8ac616d28dec5a1099a11fc25a446981420b34063445f88d2117c2a051bb8caa0a5a8dcd19103de11ee0e0802288eb11ec2948474a36f19443278590a36b12142c8864f097546ce2b481aca36315a40d751af900218ae41d87e48c5318ac2dd8628a35b070405751ab8b2e14040e491a98fce20bc3ab51a78b2a07242d691a58eaa20ec40051a3876e10123edc6ef0bc11cae39587daa343168c220847f099612d28cfc5a109ba16c28cec47f0921466e329829aa333167c2ab816d03b606548cbc75f107e1d1a8cac56b035d06c60dd83b10745069e0d8852d034d1f7e05582988993114421284c90f8220e43ef51938c92196a8c8c17f037e07ba8c7d18d17160eac5ae518d875a0ee464a518b8b3e06d48c151898786461e1a2837e832705bc0aa8192a30b0d141d4836ea3070f348c0c17503ad45fe04f80a30b2145f62ec85c522f7010c1195179828e0d428bbc2110445) (ReplayFast.packedGroup 6 0x4de69b98c6ea6ef0354637537582fa46c29b9c59f07c64602971c44125c54dc629e81a88e7f499439f47e990121fa23a2c7bd0e891d0697587408fa7158c9854197907e1f4a0c6c1970a3206329b7c6212622326a9b6c69d0ded4dae1f287d8a6d31ad437c869d26221b4c3108c9aa63316840fa9318a6cf1af495486d90d3649c29b2cc770d724d8e0b79361846e4b6c1c0931d0f614d7e2be857103954d760a781590a1e32e29adc4df09314d6697587b4a6af29042618cb08a1f13cc28753558a32145c1c05341897a1a3299cccb9261f13c42a481590d46165c28152d389e64b4a92ac4f324a94c0e310855300d610fc260845aa5b70c6c1e58404a5571c5c66052918e3630be38c8cc2985b14b429f86dc98571afc31686d8985316542cc86ab193e13c42a28c23235e16b2613c6350d0930962a086d90c7a1132611c69d0d564a4464f450b8e2a3292218c4310a1530862d286bd0e19307634e86ab197a2ee60a892808a1f1aac2874b3b8a964c3a55ec31b2009289663786b907ca08dc0b7855111ff0e043cd883f0e8e21160a881908fb308dc1c04789862221141c6c8250f110d566108c2b071a1f6459d81fb177206d42cf8201157a05b447f8c2d0aae28942048355268230bc0a883e125b51f6659d8c23185616841aa92ab1772308498183c7185e1b24375870b183a19940da859f144a0e9c61593110cea3094613843f01aa07643af8765107e20943a987d9261612ac2ac85650ade30a455e932d82a6072a955cc23185616841aa9303185e1b241f892aa944b289495d8c2ea60b4b140c84a2598560e3447f8c2d0b3a4c14100820303f62cec55e8a251772155c0b681b518420f840eb875f107e1d1c9888c2500d205440c74c2b98564cb499c535383760ec49a8c15103954d3e29e853b071d4d3634e86fea69711fc2c853498d4e17829a3c47f09294d0e1248390871b0e341d38b3b184206ec9a185a111fe30b42da85430ab230a499dc1590b2e1a8c93c438da67610441aa933b183a0fac5dc93430b4223f451280cb0b6a4c442b285b7184a024c55e84d700d203b471d438b871614fc1c6534582da4a029a1d33b265a30aa9a0c6c925594cfe0be933d8abe06aa99dd33b157a4ce499e8a25261a1584612809300d2395299ed33526714cee99c85a126314ce661188ff185a1c6c6155337810a46c299ac5a111f94cce315882aa66301f40398022a65f0cfc20a532d86aa23fc6168715185e4cae2d286eb0d920fb43865329837a4c92993c56903554c961bf932387464c863ce931f90761e9298ec83f0f354c6e1a29134a63315942da5217a42e1e6a98bc83f0fda148a98ac6c30d8e1782989c55f0a1d4c462d084e90ac216c295fc3571fbd1eee3de87baa573211460fc8250fb11e7e273849486ab307c59d8355257e4c44293852b0a864c4c51292b91772167c0da81750f3e30ac2b08565184a2af4034931503294ae647f8c2d03f630ac38a92b9185d4c4e0fb931917714c469888bb9263228943cf8c2b04022af447f8c2d0aae05d40da859f262d4b9603481948f3f06d42cf88ff185a153c2ca8715185e16943cf853b25ca16b498987fea5cb169425e84c325c94c660ba81b50b3e23fc616820303fa30ac55e854f262f054498b531191fe30b42d381f703f607cc5128c2b157a16642a785950e2a05bc61786eb07de1c3438785310cca19d460e8c270986033c2d687ff100620fc41787d30e9612a40c8843f029e054c612925518514afe1aa8b3b183e308c98c9311177223fc6168c230e3630ac2b0856503f230940498abd144a0d0495f80691ced4c6647f8c2d18461c6c615930b8b424b9a1aacc1f06aa4c2c5dc531783224c563a39313907e1d7c8c083d918411e7e0ba859f11fe30b438a8c2f0dd61c341e091810f3e3082988c54302ea23fc616918b0ebe20fc3a3871b185615942ac8abd18524c3e0a98190a61b16842da530b967623fc6168175036a167c61083d923021e7e3b1882f0f3e4c2635b9186a60723fc38b8c2c86ab2cec47f8c2d183e0d549818c2b0aca156455e8c2902de165c0a993078d464a02981c52d0a5623fc61693090e2a4b8461748fd89de16da1aad303260e30bc1f78c210b4e307c47e86eb0e1a14fc36181e9183a06fc1eb8355068a4052981c5a726064c2647f8c2d0e36308a983c5a7260623fc38a8c2ca60b23fc616871718454c0e2da8c2a83630d140d853018162043297fd17f004512e626d84b8a5fb1b0436e519f80d2063a47fd19f11fa23fc97dc6db0c6a18b497cd2f50bc21bb437b422d8bf208b297bc54d098a16b23edc6350fb54bd637786f68ed31ef43b452f389ca16ca3edc7db0ded4bc63b1837f25df20bc3cf52ed90064bae417874aa5d31afc35d85e0a5cf138c2d852e5984e11fc971c67509654b862d283ef03d2163c38652df82de0f6496e527d8b3206f42d687ff107e05b41ee927ca5274a4c3af52dd8aa216640de92dba582075a96cc6f30de2178234dc4f70de21a6a96bc0e309694b56279850ea5a710ac28552d18f7249a40ec52cf81620732966c4f30a154b2e4048806a59306ec1d681caa58f072c962d2650e914b0e0da816d24be075a960d197032102560b6928c8127024c0038094a4e318d493852bf863e307295ec61f0dc14aee37586faa5531af42d292a8a33f)) (q (ReplayFast.packedGroup 6 0x16bc3af87e50dba1d9e9858cc08dbb0d542d7875f0fca31fc1d683c90dba4a423a7c767254a101236ec5af06aa1d7c3f28c7f075a4c641e486e706aa31dc18d86dd06820efc88846dd83e224c4497874f196633040bc835518ee0c6c33387890d82465437086dd24de01cc316923b26851e2663b8cc10b3a169c1fa8c8703da1ae411b80c90f121c1263fd30b19291f966148c7f075a1f94948c3f925070efc8a24c7f875a06ec2ca83c9078632bc645854d0d824e1c36e4807a54e10123f2c7e507920f1463d47e58fca0eb42ca85990a9a1c6449c893718f60c6c20287b91012201c97b85ad148e12fc3a78cb698531c6464c479ba6de10123afc3550b5e1d7c9d3879b0ac230ba3aec7bd0eb91e6e3cd929118fe30a42ac92070e2e2b4c65691811975481e56a8caf197a46060368a258b2e054c3e7c18d258a4b223cdc565185d1d7e2d783550f361f3c98892830dd61d7c64a918f197e06ec8c09251240d1d7e94186eb0b32165438d8ad3192e06ec1d68a25275e1d7c5e94a25875a1bac9288a2527621eca955c3a70df149e60368a3ca40f2b4463b8c87078a1adc9b1479b8b5e0d543e792830f36481c9888c95231e06ec8c0d311192a2f441e386eb0b4a46049d652078dd6166438d8c9717a64ebc0dd83ad0ebf0f1c93c8c790ebe0c6c41f87b108091e6e2d787cf25061bac1aa931924a2481c64a918f197e321c63b83c30d6e08dc96d87b1107e1e6c1a2837ca40f16bc3e792830dd649440bc85a506aa165438d89351266325c6448c7903760eb496d87b310761d5496481cd029e02c4955834109be1a243468495093219b433886370b0e4c5490352ab82f207c404281a8a5074c44617d283185e32fa941c71b25551f3e9d387cea303167c33a8c7719660c6c06a92d08f9f0d542d787cf0b5e4c2c6144c7f992e1c5c64c4c29a55632fa3e7d2910dd61f3c38d8cac8f9f1c6c3e781bb075a4a0c364859919120f0c6148bd323021d7c41f87ff275e31fa614c5950b3230a43dc8809100e4bdc63f93a314894a0e2d285990e1a1c2c1e0867518fe1ffc403883f10121d7c3dc8c2924a21c6c93ccbd318f232d406a81d898ff15342ca85990e3616b425f8cb498531c6c512cc7925b632223f2c719195d1f3e38d8c968b5f16bc3e787d319411f3e1aa85af0f9e1f923f3d3b110011f965648c8d03761f9c65285a50dd61af43858675193a28942ae8567193e326c25f87e4944b1af4490891f18511f9e56485510376289463f87e70aba159c64f8c9b09e2054c3f284bd097e327423f8491092a107c05891aa8fcb054c27885510b2a166492c880110761d543f281cb0a06308e1d3934c8fcf1b042a8859526a605443aa8757107620bc3a487e7031a308c03686d90c7a326a512ca25159149b62cb854724f136a694187a48f9f16bc2b5891f124236a43e7930b194136a62b5926c98534aa436e47cf8b2a16bc2b58c8d037632946148a3b0f9e2f2c9bb8c9b0c7a13b404284790a760ec46d486d90d3a1aac64f854524f14dde2ca856b037615349598c7f0d821b7434e86ab193e0ec46d49278a5670f8437381bb25664df2614c5950ad632340dd8c29193618f41d88da903961d4c41f87a3218e31fc981c6c10dc1431e37383db036136a60a781590a1e327a614c4c5077e30a437f4da798561b7436d86bb0fb51f3e0bc81f10f9e1fb604291948f9f248448f874f03e205e42d3856b19364e843e786c1232a1b8493786dd00e601f431686ab089a059c27c85408f9f139c63f8c8d194a4e6c0f881790b4e247c1aa8c6f07ea08dc0f690c701be09123a7c1f102f2169c07181e7037e070499891948b5f0d5465193ab26ee32842d08ac90aae4c4464d806d26f63294375874f1796494447e8c7f1476024c35b816f1b52369c4228e550e8e1d3441f88250fda1f3c2919391260610f42d88c9d0a5619d42d7537b99464eac9bb8ca1191a06ec2ce86e715920d549888c9b00da155c27185a10b62156464f84f10b2e054c0c687470e9220fc41d87f30eaa1f942bf81c90a0211f4058841f092523f62d081f911f94dde5648557191a06ec38a8ca50dd64ed45e5937b0e8e20fc9d7875f26ee32729dac6eb0b2a494463f816f276721143a493b190761d549a953ab99464de49b48ca0a6f31c549d553778dd616942cf937918fe1b2438683c126ee07629d7c5a50cea4eb6385870f0d920fca96bc5a70882135496b53aba74e32929d4c4df0d054e9e37593a4a4a3169c1f89250a74b0efc37d53a38b4e19d4071870b0a7612e29d0c4bd0b4e247c49084bf193a038c23f81e7096a12540df81c108924e7e0608022a73b13c4280539b87be31ba9ccc597260d4e5e2d085b50b624e562778204a6df49943d953698aca4c2a968d2d108091d3e564816d036a167c0e9855726f61d1c3a4874d0e9e20fc41d882510121d7c3aa87cf1066075c1e08ac90aae4dbc2d093950a5615643868c9f194a165c0a99369074e072a9cacac90b4216d42d88205097a13ac26c8c9b193a01b49c9c43f08b54e4698884d719364c0c64e538f8aba143a9c6c69d0d5632e49c5c59724f14e262b586dca70f1a7435592b719794e1635e86dca70724b449592a898471aac61184f1193d1c9600287fd0e494e061d386faa6ff05b40c8531389e64c4a9bec59f07ce46029bdc16d1089) (q (ReplayFast.packedGroup 6 0x5b40da81d50ec249940a881c8a7bb4bdc65093db193612fc64e847f27b2328c25e820901c6142e25b86750a154f6e2d7833d25ee12f4320868ca7b34bdc25e85af27af18fc9eac33d0d194f4e92e81d4a7a3156498653cf828a079a9e6c17f00454bde27392f68dbf187c36f53cb8c561d5497592c38a06063c34e851f25854b8e2c992e2a79311fc259476da2ee1db419653c78af6129297bd2f720414f160bf814ca7871f2c22b53c18c2e09329ded1e322ed4bde97b93bc8fef1bac38747258e4a1fda9dfc15103194ef65aa8c8d03f22f2c9da92b5959205b495a8b3aa7771b2438653b98ac216c295ac1b50e8e03bc95a4c8d95922d546468ca0a76f49fc0c7411b823601fc8d353b5993e4ec62ac85b0a75f156c92a53ad8ca60a5a9d5c0470bfe47da9d1c67526d71bac385536384d20e428e7c6eb239d4d0e2ca939aa5ef4bdc2728ca0a5ef2d545648c8d8b2a3232390c721016d4b8e5aa8ac9191b4e6c400926526a63232961d36308b54ade2b3864308ee14ec36f52b583ae31bc1ee8c8ca547158c2d847378dba1c2a390c7210e6d49f622084708b5f16bc5aa5233806e00ec286522980b21502902c435259947be0c080228fb718b43ed51d98b364d0a63fc55f18fd132620b84c8a39f4e8c9d751b98b2e4ada8dac59f258546ae2cb92b4a34f169c8dc518f89e246aa732c599234d20fe35c936a9077154493e48398b3e4a8a41bc2b123b120be2d191b48327152c0c9482d86ce463a413c4d325c512e62d184b8904b166497b42238be6088a411c21b240920762f1921c9033086c914480f842648ca406c21b23dd202612b8e648f7b096c8e7429584320a520ecc59f03b108e61098238847b084c11e428f842a0a3a148c21505210a3610a828c884b105c2124427882e109a211c417084512962cd84a48a0713c428144ff89e213fa0eec59f03b907562cf81d483b7167c0ed47058b3a1c12255c59b095512a62cd84a88947166c25144a78b36129a3d6c7bd0f591e663de87988fe720243f9475b90121d6a390c8270e411f0641c87c08ffb20e440e4785904a1e123a1c8250e851c9e41787268ff720bc4164795905e1e523f7c83b0fdd1e4e41d87928fe320fc3f847a3907e1e8a3c3c83f0f0d1ebe3d788228ff31ebc40c47e18f5e1f823e3c7af0f8d1cee3fe873a8e5f1ff439745c1906e170239cc8370e71170640685c08fef203c2e0457f8ff615fa3fac7f70afd1fce3fc857e8fe31fcc2bf47ef8fea15fa291c7f10a451c9e3f78522800b1c9c00247218e42001211dc21304754e860ba81d78b3e075a9cdc5510b5b16642d65391a6ee1754149938d8032487a969c55b25a54e1e0bc81e8a307167c8c152738b4a49ca979c5a125e54c0e2b59302a4af169c92b537b84064cd22dac5a50b69486610c9218a4830854920522d843648b2904c2192411476e10d91daa3a317f48e851df843a477a8ddc21b2375466e10d919a8463085c118443b883210ea3efc21b0fbd053627c814c845f085c117422b842e08aa125c2190495093610c824c8527086c14945b78b4216da2d8c5a10b61092610c8248848f0864123424584320912289c4f30a251436279850c8a2313cc28844b58b4612d22dcc5a10b71113620d844c8537086c14d537784360a5214bc21b052d12de2d184b68967168c25944bb8b4612ea389c5a50e251c2e2d2870a8e1f1694387434f843a0d3a8bcc21d22f14d960be919483db169c0f641e78b4e079a0f4c5a703d107ae2d381ea8e1b169438647118b4a1c4226ec56109b91a6e361869aa47b086491e51e1843647828f8c2c923e146462d39190a6c7187c36d41ef8b4e07ba9b0c3c10ecd4d762218540a68707542bd84a489ab110426a8478a5db004c0b252598aa216640ca92ed24b14b760b692dca667159c973c63d0db14b4601a808a886313cc3578430a4e71b1c93952a58d5e1a9c94c52918dd64942903c60d0c8946fe2d184410a81463e1b49074a2f74c7c3b04c7f835606bc0ad93309853169c8df47ed88ca15022d9c16f250113762d084dd0b651f9635e86e08f8719748bd87c28f9f05f40d647cda6661b4a3d2c0db01be008a3c4d2c703191d9e2cf816d03ad1d7e2cb8153259108b610b822c8e97053c0d546dd8dde1bb42f0450f8ebe143c2b5855d0b5e158c1aa85670e964e9c36e4755905e1f32280c4f102a64b248d485008e9732ac64a8cb923022b4236ecc290e32481a287d3a70ebe16bc1aa86dd0c7a4c44287874b19822b4464a918f03761d5464386c10db21aac9ae8cb90a964e323aac3c926224d923a5c63d0b2a30a40dd83ad0e322b542a8875519160f0c3a547558d824e1c36c474b8c7a05bc60e86d90d664d8463d450f8dba4c443af863d0b5e0d54981850f18fe33048c78c8707924d7435c90c7068a1e943d1883b107e1ecc3ce8791080a0df4128836a8a1f18f461483ad0b2a4c0c38c8c8b0a1e0f0c93092c917aa1d6c952874b080a0c94523450f829e05642878cbc8e9705e40f887ec8dbb1d7c2d783550dba1e243e787670b5e1d7c1aa874b272e169c973474b87920eb40dd8cab15a201b45128cb90d56143c0a7818d0e921d2c41d882f0eaa1ed40e3840501620c9452186f709ce484a3e7c5af0ebe1b741aa8c7f0f1330a42ca8719195e2b54903806d0a1e053c3e746dd86aa) (ReplayFast.packedGroup 6 0x13149e554af80da063aa56c5670c7a11c2a55c61104994d860da81530b2e140c8d587e3074e03bc9b0840ea953139c09d54a7a5d647ba8cbc1fb179e324c8f7919725c5528e34e85030fd61d749a98bc8a943152c0a9816d294e4a6c34e94a3192e4c44a018cad29421d8aa53c1b50a96054c2cb8a4529461a7428187e301de1d9c1f48a34a94b1a8c66154a38ac64bf294dc16d036a152c0a98597276e140c3f187eb01de1d7494d81d4a9434bac8cf549f8fe21d4aa4ac1530b2e5254523928125571d24375869d24ca4aaa93dc1d724f6140aa4ec203148a5194523549ba4ca072aa4cd3531925525e01f80c6a92b501c51b549390064bac400926502a6165c1d381cb0376501c63e5491a80e322aa2ec5030fd61d74a2e548f955a06d4a3dd1b907622b1aa2ed35319294fc6a1881cb03762f22961c3ef255d10f628592c3040607ec4ff8b25152e2d6c2a5931116ae1f4c5af93f116a24cac5b086b516a6152c278816d0b3e1b9ca0183e10ec649a43938847087a10fc3828b590cca513e26b93c8a7e34c445ab806902da47bc3a380ef28ba2d3a9edd3db09514b0e2858b5d28f64cac5b092c30e2a2d7a961d47b16ba2d6c2c98a9728961b0494f8b5727e2513c2628069104a2004401862b0eaa4bac0aa92c2a7e351ec9958b61152e2d6c5ae8b530dce1b0494f85990b2613c4a2581d3037a500c103876101de0cfc3f787ff08fa51b425e8c9d0922125431a93f0a8f72d745ad8a9728962d440b7947b16be523ca278b2516a61c545b086eb07de1c3c5a7867507ae2d64261946d0ffe4c74984548f96a22a5c5ad8b5d16a6055496f547b96a205bc45888af291a2d8435c8b5307b651eaa46d2a9255e102437f5487a90e2b52a45d32b193206f43b383dd18f54f2e40093cb100552260aa8190a90f1c5456954858e2a32eaa41c7151931520663c871518f551fe0508296a8fb2d7c38a8b60a8f70554a3cc34503220dfca3bd31d0e8d51d626784b6a5a3015c96854738676103aa38c1d70782103aa2dc3e928b551be33a8c90a8db164c2d6546b8cea12caa34cc8f098a3252a33c0ef0ffe2092a32c6eb255e518e20486faa8c3182c96c545f8c1617d42f0545d87c6516e06581daa8b306f4a2bc3dd03b12b260668ac9094d515632186e0a8a703340ea545187da4b643865403837a500aa27c9ff03ee2c92a26c16f02da28dc0fb8bc6a897512c56785511971512e2a5854515a151263e38772923f1adc369450b8a164da448f4ca38e161c3433283c1194612a29bec1b526f9511e0da81d6a6f311342a04ca38fba1da40ec4ca181de076251dc6eb0ded2486375855f25aa4a945aa870a923f28ec650850b123e2484a1f9379194551162408658a887120c24b544182f6023aa1fc6ab285d50f604e80c6a87714ec23c543982fa06baa1bc441096550d66148c7ea86306d40e54ca580ee05ec9224c9f8cea1c2a64ec4e70d19326e2b5942b16ab14fc0d54a3b9476328464d8c9f0b2615145aa8ca5286220042d684bd097e327423f919d092a50ce02085fb087550c634e85930a8a18ac0ac8502994b142c48f89210dee1bac6528715194650be2b58da6a85b03340ec542b8ad650a631f86e0a84f0384011542580b60932a11d3fd0df94676267919ca8434a4c2d6541f8106069aa0ec6eb28371af43855419810606ba7f7c63b0bc128ee6508c9f16aa143c7f78a3b0a1602240d34fef96aa143c320850b0112328464f8fef283228ee0a786410a1602242b485930a8a137c23c84750882107c64e939d0c5620042d684c327aa28eaa0cc50b207302248d94fef8ad214f40bc847909da082a7f2d0391fde09547f254178a7e06ba402cc1f100950560bc81aea82350442815413a73a5046315940f900216b2a06c4bd0b594fb61d381d0a5c70f640de93a0959315ec0ea450b9592142c646c4e30b6d16be02b827a8a17142c51d8ca125c6327c64684c50b5e156c64d52558ab6137c92a842b27d94b8e650850b14764b8c25e84c50986326c64e940ba34211fc24a8491013a502621780c6a80f05bc59d540587e207a22d7c50b147616bc25e84c50986326c64e8641085649f2a01c3e10ecd4f7697593dca80318fc36d53b7a76e140a9ffc75508ad2b262858ac909c608329fec58b092d4fee029808ca7f305b406691d8a7df004c0af53db983e1d9278ac15525012f2e36e85909593142c9ed93ef0b6214a49d88ac914764c4464d80691d0a2f2c01d803509312f2e64f8ac916aa054c2858a3b011a004c0298161237a3c545e58c9ca7ef155c0b791ef25021d2434e862b0dee4e742c5841f09214fd62c5849527e712449f8c04108754fbe2d885292622326c51d84c1193a11fc8de84950922027402080c6a5574aac0e553ed8922126424193eb807a031a9f4c5e127cf121433784b2a7cb19bc2f053e38c8e178c312865d0ffa204a9f0c03701191f2e00c815e88bb11743e584fea7bf065c25453dd8ec61f5c8ec53db8a1608329ecd3150e154ed636e86faa5ef30ac36e86f8a56b120c24951ef82de0652637c43f09492f2e0678c6e830f061c8f7450b8a164bdc25e85b725ee12f428593b50a1607e45e592b516a9142e2d7833d27b2328c65092f7097a2b249ed8c9b097e327423f93dd16aa4f7c24a81130a154f7e2ca8141027e02c406480e31796)))) (q (q (ReplayFast.packedGroup 6 0x4bb2a48c043291f17f48fb548da91a0fa41ef8be6a91b2f5c1f08cc4a917522c1ed83e717b1522e1f183d707ca2fea9a2c593268952163518d30a8bb153ca2e547b8e2a3572a38c16d25821d9aa34c06924b151762a48557162d5136307860d0a8150262c98502a50b0ebc9424b0b8a8a152c2a38b0aa7ef2c642a88d9aa7eb17f435853f18bea1bfa9f6c34514b94f7e07181e6a79705bc984537582de06429b0c6b50d6e34e29abc16d17dd4c8626b85b68fd31e6441a47978fd21e5a94dc16f232f0d141ed86b9218e4c841bf477f8efe1e3221ece971c76040478e40b781124dd2028c50b087a014456780b7040607ec5208bcf036a05b49888ca90aaa01a48cb8c85265632f40a8818f0e8e03bc3b383e918e9465e1018a41262232a40348555232d02de567944b197202dc5e781f714824a6c9958cbd290a1654360929f19522094400926529314a6e0fb8595190a05bc94d8cbb108a4bac38a8803197a16b437583ef26ae19d4387529b990a05bc495892d291a32f442287470f46431c64940b79972512c56780b7190a4cac65e859502a2324c1f083b1236902de0b681b5108a1d1c077937318e9014621e850b00a207ec05b8aad036a4c4456585470fa62b4c351947aa4f34c4427193f50df5285620f919c8df349940e640b78a1601440fd8203087a165c0a9854b262202dc3e986f917a628545e680690d46140c3f587358e5a0632399c6e50c621c1433286848df34c442a586f929421a8c3998734a35f05b4a01876325d62cea37cc16d2656152c0a98a47195e01a40c7874701de522a05bd31102a607ec1018597016e1f4c37c8bc717a628545e6806909c64fda37cc16d16761d1c077940326fa31f205bc15303f6080c2cb91af0df22f545e386eb02de02da37cc1530b2e06d40b6949525361a743518c891986325c37583d90df20e9c8da51af83f61b3c2b194b1293a4a6c34e8c2b0db64e1431a893712724be239ad1af26c11cce2a581530b2e05b494d9279276d014621e850b2896014444188850e660e9c56381bb23721a7435192fb15a51ccea258ad10e662b149958ad50b2e1bfc34e873503ee27a40ac85030c562004412871515964a8456947358dfe1a74a25948e8e67165c3998ad50e6a0e9c56381bb218e05649a0c1cb260f1d6c3d547358e662b5437f869d0e6946be19d83548e6b165c0ac85030fc61e8c8638ac68e672214441948d15a64aec1d38ac703764cea38ed46d235e4c3a24dd29328d90146a25843d0a16014438e849b0e6a1a7439983a7235606ec64a473382a6165ca2587350d3a140c3f5872d09361ccc0fb83eb148651cc1aa928180ce063239ac49b0e6a32fc0a98163183b1a8c7e1473389361cd465f944b040e1ccc5e8473582a6512c2cb87350d3a517239ac92f12624bea24dd44b09361c542ce81530b2e13c464b81bb0dce4d4c3a9875724ca1fc4943880108fa05a69ce85ad083e12f4248416382d2002c0b1449b893605ac0b686c1253e054c2cb873503ee0fac1c78343183a1a7428187eb0f321cb41b7818d074e51cc1aa806724f13076360929f02a6165c36d863f0dfe0d541d392812796019c60e8c8ea50328f451c806d183b06ec3c4473582a6165ca5188db11b24bea24dc6c1253e054c2cb8b3b25021d24975869d24ca200c2d6849b03ee1bfc1d381cb037651a451c449b96761d2493281530b2e126c1d393f08e3b054c2cb871d190e05bc39a9307197d1cd60b7892f1262054c2cb92810d3a4bea38ec50b0e3a1cd40a985971676126c38a8749074e49940e581bb192d1ce638a8a448e6b05bc38a8c888e3b054c2cb873503ee1c740b7944d27961ce434e85030fd61d749a98c7c8e3b054c2cb871d27961ce434e8503276e18ac033880106aa16b419d863f26811ce636d863d0c5a18d4492892325f11c760a985970e3a1b6c31f873906a91cd60a98597040e03cca26871d0db618fc316863506aa2cec3a38735122e246497c473996761d1c98e8a37107e28d239ad31d01de4df441f8bc48e3b1a749404051887a054ca2585970a161c74028932b1982330c39a81f7148e1a8c281862b100216b441284bd098632bc65b847f2342467424a80e528111cd61038bd50e670cfc351936080a3054c2cb8051190e32fc0b7930680a3054c2cb80510e661cd428f816f19161bac1f7870f18d628ec33286750d3a320c28184c3019e4f7c3f147358b2e054c39987350a064edc3f5862b00ce1cb43ae880106aa52442d6833b07de040c9f6840e8e6b1a7451d94a48e6707dca2693071489126e0a98597269a4a02028c1530b2e081c079833f289a01445ea86eb016f4db49404051a6c201443518c8880a3165c39a85ad26c21a7451d81b50b32054c2cb84f12922330c3a38749016e1adc077931724ca1ccc0ea937300a2126c0e48739012e036239ac1b50ffe524c07794708e3b142c21e944b02a6165c36794b3183a4cac360929f195e4f2c52381f7067e52c40b693610e3a1a7442586db0e6a18fc05b94aea96724c4497948d19813076285843d2896054c2cb94b303ee4b0c5238c8b279605bc657863d183a1b6aa59c50b087a512c3678153040e03cca2694b10e3a212c39a8b3b016f06d42cb87470e9203bc932862b03aa07249ce8097005e02daa58cbd511b2236ca4654afa95e0d529e5c069104a) (q (ReplayFast.packedGroup 6 0x16b426192572a1e1f7c76f8ecf073a3b9292bc6751a5546961de932b18fa1be47f2840d29c64ab429886eb0e1e16943ef8861a212444c1ce90cc8df346947f283bd255a1b0c375870f2656495c37c8b7d16c6080c18c8a028df31bac38792ad0d860ef47f291a524ae4cac336939910c21be437594fb2a520074a7e4861927625b418c820310c14e660fe820114ba0c6466746f9a34a0e9c957932b0df234dc6898d3128ba52140dd91b88df31bac38783bd2a3219d495686c31fca469492b840d074e4abc99581fb04061bdc34e94c70b2e4e6468a8d2f19a21be45f7539982b24e640dd85492715531e666831914b5495e375932b07fa2464643891725320804a7d8050a34b0ef41d392ad0d861bac387932b2a4e153c8d28b5118fa246448b81bb24ad4696a93854f074e1bac387932b11160c645b180b30b2a19d46658cc5098606ec2d68a9ba34a0732445cfe5077a4ab436186eb0e1e4cac44588b9116e2dd4501929903fa54645b194fb1536058c1428b7b02aa3e6a445c54f074e4ab436186eb0e1e4cac445886314ae218494c81bb29f64cec52d488b9fca0ef495686c30dd61c3c99581fd03ee4e64445952f2a62531c56b854f2a594e66375909b17ce2b94a7d815102da4e6468855318dd61c3ca8c8285111654bca6383dd21c954be2a7888d2a5a2382445c54f1116237ca96c16d2609531e557866d298e54a45f555279fca10341de83a70dd61c3c957932b16fe322468a85950cea34bc668951906321be452f81f717dd544e932940e8df30a140dd83dd01aa076486890ff0ec20af437c4fe5a6561bac38792ad0d8e0ef4295930d2a263f94a93950d082654b411095190cea0cfc33e867f048e54bca98839d203954c66898d0f14ae130c810552f877a413484e90eb045600e412d8e72aa5b546461e95211861426e4ae895f253141ae98781590fd61e641b9505da0ba426c152906a8fbf478432987df0b2154ae295821729da47dc2e285c92a531baca7d9314aa4f544c95686c72656543480e8377048e3faa7f2d2ad077a1b1c9958fe52a4e54341aa552798fa093c636824729e5547612d903c9fcb3f941de932b255a14ac98686eb0e1e544c1a28c870a9e2d440dd891712320e9c3619257a53253ec99d8c849fcb544c1de92af26563f9464b834519113f96957932b255a14ac29f83bd2a264c34a8d951d24ae3f9420954f3846e3faa7f2d2af1322263c375870f26564ab429f81ed284a19d4a79833b067e19f433f8d550dee313453684c30bfa3f9292bc3451a2a495c1498cd12a430a147fb551da6564abca8992ad0a564c34a8d93c52a3a5482a92cb8d068a2dfaa90d01d278a5484a91c3d907c6337aa90caef16fe34549ab9070aa3b0e9c29f852b0356053ca8e8d15203a0f74668551f84e208aaa8ec345171a16540da94310ea603bc9b98cdea78b4f145f7551b9abe0d1469b55198ca64ddaa80c1bd295e0f64a80551795a62d7c64b8cbf1912432e0b790718aa24c1282fd0cb20be443414f9070a0bf0a94155905eaa2b00640b350cba1c2432c15b904aaa274caca719010aa2316540a88788a9fb14aca819507262a005ca7e550fa2fe1e94063550d8676104aa85d13f1f620da48365139a2721b4489f55098a924ceaa83c01f00424c523e6c6a30f99541601e8166aa07003400793149dbf540c7688edf054a3bcaa81d50305460ac48865503a1960af487055018f3a4c7c1cf54258c2e50920e8cc95016629aa0e3c1c70ae60742a7fd4ff0e2a2632a7fc71512de4a6c46754fd82be008c20c850ca9f71abc37b54f9894e53de2b785aca9eb01fc0a054f3a9e61c3c38886c725b153ce3368671262a4b64a5c54f18d1a12bc34254ef8086144aa76c043008e1432a75d2a50d1153a626f868ca9cf1d9460f87630b3e033421f87270aeb15d425254e58aae0642a70d2cd29c24b52a71c34f0d321a5c38654e1808a057aa6fc64108f1060e29e8183096a121c01154dd85d60be480047a5807a0104286447ba9961e94a6581ed03d6060c23d54dba62a1c42a6cc07f00ea008aa6bc09d01d551a626294688d17134c33a868aa9ab1fe43b954d38b161242a68c4910b161bdaa67c44901c212d2a66c2b720a152c638a8aaaa94317543584087810e52827eecfdd29620d741ac8fe09fbb3dbc80983631fb9532e0df817f03d14f161a28bf8a50b06fc9e241dd87b205d4a5781bd0f4249a40ee47978a061e5c94254c982a20ec47b954c78b2e4c3c3f5872d0eba4d4ca038be6a77b4c3c0ac83b1068a528a196c32d0bde4ef43c7530582a2165498254c5837e1642982d30526a5530e38a8d34a98352bca5992e2a6af05bc9ab53cd83064f32960c1530a9606d496054bf868a0f6499194aea97b15242a98b08a9774c34295852d25c152e61f7870ca94f155ca5347cd8a921f342814bb98b2e05bc5dc54b7836a1d9aa5ac55700d247baa57c175295d52ce93487a0a7b74f6c0ee54b19ee60d5c7b354af87b24c22960c17525824e82a52c50329471e5c1b750df87ae0a1486f54a18c8213b423a549d99ba1c5467050d5a1b21b4486a5493a9265284a4e90cf057e3b3aa50c29f056a0acc76a549d854e0aa47715493a926418c76082ad2091524ea498ebf0572413aa4cc29f056e0acc87d5495854e0aac893549385460a8476352ed800e) (ReplayFast.packedGroup 6 0xe41174dad84de558a6d5cdad05860afc715472f9b5637b2037c7710e5e01ba6d5cdab04c2388a6d6cdf1058a37da6d1cda31b5a09746f94da384be368aab9cb7b17120f6c5d855718e2a344aab7ca112adb284c38a8a0eaad72e5c5cc87151735384e1058125035936966f48da504c2384aab4c6110495559e0668dbaaab716942d3955b2ace37fc6dfcdbf180d559eaad85a50b4e2fa4690956587c2342a41bc5ed106d558e308805704955586324828eaaaf33a4676871519d5368e1318da2a3d7185c1234e2d87d2351a672cce5019a293270cc037011d37f630895569b8747ac6f68e0b049e094412e8dfd1b8636aa708c0570491371e02b82449b87015c186c61104910bde38a8b4885eb0bd46e182f70619370e6e18e1085eb371c71682f51c31557e2a68d66aab7169caad955d87aa0f3c1e48be6aab716942d3955b1a2e0f1c5f8555b8b4a169c1e183cd17f555662d085a70415555e12480170bc154f65a48719169937fe1f383db17e537e62d285a707f136fe1ec8d46861b0c341848dbf2a7a37e26e1c2f905e6370ca9e8dfeaaab19e434255538c2e0922aa8c3d307a20f145fd554f80a603c2aa6c04f0616552a5ddcc3318760f845dd554b8c1208e2aa4c71514a5551e053919aaa8b06d42ca81c8aa87082c0998494aa831ffca36c54528d91fe62c186fa8eff1fe43bd43278efe0c9aa9fc617241154f62d185a7014e016c07851eb9c46382c12f8dec86fb15ac370437b86fa14841bd40b5805e10948f580b4aa7700a48bb476f8bde1dbc8ffc02d22ed1dfe3bf828e8657013c30382f1065647fc11c45bb8b7616fc32e5539aa723ec41b1906caa730d641ab8f84a5e715940ff92f2aa6f14fc385870d0c2e0e1c12655358d2648faa99d07d06ba44eaa98c55d0d564b32a97c673088e12caa96c47f099e54ae21a8490aa5311ac2fb803b087502960a280a5004548462f19210aa4f145428f85ad2526075aa91c55f00fa05740d4551d9dc6418c1619126a1bb4ddc14d80a105c9412e11b83e5215d0ba637582e90df53a1e83d8e8704a642ca735c00d0036031a72fc5fb0dfd396e72f825f04b2098c72d4e5f9cbe098412a8e6a9cbf547472f4eef9a6608dc6804ed1806e0242761cec31dde437415f8ed09ddf0a9c1548eee9d87412c83782ad1d851c76a91871d1daa0aac763471d85621c72a91cf0521160aa487d5517aa2e0ab415f9058aa2f3b6c1538ecaaa1f077c05280e6a8df070c2c85411833e022a405c54528211d163a2880aa60b07cc0f4449b8a8a126a92bc3b12371469648b8345123541ae1dd88ba9fcb13342d84edf84024c323efc6a320d51c76161904e8df300fc1154379868a325a174c3790df23f94206932b29c60ef4956853f0dd61c3c957871d05d24424889952506ee4284a1287df2a464f123efc40d1e8244241d381fb03ee07cca8c81ef2a3621840d9859515f629b42a881510f1202cc07e8e648e3b325c1a2913507b22f4c0fd81f32a2d0ba67f2932b29c60ef495686c30a6214ac375870f255e16943ef930505d207dc0f99519234a1c74a878edea34b0e7492b471d9da60af48d242e9a55a1bac38783bd1fca4c142d285312656538c3ef83790df24abc9e282e903fa080438e5305a1364394a7e88ff8ca60a62174c3d905d11c76298853f0a561bac95785a5040e1c74a9194fc86f31be47f2840d2656538c1de92ad0a6214fc29586eb0e1e16941bc81f303fa080438e930528de1f7c1a288ff29fb3bdca63c2bd22a523fe47f9519290b3b4c1528efca8df51bc98d83d707b22f12a37cb53179228e464a8175036a153c2ca946f1dee0f8c636546f81ee04149ccd42103a94c16a718ee12212444c1bb90a1284a3d041a288ff179228e4066946e91ff23fc0598a1907c6292a47fcb2b07c62d9238ed17f018e00d401e81ac86f30de437c932b29c60ef495686eb0e1e4abc38e82e911fd4696a8c90ec8fbf222c3ef90da85d346941749257111631b292bc2e918da0a7c15282a320fa54ac0b18efd1f7e00fc1b091f70bfa458a8d2c6c32a32436c1bb909d284a3cec17a8c6d1dbe54ac82682b721d93b7e0b18f9b06c20d7487893f5209923fe47f8edf21c923fe359909b158e2d4c636855702de0b9c47f471d8df24caca71871d2635426e15291529dbf14c4375870f0b4a1f7a38ec3790df23f9499594e3077a0f641eb871d068a436c4458bc5169e2b0c0fd855702de4c1463b488b854a44ea38ec6eb2a321c3a1bcc6f91fca103499594e3077a0e9c375870f255a0de4a8c886086f3538c375870f2212444c1bb8379214250947a09257060231b45b28ad90aae05440c88fab0e92058c932952b038e0aa483046f99fca10341de92ad0a621bac387932b0b4a1be48d2871d0402080c3ef888b16ea295c57280b302a23b847d5917f27d5222ea7188608e3b469437c8fe5081a4cac1de92ad0a621bac38792af0b4a1c7468a87df2732334238ed1a50df23f94206932b077a1bac38792ad0e3a5214689471da656469495686c30dd61c3c2a78edf11162dd484d867529f6343c68884c30e39521629886eb0b4a1f7c6679399850a433276fd1a50df23f94206932b29c60ef495685310a561bac387888b1dbe2d8c1429257aa32433276fc0f30a9e0e9c37585a50376165405981cd0eae49949438801261e))) (q (ReplayFast.packedGroup 6 0x1ebc3bd569782fa0fda268c0c309a15a56021822a809315a40ae8048ad27087410c8394abc30f54af0569189ce1a22b47c5b50a564ab2b46c1b502a251c2b45c0ef25195a260aa8bb0ad0f010cb0956858162073a3ecc17507c61f62676c3dd19d95a0e1f48ce2ad03020c19e8140acff429415882bd219959f62738140acf74dbc0e6567989ce1262b3bc3f9071d59d618f810eace71724011567187a23312b37c4350a25134623f84d1092959b60de942c8f4b02cc0e64049886648cc3d294ed009159ae0a7933eacd3018c0d456678a5e16422dcc5650b7159963bc82dea7ff4ffc4014ca199421ec2256c4ad0a81598e3ca8756acc31e541b7565f89da1a32b2ecb3d064a2802b2dc5490d4606d40ac83b7271555961f3956499f319d467c56598d964d72b2bd23303595956375965387e61c3281cc17d2071594626b93b0888b106c222564f89ae32dab26c22505bd48e633a84d7264248e42d8564b8d921c2ab24c2410721591e1ea83cd1a7159161ea83d11a0d01860308022ac871abc96a40e187a20f346674061830e08fc03a80e108920182b20d6411a860f546b05641878e0f846bf563f807e584ab1ed14d06c64202a9cd53920ea44cc1ae8fb8ac0b085cb02563ba4a6092ab1cc5d10bb61b34881563784f24864140563582ee008ab19c39307161b1490f47418e82043ab18c449004558be04e80e6ac5b0af477b405d848a091c02e9252815b02b414d562ba98234e2b14d11106b24422b13c52b0a5a0e42b12c3350829588e295852d071d58862ea829aac3f0fb49dd561d8bfa0b5cabd561b87160e4c0c0921ea8a705b4a295619aa663efaa13c5270b21037606e94268feb4a1c3fa5617867e104ab0ac79506e5584e2fe8230ac231d84711560fac1e0f841f48cdcac1f35841ee8d068d1719d434553d985ba1bbc86e468b84461a2c2c584850c6e4f622d7c5af050158361ee8e22ac174cac5455609866a103ab03c3ed081d581610d82dcac070cec61845af8b5e0232b00c0cd1aad57fe02b808ea9431714a5055fd875e57ee14283a4abf348cc0d455e1879a0f1c68b555daaba57845fd55f7a0d2523486b55f5852e17148fb5103883613d42a040b9817202fc011505da0ba440c15b829f220d440e89882ab21b13bae77584fd1d41434e86982bd0546440a869d12f0562434aaf9c5c50b9a1912af8c17702992d562958b549d3b3aa474e82b71d4157be10e8219072157b629884f7243e0e429b8c52926e157861e395e0abd7014c01a808eabd323244658022917322e445b8022abcf05f4a0c48e191be238401155e587920f0c5c044d989b216e4294852d096a578e2c681e6abc30f0c1e48bf09bfb08646fe476f85861dba195c259065554061a29500a97f06f4a5f484582de2112a4ac557123d37fe1e78dfea82300dca08480b8b26202aa46c29f29294fdea2e93f6a9175234380948aabbf155c8f754318b2a50c2aeac5a52ba90e862fd83a09b4b09ac6d2530582f24c12a9bc05d2a6d547e01c951ea97b155ca5e5405814e0a4a413c1852809088e2d288268423084411154138a8a164ca0955dd8ab2143276fc5651dbd52ee0fd94ba8863156c2185465a8ca4702aedc20127a11c3e36386c325b24a64387521b89e6486aaecc4bf087e128aaebc1f102f206bc6149330abab13d420d856b0d7a1502ae9c3c5078624f2ae8c3d907ba24f2ae7c5370b2156a62ac92cca08b1af41be419b8336150273dc271045d39c62c786fa9cb713b4ad448099cb639ec404904504ba39c2ae6c419083615a423b55cb867618fc13f55c9877a0ccc20a525980ce4962ae3c6410d095716007801d018e570e27395aaab830cec20a55bf82ea25baadec21f0e3a0b04a8b55bbab7243b415b90ccab730a7c1559118ab6f1d740e755b58a8e46e2ad9d0dd05b949ee2cb927aab63169427a841b2b371b24acd542d87c250b2ad7c4cf2b5556b625e95ab8832107424855a98832106c042856908e5569e26d9066ab4b569438d871913c556964d787151365521620c841d092d4296a428ee0a0cf107420d946a9cf7396c73d906704a64292a56c419083652b2ad1c593153651b2ad0c55d0a19567e295850cab3b15ac27a841b0d82566e0be8540ab3305e494b5597876206ec0e5559587de0ba23f3c7e72685564e0aa81511195126e24d81d6a4f705640da927aab1f0edcac75591883254c2ac7c1590b2e4982ac6c56b2709562e17483ef2b0b1bac2d2946f883a13d4010801d28dd20660508818a4fb037424384b48afb134c93e43a18a1210ea1cfc3a10afa0e7a7f7c6331fdd46ae2a591aaab07182c32785e0a5a3029c9d64e17a52607626fbc3e707c231f26f4d5851bd20acc1608e169bd337a415d8df69c0f26cc4d58715135d380e6bd8d770e2a35e26f1cd471a861c546a24ddb800e00240784db9800e09226dac29326ee0024ac14dab9b5636d46d882c11b7137466ed8de3058237423dec7bd1c060aac71547bd854e0b04703421384261ef26d2c12725a1368e6d18da4a9ab5354311558984360a5c2eb8022ab0f1c644e455859c56383c15b8df0ab071714117558181420a4aabfcb210e322c72abec5f92af700fc1174e138b4214e42d385271c2606aaabcce0b057a3892abbc12101d955d63088246aac71c646324e23837a1d9a6f9c5f904ea) (q (ReplayFast.packedGroup 6 0x74c9b48204aeb31d3c9d053ff8a9a10fc25f93ff0b595d5e05e80c500455d5680d9755200a0aec8125755aeaa3f7c1609024aeab5d5c7b881c51d6a00fcbaa822f067211a47fb82af20495d5e02191f72eab171481282af058a3fdca3f8eb4ad530eb4b5447118d7a1c428a1c2e705da0bac7f590272a7e3c7a1b3d01b1ee20d9c8144a2d945a01b40338a7ca11f17dc21d507388a210921cbd06f20560e5c1ce8ff8a0df0e5c1cd8ffa9f8f19241484fb788d64ee27d9c0c7013e079a7c5cd69098235c27c1cf8322863ecc1b283571f6d3e0e7c18f8b211e0d848374f8b86b20d9c8394f839f063e1c1ad8f8a9f67450c7d9835f1f8d450e1b4836306ba450aa8bc0110012022a38ec71d1d7f545c16282af1d7d036604d924101b21cec3c04713830a1c4cba9c58f03dd4ee62fb864489d713ac9dc57518aaa4b92222c569088a008c03c8472ae9f014ca6b574d82f206bcaeb974b823e5d260df81e6ae8f3dc491b9010a56b0fac0c2930503e606fcb9d96330a5648241c785cf243d0126042856908564ebc270804908e6056c22280bb256951060d59441034d5d161559192a7db4fb45355743890a12eaba0c013003203aaadbd5b70fd55cfe0a281c2aa270ef437f53d3836a4f4caa24da380ba091c3088da2a73306d42a7859527311d162a785952a2650c2086c74502195cf6140827b00ae0932b91d7231fbd4b860f981790d7a4b82b9dc1af0356014c01b80a4ace7085cb398230ae7300e4b9bc5f904615cd627c84f302cd57e62af815d2bf15cce96a97318d260d3ab97c1791852079c09f81bf26614d26a7d93490ded5cb62f3971904255cae98781590fd65c1e3ae81c6a7cf014c0468ec7801203aa760cec71d81116e28c851f08b54536285820100a244fe2ac930a9e6731dcb838c78924b44fc8a683572101245611b8f328f0f08dc2fdc345215115f611083af1fc113fe1108fde862314ac29d86c10d761afc35e89250c7a15f426986db0832107c9f3869d0bf6178448b89370e32142c355892b2d6a4684a7485930a8a13fc332891b01920c4c19d87e3122a0f5c1aa8787046e0c42492c53b124624949e484cf27cd4f2635f86bb0bc249ac9e457298cea5072b93c4b3096e11240735725809e0bc411c551da0c241ec12c903e9d973e141b090809d8f3b1c76582b3056a3c12765cec71dd20afca8e4ec785820b0c15b8ee29d833b2c7638ec1058a5472763c2bb1d8d3b2e8348ecb0572422ab91d00504be408ab90d25326f11fbe32a93768fb305448da4573898a15ca28dc6b70fb1127e28d849f0fdd1c4e3648712ae3f1b2414d86550e15136607184d8ae3b14f40f3571b89865bcc28a81db8ffe076ab8cc7772e2f1f042125231801600241679231052d5c562298424ae270d341a780130b9e0932b88cfb91f860d947c2570f8376495ab86c6bd28555c2e0a99470abcf07f4af357098e36142ab83cbc518da1c54a608c7b265631aab82c15323695c0e0de83c703b15c064b096ff82fa1b04af756fd8c7a4c0ab7dc6652d695b0e9548a3aad6b137c31e8682ad63362438c8d66abd73574af0c7191a81076e0ed81d90a325ad2564c19701de2b2228ac7652d62307c28a84a8a40b1ab42ae9204aabb5784aae44d983f21362a04c5452811549e2a296c2a44b044caf540ad8cae02b2911c3852446489414d4c2598563092a73c4c129cd060e0bf818288bb151c22e54518d9251429dbc54b276d132601584c8a85b0f840de80cd098650b4a93838cadf3199438256f58a9a131406696f4adef157435592fcaa83130cb7995408c6f19d431b56f5887e0e32b79c4c3278d5bc62218470894f035425356ef82aa202ab76c63d0db5476626180cd0a9a209421f87ff071a065c8ec4ec7857a3b1a62ec6bf0dc128b6516806918b95bae2fc8750add318fc14052b780c64adab73c06703295b962fd8490accf005c00e841b01ce12d29e4c6350db54f1e0cb80ef019a076c0ec851f278d18de2d1847f099e599c9e4447589da11d431b862f0db95b7e31b96deadc7153c9bf56e187ba342ab6fc62f0bc147f627a91fcadbb067c13f56db94e235962618d64adb354b42798bcaadaf1bac38586750ce21694279855f254a150400a844cadab131425f8a72ada705f4b3b56d18b92176c35856cf80ee1f3ab66c4df09215b2e27b86b0ad9301e48d956c784ea1a32b62c16d29c95b0e2c984fead8311fc2678494ad7f1904238547588fe51d29a5c5a3269510de21b850cad7b4ebc91d92d2ad77122c2c856b98f82204a564c0cd15915ade120961a95932b24a7bc51f0951515e0de9456900b01ac22d44cb88fe132ca1b457380d2043a1c6c76501de307c3ff94f709490c3e0ec830f071a1d92253c70b0e1a19941e096b103b215cc2bd85ad100a129ab5ac5730b595ace36483ed0e215ac63b280ef183e1ffca7c546b88fe133ca3554578196515a111c47f04455abe096812b0d19111e22384b8a68b05549a252ff8a6605ec97f56ad888e1502b55c3e3036a4e8234dc6eb29f64a9434d9298a82f14aca0b56a98766142ab53c3b3039d5a960a98502ad4702c40e356a1801a007c0af569f8dd653ec387c70f0e195a76005969b8b8e487a62ccc550e2a3162b4cc2ab1ff10e8602283a0ace30b0c80648398d4620e2b15c3cd2ce11ebeb158d608ef7) (ReplayFast.packedGroup 6 0xe411557a18022031abcfc0c70dea45fabcecfdf2f370aac7fb4fd99fb23fa41578fe0ad335e6c1609698af373ffc153902c8eff181c3bf4e7b807239eab8bd71710255e66bcc8eaf053e3aaabccc2b505463f62afdd6b90c513fceafd82bd05623fcaafdcfff054640328ebceb11d760a94757519581064652148c2910bde475cba25359a6b210121d5c3ab2bf55da61e381bd2ed1558eab18c68a8ab159c3609454a89351241085797a47a1b6abcac05b01d553be02394eeaf270ef437d4827904e163c92857918b2e054c1e383ad2369042e03484c102155e3e9e68540af1b0ce40418136af1710fc26084a8af131624a0d53678ad64d9abc3c3b9062e1012bc2c15327395e0e35586f6af031aac2ae9384aeff0f7cbad577d8b2e5a92bbdc59702a60722321c6432ea95de60fd930c98df1304637577783f64f42a4fc59d0b2e13c40dd875f0dce527abbac0ef288d07fe0ff91c08b7307fc2dc57738eb60732bb7c0cb2edd5dc62b595d6aedf0fa40ec576d86361012ba5c17903e230a4ba59330aed70a147fc576982aa51c22b9c57306261052bb3c567237d5d960bb9296aec70f7c33386e70e095d562b38478978741dc857825122252ef65de83dd07be2f0a5decbbd07d2313ab8ac54108ca06bab88c21d04320e2ab85c5e72e2916fe3ba877d23a616fc407477f84721dfc3115709885612424d9d5d5136558ae5568b25227e2f44acdc8db11b2566c285962b17a61c64b618bd4ac575c24acdc3fd02a216542a8818b2c562f4c5e493530eae4bac4228bc72dee566ab15d62b0e2a2f52b15d32b1792432c5e3559b82c601447b853b7879a0f1c68a52ff802a006c07552bd82fa0e4c0d781ab1c33015c70c522982f2079a8a6ceb101ea394a639cc73229a2f9c1e28bd6a29b0f0c1e58bd8816b114c05a4cc78b4a566a63bc17b245131ce1e3962a98e33f6c7f982a91d61118e23180590899290666a8bdb07b2331a51ac39d05f60ddc662474d82fa05e41f9452382ee4bfa22dcc7708b64da4561445b98ee2d3c22d852318f2158c36fc4e50b61116e2918c790ac628d436f816f18d61b0495184bd262231c40348151031a1d348e492bd08b51b7e2918c79254628d42918c79262231c40348555097a158c2668c730dbe453452087d0a29b31d421f8457083e54c236fc43f0b36155427881530b2e4edc0c7869d0e8e1d3498b91c90d661b7c9c94523991a148c1fe914c8a47148c636457782de21140a883b70e8e1d2498b92650aee15b40e54523969e142c9888c710e2e31ec91c8c73087e166c2ab81bb2e1631ac35b816f0a4644fc63a452389e21d7c3ae8522ae17142c38b8c7b0dd6155c0c586c924a24ab45e2939707821564a38815318e95a2e3f795190e155236b459499291a433ab45d06321160a94827563d8a9606d4b8553cfa4ba2a2208ec179035e575c08e93ceaaef41d487182ab229152f6203840b066a31dcbaa8b6e905b5c44416963ca86f0d9483653db86b62492899d07506be44ca944c273045947fe3379436a2f710fc26080cd27b52a2e28c968b0ea52a262cb9288950f07d42dc4a7d8ad6515253ac3b70b2a4982144c1e52aed08f60018289047929a616a951e94b717bc16191fe949f10fc2ab852314831cb4ba84a2d8d820e3a50ed26f26ca00dc0b34a0d87ba58348bd975a93e707ec8e0486f94b62a2436094bd14ea29a4527886f143a06141f58a0d071e582c4f9816302a25654b088a8b14820f7c1428f9d26ee50141a981ee90df293c5448a5b14d221bcbb1487182ce06b2437d4bd14ea0f749508a7d10e221bc5438a41077a1bfc354976513e605b42aa8e230ec64bac0ca8063145a572c12093b4aecb1bfc35486c110e221bc1be862d27692a1ea5e8a7507da2a2c37383dd037a1b04438886f075e57f43d5875b24d2388c4f98edf27120df454386a90c5a283436e85950396053ca31926eaec7293c53483dd037a52f453a8a5b15124cac54586e72c1627ccb088a412bfa1eac9348e22ac230ef4b04560b8d82309e0be938906fa50ac1c9838f0c5a092400991de9513296c544960b150e29a46138a1d297a29d476f932b13e62a2c1f0961114b62a24b058a87297a29d49958a8b184e287453483e1037a4c7ca5e8a7526562a2c3738a4f2bfa29041de9278ac1752f453a87152c15309ea5e8a752ec6309c5435763a97a29d4baec1fb1919296ea5e8a752ec65d9450e8a5b15125d7476f8a86aebb52f453a8c27ab2a1c545454a5b94d228341d897632eca28740bc94bd14ea07cc52d83452eba15ac94b81af151648dc01b86e707b61ae48638167263e06fca65884103ce1c143329133080e52f453a83bd14825014613875120bd5d9652d8a6907b205d40de9763141a53040eb8a890ec25d7498f90c715155d8e52d8a69297a29d44f9816f2ec628745069071253653045438a8b28ca2a22bb1ca5b13e629a4506816f297a29d4838929b150e52ec545575b83760eccafd54bda97a2a1c438886f0e321c6c54596c3151152f6a5e8a1d2eb63232bafc52b0cca4daaa5eca692ebe296c3e98a89149e0f2c98c89f302de283498894bd2ec34c24a3b8844aebf1f4c544871725222a2a02fc05f04915d76ac6887110de4aa28d8c17b00f246c2b72c3af2a0149e627186fb0dfe49e42c596e4861f0354187575b87fa))))) (q (q (q (ReplayFast.packedGroup 6 0x371c7f547398e72291a2b9c5731232245c1bc97c512660ff40288ac52fa237de0b18f70955b570437f97b72e621c4680892bf203515ce38885731bee2ab45924df787fa0fac0c28df700a2532c20981ed2c66016c80c833b049140662e786cb243e0e3a6fbc3eb06f25bdca4397c9200637dca415003867e07dc2094df78b2a5bdc92a87e718fa1c5452284c5195931f652384c5195d1c462b98c8717a20de46608711192a0f7c22d471195a21c441f5901d03ee290c63e806924aa32aa63ecb5d15a205447dd8e83006e057c009925527c11c465ae8ad102a20fac1bc8cc107fa01440b18c9508b60f7c7ba45738ae6321c5ae87112dee2b4465c8379198246bc64a471195a20de466081d3197e5f2464a91af07c25e6c65c457386f21c4463e8573197a5bdca408c9907ba0de456a855103a65c5cbe4457398fa1c542b98c9706f2521ca01876124ca51f42ca93528ae70ff4b7b92a100a22b3c6548c93037a500c3b0876524ca1d0c6fb932f18ea21bc06585729bef0e9c5ad859526a131f61fe84fb00a2058c63e90031ee131f627d8163152e308e0ac8f708e230de4be28917123224cc3888c84926715743558da68e232b146458c7d28061d843158df70aa2164c5a8970518465a921bcd7dd06f2164c499850b2656565417483c10e224aec1d39019155a5c1496e8ac4955b566c55652dd836a4f3c9d05019952e400c5a992dd16491c46499850b2b2a4cac37583792fba1c4480c8c8918fa2f1c5a881bd0a8a1bec1d3933aa03324cc28597dd20320de29dec1fd265d4d9e35193bca03328ec38882e90782151434e901902ea49ec5af94c116a5406634e959517a62f241a28b2511b34c3c1d8815929451c4617483c12b2a4cac35e958d06fa1a7480c973126ce508446c88db0e2150862a2817524f54d9e48b891926cd4dce0aa9746a03f1a74b875019916222bc954500389f6474a799c69d147524ce1fe93a686f35f7480f8a3b06f232ec38d850b26563214aca8bcf2982324a1bcd3a726565cc4aca8f332fba0de45af82e92b2a4cac95d883b874e101c5928b5116a60d140ee950105d644221bcd32b2e62565435386af06f224cc41d92ba9267246c46c94c1122d20ee1748409080e0e9c2d295950dd651bc2ca932b2e621a9c357929929d64dac34284bd0a5614fc4998c7d178e20ec3a2874b158924ce9b5853f0a560ba420484070a9e56549958383179258ac1a281af1b5a5f8488482f321510e0e2ca81b528424dca1bcc5a52b2a1baca3782e907824cac4998c8917a64aec94c8379036a05d49b9840708124dac80c876320061acc17992ef0705407e35e901f24b624b449596c2afcf05bcbf2c75f258a2ceabeed7dd2b2a4e9abf1d73120215f76bee8cbf2fbe3af2bf0d36b227a1b0c1a757dfa6564e9abeec931125e5b0abc4c1fd283149c63368658978b020c10547118bea1b5c38883ef178a2f245e3863f24e20d5434997888313005c010818922054286859825f21415f6e126827eaf130dd411b83452f1242a2becc1d50ffe14642d654618c56502289bc345226d138627084948e231af438894610e19498e202926323155f5e8518f4305fa433abc4c5a523d65e2402e57d58a1e2d72be9c63d29d15f460a78155271e3212be7c55110895b9e0b796e6a5ef54c43558e5f25ed4c8e991837aaf9b24e438a8934af97091c8f586c726d55f26a3e8b5caf8f49a497157b983da07ac29f858f29715cb6b9689329d731c5475c97b8af8b5e9464357c387624ceabe0d0c703760ec4bdfc7ab0eb62a22a43d48715a14b0664492c117a548d634e9234af7b173c32247cd82b21f32bddc20116b95ee65e793d12f695ede90186feaf6b2f5438a8bd0af67019c3c447cd8b2e1f32bd8c3fd00a207ecb154ca199421012bd7c59502a206ec1d88788af5b165cb8257698a965da2bd5c6b902ea0f341d486e726530d149945483a906325abd2cc890e2a322abceccc115a2321c5ae929b19295e6e5688b5d0aae5c5ab96c92f0e2a24dab8bc1512c5654fe0da9470a72b4f449ca93b0a9670c7c26192a7880a4a9ca36538395121d4c932931d0f461ecc1bd839f05ce10123a0c0692ea20c7c0678740a3a705540a88b5aa03f1aac9c14f178ac64e5a75ecc8717a2530464a4eb9a9823262756d4b323113a5e2959396804b0094bce4e51853a0efa012c0252f4e407a3bbc03f291e1dda408c6050c4a20443ba82ff04250096bce802520463fdc158829d0f824a248eb47c1853a5e923bbc0c70032108e0b3815f0063157c9664025af3a009422997ab1fee0a948028a691ca90096bd58ff705620a94bcd802500623f6c9058eb080630094bd58ff72f3a0ac414e8031241608ac5349201000e38bc2e182492e5a3ab2018c41f05620a74905803109323ae420384e7068100c617d830306023ab475e953f1d2d00962f68ff705625e6c14e824f2e2e009401580312f5a394430397af1d56393c7b38127018e50f400c8f1723a61ddc3e0842309f6059abd7d7ad04e23952bd6c2a520095c5e7fb82a5200a5c5c303979d04ca3faa728d7ad1ca2099472757ad84d609c47eb5717849e17b4b8b8624af573fdc157901aae5b114c015972caf530a7411552278062489abd3c29d2755204e40987c12e1508ee026860704b608eab85c02b2e155e962fc91f4af47) (ReplayFast.packedGroup 6 0x22c4457926b0d521b7434e848712662d6c2c989ff0a7614bc29a837d253e50ac30f8b5706aa01ac22e841f09021bec8ce8497089a001cbcf424b88f212f41254479890e27fc2628b56849715cc0c9856b23a60de494f863d0a761b0435d86db0d1a11e43548e7b011201e41aa824b06822d845a8834f25ba2d3a2b9c4870b561c545af819306f230bc285873903fa0cfc20983c1090e16ac38a8c970ae612f4be6972d193a1a243328a432f4a05f499b8cad097e32d423f919d0f3e17dc06080bb18fe10ea39cc4870b561c542b984bd06f21ce426184c5196a502c65645ab86f23264be483791986121c2b985ab185e142c0c983b103764cec65e8bd103fa0de424385730b56330c1d881bb267632f45e881930abe2d74be283451d7240440bc923703552f462b98379090e495463e4b5d832605f4afc855f09e6121c2b98379185e142c19f95e7266e0d541158caf2e46370c25f944d2772467465b457386f230bc285848703262d7439c81fd277a5f241d38bd1198632642a781bb190e15cca60874526765e940a7933f1979321e1bc8c2f0a16064c2438b5d0e722f4464c8cc303fa0cfc20997c92f9a5cb40bc8c2907d631fcbe293671979236635188d897a30de4617850b090e2d7439c97c903261c5464b81bb03fa0cfc20983c10b2a139c344866514865e940be83eb266e5204a8c8573195a15348048ffd0b5a0bac70b4b5d86f230bc28584872f9a5cb40c980f316ba1c5464b97c90b2a0ec40dd8c87196a2f445e981f329020f7c3338a432f4a0fac20990310cfe40d2643c5a308fe467426784952a5e02c402095a3018e32ec04f96d897a30f84079942d03b61514656925519752d761bc8b61090e0de4661854f185e142c64c81930b2a0ec40dd85ad26761ffc4008cbd01de4c7493281cb029e2d7499f81f30ae6515ca404b5d8326157c0a792d506f230bc2858c9919865f14b9894af068a2f540f9901094871ae437390c7126336a43824487926232fc2438ebd16ba290c0c981f308b605e42438379198224c465f8c87192a0f6c37386b9068a431c3d3931f250e4bbc420930f06f61c1465c823705e6157c1aa81ab067648dc884493186f233042438c87126224bc4998b5d19725f0464a4a43890e321c1bc8cc10a160f3c5ae83b707ea4a0a243c45b03260de4243850b185e4c0c31f97d4890f0de46608c9507be1b9c0c984872f7607f40f98a4317a2515c3b0876924ca21246558cbf0d6a1c14bb18665196611fc2679475092a0274b934cab83765bdc65c83b11511121e2438343192a4ad45e88b5d037a32ac52183791982064ca2b87610ed2499442483b1151232e4b7b933f197e053c35a81c72ec602c4b608cb299572d741bc8cc103264ac465f86b507be1b9c0be859d195606bc99c85290abe1f8c65c883d09e2165c38297630fe21994659847d09b612ca655c3791982064c9588cbf0d6a0cfc0be93371956020c03e83550456370c31087cd197213cc2af936507221b2c9e7951d222e094485953cfa40e3edc35792cca6cb05f492992bea56305f42b586c126064e249b295e7072217d4352924f1bf9121e64a81932562290c0fe92b517a206f40c981fd06f233041ef86e7277a2d741d383a30f4e4c7c94388412672020c0398487197e15ac360938924de474c1249350890f4ce403e83df0dce05f4498892f0d6a4c3cbb18705197232cc332933f02b631fc26d80dd090e12da99cc17d035e4d942af9339197d4ac65ae8c95279e4ad45e8837919820f7c37381bb25614ad60c9817d126224bc1f5841303da0cec95a53cf86f233041ef86e703265eec0f981bb17a24ac6958976ea17342e481f835f21514e8681f835d21514d460be923b07214bb63499178a5bb08dc825903f2152101c1ab90aca57f05f470881ae83b70334b7a96f303b5474e35f862d0dc1472e88a90b104a241e28d7c311253d37de19d942b280218fc35f94912e7931d6962818e907f05bc41f4ac38f261d22441ce771cda094473042ed85da1c120c9c3790326142c617888328962b0c65c8b5d0a1e500434e970f19292b3e98e91889587064c28583790e322b544418cbd185e2d842878153280218fc34e880b097a058c7b893d50419220e1bc8c2f2a6210644418719126e24ca441c379185e54c420c892f126515ce1bc97b517a5064e1fe819300a215cc1bc8883123a521cbe48ac318e92476a9886ab271e1b6c92d84190bee5a8435f92f8910715cc1ba83792f39064e2b9837506f25e740c983a70ae60de448e8ad5110a220ca438a97158e24cc0dd90c72f7e2b3a48ec57306f224745b08c75a196326248ec1930ae62b0c1d3891d080e40741f283db18d9247620983c112392b0e38a83792f924a6c64b491d923a053c9c791d2923b2b0c48e891b126637da561c6b902de0d1494d86e706fe2d3c45888af0f3a4bbc499931f1086058c1cf870505da3eaa48cc3452e8d064e8d784150ae60de4997833b0dfe0d54bdb86ab123233045688a4308b632e40b78067032620fa48cc69d06aa0dd448c8ac3046e5cc45639539068a4bb412290a89233246463a91cb0b2616ca48cc16f06aa24640338a4710de20fc0aa94610f3924661aa823706ea24620c9d477032546be20a857306ea0de4a43932f06760d548d787392902019c11b8918a35f0dd4bce49199caa)) (q (ReplayFast.packedGroup 6 0xea39ac0a30ae600ec39a8ad50e2e11762718576880300ec89f80a30ae600ec39a840108ba2d8239ad3690075100605185730076100422e8ad48803028c2b9803b080232f422ec717122d100620f859702a61174034845100da0d54200805112551006051857300761c5c52384ef067a49e447e9115074e2f5420091b488bb028c01d845d097a49e424c83a701625caa22ec0a302a6165c2a9845d27261b440c6927f2d49117639a87d0814700ec48d845d125607ec0fa81f90a162b4c5af8a45262232b42aa80692616138c2ac8cbb02a624b465a84c1087e24e420f84990922028c0638035007a392a49cc5970aaa4f0cbc2492d8b2e467420f8501192d24ae646803a9237117448d492982aa4dfa48dc03b17a6246c89f8cba924f15548cf491b8ae6330c01d891b16be22bc9b48ad29237142c01d891b1dbe2b4a48dc4fb0076062c48bc051191922be1ea963c90770f44b1e4741819a130421f816d27ba5d422b9c741007615cc2858edf0aee16a422d932b107622bc028930d0a564daca8c90eb122e19fc88b491785ce0bac85994251ead20ee2b9850b05d20f0401d932b1dbe52ec22e883b16be2b4c96088af197520ee3a0803b0ae6142c76f85a908b652ec37588af00a24c3426e852b26d64aec37b82e9080e0e9c1e0932b2e6220ec48b862106aa19c4b9e948f000e00e4bed48af807615cc28582e927a2102495d4839a9da523a3a0c03b0ae6142c76f857705d21baca31930d0a5619ec9b5457780764ec402885b68ae700ec22e85730aee20e49b4923916b24c445ab89ff098216a454b8069115e4a445a8874108b522be54b89ff07fa0814592968f019a0f048cc483988ba15cc2bb803b07fa23f49799395272e2c9454b8b5b0a564ab41e088388aef11742b9803b0b524c4491c88af11fa4c64948845b0aee0c7c48d8acd158a2b2c26080cf0796323427191151eaa0a248a7491b88ba15cc01d88af11fa4c64948857724724c4448d8927125232c44918c82925301a401d85a908b6130406784e31eaa4f9c7424927990232a4491cf331771246e89f803a8aef00ec91c9311147a28fc51b89e90aa6166c21f86b70aed22be457803b07fa4da401d8205191924661d392ba915f00ec97983fd272a22ba48bcbcd15965eb465448b18b2e4cb2457c3bf24f1216e058879e8ae700ec5af885b17a615cc985485b807648e465a9311195a16a447e9319252229145698c8908b613043a0c16f0e8115ce01d852b0ab215949568cbb15a60f04b1e448783ca03b222ec7d300750de629d86bb27d10c46a9b824ba41a5c820c9c1b5235500ee1bc81930ae600ec9c48c2d0d820c4422e8c8b049607f494b814f12323262125c03b049615cca00850e88bb15cc0c9803b27121b0436d856b185a0c4424387190a1607f40d78dad1be61aec94b91792f120d54125833f08260f0422e885b2a62106427389330d12245c48d86651485216e6428c93068a17ec42cd06d04a2442222ec1930622121c38c850b03fa15cc01d856b185a06bc03e929709f6059c00f80211b4d10ee1d881bb2682431a188c573032600ec2b5831110b621646d34311807615cc0c9856b062210ec6d384192a6224b221dc03b0ae650041aa86db0c7a064c9c486c1002a08740068923011e01ac8d28e7c86230c442b9819300764e2435d86db06f2117421d43118ae600ec36d863d03264e2424384c3098a0c44653445d890e092c01d85730db618f40c993890d8251b43ff87a308ba32048638c8e88bb121c125946d10061d540ac9413083e151401d857328020d5436d86350c3e064c9c486bb0d7e01ac9c9919d25ea24a449385e0887724e449b87da8077092c2b9848706f21a74355845d0076291c65e8159101631f426184c5235e32da01dc487049615cc355845d0a6a064c2b591d30e32142c457892b10de49ac64986a90d5616541d881bb1162072c0e6814f0162120424b8495099e137c658843b195200ec2a681a7285a07cc5e748b18b2a1d4c93287a31002431c4128c85254232a2457c48704961a740ac880b090e1514125869d0ae6117429a81930ad6474c25e970f123628e493584c3098a120464891ff191d14d6ae2948488bb15cc355869d090e064c1bc88af08ba1744010800f127214d449648af8ae61aac34e848703260de42e9800d003e24dc495853582ce1c6429a850b074e07f4acc88ae88bb15cc0c9856b08ba474c935445d8902117239cc1b5286249740eb445d8dde15cc352848703260de422e87190a1607f419f84130e7222c491092b107f522c60fe926f07f522be0c984870e32142c0fe833f08260f0412585730ad60564a0487e30fd61e8c3ae943117921b9c0dd83a3218e0d0c5e3817d0d82579c95f83908e73169cbb885ab89f2531229ac193090e1c649de850a88bb0de4243824b0d3a15cc3558cbd0a8a5c3c64c424b849615cc0c9856b23a6121c1bc8b61116222bc38c89330a160cfc22e926b193a139c240863d08f3124424a80c1211d11760c988b10ae622bca17424b832615cc2b588b1115e369c1258573032615ac8e988b1115e49ac35486dd16a6117433784850cb25014ba1445d890e22c42b988af12662d6c2c9854506f22d8438c850b13fe064c2b58b59285a2c940bc81f3252e06bc01b8167028a5d040f3424b8ae6064c2b591d30496) (q (ReplayFast.packedGroup 6 0x11ac5b181bb1276154442e8ccd0dfe1a7492b446b8aa210241f7816f08d62dcc45986b910ba2db442d948888d70fbc94d894488b733144a0893f16ca2b64a4e8cdf1266336c0a985b288b30fbc22d8577116a05e422d83eb07de15f46838d0516de333c9b38cff0abe431c1a283b1232e1e9c28c851f0f2a1d543e8869d0da24b549669237083e06bc89c806308d6116467847d18e960dba2bec179023a0fac1f7893d1202105419d83352f6e15f43e883b1123515f619a8c6b0afa580a49eccd316e634249b383452022340c91b933c920324041de83a712361f463e88b70923755240dd85950e2a31e486380b32ee61eaa45ac45b07d60fbc1e087c9116a1cd639a8ae2916b22d4669894516e51f2666787c91a0d22d64808715116a05445b848b582de154435c94788e6b1c54570445b8e6a116a42dc3c10e8e4c7420047358e6a216c20a485dab22251a42dc73507d60cd455645b3928224fc4a38cdb0b2a1bec37f86ef0d3a49ac2d986bf0c5a0df456c4735823a0e9c39a8a4b128224fc5b2859512660ef466d8c6d02b202cc0e3875724ca4a1c4009409104a1a74b768cd68e6b1cd41f588b3116a2d8c4998345077a2db442d93731531216e5a7811d14020fac20381790ad606bcacc8df7006e08ac59e82210f2f0c8c830473587d60fbc39a95990f2e247449e879d95c65f0456e47358e6a24740b1473587de0fac08e81790ad606bc01b873519a625644ad8a5512660ef491b816718f60d1400c80b3018e3aca39ac1790ad606bc01b83c107d6053c0dd8595080e0e9c373873510021e740e588250ea61e8c1d1834519920ef4044863d04565c8c618479d87d6047442f885d149224ccbe0886e8e6b06ec2ca949a88b70fbc6838cdd0dce047452894bd12a625441f58ccf07821cd456f8179252e10540a783a716de06ec0d887ab0eb624cc1de8cff08b6165c05981ce8e6b33741f58ccf07de1cd4683411d8f3a07dc1f7811d266a341a08ec79d10b6337408e83eb0e6a333a42dc1f7266904763ce811d11fa2b7a3cec91b0b3204741f7879d15b22b8c37389490b2a06ec86383b10f561c543ad8ae1123a2b74278815910b5252608e879d1531251e2ae92f6928b05bc8388ce08f3b1e740fb932e8f3b246c08e81f707de0f041d38407127a22d41de8b7316ca22cc01d86b90e2a0d142008b710f3a24cc3c9931f02c62db41cf81551f560a7c1b5493d925a24742fd492d82de16a48388576923707dc1f583ef19a61c54668811d0f2f2b5c49e893b12662d8c2fdc1630b7305447b84577a93a337a08ec5fb09f605e40fb83eb0aee16e422e856b252e1e5c0d7923700fa371c48d892b2e9a047489b8c3123965cdcb0986da925700840b3491b82f206bc6e3807d128230ccba6811d23964454858973704b245622dcc3ef0b72338466f87151dbe33722dcc3eb07de16e46698cd11dbe1c5466745b98aee17ec27881f707de246c684859d0dce16e42c9833f082a0e9c5b881bb02b2431c3d5875b10b71fcc0e7847d10b516e64ab85b91a09246e2fd83ef26ce2dcc2fd93670fa31c543e8457787de25642bb801f001a17ec27d817903ee059c94b491799a6240638a8cd090b32dcc38a8b709077240468145fb90760fbc2fd8d0310b215ac480c7151a0121662fd894d129e336c1f58ccd0f2e05e40fb81ab2e9a48dc89b45fb8f2e07dc0bc8c2907d60fbc2d384f32a46157cbc481ab035e01740ad923700e659cc48b8c7f127624fc48091370bf60d1409a8858922f1064a989638907707dc41d891727a2471c6774917907607dc0bc933719e120ee0fb8179185220ec4a8895318fe33fa41dc44f0b4e0fbc1f581f702f2159441d84d9035e01cc2dc85d30bba253422691c325161b3241dc94f251658e22dcc1f702f215940d7974b0b711f4676f8b6e8f2f05e40fb933718520fac25e89170fa2246c667895112a6337467894bd2e5e31fc0898cff034e06bc2a380c3029e15ac5b7845b1a0a165c35187968fa307dc0bc8c29266e24ac3e8892d18fe0fbc48b883b07d6251425f8ccb19b233dcbe08b6a928b0fac6648cd719de5f045b4492d928a12fc4a4492b897a05e40fb83eb07de0f0426c80e303ce06cc2c681bf096a12dc294841b0cca06acaeb814f12b224ec49f895111661ae43738595067e1c1409e88410162030c93296a70075246e25e817903ee4cdc614891712a2254ca5e8c7f028201f464e908f0931245e25e8a86907733d467e84bf1a0d1f464a384bf12951f2656f8735a5362dba2bbc9550e2a23f44a8457384f252ac140445d82f2465222bc6c1285110060b79186814705e41fa81e8807700ec05184010e2e142c76f845c880300ec2008573262232ba200c0a30ae615dc38b8b610076028c2b9857708021c5c65b9651197a115c2d48735148e13645ea883b08b51cd60348a25193115de48b84578802028c2b9873515aa115c38b85768e6b028c2b9803b0aca3b7c2d8850b0e2e593a22bc03b09ae2b32200c43f0146154c01d84010e6a062c48d84c100d2115c3e480ef032e4fe43e8850b125632323e8c91b0982100421f80a30aa61cd403484570fa21cb42b98717277e2d82495d7b10075246e2b9891b148e2d8439a84010146154c01d84ef276232f42cb81532f0a1fac39696c511fa2f5248dc0a30e2e1cd448bc18b08ba) (ReplayFast.packedGroup 6 0x3a40f9892b2b31126ea98816681d3250451c894f0fa6570c4d9890f002e007407488e70a4e28f40ba849b13d221d224dca3d02ea253c48789a1119e130c24d89c09343255c4a78a3d019a05d44878a3f066a291c26191d92e36126c33289a10c7a1a12523d2e30ec24c7c86389de947f003c00e80c7007602cc1d98e98947b22a447d97c111dd28e64d992ba946f00ec38ed5bd0e39271e20482e8922f245c832905105463b224d9d5c3003a239c00783bd018e52124b2c925286e44ca4a7c3d907b623ea473c0950a4e1f4c4a095c310d6253c47381791366106446095312f8226924a7c9ab09860f640ed8a2513392506ae1856b0fa60254293801d002e253c43589632b3a250447380e90416559a4a7c94f0bae174431f970d067655524a7d5c30bb600844b289d3129e271a4e9c01d002e07cc0bc80eb03d9271e4318527001e008400e801701d22384ae880cd1ea52596ae187d30a4e003c010801d002e0f044e3896f10c6130c4e9853f02f24a7c47081db12c9274eae189c710c61f4c4b783c10a4e003c00b89d3011e289626f94ac93a7130c2b5800f0042007400b81af03e623840ed89650c7a57324e3c56b001e174400b817d0d824a8497e808f04924d440d6494f82fa253a477c41911dd26de2b586c124de4afc9a892fc92af255c46785971385268620c9531136d255e2ca85931381243e0de81bb1151129e2c786f6832307e48e040958fa606444ab84a7119e0eb404a889f037a0f1c1fe8527003a005cae1820b01d221d406681d91e4636ec077959d0f620fdcb86890f064a10120c8c4a7012a271c0c889a113be169cace896f119e06ec1d690c70f561d6c4e194850b2e0564b4249c78fa6227a22ec1f108b926860fa91c092af129c3e988f291df54c447744a792ae129c4d0856b07fa13d420d871911f61af466396549343255c25383c7037a1c64ad689d31342271a4e9c00f0bb600842e4849b28da05ac0ba88012baa25dc315959d0d8250ac9c4921f04621a74a048e1d06ba37b24d0c41b09ea15ac66386bd07fa5952253c09512ae220429384192b5a54c438c889b114e151435e86eb094e22224abc7191342271c46b95ad075a06ec4ab49a1812a10640c8887d2a6256b41d681bb1136255e4ad95a2832305e4aea40958a4e02543e985a7032205ac290816f12ae26844b78941112e159c4e689b90ebe1d643a18753107a0eb40dd91ab0d3a4a44ad586f7290a277c27386e501620f24a4f870510ea042e250810a934302543e9819102de255c0b5871913421d7c93288012b5a51b24d0c5a7138e1af4881855d252225aa0c8c191138206443e990711385255e46787191342235a0c8c54b09f61f4cbf288cf2b5a51b440192eb2b260642457c31f0809025645789d3012a1684a3786eb138e5e4446b4095812a270cbc888ce812b025407787ff12ae27044ffd5ad2685255e0de83c702da255a4f4c4192a62255c43749d3915e561447d48af83160ff438c88af1e2e23ca457c18b07fa3c5c38c88cf115e270a4e4c4ed2959271e20c953113a5270e20c95311399270620c800f0042007400b95312bd126860078021003a005c45c83f1255d26061a283c3226923ae20c800f0042057caee48c7836a4b1c9bf48978aba1b048814527918e149c4d088eb112e10644b389c30e3616544e395312b5a27049cd815310024994964898092cf138cad548eb91d64da44e1495b81625212475c52713421064463895b138e27a44b3871913925754a9881791382563c47549e992b6271c2b58527134213d420d8cc72b0d256e293871b134125162af850c927b1baca374527930210640078021127a270429389451385149e4ad89670a4e4cac4e48715138d256e29389c7298223acaca89c90e2a5ddc4e1494baa163f0c1ae9080927b149c27d96d1138e1a8c0078021118e059c0ac8fc28a4f24f44b3852702fa225c4ad88eb26562724ac889c1118e58f41f4894a8a4f260449e896713fe149c97e869d2b22270436089e913861514b8788c693ff56444e0893d12ce1b044f489c30a8a256c475932b1392567444b8155130206f41f0947093d316842b1910292b724f44b385db00420fac0c2894fa43e28b2495d591001e24aa49fc2752e7124f64a789c3127a3b7c44b493dab2227044a789c3118e158c1ba854b108a1d1cbbc80ef11d624fc49e963c929f00842ed8375247e56444e0800f13020d144a7889702ca05547d8494f929e27244c0959113824b84aea88eb02d606f41ec8957ab5a126a4a7d5911382231cbe0898092935a647ec494783ee174400b86c1030a0fac1c98413067209224a0c6c112812516aee95db02bd25062d38185220524fe995898125c6259a49ec9c907ce259a49dc5890b061502496c647123717bc32d91e52a75245e48b82b50552434248bcee5053e3b5a480cec51da60aac77e410d821a16b23d2c3b30f4922d60129024910f0f745b9485b84d25a5242cc5950fcd1f466b083c51a0d1f26a7697368f3b0b549014735a5ea4b3420c85e08bcb179422992268b670ec40d8815926bd15f607b8e2e8aef059c0038ec688d73b8422dcec5053e3b4a22cd75d07d60fbc22c81f308b61f2466e445b88b210240f983eb07de116c235873510b224b448b446b881207cc1f583ef08d62b5c4438a9910ba1e72235c40907d6)))) (q (q (ReplayFast.packedGroup 6 0x25408e852711461f9c4b9884724ee14d62c797930a69211e1f588d303f607dc4eb88790986211cb0889348fcf02540b0811d11a6565494d89e287df130c25f88791cb626ea0b0c3ef12ce058444f811d0832003c20e801d002e570c43a9485018e5b341de808d137201a444f88cf001e00840af83b102a239220b0d5c3023a0584ac5887a82c321542ca854f07de047429384c30b5a1ffc07787150fce229caca932b02c222023f3c59509861f9a42ac11d290a57141de92bb11350fbeae1811d10c6007400b896710aa21d40f983ef01d604740f981790a4e175c00e85d1002e07b414d867912a60fac067824d1119218e4b3885510ea149c479958513be1ad4b36876910925d8c4a94855823a149c42a886311120f04a4296112b892226261854f115216542d687ff278e561444448a9ab0a226e38a88d690c7215408e81f307de218c08e81f30a4e175c00e85d1002e11641f580cf049a0a6c0758679111b3c6478d82ff1e4d218e4e9811c90ab0474431885503e60fbc43dc71510f50fbe00e801707dd218e0e987152b0a21ea1f7c3ef01d65ee20b0d2e3111a058443148898e2a23ea442c9490075047608e8419083a5b3243ec1f102f24cda08ec967023921b627380c30931076e27a841b0abe331a08ec11d012a149c0ed886d0e361c5c4dc89df2522233cae98953075a1c6cae1887509820c7c06784050f6e1d0c980948490db275c4dd854d097e234c1d681bb0b2a16b4400926512b607320edc11d012a149c0ed884f0a4e025408e81db0e36570c43a41db83b61c6c38b89b911e6277c3758553087e13041e381bd019a076465186b30d9256fca7341db93ae23dc4dd84c3078e076a427d5c310f1047608e95c310d51c4eaee94912b5106261f88712823b025408e89671c0d059620c841b02c9047608e8967135505962b084e92d7d047604a89af0a4e130c2a7811d118206ec2d6880124ca4aeca4283a7259d04762ca88c081d30fc492881852ea502560b286bd0b4a047407487d3012a149c957941d0782199442789ab113e4cac961896f11e606240b781bd0ace45ec4dc484f82ca047407480950a4e130c37584192a6216944278895134a51b48fe880103664994460895b2ef5213e9619584908f06ec2ca934301660ecc54d45dba05641bc80a45c981e6149c2eb801d0ba2005c22c80cf0cce19e40758f5882cb00842ed921f0a4e1f4c074811d108e003c2e4884f113e270c27d854b02aa059446781bb25360ec49c5896f0d3a1b041998c2d0db64d8c118484f8a4e1f4c074811d108e149c08e84c301d21064a98884f1136164c43e81bb02b20ec4442484f8a4e047426187d3012a255c42787e71181213e26184192a62213c01085db243e130c9cd87ff107a1544a16800f0042007400b87e72b265bbc454886d02d614840b7976311721164516486d8d3a4e6c40192eb0aa2106492c8927032a22b495b88c2909f003c010801d002e1f9caf44847914e277c261885911ad05860de9452823b03a43e98527023a255c0b088a710f6277c46b87e7097e27244de449f87de400a0b0c5270fa603a40b0849f001e176c010921f02be213c995886d2b26211c42f896e90db00842ed921f001e057c427932b0bae00742e88017111a226c43e834502b20cfc14d824d11123ea47cc82e71f1d211e0b0802101d2003c0af884f2656564c42380210bb6487c007801d002e22e442fc3451f61213e20c95a0908f1f4c4ab95ad0fcd127eaca884f10ea215435e8551253e217c436960d01aa0e3621f84bf07190e6e1a2913a8667252ca85835f1d95058604a886b01d2025444a87d31356149c4608161139226720b0c419097e058208ec0e90fa6025420c811d1356225446095ad02c354c44d285930aa210640dd815326863994405880101621a7493281cb074e508a08ec49f108e0e6c19981610fa6149c4ab885f11b6047446e48db801e008400e8017200622a447092a111d212fc3f34885a4ce51b224fc333108e0e6c0b0849f2536214a24fc49f11521164801449f8fa6149c37385510d720f6c4ab816f0b3606ecad6939b0ffe200441e8705093e4c5c27888ef03ee11646ee484782c21f4c4a9439b86660584a0180ef0ffe1f4c4ab89530aa256b42d6433382c203a444441618e0203a429385d70ba20f7c3338679108e05841cd89470cce176c01085d1002e48fc446824d11b60a14442833311ce0d1485548e785ce446a46dc5d7003a0a6c877439b8ba2175c33c801d053603a42938017110203c406a892b1eca3cfc142888506663d141738f39070a3d3c1cd8f630812239a0b0c7010ba2175c33c801d0536149c33383df01d2005c0b080f11256243c46d8f651e7e10242058f631e8a0e6c1738f4f070a3ce246dc5d7003a0a6c06a88a911b6440420483b121f9236e14282fd05d6236c199912d214e10241c291290736443a495c5d7003a0a6c2e88017049a0fec7b290c905fa4402487c66702c2239e2eb801d05364004793828501aa537446d8333201d05860fb86670832003c010953102c2564c7be484791ce211c42a48e78fa621d4074884f07be06f40b689e8908f03a438085d10bae19e4293866707be211c2d3884f001e00840c283eb112e214c437816102a63f2a423c7d310ea03a4427852710c61ae4bb18847259627fc42940e991ce) (q (ReplayFast.packedGroup 6 0x4a7c31e84dc99534aa465441b7836e4912390c1ad036f069c0bc820a80cb071c0e5818d004e06e40db806700ca1c82665c24b07213326b3d84049987540ca838166997b0edc1d48b8c99734edc5f783c317f132deba38fdf06be40a265ac40705d132ce0da950899633fcc8eb494198e6250465883d707c62fca658d6e117d132be48082b105864132656d0f10da243aa655d11d20c20d7c8844ca98ace1af49734ca78a6246dc9744c9986761a3264bcfef0db5109602984af023e029a017c5ed005e109264acd3716fe2bbc42c8d14814f029c0754c91992203fc0838e3a9923394c07e8f1c981f52a40a081e501e12f7660783d307aa2f72607ccf507a2303a326c5e904c245da147c64d05fe0a3a647c11729ad322e6748be119fe333cac78b6e9913009475d8fff05523fa2643c55d0a81320e8f38a3699034fdca2e85450a962c7263ec58b2a5530be0a88159185e2ad263dc397202531e669990cb1b3531c61a283d722691bce37886f32532536a636d43d000e535a635c7530a325dd2620c34517a930be51e8aea984b001c9f74c1d82a25eca5eac3d7046e4c8a4b5c96b15a52f4e061849497a306ec92f9456979b06eca844bc9adfe25b251cca391cdd2f1e120839296db05640a88b008f9700243e54b5d82fa092c1ca46ad8aba2cf435686d896b3130c4054b5782aa2e525a7c15518392b1656292fc967b17dc2fa92cc947b0f6451e81b0964b06ecbe14ae38016023a56cc1fd02fa4cda569c59510492b3619b803a95972d8c1a28b64958b17d43704aad98820d146254a399472430254bd3310351230e0a888c2950f0bf418290c4948f0b74a46803a9487089c16e4a41908a145c2004a3f8f461ec251ed7c70f5528e61309040899b133423f93f3268d273e2b592fc84b309644e742cf859e00ea51ac01123350cae07b832a89eb13dc27a945e86ab09ec4028354944b0e149e049ff84ce38424f4c409245d274eb5c8624939f181cb9249c98bd209543038624826b04d44e0c12905bd26f616f803a937700f4b9a49b989ee13e490f49b3936637d41578de493670b041538e04935f1494a13466b8c1255343bd866a93570a8478249a1934226ac76782af1dc526ae16282b1219d268677490d7055a449a4ced67f214a0a8c8764953acfe446222dc45b056a254a4bfc2b5057a37d24b5d29328ad259629d87090965249638b8d8885130a2489989248acb05841054289a7b62592090c1e50242102c102820b0aca3f94144496987e6592c1fc428d8c9a0bfc14649678422220c8b5495b84d622324abcf07211a0b0c8ba494b9dd63b9a235c46b129641844a9c2a32099252e15a82a92199251ebcc8c7088c3110c23084630921109e22984268233027408c84af2f29036618280d8928331cc520493d8aae4dd249ac3db148524ae3799270924f07f4bc6490f8a965e12482c6c92d1523ee46d96c291ef17b483948ef8bde5d12475c0cd2e3522e627c88b8806717cc0194881854a2202474c54b2ef9239e24291fe915b107445648e1a0ce025246ed5a70129236ead7809491a702546124351ae220d42461c55728e122e629995ec915b599c04a442987aa5592019c033085122a695c978a91471afc308837c885f132c339847f2342467424a842f085a50f436e9792913705d439c4891806a50f2172cec105ca00ea446c0572aa522261fa845907f5220e2f7917691030bac04d956090f7052c8ef435386a646da431d07b0da2420242ad07b04b640fa427c2b7057a3aaa423c2571105201642388052a39211e850903e900b094412a91168fcf0ddc8364741844200ea2dbd4050b6d17262f7953a8b6f07ac0e082928b6b0d7480845b186ba0da48849731223916860c296328ac340cc80b8fff146a3fc2293c96912d61c6438d8d352d8634ca274c0832489137629d9754840315ac0f9941483eb532c1a6901482cb03541e881d882c316dc2d88565040902560fa81d302c202540b2897b040226342d08717127a2662100c09502ca25ec38d816082cb07d40b080950a4e05944c695c310ce22f406684c3023a4e64332817512be5acc38a899882cb4dec0b281f5012a149c76f897f10ce1d0444841f5812a1724100898d03ea5d744bd41f583ea0254100898d02c2172426e88bd1122169c20e84f511d61bac92889850b22257c2cb81530366501c9558bb889bb1c5c4cc41f58b92080404a898d0aca07d42da80951332058476f871712f5080610085c888e71adc0b793168403058404a871b12f6058438a80952b2a26620b2c5610832003c20d801709ba059427484730406080404545c9812a238a1f7c1b503b105861f785c90fa605822e4c095131914d604291b287df0584ae180950a4e28944bf88bd10ce130c21f8595104a200c3aa854d0a6a1a741f74535883214d40a795a102b2261229ac419101654c44c243ef8db6500430f88051209058604a8990823b16540da84c3019a145456497d8812b058408e80950a4e14d41f788a311a617244f1940301de1ffc4ff896713ad17260e9958487df3b7c4eb85c912e64cac4f188d307c20fbc2ca87e7139e1514a16884e8fcf165420c855f0a1a0ec40a794310e72499428c940e8b934b8c3b0931f11a6562c86389e28a6b04740b0809511ee56544f187e70a6a570c2e488788a6b14d498247e782c2) (ReplayFast.packedGroup 6 0x444a42dc3bd10b600ea430c7151715216e42d81810e2a2e2c76f820303f64c4454e8a0516562e140b697510e8e03bca2d8b6490b710241c58181081a0ef40cc951910c2221c8b2915f06c20d7c7e0885b20fd221e381915506c20d7c3688fbb20ee216c8a84861a26a1c0c89e47f584d208b20ccc861111643c486d8cad06c20d7c7cd885b2099060620689c708120ef45b08b8f03322ef40c087f51702221c4304ac9985a28b2443cb610812221c445c2a511160e748a9488788120e2c5b090f121b60d841af8f9b209a3814b4a47f5868a377444590da830306640c09243244106063fa8181177a06644e383bd16c210345648bb1110e2edc67e8aab02aa2d3c5b04cfd939e1a5a443c9c7081a0ef45b08199177a06043fa88871593235c46a851308d6123c48bc6f70d121a3430586dc8feb06644e385c724421fd4b378bb08feb245c2e39221177a06644e383bd16c210343fa8bb727122aac0aa8b4e8feb06045de8199138e0ef45b0840d0fe9245e2e3834f244206045de8199138e0ef45b0840d0a561b04b218bb7110f2ec43fac6a320b906061a18bbd0332271c46b8b8f077a2d8446a840d08124eac8ea8dbb2442487c005818123ee08ac2e285f9192e38145db83930a5614445d887f503e607f481c89171672284c5d28593104a13143ff8cfd0d0a221c3328ac9175536ee1de91d527562ef40cc89c7171e2d8420485c70d8a1d449008e05072614b46dd8511176138161348b730db60a146568bb69b7706644e38dbb171d2ef61de9391177936ee0be8c2d0fea2eda5dec199138e10341de8dbb05262d8400480a1177a47dc2e29376977b0ccc65587cb03fa067c5098bbd02023b126fbc5830ded36ee1de8199138e2d84206821f19560adc1cdd13b06be458a0ccc9c7077a2d8420684090dea06641cd8dbb056e0a7c87682f516e537b68ef8019052536ee5b08b8f081a10246dd8b7310c20bd68f08293280a4ddca8c80ab29420bd46f2c4f30b2136ee20691df00320a4c6d4d5b921990e6e1de89c7081a2d841cd8da9291e002401f8293133936a65b0907d057a0a94762958120990e6e8308b61291e002401f829312a506664e38b8f077a2d8420684090d561aa45d8819917025cc41a2839b1bba0af415b8dbb0ea247d47518ef102aa36a26eec345221136ee1a2906c9b530f6455581f3167106664e386ab17621bd434e8b8f077a2d842068409033236a45a69203044241841918a1303fa080c0fb8aab176a4d1459c4dad90f616426d4c6a50d82586c3558bb111ae2e3c5b088d51b522dcc1428dad1b760e3c8ee8dcd02aa2aac922826f260537367d28f97056e3dfa6ddc17d030a2aac59c815507ba3e726d6d1e1280a194c14982f5003202ac8ef85910a6628b26d4c6a90d4a49ac97496b6969f3eac7df82a51f35221e27d85a3138e2e3c1de86cf110e058c3fa8aab02aa2d3c7d88dcd0dea52841ce924d1f35221e4e38b8f03e6221c59c4cfd938e235c20684fb2a822eac8ce84cf268e1a342178cf58082423a48bcedf138e07f4ab683a7176a33d437381bd07c20e8c3d592691b591fd61a189c709f60ef41fe83a700a21fd455586e70e2a2a9c10181fb13ca2a4c0de83e107461eac934945715311fd620683bd02aa2d3c7d591dd1f7e0adc7c24199881a271c20484fb077a058c0d081f3033248ec97e87f50076245c1f08cfc8feb2d8459c8887122d066627d816303fa3b7c0cc814f08125c444e38a2d0fea2ed45098bb711ae1a8c40584bd098613145d5842f17491fd627d81630332102451681f30fea33f667a8acb8e2a2cda3fac3bd00761b9c2ce84fb02c607f476f814f09e206f41f08acb19fa36a42c987f5281136a61de803b09f6058c0fe83e11dbe06f45078da91b5b515c5b74da98dce1d8498f95fd16dd2b2e23e856f07c206f40fe86e7081a102427d83a70332245c6d487e301de1e8c41e81d903ae0e8cafe80c90a421c1433284a115962dac9a784ba922f051c91081670baa002401e8043052e245a6d4c14f037a10241d38cfd2812140c28c854903ae2ecc3b08a2d263e4a3c5be4cfd881a102427d913506be444c83b804302ce454c00c82bd292e3bda0b4c1fd1dbe0ef401d86e70b3a10344e3840909e20e9c0ac859703765f0463d95970ea61d5c93287a30fe21e54943880102d20f841b8c3a3074a0d0c141909b10c105a60f98edf077a00ec20483a702d22fb460b837102fa1b04516923b271105a623e854502d10dc65f68c1702fa1b04516856b26060e4c9c48343035a1a741b8826f04422f0267acedf03e62cd263dc6a30a9230ccb878a6b187b1c545374c3381665caa5decbbd056e0af47184bbd9cce0ad471c47119fd6408c12a8fde8dc7494c708436786b60d9c1b2923b0bb50d9e1b3835ba0364044388835906b63dc4b4390288bb7406c7ef83631ee10d9680d902906ca3f7a1ccc6e3092d0d9e1cc836723be002cb094399808648842e38230872f176c1cb8c7b07323fd2208c3bd08211686a65818503da168480c920897772ef45dd4c31987a30c461983db187530f661e83df07ae311261ecc3d07ca313a66cc1fd00fa069a66bc17b2d91075688b825d20f507262ca81b50e8e1d2497580ef24ca200c0ea81c901f216b22f5c5eb241d13562b484d48d2f0d3cb988697271115deba0857689bb))) (q (ReplayFast.packedGroup 6 0xf7c18c90d51ab530be05980f315ca0e2c10f83a7038e1d643c282c71b76482c01f9497287a2f5c13380a1185e3c3a6ddca1712a52b9614b8ae49b633e5c15e8e9e998b436476e82bd220d2f9e5f381fb050603cc22d840d077a3314572cae512a533160a7828315ae03cc1de840908b626749d5840d05320e2c0ac8cc523f200fc289943d03320c641808f40833334040cc8cda998b0a0c4a94be7850607ec079845b081a0ef45af895317af4eac3bb4b5f881a3eac1528fbe95d32ba415182b11f5d2ba675082a51d512b968fa8b2b2d3507ee0fd8ad7881a10241de8b5e94931d442e39220942f4ddc14983718b8a47ea0fdc3bd0812116c4ce837103f60dc41de840908b626744e38a4915ae28641f48a1695af080c56b871517ed2b5e1f4949c949336ec5fc4a17877a102422d899d27560e9c5028a1714da06d4a84886f0e26389410341fb83ee07ec536871514d50dc61de840908b626741ef837103ee07ecaa48a5086e30ef422d8409133a0f841ef8a1717c6080c1f083df0e2a2f8214bc297246247da0b4c37102d22b5c1ef8a4929152b5e52b81f7291505a61b88699077a116c9d58217074e02cc5eb8ad702d2257c5728edf03e6344c5f38595036a07343ab9287198a54c42b58d1102b25024557c69d1b4d05a634c840d074e06ec1f08169155e07ec5768595039a49944008ad30e2a2ba4be98aee82d31a641de845b275607cc0b4894517d52b5e5eb8699016603cc1b883bd08b61034a4896eb0db633141f08ad71dbe07cc5f6871517dd33165728d151dbe55c25ebc699016603cc22d840d077a062c56b8bd70d3205442068fab063233125ebc69901660e9c0a881c70eb21e140c580f306e20ef422d91d5043e103456b8bd71f520e741634bd7877a103422d91d501e61a64059818b15ae05441b88bd71867116c20683bd1d4a03cc8fa803f292e50f42fc8011014253a4787808d185f03ec7224bd7873a0a947da4ad780861f2c06395f521490dc634c840d08120e9c5eb80b3185e1b9c0dd8ad702a2071c3a987a306e12b5e34c83a7081a2f5c0598c2f03761b9c1de845b186636c40f98aed0b2a07343a987a32bfa2b5a619d3ab1dbe1c4c5758c330fa62bba6d8c699074e103461781bb0dce03cc1de845b2756081c0b48db11a6238962af8e1d90724b326d8c5950e2a07343a9926501de20f44008db117d654c45f74db18b2a511c28c85210b5a1c1425e86650d1130be6178ae51dbe07cc6898be70b2a06d40e6875324ca03bcb79880103b2343c56980c923423432617c151038e1d4c93280ef100252dc5f381fb1a26165456987152736343468a84bd25392f5e34c83a717ae295c0fe820303ee2b946898e1717cd2f5e5eb8c2f03e607dc4f64c2f8d320ef422d93ab081230bc76f81fd02d2297443787152a62297a617c6e713da080c576871515de54c40b18c2f1f752f5e34c81bb0dce36c41d38151038e1d4c07787a3280657f45eb8a4983ee292270bc5950fb136c620494c7081a1024889499d933a1fd41c591dd1b61267636086db0dc247742968a2c92a726744a94db18d8230b41c94b299652419222dc3bd0076116c2068db11c1756ec82682a520f9381e6e682a51f1136c622d840d2b761034830445b877a00ec20683bd0526028400c93770baa487c4bf80ab00121fbc8f086f708b65cd42c8497faaf2381c6d8445b881a2d4422d897f2af2164222dc40d08b63a72703ce0b056e3892702c3330f9646ec37b4ded8dda4e348dd4ddda862071c0598a189b770fa466f4dad95fa358c5fd9431258a5b8a22dc40d1dc2116c6f69533056e3b1267ec481179532b648e8afa992f0fa45254b53a89a19125a8d0611f560d748844b2b8032002c0634b29a2560aac8684a9d8012545245ec19f111700dc0af4887937236b242dc62d24d51e5e5d7871517590a5e2e285c7271a0a5a368d1551f760da483b469985320bd61a786992e621bda14cc18105ea1b4414c83df07b62d8a14cc299081a10241de911322a600ec15e8a9d23f23bda14cc1810da20a643a0c3db08124c6a14cc3bd081210340c082f50da21d045a8879722aa222c89a836106be43947dd907722fa0a64a7e479796a20f8459481f703f6280c5be8323167e500438a8b7e8e831d04655911307c22ca40fd8b7d0e2a2dfc36d940104591d061ed834522151b461de8b53081a10243a09113226a1b4454e915323f258b2368c409117622f48aa836106be3eec83b917d2d2a1d442e385f9192e45443688b8c8e83060417a8b7507ca2d9217ac181081a10241de82f516be2d941f48b2b03f606145c58a2d0e2a2e3217ac40910b61bd40c0840d077a0bd49018ac9153a480c1f08741110e1e5a3a0d2030d5628b40be818502c62ccc5918a930e8205547c2479796962cdc11081f70f2e2842564c3bd00750bd656482f5110e2d7a5decbbd21220a7c87f4bbd854a53325c2d1e126ee0a4ca5080ab1bc9221e1ef888703f62d8638a8b6e96bf444c8a9803b057a0a9477b958121c92b261c583fd0d5628b4360852d02fa0614370805104d2221c54ed11322a60adc83b488787be0f8459342f596be2dc414283df05ea439242dc181081a10241de8ac910b62e345af8887166e0f84889913522aa222c1b0835f21ca3eec83b917d26ed221e5af8b8d03ee28445b883df0632) (q (ReplayFast.packedGroup 6 0xec02882b89c17014419f8e068967106c20e84b30129381e01d82a1a91a381c70582a105764162705d069055e4122703d48d29320b04afb4e05857200ea028c0511b7537760508dcda3761bea6ddc33f09ce478434491db0f3d36b634492d111fe04f26d4c2b500750dc65f590cb17e901460288370995b2bf438a8cac98f7485c2004371877a0cfc20a81f7081e4aec1fd4051867e0dd41b8816900a231ec69a93d92f2534d63f786fa98f70cfc1ba837102d2014416e8c7a99b31a24305868c98f70cfc0288c3391c600ea617c41b15ae02525f3cec12b02238a5dec715163126aea588aa8933b305438a8c12817f2674b078be107be3062028c21706ea0dc40b4932b067e01443fc8e710dfe17f44d596af022a04b405f86890462182c13488b92f2646dc2c586dd0cf2106c56b4ae5a3361a1256cd6291f5526ae1ba837102d20cfc02882e1015a1e7a4d0c13b2a8e1a22028c37106ea05a419f83fd142e01424bfc58b2a5e1b72028d7b7042e1bfc8fc948f23ba17f400782b900a207ec37d852b0a5a592436e42b9934225fc15c82a313550ae64bf90fb05723b6a4bfc2bb057a0a9476a4371a6560cfc1b8932f077a25fc5728ad900fe37cc8fb868d0d0a170c2e284db0cf12b6609f813709b647d42e185c50bf255524bfd32f077a00ec9978ad9077a0cfc5af93912b0254643f78e0512fe1a1431f8b8496bf0cfc4714b4f9b9a56e47038f8095b34cbc19f83bd00762b6414f4b2985e2427a1b8d61716520a741b89405067e0a7a561c1632d422b0a1b8c3eb26560cfc5a7837109b62d7c8fa94f523ed2d7e2fc94f086e3376c8fb85f9169e1a14346811f04fe08fc12080f106e219e25a7c22d24021a14a7885c30b8a19e2594d5c900752bc6235803a95cb482c1158039026d2b66ac08293280a04f409b8011001213b40484ad789b612d256ac00d003e059a471ce0b11c52b0e36e9348957715ac8e9926b27924e220cdc1a32e6a066a2eac29326ee004400c85cd0baa092490f838a924f0cfc56c94052a3256049bb8685124e17344db95f2955f004c00381668e8316540e680b10e812a6e0509588949305642cb95b7261d271e884906d056e44ea3a0c74119612676b078bf692ef05640a88af6929f0094658829f1bc245fca4b48e39b524182427c55f03f520e65de8b28901b08acb4a8cd8853f00943a8900d053e3fa23fac1d1077a1d023a8c0251ffd1d0650b8713ab020ad6389884f1fd20ad475d47139fb659c4758469983a2104a22dc03511223eca206c293280a0f9e05581e68533044c0f341d195ae0a640fe81f31dbe07440b483750d320ef422d93ab042e271c01d83e7081a253c1ec8c1518324d9c2a28c1b2e1e15ac557440d9aba29bc6b08bfb02b202cc0ba93d3233a58021f3c3bd138e05a422d8375053207cc34c803b03fa3b7c0e88217074e0f6c1f38bf517ee238c0ac859718f615146ee8bf90eae15ac9438aaf0a050dae01c8df3291e1b6a14cc29902d20dac1ed8ad686d70ef4204840d08b605a41ba91d50d320ff40e8805102c60a641b58af702b23eec0b483750d3207441de8409081a116c8ea83fd00a2058c14c836b15ee05641f38ab103ee27bc0598fab16be30ca1b5c37502a23eec7d8870306ee3f047c8880d169d0a660e88163077a05a41ba869908b6475410f89c708120e9c5f3829915fa35745dc87df1f763ec434e8d6306ee1b6c3fa8f908533271c0b483750d3207441de8be702c6116c8ea885e83a305a41ba8699077a116c9d5821f138e0e9ca98871303f6150c2af855b03a20a6457e8d611aa205440b785951b5a51a40fb8a6e85330d1414c8b1f02a22114561836a853306ec865859515aa2c8458794c1157607dc4fc80b315362b4a0e8c3bd08b607ec2ad855f0a864eac389953102d20dd434c91d5074e1d0414c8af902a221143a3874901de49949be81c717ee07dc0e8429986ea087c2ca871515f6353c0a8816f2f9e51a43a3874914da03bc3c981f726fa4f141b541fba75638720b4c3bd02d200ea0c0c4c510b105a61de845b275610344e383a702d206040fd8d1703761d44a4896eb00860a6436d8d3b2a1234d4966855f0f9657d44a9475183761d4441c8d352a122a2469d8757250e25dc34e91ab28122bc476f8d3892ef25dc10b86db045a17e431992f890731d449d5821f0e26144c69c869d0b2a565cb0a87568ea34eac0ac81511a6a2bc42af88390a2507ee1de845b03f61d440fe81f31dbe4eac8ee8a490a262b5c0c089c7074e267463d8d5d182a0f74681499d877a102422d899d138e2b946b14bd78dca1bda572cc1b07ba34223a8c9c703020ef422d93ab03f64774524851317ce0a5c2068b4e8a23358c1428d0883f7060422d840d138e10241de838b03f62b945eb87512c4614448fc883917ce2ba2288c181077a116c9d589c70a222d7c5f3c15902a22c6a3a8c17d0ea206b25ebc03904ce08aa572c3bd08b6285c206829912a51d46295838e8533116c1de875129220a620fdc3bd08b6285c0fd91f923ea066414ccbd703fa04b40b18c7d0ded07ee1de845b142e10344a941999f3643c41b090da82d3116c1de816903f62f9c0cc91dd23f2285c14c80b31da506665f38ad703f603cc1de840908b626742068ae5053230bc0a781591b760e2c3fa80f32756525c28980a10332) (ReplayFast.packedGroup 6 0xfb61f692a1101a21bc1d88a2d15d60f741ef8c14945b2034224818507d6074451696110dfe1bec8ef91dd1bda00ec595871c95d7165442c87d9098a302228dcadd15d64cac28d4aeb87da4a8458481bb16361b9c1ef880d10de2b4c4b587ff156a1e8c1f595fd2c2200ea4c2c345073d22f61de92ba86e3063c1b88527117a432c58c871b160122f629388bd219622624c1c9a105bd226644c88fa917b149c865874090b70f5cbad45278a4e346a3a0cb1b0e322c021b8c18f06e2014443785950e82216c5758ccd076205445e8959517d5216e3a090cb16325654a608ab48e8316a428d8c792196530a28dcbbd16350dc60c7805110de146c1b886bd0dd6327c38594b90cca432c45e451b8376165457583b110b2307425e8c3f0c7e32621b8c05110de06ec2ca83710a3600ec1d980b3039a1d4c3ab87a325d65f3c8638b1a8a37236c2ca8335077a5e4cbe986ff0dca162c37786a92b66085c8f9813f10b64ba424884970d0a12f405e80c50c2a4f3449d96110a860f042d687ff08231e8c0d8437190de06ec2ca85a907f6081c208803b076602cc0e6875301de4b8c1b88ab4831f063c5c444dd8e322ec2223c6c1253e2aec5ab930283fb2e5438c8bb111921c6c47d8bae83ef1a749c4418f831e07dc6a084dd088e07de0fb8bf503fa356c38a95951ab907f60fb8bf524ea080401b85a7130a260c55d81672e6a1bbc24094c483ef07f40fb4447930623ecaf543ed87da4aba0fec1b519b6165422381fd1ab64caca3d41fd930a260c2b586c12542474ca158ac51a9651446ae851b10de07f44db451ba8ce5dba223c1b519b63444b5587610ec6499497784471ab61c5428d8d5d18924aec19d83a703a20ef43a08c92888f336c68896ab0ec249940da81d30b2a260c47d880d07f621bc2239611192521c62b591d3285621c2725c71b1825190e26f80890c852db647688fa96af120423c4ad789ce2b5a23cc4e708f121c61248e11000e21c249bc31b2eb112ee25d8094831f2e240c781f689b31f6c36d41f79a821c6426c41c983921c6449b41c99af21c546bd418f95ee07dc995818f1aba0fac0c287151ab628b4224880d2c22058c0e886ff10de324c0a883bb23be02cc5958ea6831f2fd40b6932b1aba154438a8d5b254220346a5886f00d205440e4818e95af1e7c34686f70902216a493c0bb273d1356974854083ef07dc26a84d99a821c6c26c8d5a89ab57840fbc92703a207dc26a49778b5a200c25bd2eb2f9d07de57b8715124e12dc0fb886f03a234444c18b89130a356c0b785950df651a437f86ef1a961aa4974929e926f35ec38d8d9e925f02cc0e3492795ee058c2dc8b88917b2a9455a811d1621137638d8d5a89b3260c47d8d5c89ab4aec6ae44b795ee15446888b8917ea25dc66d83e32a7d11260c283eb0d820e4c5169277037e07b420991df2f2d111e05983bb03990e1e04284d486ab137c26e424b819e12920f5c2551cd906261c38389049500cea248032827319cc223409181220d5407184db027206240f5812b066e19f494484b723c228da0f5c4db0d12112407184db027612e433781eb15ae00ea25cc03f2e6d11260988125127e0b920c4c13901220d540718c2f031222f4a6c893f043a54e20c4c33d012207dc1aa84d9124e085c10d818905420b7449b892f0e32142a0c4c33d01c619d425c8189089215ca56bc29d054247848ed84b6924f04e431c80e3185e18c436e83550df507ae19b95b283072db45ab8a9e827302441aa84db2d5e1a0c3468337067a4eb401d97b70e3902461aa80e309b6249c0488e4b066e4eb409c8884827f49ac37f41399c96547c01f81388123249c33a80e3012214f40c28ad70b1a07ac40683f48123136c0718c2f0306249c33a8e6506aa079c2c692d715ae14ec0f68091067a57bc20a83f481230054048813f067e399a732c35501c630bc26d81f102f2249c0f381ed0b1a2b5c7328183265e163456b853b0cea399eaf783f49ccb01f4a9181392a0a4dc272dc337077d392e09f8035027938ee617833d29b204fa71cc2b11d1138969d08f9098b33eec83b835d22690d561aa8c589b773eac88e8361221132be17382eb1e69316626883be9867238cab14b5f96be1c6c38c8d0896bf341c38b8d0495e3086c10b83bf066e0b7a564c7190e362782489c0c3077d240648389130e322432154ccaf21da2404154907c924f038c26d84b709721634b8e418381c6008c0c195e3299d23fe62c8c5691c71c6c38b8c66901b01449de8355877a00ec1de8dbb067e0d5464e96eb11c50d560288b5f077a0cfc0fe8ac90d0a0d5447f8db51b510d56493833f15921a146198051077a2d7c0fe880d034e47ac094846b06a9249e619805116be0ef419f81fd124e20345784ac9986601445af83bd067e07f41168ac9124e2bc60d3812915e12b2619f8051186619ec26d80951592086c0fe8413034e2d54ba58e2495930cfc02883bd16be08b44718ac89b5b171cbde4c3380a22d7c1de833f03fa1a346d683bd045a30ca5afc1fd283d014619f805116be0ef406182e09c1757245afc03b1c1601445af4e319e120d847794e0b9c1638c4028833f03a232c401d4e31867e47d42fc8c9c9c170cfc7058c9c9c3b523c37f4c2f883a30ba705ce0b042e4fc470e957d2b8a38be31893b49c4b4dac1fd4e1d867e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb46ac81bb1b36063c6ce86e7101a21bc39f8c1113a22d5c01d8d31076602cc86383450f521e1467f828506322f541638c5f043e0cec17a89c68e7f3b7c6ac81bb1b36063c6ce880d10de0f8439f81d90ec24c7c3738cff2eb62baa0c7cedf1ab2565499588bd182234c401d8cff07660a14a804051831e0144646418f82822c5c5d680511ab2382c4378163031e05441de88c99ef600ec01280b32b023a6a454c75725d64a0244cc641067653a2438d521007501460e8927900a105a6066843f0982328a028c14100a205a460847a5899e467472f897e8f2f5d8c33380cf115105a60a095951b3a356467f83df2b2a367458b8bad02c60ec494d81511a620fac0b4405183a60144103473f819633fa387c3eb081d1bce346849119ea12522a7c1411396203447d932b2b2a253a1d5c6f30e1d0e8e0e3873f0221063e58b94c9175905060c7811d02810d5651f83aa83fb1b242d286eb14764e8cbef8af10e1906060be854e828307f42d481412b2a2ec40c08aa5133a1e5a0c0c1412b2a2ec42d48181145a1e5a0c0c551028256545d885a916f655cc35c879702de203443784010f42492c8f7975100c60d545cf4141901a23242d4814103024cac5d88715175e15ac42d86c123a62b1444c4181966620344648b7b03022ec447d894e83034b8c3b0931f07b206f446488cb0dce1e5c55d86ef068a1bec1d383a2828321bc59985a9154a081c2a8816d02822dec9958bb10e2a500c5d7876325424bac9728b9e82834b8c1ec87610ec64c7c97596e7168e0cec20a83a7077a2d6c1a29005204a0a941cf411d8282060408e87a510e2063a2a7c8db0ad65bfc2a7487182f2169c94881c910e21b0422383ad0e324a7c4378d032d620f1418f890b900e2b4a438c9a5134607242b5854f8d822aec8e9942b27121bbc2408887072221c400982488283063c3d28141030104f60bc84e710da030c0f8813c828305049d3854f0282149c1d689648283149c2a7871b07860eb40dd8595136a28ec0a0869d2e6221bc4858d01068a0c7c2028cc90f621ecc058931d0f461e4c1bd839f06da3bbc141821f18c20cc416f490b90de23ecb94970d04324bfc4df894d12160d140678914936b1c645c28d03068a21bc0e4871907860eb42ca85a9063e10143d887b30f724c7493292cb06f64b245698237029e5ac46318089036d153e2a793a70a9e5aa4293896587ea2e222a7c5270b2a26d40e48d79257605041d38ce710de153c6b7847f099e19d49d189650fed153e1a283d70a9e130c06785ad0ffe4c743d1819726120dec1cf851f05fe12a24dac9a311f62e146bd886f126a431c33287ab2d6a4b2c56996b0823b063c0c087a5023910be004829a827b0cdc99b813d136904765b6842f2fbe1b240be85a513d228ec37593a326d61c343328af110de2ef438d8e4b023a36425decc01023a35ba578c4e7066e030c436849511da1a342c38483181e117c8e249e9adfe23ea217cb6d13d25954359852715e21c6c725842f02ea3ab2578cc01298235e24f4c6bd2ca9050627388dd066e030c43688ed0d1a17dc0a0813b25761bac4f48af10e1d2db65de8b6c888f5bfc46d8446977b16a40e496ff11b6111c5e74b6d96da5aa429383f717132ef41df83450dfe5cc48a04b6d96da2e2209ec141027a54a4aa3868696db16a40e48b6d179f4c0c2b586c1041618fc31e83f925792e262d48b6d10de082c5c44bbd87b60f0c6bd4b8987ee149c0dd859507620d145c487530ffe073456980b12d62137c24a858b0dee2504b989014971303bc3d192e3218e30525c2c0c3066e139c268879f0d123364240867896db21b4061833709ce0724476868d09a204ec31e8ddb211d1e960c087a5031d253e2d28a3b25761bac45e8b8503a232d44a78cbb179e53046424b5783e649dc2c783eb2e2205e40f694cb11b61bdcb9d91df2c4526d68f982de91db139c43695290d191e9647687a50dd616944068a3b257622f40e88cb500762e144a748ed8f4a4b8435e929f101a23ec437894d11da25ac4da483ba4420e423d2c7a502f207cc5ab883b13a200ec206952096af1e944ced275040200dc2b591d30b4e236cb9a8167003e06fc6d38abb0d5233f23d2c5950f4a2674406886f1076515c3b0926506e22bae01d89d1866a26debc983bd0dde1bb437f93f52b651e962b591d30f4a5bfc3608ac510b6226646d81d12769216e981863f0ad6474c4db47a58b2a0fec406961110de00ec1b8875301de1e8c3d28ccd28ae2faa3d2d2e317be3054373885a8e830404802442f9a664b8c609437183761e920c0c3710302063a1f6c7171a0506060c083ed085e072495d86eb25221b241d387411c9630023a0c70d0782385a28dc4e710da030c19b8c9d2a520502217c181085e339c4a6871911f6340a217c18107da10bc1f685950dd64abc92883c107621f645b6442f885e0f141ef8d7a885f16549a992650f661d4c3d18859097a0ec40dd842f10de131460e88af18a651546b3442fa7ae10bc6bd976d18c510be38c86e72bfa0e94285828310da030c19b966487db2c043a0871b11322c620c0c51b07da060468087152656340a0c0d2a119de20340c0886e87db146c99583ed101a21bc46d83750b2a058c1d8885902a212f426284c317a226741f5816907be27446c4842f1b2505a67e281691ee9) (ReplayFast.packedGroup 6 0x4dc8d6807f29b24f34ba4405f8a82494c02f4637907e24bc01d457b82f215aca0a929700fa2b541fa847a88e705e42b586c124de287443e84f9028e332a0d9cd61163e36348c08c6681af1cec06b4169836a152c1db892882cb05949b4857b02d20edc0d9854508e6151456e8bf888e706d479991b8836715ec0b486eb182e05641db84731abd05a6375857b24a22b142a289d1138e2bc456783b70dd615ec536831f254e05a426181b30c6e3552578c54519be2b76799970e959f407c37b49d18dd6059427d83fd13a12ad61a28ab4958b1bac928857b1a6e34144e38d5f2a362ad60dd83b727052a96acb875315174c743d18574949f1904b2f49d18df604f41df49c7936a34541e58cde904334dc1e18d5e82cb15ec41081590dd62bec1d6816524a22ae4239d36d08e520860b2857b0dd632f494888210eae4a1c9b688e8925324a49628a8892472f8c1e28bf89043054c2cb875f039606d45fc416582ca15ec4108aef076e563c55c88fd15c227dc1e5831f02d206ec57d48219042059491c84fb02c615ec0a98f7103f2248c52f8d2f19a24c440678d271e2601a49f38e46924715ec65e8922904315ec9ab8cb910425eb44e8492382a6152c0b793752fca4bac66f87b50796101418f88fd14d920862bd83a7075a345491a8bb882cb15ec49186c910422c745708159076e4a449d18ab9162a06d4a18925d02c920861fe89c704122082516c33107d9271e3759251124713ec0b1857b0b2e248c5778159076e563c7b88ab915c20f2c7dd81e515f63c4c0dd9597068a05a43a982eb0f460e7a491c3fd0af613ec0b181531ee208344918337197a0efc7dc492387fa15ec27d816302a63dc41068c810b2e3eac4e391cf124634bc68a8cd1192a140418d84bf083e310c0438d2693a35f945fc49c79abe5f9c69b4827841a209a4dfc597167649fc48749b5878a0f0c668494da88a4c522bdc94d0af50f9e8cd954707cd26768cd80092c252536375941b0cda19d427d894d012a5bfc55d494d8d7a4a7c1fe86eb283619b433a92af2e1a15acb29874d129a00540068ad5035a4a5c0f8808e929b025455d4925802605dc9bc42dd85ba58fc17048c385ba381a43fc46b137915ee2bd86eb2836158c3f2867b254515ee2bd92af07820edc79987648af74abc2bd83f107fa0824410887f11f5208627d816302a63dc22bdc3b70af628ec34e86bd253e2c2c375941b0cea0254954970f111d15ee0a986bd253e2c2c375941b0cea19942cb8a3b0d3a140c9c587e30fd615ec0dd81970e5a4dd46878d132bb234321c6c0d5071a05923b2c1b50ec91ea686e8a468ecb2a2463591b88b37151c692457586f60b9c1cf44ab868a4614a5287910a32145c56744a9a5924dbc96d4473836a165c0e58a8b27150b1e0a787ce840b06ec1d683c302d31e6c544416187fa0fca0a0c169028211cc0b0816916320814680847318260f44028894d272e150cb46416988e6081402882c7156a2b740da871716361c6c58b92390dd64c4458893971612059406a852b087e1d940b4870b1946307c4378665097a12ac99a847d0f3e04ac37942c788e60814163871b19fe30440da83d111850b1e1028473058e05860288965272e14b40b043ed8c721a320b0c4e303fa0582163c3ed058e26d438b88c3182911ce10284731632356c25481418282366a254cd0111fa21bc9888d8700d20c7c1e283ad137d11ce10287a908e62bdc56e84a90e362c5a254c3c5075a48e458888fd262221bc584831f019e10fc26084050f62065c985975f095111ce10287a908e615d4948859b0e3635622cdc0510a4e28ec0b1973102a2217a2bac7a924724a4447e931110de166c6a98d110aea352a2cdc8fd10de0c7c98886eb252248e41d683c5080a1ec43da931d25d63234985852b255a4dac0f08665135e11f42cd8a411a45166e18f83ad078a10143da92eb0f62065c4ce97511a56147c06784aa8adb1304b3a4473840a1ea466d84730e3633fa239d23919ee166c94888fd262233344378cef02de1adc4ce94b508e6293c3a480f70ada499446547a990420fb4492871b0f51249647e886f26222494034831f136a49e41d389bf880a1ed497593be936b0f141e98d5c840b01446bc89b500a230040da8ce71a8208146bd89bf0dd601446009239262225946b793971ace1b24296816903fa21ba102c05116023004b06876910921d8498f83dd0d6a1c5437387052ec635dcbad86651ade142c99084d7040a0cdc34449b580a226d44dfc1411aed26d64da805119ce35e458092391ade4a4498888fd1a36359c4378575819e11ce2cd8557296a130421f8747032e15d423949b580a2380c0288d7900a235ec6738d4111fa21bc4da83a724f126d602893111ace2c0403486b500a22c042718183031a1d1c3a4883d24ca5d8c0e38d6f134b02c49a3499d875a52d41e1935892cb3a5cb2a494f9c06253438b81c91b3925366cd87191b3d2456067978a919706ec1d681cc907f0ee401d48218e2e2c6a3d4c7171b3919660c18fbc8a4f149c6984485890a19623c2c0371042023a39fc17b035d110e22186788a9f336433c42f5877a5892163c1b503762fd20c7d6e728ee20fa028c14100a23b7c5d68d59031e0b1c42d8d31133a153c60892b31b390b1e76f89cd1396074455d86ef0df5063e0a080511dbe)) (q (ReplayFast.packedGroup 6 0x13ec1fe938b0d3a229a0b2c08509d603cc03281f708721d942d481650b2e13ec1fe81530a9605a460684ef0d2e0fe45fc83ad0a0210840b1878909923f2221cc47503ef021445281f726320e8e032808509f64c4493c83a708720e8c4fb8afb15c22c3458a81bb019e199cbc587d524ca2a221d1c0852616150c98884e300ca15ec5368cdf1a9e355418f83a2887349e498585292622138c8ce847f237a4d1c26684390de60b64a1e457b8b2e15ea0fbc0852632229403281651522342418f8d63075a02142cb8b210a96140420f8a9109c64c446c781f7074701a40a9843f098224e41d1841f01621262452c8fd010915ee280949f083e021a23ac06502ca358c59097911835021e23e8490810b021438c808500ca32f40b285971abe05640dd86e70792021c60b92c90ea603bc3d1883d03b2511c1d285210e0a0c145af4087810a01946af83c902b232f42cb92c924ca1ecc0438a8d05db22bc682408780ca02146af86e70b2e056496487530f460f2427d8d052eb600ec09e80651abe02141e486e7037632f40ac859725921d4c3d183a5107a13ec6408b1d2766148417685f0810b01940b285971b42358c2a2815925921d5c932928710024e742d6841f0af62a440b280651ac634246d083fd0b2e056496485450eae4a1c9ce841f2e1e1a744f089e3197a13ec043808516411146ba48090810b229c37b808508e9021e1e285450b2e05649648757250e4e7420f9265100216b40dd806502ca54442f884510636363c0438c688497130c125476587920f545fc4697836a06ec5fc457b898607de8ce8d9880cb1f4c0fb857b00ca059438c869707aa06d427d83fd076e563c3b28a890d3a1d4c4e780ef0f4620f4689944707de1b9c29083a50e0a0c1464546978e3222944e7869d0d824a7c1fe817d0d2e0d0cb3b4929978a1f3a452c71917ee5f045f646978b2e302c0ac83b70a8e52920fbc57b00ca05943e986970d820edc27d83fd03ee06d494f89cf0d3a22942a2938b029e111e9378447041507de34b86c1076e2fec60c81bb02b215140fb938a914f139c37b86ff0b160efc19b86f28d2f1f4c4e885450d2e229c4948a550ad6139c4cb863d253e0214a1d4a55aaba0ff44dfc3f7041640724cbc4fb203e1bdc36d858b08f124a6ac78d16914f0ff41fb8bfb13022fc2452cd8d02b20edc936459b81061f3a2bdc06507fa3c5c10484fb02c6308a102c3d307aa2f82032c0650b4e13ec0c0816500ca08142b591d30af64c641fe869707ea166c123871907fa2b741db879b228a444c80e9135215e0efc16a8aad20ee094c741819f02b23eea2cdc16500ca0ff41fa82050af61c64a1594010c864c6434e8997076e2294be0859b2e1d190e29d8642914b0ff466e831f228a444c1bcc331077d08162d384fb030215ac8e9857b2632165c10283791252091c0ac88a70be2229c1fe83f5189e345c4528ce0914f229c68b83c519a50de62a2856b23a650aca00869d0d520564405970f097a130c4cc899506f2355a102cd07063e08124cbc3d3079e1c646674929864a0c7c61d48a787960f0c670457b8af6229c98c85a709f606041fe89290d2e0fd438c93ed226915ee27d83fd0af5229e98c84fb07fa229c2a2857b14aa29bc1e2970f156a1a744e78a608af707c40bc856b0356505456a807d02ce00842bd499385863ada4acc331007515ee239857a914f13ec4ef89db1a0e2a3c22e847318ce0c6c10248a5846e42ba3cdc325063e30e23ccc9590ebf236c011410b90da00ea032c7d302ca042c38c80648a2f163c37681e70fb614b429f86d880cb042c0328af907920eb43af869d02b21b9c0dd85972372565c28b8b0b0ea65ad441e96f88ebf056457c859728022b0456f8759863617c61d6879b2b2d042e0328afd03760eb458f85450216143e34e91b88217229c45292fa80cb042c38c8065021513661df850f2f6e08847c3406589b2054c2cb84fb07fa058c1db8759077e0a742f8869d11d246ac40587eb037612f4396875d132e264c0e3818d00ca040c62793d714dd17c61db86c10a96165c37b94012666162c2f8875f0a02499420f8801281a12422f8c1530b2e313c6a8806d031a1d2497592650c56200c0e3890f104a02c420f967914dd13662a58597076e26fc68b850110b25c3c20f84bd03671a74a68410b83660edc27d81630216054c2cb83fd0eb20efc14e84d90d3a23a48d587eb03761eec3cc872d0eba261c4c58add06e606342028065043e018c18996e91895136614e83fd0eb2061436081530b2e1bdc999858b0b1e13643ab928711d2243c20f85f110da125c10682db05b203147bd81e71ece3db49fd86631c82207c12e91e32a75136637b86ed11b64b244c484d88eb3054c37d86ff1ee6162c34e820d11d21e7c3f580b12e0d042e2a583fd076e26fc0858d13077e4d34b87410b876e152c0a98597137e344c9d995970dce0f24a4f85010a421d4c3ac847d083e20f43a1919d092e5b3443687051a5a02c4692810b14b926fe0a98bb902de501c34e89bf0e921bdc20f92650b165a8c24b41b39ac206ec1d697e7235634e434e86c103652b761e983c919b906ce9999401036508166b082051a7111ce0bc85a70ad607c4aeb8473037e4f7a562c05f072128761e7840493a33064ac78d3892530f3c1e48a56907f05ec03981ae8e77) (q (ReplayFast.packedGroup 6 0x15d6042879f010a32f434b8061138e2d7c38c8d3b1836460c1a297590ec21d8c98f92ef0ae90186032811d07da05f403081f12a461f5446e86c907e25a4c23d47d587da01840f8817d185202141fe95a5159231fa030c08500c20e364c78991096a1e7a030c3ed02fa018446e80dd8d9257bc25a4061810a146c1f686970faa1c6468489e313c20e346cc84db0fb2053c0ae815b01ba1d64634833d0106018405d813a8eb316543ac47d989e6157c0be84b709b6168c96a96430b361a9c2f0866f11ce2d4c34147d5810a1c6460d479f8e32358a3b2c69d230913261f6808500ca0ff46cd89d713aa357c54681bb075a34141e287650992305c25a8da107f21e7c3d887530faa5db463247d582fa157c4ea89d701061f3c0a7815d02b6071cb1980b1047e1e24011479f8dce0f1407787a3107a4a34a2c83a50a420c14382478989ce47b2264c17d13aa275c2644765810a357c4ea89d700ca366c1fe8d370eca305c1f9969f2f5636823b2c3ed00ca02146cd89d513ae133236cc179286916c619b84e7009221b40618cd90d1a10d4b408644871b01246c7854d071912de2d186cb2d59120e24193af0856137c0ad8444882305e40f88c29152d0fb620880852afe1044032808502820ff41db8151096e165438c95a51592358c42c92c9097a49943d98b5f078a1014189831b063e31a45488a4f07da33643448d8f0dba4d2425f866f1b3112de042841102a20edc03281411b422d7c1e98d5f096e2a3418f84050f661ed493292eb038e063405880691b1610ac9ad44b7810a10446d083d30dce0d545c28cbe86ab06ec1aa97868873139c37b8c7d122d10460328085028210e425b95850822228425a441180ca02140a084b70872561448c86c908221654375870d078212d43ec88f4896b1b2425a44b7a52210e6042806502821b64208876507fa12dc10685b108722bbc57d876794760d14bf14439810a32f42ca8085080a1ed497597cf087116c6042831f13ee297c8658a6c896f021403281410db210443b283fd0ece12dc95d8e5b00ca02140a089190eca16540428afb15de10143d992650f264b241a285b114761a741b644b7810a165425b84398872345225bc919080a12dc3da4767810a1b6420883fd06260c6c3b38c43239e293c6978d27097e32523b3c31300ca02140a088dd08221bac37b878911421d9a3c4c7892196263a3c4c31311ba1d9e27394ea8ecb0f041e5897312e25a7a36cc411010a337c57090cb19a1104604280650282104436489d513ae12d6375936b254a1bda208c085082201940a083fd13aa275c1f9969e88234a440428b1d1a6e34141e58411151a0c7c6af83ad096910460428b1d1a6e27544eb85a500ca05042798d5f075a1baca8d815108225d1cb4f831303c21644273848119b24d22197c32f007512ee20d841d097517ee1a283c5075a2a94208451b878e248a223c17903e206aa1cfc283073d02163e9808483ef1aac4e74085810a111c2ae86ab271e54c497a8c2b0832146c36089cf03ed146e9c7814f0a3617ecbc0871914ea25d42bd45fb8a365e042bd871911f115eea9884191265146e9c795310d560ff4a0097810ef2146cb2383f7246e15568aa907706be44d22a3d0371fc60d7c80a451baa6210644788932888f0194042811d0af61b041fe8c110a8e36741ea851b162e05f44e78447247659da28dc1b5076e0544a38851b0aaa0c4cbe98d848af704746088d310a8e3674bd58d588a8f272c47d451b8e9e1d9a280ca5d14a224dc51744eb879a498a26cc0950b46225a21bc4e717a506460ae8436810b1f4c0424181ae824642042c19100ca021438c89c309b213ac5e48933030113ee1419444830313ac26c85a707fa060429344eb87fa083448e85fb162d136626c83b7138613ac355938f029e13eca008933121a0c9420844fb931224ca275c3cf076e356449a90c7068a1e9c98f92ef0f660dec50e82f319fd13664e1886f10e624ca0b4cf510616452a042c065010a1aaca9884192f0205a426c84fb139e13aa27dc595271e053c35584fb25920f0c3a987a317ae06c227dd53108322654a1f44d9810a5e040b495310832276ca1f4411878610142f887b10ae210420fbc6ad158505a6a9884190d56169c90281f70ded02160b48084896b10143d887b5263a4bac25a43a38c2a15020c8c1910746019426c84fb0e324e3ca98814f0d56169c280817908ba07c43bc8c2908ea32da280c501271e54c420c86ab0aba13cc2d394e12d422bb400981430d82234c356978309b625fa280c375079e1c041fe891d03e20fd480e44fb80ca0e8c26c818b123913be93e809089b30ff4277852709b21c644e689cb08e62c5a26cc719031635641e4816302a233fc6ac83ad07fa139c9eb8c5f09b20c6c19b851b01863eb447681e5027513be38c84ef162e356422e81bb075a1b9c62f834517aa33fa277c71925363562275c6ab0aba25d46d344cd82f213260f89434896b0f0c5204475adfe567463f443982a217c2210c4b501290e8e03283fd03220e8c04286ab0dee1bfc2c589130f3d0e8e0c8816883ef1bbc9c786ab0aba13cca7096a102861b74974944d0db105a647d9781023a272a0b2cd611a0e0a146604085823a3672032c08526d201941d1843880cb05940328afb010a13ac586854703ee2ae40da8159075a) (ReplayFast.packedGroup 6 0xa1418743b980c21c5c08487bb0cce1f440848aed02122be456f828507860ee4bc387b10f4626123e8c79f00751eee3339291163d1ee63cf810915a22bb456f8ab707720c5c275479f80c21c5c030879f0f721c6c0848085113a227c57c87bb096a1cf40a047bb82120184a608aec8f730424030871b163d1e7e08480610e362c7c55b80610e36042457c8adf25222bb41e5889f113a02141fe8ab5068a0504b4f8a3b254a5cc4808913d041a079419b8f4705f244223cac337018659f23c4c1fd2ca918de47680c3130506e616c803a821344fc04281b90e7a04220dcc2ed26d2018489f808502824c3c3f5872d0d4605642a481b907fa5c3c31b8ab114322feca72896502d607f231bc14102b2058c31b92911ee207e44f7884514ad18de47e8a6e83734da403083b7227e02140b181410a92165c0ac86a3261e1f7ca84972b294a5c3c3f5802d037202cc1a1875d0c6e087c7dc8fbf0bde198c40d881f0efa478c7e388831f360c941658b5083eb0d140fa446188fe12dc5e544418882118205dc0bb0f11109e2f384268c9b00a43264113822622423bbc597121d1d6601588f68e7b596c030466b80a22e520c8c55f0321199e38d8060810b1b3c04245fb8ce219b433a80950bc115f6a0e866d0ce25ca404a926a8aeb009cb8c456d87b24ca2291c5692e29146e12d8810899314e429144a991c253aa24ecadd0fa1120e16d8776889b18149f1443d887a453407d857c88671b2c1f6c53b0d8a4fa21cfc49d061619aa176c71700c101960a7959680c30bb4032808502120182176d13f00c1070e0ba92f123150446359918882134da40a040c9889a00440e1409181963282030c08500c2357c1768da10dce0eb42648d05063e032469b8091147e2872064c08500c234141cf83ed02fa0184264831f010a357c1768da1079201946cd81bb075a157c279964325aa1a9c9d78d8b08661cf40d68063019202c4b608d95019e15b2064c9d713aa044408484c101923654a3a84b727c910ce37389d713aa1e8c0cb83a5071a0a0c6ca84cf096e25fc2f0866f28890e7e1f68065010a01846cd815d029e132418f8d5f05da36841e483ad13ae27540788d8b073e071c05896c11b2a0e3425487dc873f362c4eb89d50ea6065c1c68d95099e4674a96897f07421bda1c6c66712290bb6042806100ca366c6af83ad0992275c4ea86eb096a53ec410951b14764a949b5931505da06a63d887a3073d024604280611abe34dc41081b080c3019408e80610b2a0fb40428091090606a45368cbd071a1e7c2af92d52e624a14b218991131e1bacb4f869b0a364dac3dc9315259610cc4128d4e871b02140d483ed197a01845368483071a146e66f89c7115d0e360ae8991131e16543dc92cb104a03c46a741a989060fb42af80850e320e3496a9731035234ec125c3fd07ea26020d4c38d275e0fb42af838d0a1a106496a809102f25b5c359853b0a36021424189b50dd6107cb2185750b4e13cc2ca946b049625546798cfb2d3e4c549ff848100c616440f081a884970d141d68595010a0c7c20287b10f724c743d1819725960dfc0d888250a3e15e41258d828a3702142418091136a1bac1c683ed0abe4b54b9892850a1a1064b218575075a16544b88cd12d3e1a6c18f936b262a10cc28d8d26873f0e7ca22438d8aea1c641f68483012205e42d3855f0b2a02140a7815d2592499440088250bf658e4564838c8bf716540a792c90eae1e542fd8f33230917ee0428483136a15d42ca814f259249944008825246e0ff44b8897319a2349c95d869b0eb20efc62183312b8d15d638c83ed090602440308595010a21dc43c8a5f15225a7c37594fb14a617ec51d814f254a4dac29d8575262910ce2af850d02f2169c2799327086607842c8848919ae008a2bac55f0a1a107c0bc85a709e64ebca35848115022a142c893ff03c259a2241c091010a4a443cf808501224a4424183c516bd120e04280912522018438c8a91090615d43b2c31f16bd15d6042809125221c642ba93af1b1d15d604280610e322a4465e890a8a37201c41244a98f761012241c08501224a44030871915222b241fe83ed2b4a16540a7815d259249944008825071b363c078c4df09065c22048c08507fa0184105859507da32f404880f1131e26445fc8d150e3249846b1814f124103c604883ed07fa0184105855f01e2595429f874b01e20ff40489655010a018410583ed19721694375946f0d860d3c1c6870929f61b1c34b855f0b2a4b243a9875701de1e5425488f517de1d9439a44a98a76460cb81897114be032406693152e8634ba1c6d69f0aea4052078c085012232e41f68cbd07fa0184105855f0b2a0fdc38c8d3b18360d149309015029e5cca048c085071a0fb42af8061010a0244ad886c9274612d428d936b11ea271443b866511d502460428cbd010a0ff4030820b0b2a0fb45af871918362a44b358bd080c3019408e83ed01e205e40f88c290abe0214223815b01220254030898f18fd018607883ed03e205e4614855f088e056c048809500c202141f6895518fd018604283ed01e201842af844703e205e4614815b0122025465e9419010a111c0a785952bae25c425489108aeb0d144b840f187fa01841f98085138e15d446e969f239e005410e801b11ea25544c789c512e203c406a83451e91)))) (q (q (ReplayFast.packedGroup 6 0x3062081d645040a306205cc667010a0424002818b01c24a440c285a700c212741db871716be35844ed89df037654240a084f30246040c5478337185204e4b4883e702ae038c06f8171236e06fc05c964d0045055e0c28c29066e079c2c681bf1ce21ceca6c8e3b05b602e433d823f04f904e655e88e2820700140a8806102120c7c8d185f10f621ecc3da856f032e499497581c729ca063405880f50a3e040cb6084a51b2d048e002818b010a04241fe80e1076e4a4403087171ac206eca84814109e6169c106833702725a440ab81df0246038c8db854e82af03840c281ef0b1a10da09cc10907fa00140c5820d066e021407083b72522018438b8d61037654240a084f313be276c5af849d0b4e07940f08157080a0c6c4719691236e05c426d8139145a25fc9a441718cf2139c66c41578f6a4bac3d99265076e00140a8818d038e018c05894a881c3018438d80d181a204240708ccf021f042400282ed1a721bac1e2896d12de06ec1d6806103160214a84814129f628ec952936b262a043c189831f2d222972087c00502a206ec1d691a30be21ec42b887a309f60e92070c0d101bb0f0c002816f00c2155cbb040d3a8ee4c22068c0d100c21c6c0848d1300c21c6c0848cdd000a05bc03086b70aae062c0848085079626244c688452d1a1d1c3a492eb17ee4c7431587b506fe0e0498791a30686050417982f10d365a7c7ac81e5204d034603087170e3604246b040058cce0012019c55f12524cfa002c0610e2e0edc01980e103860014068830f02fa043cac280dd03f90346084887310ea12d439e886e800b04240e180050e7a3672002c03302122a3c18780e1038600144ef89db02fa043c1fe855f0b36056c0ae83f92c6608fc05d8022800b0424633806102122a3c4ef89dd13b627640da817d1a0e591418d8ca1080a034c06880d50f621ecc3da8d9701de49943fd875503ae146428f852102e2092c36983251b3a165c0e5814f02ae13f429a80051b1a1f842638454864b136c04287d9029e26940e3424b8c3e18841c38d8c8387092c070c033064a0fb428081c3061e020c084810f07fa561419e83f301c225b439e969f1a6103861fe96550d660fccac2810901c201840ba918b09d61d8c9778381046a149cb4f83ab191618e413e83170aa7089c01d4527a98226220e1c10901c2018452e86b727da070a280c109036a14041fe810901c2043cac297cb07e64514a7183bf226a0cdc556911317860c6c10b969f19151406070850087db0c9408487af00c10c960878109183204240878bed00c223cc47883fd07e62fdc9b3969f18210b1e041827e8067043c08482c7036a00cc1db83250dd61b24b25870d07820fb40da830f02fa043c084873d19420c7cac280dd19fd0fb606580cd19f10c9605f80911a0d0b1e019824b82120edc0878bf71832042408781bb00c2542460888f311e212d2019c10900c2092c3d781b502120edc08783fd01e6082c18783f318e640ac6ef83bf053a00cc6678091863e0242125c109021e0ff4079820b17ee2fb460c83452caa1b0c1a79010821f018438b810e83eb39e407a8f42821f199c08741a984721dec334416587860f2c66e410f82ca043c1fe829d274d0596087830f053a04240b2849d1ac2341c0bc978706aa1ecc2b8926506e22a3c0f8840d0ea1043e333830f03524a440848cc11a0e358424e81bb075a04244ed8061010a54246ce810f151e07c42d8410f863e468c08481bb075a0184a848d9d0abe13cc4ef89db02f2169c0c880f11b1a043c6cb84b708fe54b4267934717960fb405e81bf2c621502087c31f0f6e1d0c3d88197021206ec1d680612a1236742af80cf098231bc087856f00c60b1c2f841a9861e06a4030817903e230a408483fd076e07d4689896f12da06eca848c7f0a4d07d601d81f1021207d4125817903e230a4192806102125f2c7f588dd066e40142a9895118fe4d9c67f4553a2860bc41798ff71e3e551c813424b821207c4125832581061e52125ccdd18965f2ca7941f587fa0fd46b0849d03e906a61878109049606a46678a5d0dd60c7c0848d13078a06ec1d6896d12de01841fe84052a121ec429387a3032e53ec51d92a50e1614ec98a819128d651140788d2d0506349406783a50af231ba0d4c5a70067018435b803b02120edc375868711b625445288cdd068a4d9c1e18cff29f628ec952869d0e164c540d491a306261e6c19284a90d0a12f430f864119e2154c3698829105620c498e879323920dfc1b6851f00661152343c109076e018435b83cb0f3e1ba41898687063e21d443993ed11b221bc51d92a50d3a1a1430f864114fe154c3698a8b10511ba61e583b70dd210121bdc23706f51ba61db8a3b0d3a5cc43d9879324ca1ec43d1931d07960d140d8837b06da44ec2b886e9046e1dbc465479f87960184084898d131229ac18f91a30f621ecc3da931d0c561fec9878d5909e6157c51d869d254a1e7c19886850c3e190448f85531a991e7e4c589871896017411b935506f642dc85a891f06924842145c6e905160e92125c1091a0e2a3c6b0849d063e0eb420287b10f4604246b0849d1a72092c0d8973117ad1a1e18f831b145d0c3e0308717061d0ee62738686861f199c0848b1f02120ee455b86eb036a1e7c56887b915be1b24b25831707a24e8c57c86651626) (q (ReplayFast.packedGroup 6 0x1aa43678105224e153c31f85f1224a1a3405a82e10ca61a1c3d840cd803a153c338866d086e19d404a813e816b093c2f1865523ea433c14e9193103e20543148623089e181ca1990a32242099c2298e78812f025c07a80b4813b07d4771401da5760fb434a81051c1a383c2a7873d0dfe2034ab7809d1dc60b84329801d0d1a133c33c86130c2a53a42b7829b2a8e510c00880091e86141407a85411cf2401c0ce808c803b153c32986ff0bfa10dc305801c813b1bfc2fe880d020a449c21b854f007e195446d90cf0c921b34892868d0bc6133c04e80c7276a123c14e86170cba4484beb881f2e9e47a4b858e78813b433c008809d1e865f5c18080cd019e185c126911f07d62cc2366c6ff0bfa182c9da4695a5761eba0eec6950d9904160ee81050d67138c34641dd8d6607742bc4765aa7a2d0a2bcc7650dfd077637f81dd0d56153c46d85790ea11ace21b86ff03ba153c2be81050f3e2034ae094730d66236c3d988888f3f10dc37f81dd0a9e15f4082879f0f6e32743d9c7b90c2e19cc34387b305c11a1e37f86ab0af31a1c2b7c5f1015a15e42b747b9886e1bfc35493b48f6f2dbc17bcb730e322d9a0eed2bb03b9078eb09842f05b907763d7880d2ade1cf40ee831d05ed077637f854f03ba17f42f841dd8e7a1ebc40681050a9e077417081e30c2e19cc3d9c61d2e9e09fa0f1c8db086e4ed20eec7af101a55bc2a785f10f66173c30986150ca61bfc37d85890b061fbc14d81dd044a0044358840f082a1ed4103808d03c6486a3dac1a5033a15023d9c54f0ca6041434687b1899e19e200ec6fb0dba007414d47afaad61ea63d4871b0e322eda3d4cbb30f371c5c5da4437842e086c5234105820a153c305867b086e1e6c951800f148e1ea446e8750801f182c25c973705c2003c3a847a9901a153c52387510f3f2304467871911ad1e6e40693f10c161914988877b25760bdc18d956a8ef72dc45b3871b16dd10de9f8854f0c1610dc52382170e871bec39bc8db0db910de2a7867b020a10dc13a8655134110de2a7810505ca030c8ed41ddaa8e195427d41058a9e182c33d8737020a19b4aca932b0cea23842f880ed042e04fc49f84371422280450589fb140a280c06a81dc820b4fc42a7860b0dfe04143a188db0ea21d9652382dd2f6d1d4610d8653027d1d0e32293112ade0bdc18e873d96e22d845b942f796960bdc5a64105a7e2153c305873d0436041442993b48e7b1cdc2a7867b27e2182c523821704d209d420784150e7a079439dc8ad2769041633d85f104ea195408247378a9e19ec39d863f25764fc437f87370e864ec437d86ed0d611d0e3b2956a8e771cecb2e831f063627f2359c70f2606081a2f8c6b3148d04162f881048e7b187421b8a008e772d9c5a1831d140d1cde5088a130e2e281a374cb5f2aad1ace32987a88d0f159c8e9466984963c82333c5a72f1d195616891da8c43184c33c41c3822a070a188c675012a19c433685a50bf64c5496c84f70621187630e8f3d05ce3cda30ec2eb165117c608381011e0510de21b8e8f01fe38fa2d8c27b0c2e5cf2252c4a51e4104e609c82808af30b446ee4187830e0e422b8c4cf012a4ed20d4c609035115be8f984968adb513c2948fe48a9f0fb43428689099e153c2b0c6ff0df6162cb1f8779092d153e04a85f9042e38ba293c1750ad9147e294852b0c3a1cda25ac0550116067420a42f1896a43141788f628a3328c45198715145d14060808ef4820b38dc0828e8489f713ac71b80f71c7d0b861708e0489d703ec0808e98898f023c049856b18ed1136229844c894b03ec72b4001894a206c40f877523c6084444190bd00020bccaa544b585e60be479b44a58bde487221bc10701f63d72202d04121460adc86143ed948e437432a86fa823f274cb85405380a6047a1e7c7c32e15047e08f808e816b178c05a43cb93fa2a540348b4487872ff4b418d6c876f3474674823718a90eb651a93c0870f0e1caf28b8f079e2dd21c3cb8317360f6c5bb4381819e2e4a192c381064a2d941e18b6287032e0c5b383d716ed0d561aa83c507a62e3a1aacb6507922dca192c3c507962dd2187cd611a720f5c68342ed93e22bfc0358abe8497092c67280cb01aa29ca125ca1b17fe033c5ed4205819a282c06a8a00819b032c0668b6a83db07b45c183e1173507b61ea83c7171d077e056921483af00942b041cb804a3dea0e1c025205905c681689931fc1055e77a90750586452209cc0350b5d048ebd1822b0086069a087cdc300bd042634e89cf14b1040eb9d81ec81c358cc80c824881a313240d74085810a28a40368a70810b01a40338c5080c34bac42240058cce001404280610aae034407086eb0d921c341e0968c81c3021408481d32c8a048a06ec6cb178d0216333810900c21c5c0428be119ba341c375925101ba333a042c3fd010a0efc01d80e1000a062c084831702061bac087890524a20824bb58bf6821f0014030855701c2054409c8109021e344a081c08500760c5c0308717000a042424e8d6102a217c42b8810282734dd41e5935882070f141aa40e1810a04248c640b9a05e0bfc7fc408581c2040c36486eb00c21c6c38683b7078202e4070800500c2155c0c58109010a5a3447988f117ee12d40dd95090281040e33381090172040c091c061000a155c08487172d1a) (ReplayFast.packedGroup 6 0xa6014806f0b9106a65268005140106962df876b0b9105c675b80f51e4104ce83a82c31de9047e8a581a92289013e13b8273049e0cf419886810cfa00ec007854f12ae191c1cf87b3009e01340d481710c51013e73182c31c6d003e25986311cd61132000c001009e0bc4346800f02660bc40d28001060e013c17881a50002047c342868d148e194cbe984cf012619e435f837c801f013c1788685034a094421b801d000a2424007866d0ce204fa196c61d2fad0bc60d2804f05e104ce099932e85e318b425c41a5809e069434280010dfe01542f841a589d60004027868908de2044000804f0d1211bc1288303127e4fc440682e5006a1bec25a87f90b12069420a40cd8c3a3fe417890f2801f1bfc34e84428003013c00086ff001e0332178d4f1090d033602785f10001003e4ce857880030004027868480030bc402782510002033433d90bf003a001473790a3020e003c19642f1809e09440668e6f2146000433d90bf020e0bc2196d0a321861014196904085e3182c33d843709aa215c2264001819a013c12886890ac2431486190a305ca1014820848f0001033602782f1019a003c2f840cd8ac2013c34484e7009e09441788519086e007400280cd0bd114663448e7909ce418c52382e5086e14622f4c6350c5a24249da42f185e2094426a4501a6d60c0a178c2f109d7182c02784b9886e0c22178ce810c060944027801d000a1a2425c8501081e105417884cf090d0bc627582f1144d14062808a28897312e42f44603809e4442184d3f10e8506a63238703061206a228cc029224e02846ee8519053a01044b3892d22421dc489487c50cf61d6489144d5901a1352066c415081e0b945238437003a001406645e9809e094488884d5081e17a420a432d80520cb22f4c04f04a2135452382e5086e0074002880d019b03346ee80c505c903369f880a10df6236c06393b50f4a033414e8603090e0bc4194878f0e4608e4b92804d1c7d146689386fb018e236c066829d125a44a226ad2bb0605131e36a86d70fda131a0d2c093034a2d4a128c561215a013c83a82512221047e01c811e860f1af482287d8823f584c37f404f823e0cd402786fb27fa1fbc64142c98aba159c8f9411f823e1bfc18382c90bfa08bc0048dcc860f4aec18386ff0d3a0c0c221c6ab08831d940028c5507db314c2a2970f188d0c1e02783010d020fb2180d2130df5067653c8a7b0e2a29da08fc04f0227158417140558072584a027c04f01420b346e6404f809e587437f404f902e015433e8441066a00ec08986cd0602013c95d819c809f0cd401d879f009e0c1c2f4877e8227044ca1e86870fba010408f419d80aa19fc22083350076067433e87bd1cd61becae285890b161e94226849118da184c30a80410d9a031c28c95170f6a2522220d2bb00aa13541a0867f0cfa1bfc35480bd018a1bec40388db0b161bbc2b3844308821f849da83ed1201110e2b39755252a110a26ac0550cfa0fb4181444da76a1bec72f94d280ab015419a80b9aaee00ea02ac81700a90166674800516dd015605c8341103a1a0414e87f909be1bfc35486ab2866113401a808f0126236c37d801500aa01642b585890dde135240ec0b90d0618f4403481782560cdc44240b9a57602e2408d36b27e2481a05cc0b90dd1201e37d86ff0d56162ca1984908ff7185c51a82488fb31b842b380928f7b1ef46f840a7824e00d4aff405b80b6029a3bfc6cf07da1dfa180c7d906011f862e9861312760154b1a808a83eb0c1c19d8683099e123c28d81f50d9a114c3dd8c3718b6033c51547d9881625223eac30703ea17a4229970b0f8a205c31286052295047e183879f03ea17a43038453023d0fb61f691468fa3170c12446959036207c3be91e30be61a5482790f904c2084234ac6950c9a42349208f2e8d2b45cc9208f5e8be71a5474a451b80b6323a226c687089a146c8b5916d125a3a3228dc687042217cc3b987290fa21f548b884530a351f5632a919321f91cf63ec8e6283eb07d48b5430186021f522f4c5e30bd2422a183c73d22e10c061808f3705f63cf2180c3070602427a28cc6870a3203f43eece631d261f661558e748fab3d6c85d82fd21e50fb61f690ac833b06748b747d19d263a5440e8e90889b422c84690891cc6113484247bb8f7641d23e1cc3518761c6461c47bba28e098474047b98b0616246d28dc71c22015c047817d08da59621f6c25520e90c0e61988fe81730fb4181812101711a1e3438a388f673d8474c82c31e5d18a6841916705863c02311c6230c520b0c8ba830b1ec105c609081708f3f0414861473da1120aac87c46878d0e095412d8e628a3745d48b8908b21f63a4c86185e90a351b367b08f2f05563cf2359c5e904c2535432646959cea490471f4687a1123a4412990c08cb713cc64340b981723fb2181c65b0606431417d90fc8cb743cc8b482ff2175134e91284d32e9d0c0e1848303213d1956323865b103a17bc8444629a11a0c2c79746239e0e0c2c74c42e385c628da2a7d08705863c0a1f6c3ed218a427c1828f3687db0fb454382ff1ec50fb687e830b1e7907d684282ab21e9067687b82ab210d041682082ab213d033637693f12b05007600e86b30a9e007498886fb0b1619ec9d886f2816b39c45e5401d819a153c00e85610be1007600e86ff0d56))) (q (ReplayFast.packedGroup 6 0x70e71c8e72834b0504335419d800a1ea20b8cd6d0e2a35aa0b4c1e1041104ce7318e4906ba39fa097c02b084d023e04788cc823f13dc37880cd0e1903a60ac8155153103362d2870701ed02760a4834c811f00144d3406f82fe5d2201ac41b083a108200ec19d000a1eba00bc63f04f5000600e880d0002023c30b8035043207d4066801705c254641138742802f00d404e801d0002023c34686170432005cb0384cf012a01ba00bc1f5038600d400080cd011e185c10c824d002e096452193b4819b00d404e868d0002023c30b8249099e005c123801d0432581c037409d83ea000413485f9011e19ec30b801d006a086420791eb07d61cea00ec03504721a34273808f013a19d401a80010c2e007400280cd2a8e04cc0748a3504990336047809d0cea02540b4803504721a3425e80010c2e00740028219148e0b841338119026603a412682591486137c24592d907560c444d781e1023e05c4b8680cc813b027401a82391939027601a8001011e0694aa381690c2e007400281f504ce070c04e886b025d07d604780350be106960008035011e291c30b82190dfe17f43a14169806a000404787fb0af104ce1058668825f1d440ce406f80de19e2089c007061902d61ef8d7e811f00d411c868480b72abc6524035811e00d4198951922920004047826d0d060cf401a80b5099e016a05ac001006a023c19880b5007647c425d8133000200d40478241043201bc40c40b5811e0cc401a8001016a044c12640b5806a0004047833103e9023e00080350ff6023c13b808f066e0692047c08f066a09c2047c12f22ea000401a91f121160d0414e816922e21a0c30280b51d260a5402b8e11249e186c30c808e825f000401a87fb04e204bc14a803504e65c7c008827e84e7018c01a833502d200048f882190f760c0c42e86ff0d3a1102097c271006a0b340b4829d000247c40978e1104e504be1388337006a05a414a86830002173430d861904860b0c047c42f011e022c236812e858709c401a82cd02d20a7400091f104e738dc7318e95058609cc3b942c3806a05a400091f10f76296a14ac001104600d213bc4e70d0509c6000803503ea044c12441f58b9a0a520d2c03500020c34089c0111b9900d6000803505c60994089412f82fa04ba01ac035229102d613086b30d9e0c0c28086c92f9500d600081a5016a00d2097c93b0df502d619d833f066a02d4097861704b2092205ac0b52af600443e8412f86761a0c26f80a7066a00ec19f81f50e7901be2e293b4806b000401a826500dd00d601a867f0002185c10c8249002e113201ac1a500021a0c01a824f04ca09ac198803b091e1f543ee4035834a1a0c0008035099e146a01ac1a50d0604bc000827105ae09dc01a87b90df509de34192bb04ed09fe000824504921b2c9b54277853a09dc24784df04fe0b0c8b990fd22da178c32486950cb90b0e32382ef060a3d7c1618f2e85df413c87c82c384c2246a13fc1a90f861edc035800519c509de2f98e950f0609ce394865484e30694341812f0681096600397a08473000430882190611069633e8169800248f43408611043212ec226404f85560692007c0c30075000600090ac8007197c2de866280030004406804f001e1a3400182e10d0a0b94000816900721054267809509be10dc37f86fb0ade1abc36e919b0b12160c30a861300221ed4046409d89f602720e1c0a105a2525a07bc5910156466a000c0010006139c1804001801e000c17282e1086e0074000804f0d1a1a1425e865302d210940e194010d3a17f4267809525d21b84a15855d041a401c77a823901ee3c8211cc00514ee27c443781531015070e34282e10d1a109400e8005222205c477a80f71ea105c653b8a790e2a4aec53d4169801e013c13940cd800a29dc4f88a590b2a15444bb404f8002003c00186390c6210dc2b883008007000c0618003001e013c346812904ed013e6ee80010c7218c401d8003001e10dc0e18c2f2769000e007801d000a0004127816904e2013c14e82d1019a000ca78974e80070cb488883290f1e1e2c391877d02e216fc7b08f5f2ac2181c001823882e343e412c8f3c819b1a3400e800502e2123c13f82c305de0b9c06642c3809a0ca43c7878d0e461ff410982390b7645c213fd127219e449489085e30c920f3a027c169009e09c213bc00f04e709fc0004271801e09ec0004251929a1c2a0b8ce791d2639d417383290f1e1e2c3c687230efa1ff4ab080030b7608e20b4c0010c62003c25c411f894a401a082d2450a7e0df205cc4532bf65c2a007d0ad00020cf400740b585ae525a007d14900020cc405c80b5049e003c968810504e23a04026811f0242406a007c0b900020cc4a8c8001001e02d405c825104e20cc419d8e8102d212ec10d81a902e21bfc106820b0bfa52440bc81ad248a147c374425186620416099803a8173452400080b5066200ec77a82b121c502d600083311bba0004198804f00df0cc405c404f807e3872007c001001e013c10d86810cfa18c4259844c809f09cc861810512b1003e000895900020cf414e800104e6003c171821b009e3c1413b8e9300de48b48f085c50b9a175c7148e2b016901be13987b301ea0cec139867d0c7e188c3bd80051499003e0008959009e003c095902c801f0a7400086810cfa003a027c04f0001) (q (ReplayFast.packedGroup 6 0x1b9c38a83bd007624744fb84a315de0dc498381b081d316a41d88001010e05042ca80e903db27e41de803b06e249944008ad324aa2c3a074c5a90762000404381410b2a1c5407489f7077a00ec1b887530f46094c57040e9830a0fac2d3855d0d82115c20d8392810f05042d4805102c60564043888f13de03a41de86ff06aa1a745ac8af481d3134c01d800101660744074408780a205642a284f10b2a16640dd83b103da565ca8487530eae4994590928710021b9c9ce946d0fe2107c25e808683db16a41d8800100a205642a28163028216541de81d100761124acb970f0eae1a74943939d083e07b40598e9b04b25714735844d233a535a0f6c9f92f8227b20bfc6730cde04fa0a0c2f302a205fc3759251093e16542d4800509f6018425e81412f02237419b92bb14761a241d392a5135a25e44b081bb07dd05062d4849f09f60bcc0bf86eb24a200140f6814105f2342c1968d4485f300140dd90cb0762542468f42f3893e05fc375925109a2001424f817f0dd649445738af3068a16a427d889511262b6c19b86f72e624a948848685227a0be41798f47243242a2268c00515ce2bcc4498b0126ce23ec582449f893e05fa0d9c1b3023901862a880052686216403041ed800a07b4865897912f6030a0f6c00512c62584061406190060184685417f89ca20342ca85a9000a05fc6f184fb26a621643ab928703da134421b41ed897a001425f817110da06cc215814082ff16a440684e509aa13ec19b845109d6138c0f6817e89f7001428583bf09df0eec00044eb89d6047427381b289d7165400287eb0c561d744009353273612fc69e44d5a71e5a8426a41ed89b613440f693a489c716a400280951a7e267c27144d590ba13541df44e5800a16a440684bb112a224c57984e3876200041df80c3866e139c061921315ad135619b86ab0871114631e965e82ff136c228853d02fe13ba228c0e318521142269c3b107762b1a180c0c30601130669087151a3d12ee5828715160d12e62d48000896b1beca7486ef2dbd12ce8f595750d0912ae536825314a5128e59083db15dd04a609484d281e3236c078435589461bea129c6e72efd013e129804e85af00141aa4235862608d2135c05105ad029e13580a6894b034c93c443991b610e208dc3a9095501d603a811a8323034c9da40f1832203c223ac17d08e911ceb7f84728947236c3d2448789f224920cdc037033511e629b8ca688df26e41a94235846a211a236c3df05e1113628b86f6888714fc3a6870c888305f4af744379aea1c546b9442f8dd625a43fb410382f2040c9c344299a3a00145be43c9967200146034273879209ca212c29d0849109e601800516691096206802488433ebc89784fd226110762a2955e883713cc2ae805e880b1024203829e87df4b1c49e43cfa5961caca7c439f844634f2196c0050d464d9c5dc8af2865306d4544925d07dd019e03383cb00d62a82188d25d26f90c260a7938f2d110c1e0a7938f0305019e0c5806707950bbe2ab968c81a74da406942678d8207e60be839082db06f45c140d381a64cd436f82030ac605b40fc8aa9000a2c120fcc16d01a61b7c2b1933503f2080c27293b1074e099c002814119662aca133c16d01a61b7c296852b266a07e410184e527622a7c38b8789155507b62c5921308f25aba0b6c0d30dbe158c2a1933503f2080c27293b1074e05b417781ed000a165c0a988c7180907b636f8563266a07e41018b99166e5da45c6416d81a61b7c2b1933503f2080c27293b1074e05b40028141077e030c90986f70d3a064c8d581bb17e505b606986df0ac614b4295933503f2080c27293b10f1207b40d284f102d907b638b8b8f17625da459c416da66a07e41018b2d02da167c9888b9117061b7c2a181ed1736388c35a86e70ec61da43938849087e1c141338b9285df05045d742678cca15b211cd55d04cd034e3e980d283971a74355970f10dd03a674d9581039503960da816d05dd034e06981d11919034e988930b09c6323429485590aca034c23f919d2d8246f4379804101ca0b6406340d389c64c2c2ac9311074e034c0d280e904722c145e68af28473054c0d987eb0eba22c40e381bb016234f469f8499083e298c21f8069098224e20d9c77711d2107c0d940e99722281c5c984c101d1089e35a879681d3058c32c40d3a62200140698ba314222ea4260800515524c2c2ac8baf09c6058c0aa8fbc81a7001464684e30aca4c2c295931101a627945508aa309821c5c55592ad03ca2a640678f5481a7001464684e30aca4c2c2ac80d3140a089c43792911476058cb988a0302aa217a069c005191a138c2b2930b0ab214ac988823925224ab4375936b064a07940f08665135e11f4183806901a6130421f80e909462deca5387d681a72e1c5bc816f01a6577a074d30b0ab2138c26081631eaa3ef406780e8860f2e745cf8b69019e058c0aa8f1284734c4411c8717000a4c2c2ac84e3175613040b196891f7908e6002823885e31b9c1d242ef8a9622c40a98c7485af30040028b32859b298c0028a048587286c00289fa852b2ff40028b2e84ff29c40028a0884ef06d45f9427387c20f7c5ed42719ca6402c1308fda84db39543a08eb484cf099c6df8d2084cf10a46ff8be884731c5c5d24227800a1c5c50941c3838638d20fac3d5164d) (ReplayFast.packedGroup 6 0x8638a8065028200146a2802100ca050403085a92dfa18f438080051a165ad4a7484fb066233541fa8c4723d6412a010c0210e0201940a080610b5200144bc897b1bc6350469e856b098a13ec0ac880b28261a7420f81708043018438085a9028201940028979004105c661586f70dfe1b749fe82db0c6a1802010c0051bc6008416640a38c8629f2032c0a3028200142ca8061037616a41b38217043601944d6871513624a4437586fb074e25841a293671346157c51d869d02e221a44a1821d039a137c111899f25fe130c0678f4a839b028c0a080050b2a01840dd85a906ce085c10d8065135a1c544d892910dd61bec1d38961068a4d9c4d1855f14761a740b8886912860f5c2ef821d02f2266cb6b8ad30a761ffc400946b263a1e8c9328793133e4bfc1bd828b039a0db4067876f1e9905c619b844705be053c058836f2cc6073a032c0a30436086410e814100c205e42d380050ad65c041a280652f021af4a0e89a315aa250c0ac8dcb1f1e3e642a0823705fa241c788845d09624bfa032c061000a028c0a097010b520d141b3829d037616544d886e7218e24d43d387ab0f5a4a1c3ad817100ca4e3a0b8c005109a083c10c821d0b2a16644d18ad509e20564a04857f1f1e3ed4350864b0c1217aa051c5a902820d9c03080a302e21bac18ed4fb14761a9c2fd936b0d8e1fdc95d84f30b4e236c12880ad05a62f2c24b81e10a1224820b8c0610146157c2d48141000a072418e801d06e203c40b84371876216a41b381bb0b2a00142a684c515a61ffc4008803032e49943aa9597039a053c058850d2d82107c21b93ff087e03d403584552f160c0c30f866506621a1218ec0610282028c0e495a509990726355953125ea106455d40a381461bac08e8545159d028e18e80f3028206ec2ca837103920ec42a2970f02b22a24051869d0eae1bdc943858b273a107cb66437180c215ac1b8811d07670ec431e81bb0b2a1514b87815915121a743ab926526664a1c400853b273a51b420f84bd08e10dc618e80f3028206ec1d8811d0147001420e859502b22a243ab9265250e20049ce946d083e4674051431d8282018418e929106d60dc40028a7910de4d9c52c43718b5205041b3813d00c10dae2b5857d27090c762d4814106ce018418e85a902820d9c030800506d65bf41b88a7b14b25bec49a4371866e11421b5c141037601842ca8599000a1074010886f14f613c437383b102b20dac52c90c70f4e1eac943875b0fe64e740e7847d083e02c424b436b8396273a1b3c3bf2d52000218ec13d0039043626180cf063a0432051d6d52db501f60f880a2804308042b581f102f250540d5807d00420fd408140218042106424d420182f207c461485a708ea56742394141ab2a080403081f302f216a440682f5007610940a0841b01660eec00083670e2a5274b95899513320c64028855f200a101c081436785ea337c18c8367067640321b3c12309fe31320a0c1f3028257041b34201901a16a403081f303760fbc0bc82f5007610341d98001028208041b5834506e2542422443718a222a447fa80b3069a2cac757436baa42334a100c06107de16a40f982f500760ecc0008141101a05e42ca87150876297c6688371260e094a0a0c1f302f20bd4206880d04020dac22d8947080e0502224c0510abe1d2cba3443b88765f040a7933d00a1106e61e8a6c8367297c38a8a60828307cc1009275006e4c14a65858f2f06059a074c3b10001021e35f935c80c316a40a08087041a03a40d9841b02a23dc40b196a109f6018425e92bb1476142425482d90931106e04381b301d216a40a08005041a2b9c3b38af2836703a42d48141010e209a074c1b301d216a40a08005010e165400e8de309f606ec42c83b1183a1314181817106621904a7441b381d2001404384ba81d3021c07481b30aa2165403084bd08361fac226441b800a1cb43ae884526a6342a0d9c0e9000a021c2ca8b0715ce0c1c21d8af281d316a40a08087041a061436081b30892106c2ae84d90d5a1aac074938e8837001418386c102c6372420d8d41093e4d0c40588030d3a4baca009281188d127e26284c31a7a5d9c69f441b8b2a4d4c42c8757097a106a224c5510d82001416681cb28024ccc04297ae83670014183859513e22bccacb875724ca4a1c4008ad315fe4ccc34e86ab28122c02074cc2b25ea2b0a043d59507de021c2a885950b52054422480e9077a0cd400086ff07621a740d9816f108a4bac3968f15100620d4028939b0d561abc25e97930d1a336430f891f1322263c36e41b3877a1bfc34e85a900020ec419a8d1712be257438a8d150d561a94028880b098a12d468640e98892021c0a883ef0aa2165401d80e90eae4994975928710022114940939b15a612f40d9891d093e1c5462288991a51127e62188991a4d1126043855102821654224884521961d249758a6f0c56200c38a939b14da12f4226c91d0365112604383ef028216545308a570e2a4d4c42c8a5f0eae12f448e841ba50e06ca1f7c3eb2c220fac2d4803b077600040e8950d0b5200ec1dd8001065b07441f585a085f3464490f42f3a8e60cec34c41ed82c6391a0d8d4010c7e0cecb9e85fd23ee0dac003824d2b9503a61dd892e810f56540438cad010e05042ca85a90762000407481ed0b520ec400081410b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x81637f85fd006a47d2070c02503a2081c406817d006a00ec102825916562f9c19d840b01c1081601280350076074469a871c804b081c01a803b0b520094000841506760814ac08db504520b0415f8eba84533aac1628fe8840b105419d803502462522012d32b101a081c5ab885b02fa00d401d802505160ad41688b2b191100964068035007616a4091884f142e4eac19d806505ba009465882592c5e46741028f24840f081c0e8932b006a00ec406822903e60fac0c285b729960b4601a8c89053e096419d80e083e70a2c15a8025053e3fa4819833b03e50ad614580352b020ad419d85d4851700d42038713080908a60e88035142e22d2103c5a9101a00d401d86fb1a6a162c11482e305420964595833b1292102c103818501c108a6bdb8e1d275608a48fa849684bf05f499f855f02b620fc070420f86be3f7a0f9c221177505be2af816e83c70c54832904905f640f20e5d3ab09ce59e4346863923e9065676092490541063e70c839082df0574b2b4035901a00d2074cb6f16922e2c3c38b7c812b097c1078b74806b236c1fe80e90d9e00d438f884b0ffa0ef404a82f503e627cc20c86ff0d56058c028829d000605547df403581d20ef437f86ab05ea0254028869d066a5814b0481e5006a12f4a3688010c56549c20f880b031e18fc342870f0b6207cc0b189f300025cc422c86a92f2605bc9fe861705a22b641ac8caf21b5063e1de86ff066a078c2eb80e9066a0ef437f81e30b9a1aa40b74095831e03a41de86ff0d520bd419a9605032a0254103419581d20cd41de86ff0d521fe42b5959d23a605ba04ac563012a4a8a0c7c0e9066a0a2c0e5416fac0a4ed20a0ca1100ca2a3209fd5f1088903a620d8335077a050409f802101d20ef445e8141027e0084200841503e610641e7840f08b21c3ca8993610aae0ef4b02840f0782000434e83b102a253fc6898bb9127a063c028874718961abc41e86fb0e664ed2074c0e91abd050645e83bd081e0f0420a9513027e07cc38781e506f65cc40a08aa916fe2edca9282e902de1ae48848f4706fe03ec3d0924b032905061de840f027e544c3879731117a0dec20a81e503e60f040a0841916fa2e2c17493cb068a1e848848f47249603ec8f74141877a26dc37d95130d5e103c09f870f2e62116420a81f3117a581438a83e502822e3c1948b4d09660eca09fc3bd117a1054103840f07f605f473896050ff2544c4db84f30d5e157c37d858b11b62f2c09f86cb07470e8c342437b86f60f3a16ecb3915962cd204ad1d309ae02540c8413f8b12160ca2686dc806b1bfc344803519b21a3409f863f0ca60b7220dd13f0949106655380e915f110060748d6087df157c3bc94ed2c2600c21f4ca03004229720a0cd3902822e021f2cb1f02822aaa1eeca1100422a321e7ca0f01d229aa123c8a3048d0ece5c08787171d077e0ef829a873f18cc62e438380ee1cfa0a6c15b02990dee50987151421078e0f195b2810f159c043415382a622a4bbd430f861e0f6c1ef8cce86e32abc0d6436f955e069a1b5c5890dba185433343678dce1ae4293432986ea154435b871511ae284c36e863119b21a1425e8b7304be1994339840117561e8406783ce863b1ad436942e98aa2155c5d942df971e21845c6428b877a58142be951284e32dcc11b8b8084bf083c5b183df1701088e94d8a5c841f083c1eb83e5171d083e5b283db16e5032e13880cb1c9e098c7f341cf8b8e48fa0e6c54b0a0505fe6e38da2827b31940108b4a819709c412f825d1cb102ce91d91df02e206b2032c13d15d605fc0da80510a8a019495d8a3b074e143a032c17f036a04f403280510166032c0e683bb065254241f48d62839b0f741d7832881670194059817f027a01440e781b50a8a16546848cdf02b250b48c78a1519f505fe01080510a8a01940bf8715039a1bac0e797930075073e05983bb2e5507365928bfa82ff04f40288545004216a45f18bf92e1e0ec434e800125ea07441de937710e104f602881590b52008403280f3027a000403083b1066a1bfc34e880b097a131426188ad253a1a244be817f1a9104f609e856b23a601440ac806501e607441de885b0362048c464803b153a0a4c9f58c8883970fecb08417180262b8a030c06100010196028854502e2072c0e686eb2c3e073c40682e914da295c1e08064839f00840e686eb2b0a587c02881710396151435e8c9f101a21945258a5714ce0e0c25f8ca914c907360b881cd00a205c40e5880d10ce21940ac81cf2c7a27bc55d86ef041e295c0ba93810e71083e433886515761bbc42d81d10df5073e64b8a6e839b203420d41cb8042203450c417180a215140b881cb101a073499582e907822c9452f81590762226a0e6c80d037616a41d88a892a1200043a98a91077a1e8c2558a44839705c40288545004220345928a2082e304f42b580510a8a16a440683b103960ecc000938928020744a0b878516a904f60b18051004216a44068207184501960ba86a324f501861dd803a8043018409e802100ca05042d4800512f2378c95d86eb063a0efa09ec13d004201940a085a9000a378c6a28d4102b21a8c4058171098634fa09ec065028201842d4800509f604f45314171898a0e7a010c061004201940a0800512f20dac6a34021800a01840a080650e2a00846a289790391) (ReplayFast.packedGroup 6 0x74401a8da883c728bc01089fc812b0914618809503c600841878cdc813f2cac01e93eb287a057c04f922887ab532c2d0834c87a7309476843d18ca60c4209fc8db027d053646d814c879f236c36c436b91b60daa1e1c8db2ead040e46d81028187236c061425191b609420c3c8db030d0efe46d84328323236c0c843bd91b610421d9c8db08c10eae46d8ac28747236c4bf407591b601d21cec8db15750e5646d92e886ff236c23c437b91b60eaa1bbc8db25f10da646d93cc86cb236c264435991b64d221abc8db2dbd0d4646d869a867f236c345433991b6575a19bc8db1795029646d80a4866b236c23d433191b61f6a194c8db24d50c7e46d9314862f236c96c431391b6469a188c8db0bc10c2e1ad836525da176a17dc8db124d049e1308fde81a3236c09380c101a10bd616082c51d890bbe1398ced180d0ba610582d99ee240a41b48fde856b3dc42da8fde854b37ac713835f1c350a8686d904d06ba3e6a13ed25b2712058a12fd0f106be436a10ecfdf066e00ec19f812b1d8a0efc83a82c520f908665ee83c280370864662801b09fa36c210cc2a50562252a099c035142d03267df913b06c2458a063d10d1de60a8c87040af95d23e92030c0352b01006e8698ed8802b1af436083f4801b018400a80c7001a0324472400d802a018445f801500c209f44b08175015e26b44bc825f018e0ec4006873902b2268a006c00d00c2005445f80c70042239413e8961015e26b410b821d0d565e0400d8311136100360308015117e031c01088e504fa258405789ad0b52007c0068219043a057c183820902663dbc1bb8f6884fb018400a80af135a031c2d48217003e003410e96ff1126154445f815f060e00842ca88e504123f741d388c684bf0f041f092af136102be00a80c700c202bc38a89b10dd6097c47282430265097e00a80610192031a057c061002a031c05780c9804222fa057c061002a23940638715136203244b094c112f1006e989814f28620e9c1444015802a0c4c063871b000a018410d8217043223444598317063e0c6c01d8851015e18fc9eb89c104f90056063871b0e3200142d488d511a21bac9c0800100c21bac9c092af07820014b9488c5018e085c00f800d00360054bc095e9077e4a9c25e84c310a2080e19b86368267018444988bf02660bbc4d6413380c222fc00f800d02be224cb1e938f1345031e20d808f00c3031c03081d1006a00ec06989890266236c0698035007617742ec821b003e003400d85cb043a101c1a8896d068a437c4a840c780c2074401a803b004a031c4ae88b70042237c0998cb5080e25d41f0901c8267086c10b829e818f01840e880c7082600d401d821b042e1012063c0350076101c06381330676240a099c0350076101c65a821b003e003400d821d002a0d1486f813307b61e62099c40703a24072063c2170432087411090770fce40fa030c0350076086c10b800d003608740998061075e000476f96a11f060ad4101840b018d01860998217043a01842058289056a00d401d800104be0a84735425f8436085c10e825f1d850ad62ee85cb23824f44358425f8436085c12f42a180c2102c10e833906b5097e1ab8ebe80c300d401d821b042e524c12f8061117504ce01a803b042e003410e8015101a0a8415a886513124c4476f897d111e0234b5088bb00d20eec09942a1806a00ec2d482a1006a00ec83584b8856b00d401d821b042e08741d782b51d86000412fc035001a006c12f42b5856a00d401d83af073a451215ac03500760ebc10d90e2818f031ca4942a1875e000212fd37b018d090e1e093bb1281090601a803b0dfe47e4150422988060002103c20717b233841ea8cd4840f081c1e88e2c840f2fec1e98bf283b75e0403240c98d921102024c6c902fa57bc02440b784520014103404983b6008c37584f30abe331c36485a524a24dac9a491b70cee012424380c880931bac364936b03b613cc2af8023269216941a9817d158a4cac3759251031e02dc024820a831f1bac06986fa829b1bac9959291085e19b49a440f18d5e2cf421a860081c3351406ec005171902be48380051155008e01185d301e1008e2af817d0b9e097c06e8023244202cc989402381c2037412f82b50abe13cc0be84b70d96174c2e88205031e2d741ca85a70b02161412180ed029a0d04011824105b20b2c057424182fa1b2c0c784f30abe12dc3fc8b5c831f0384365817d0abe13cc1c88df924a5038606e825f056a1b2c2e7820502fa157c120840b01c250e40c794408483037412f855f09e605f43658393257a494c0e887f881c3102c910944081bb0ad436585cf02fa090406e839101c2102c910933e81c30ad419883bf083617442e992bb287e038212fc6cb0b9e05f42af825f048220ec2cd425f901a097a168c3bb075e0ed45c1425fa5e607dc12f82b525760cdc070425f856a097c16842dd85ba40ec1828f2885bb0c2c17f8f2a84bf0744203825e85a3396c15a42b9977e001459142b5856a185c3088684856b0ae4069855f02fa1b2c2e78393072248840d6933f08120ad42d385811c26550a15cc7f9056b157c279817d0d9651341d1422996860ea45a042078762311a102c17d02dd038603087ae804b00940e88207006a00ec37f80e1040a5edc01a949106760ae48ee95190d0a37cc13496270f9d)) (q (ReplayFast.packedGroup 6 0x49bc092d221155e0c340fc40b9ad0e01540d640a9826204944de405baa6a4bb4bb2401780b608b41678035002e256431f82c7049e1b3c34e868d097a05dc22b855d0592058c0e481831ef23dec7b68f6b1d363ddc41b82eb01723c2c72086f5015253c4aa741c981a60014048842715265bbc135417781a600d400b82c7001a1a94355857d04e60fe41a781631eea40541838005012202fc38c83c880b7005c4ac863f058e0a0402d888b0129016e4ac863f0d1a137c4ac863f002e006400585af12b20a049eb8685233604d200bc9590c7e05dc00b837d0d82016a0bbc1c9058e05dc94b814512b218fc2fe800d28560dfc34241c9858e15ac1c189590c7e0034112828101020722112c2c70ad60e0c006822503931d7c00681c9153a326a163c63f006a034c1049303006a034c105832f058e082202dc56b001a07248e9805a877b061404e43b9870a5c4a0bfc19f0419043e402817f030a043a07cc0ff01f238ca177c0d304160ad2139c20705de09cc1e2809117c90e56177820684c72c8c0488b4283ab0754131826120c10a964dc82a4841f40a41079010823b001408e8d7686bb168c256426384c6075219bcb9301222cc218dc091172d0c260698bc1012231520fec9b91b9e37241ae8dd282cb003434991df06221214ba0414d88de0c42088d0eb22ba0ac477d40c19e263cb41ae8f468123059408880c1063606f41e383a7029a05f402489e90e3600145b8809103fa28420a6c16502220304364936b06361c6c002800d06122aa4bb48671029a2eba184c2fb02cb030418d8111037a0f1c0e9800507fa034c1fc8719033a582c5558551061251c2060c33703a60ff41f9831b018200149578164866f0c6c06080050e322e0218dc31b0182074c1fe80d308521b0419b83f9184e04440e983fd066e0fe406983c70412407219bc2fb06370ff408880c103a6001400680d308520c6c2178671029a2eb419b9769154d0c6e18d800501a61e6a19bc0d307fa030408883c7066e10a40be8005074e06f4048836703a60674364878886cf034c507433781a6016218dc00501a62eca0b2c71b16fd044606980dd82ca001438c8b8f001a23ec38d80dc81830f341ba81d307fa034c08889bf022200141b3871906362aac0608b4d072a0cdc1ba832f058f15ac00691d3058e072402dc05b04990c6e1b38111072a1c64002830925be2e3a060c36702220e9c38c8175000a0c6c0608b8e86370d9c0888719000a0c6c5b943678222001406983a7176a0d9c5c542c78c7e0b1a0b0c15b0ebd044600280d302c204445d994c1171504460b086eb02ea0dd40e9800507fa1c6c5c692e30ec64bbc088965282c31bac610837503a605821cac0d303390cde1fe8e50861f1e7418786da85f7003447d42d1863e1c3212dc5e30c0e096c31242599a8605960028b8a827739441688000822f05941eb8d4281c717b48c940df8ad60ef201fc44b007d036e2e68481066d00e627380db00722b34007813b2d8e00e406f403f872a196a01cc0392f4e59e201cd7a709ce036c01f8039233a124424083e5147609642e185f90cf20ee201fc4e7067a0a8c24c94d32c3a482c37e4039807e00e409d40db81c6036c06fc7790215036e07180db0016139c1518199093217e408b868c81b7036c06f84e7042e1d7c17d80470931038e19e84e70d12139c19e8cd909ce101c2048553067a038c10b86790d1a0dec49f81e50801102619e81ca880f036c06f86510c9e169c2d582170ebe0bec023849287871374335429d853a51fa14bc29d052d072e14e81ca832b0a740ca403b878600ea01ac035007506c614e81b0880b0a7427d4301860200ea061c0c30075100e14e93ea88031e5401d4203840600ea1fdc29d1bb90f9614e91f887ab0a7420641fb853a07ea1a0c29d08b50cb614e9580826b04d401d4315853a5a52187c29d25110b6e14e91f485ab0a743f742d3853a523a165c29d2a310a8e14e91e685270a748f04233853a08ca12fc29d23750896112803a84b30a748fb422f85aa00ea116c2db007508ae169803a818b031401d41f3859600ea05ec0bd0075075e14e920083330a741174133853a0d02063c29d052503061e3874f251902fe5c5834516f902bea9280212a35027e03080352f6d01860e8801b00c200d401d86f91b6a32c2030c1d1006a00ec14584128037006c0e880d3080e32d40308025017e4072030c061196a101c0e8901d006a00ec27f8c3080c3018465a8035240208acb4e80ae80c3203401a86f903a22cac030803d012b0b648ef82b480c300d437c8cb50036074401d81f3006a2cac12c8a9b080e074401d834d048a075a00dc1d1003600d40068061080e025404f86f9018d0256060833480c300d400d81d100c21be4aca800d0076034c19681330332532c1a682fb013e20e482f8b4f06ba02520ccc459003600d40e8832d0266034c0cc880d1655066601a86f9001a00ec1a682fb013e2d4418a831903c504ce01a880d04b1031e1ea82b48037074401a801b080e16dc063412384be4132063c01b03a2101c1ea80350076565464480af83a200d401d80d323ce1e74099822d2d2a048c28986db0332032402882b11d4a05640aa89ab154d006e01a803b061e479c900822b2d2a480c6da85130b8e002c028921f0036108406380af1c620d841518cc4861f) (q (ReplayFast.packedGroup 6 0x83a0f6c0d304120b620edcbaf000a35e20ebc0d304164082068ca9d001a06e4201812b01a1073e5bb823716cd073637a81c3815a03da027ce8521d242c483c8f55009e456a0d9ceff06c23bb20ccc0ab2399064e35786a700460c420b5c0d3000a378c1d38193004213040b582390e2a226c1e44193800a034c1d38d1d1afe431c1a296610f4d05ae0108005180a347c0c9889a8237034c0c78b3f16862d045a38593023504de09b843d004a02440b5418f98aa00145a441758266088410e41578ad60e7a097d3fd0df502960028306810b085c10d88c280cb019450d8a59010a29e4a608a62810b00943758a59031e4abc53b83c12f0221bc2a28a0700ca056450d8175113649ec1d3869d0df9019e0338085014a09fc002806d0795044634882bb00461ac207dc3ff000101ce025807281eb0c5c495831f0e15009e01380fb0dfd009e01380f481f758741fd826a81eb055c1518498804f1a0401381570df61bfc2fe81990012097a04bc20b00e3089462a404d9c061f7c3d7404b9f1600be2628d64804b009453d402b804a29ec0028a12804f0aa40888953004e00ac0e18a69005e3b4c1578ef4805f0ac416290e28057009c0268953055200ac22980fb025e0ac4017909d0f8e0994398831503ae3e6c2e192091e7603d4025809702a201c2097cecd04ca075cbd485c31b7103ee013804d08a6204c12d404d92a60aa402682b1058a439c07d90e2809b254c1548ef91da603ec1578292804f254c15490ed1dfa0ab404c914914d203ec0e1915708a6009c20b85e7025e458c3ce8265216a15d40268607042a08ec1098375050e08cc89d834706921c92097c2ad229203ec8ab85e70d3a04bc18a81d72f523efc06485c3000e17940e787bf06ea1dd411d8249216904be2298417042a093c13290b50c0e204c31386a30d3e04bc3df87750b820a1c1094193832632e460283d91a3d064e65c8d4482d700945114109800a009450940a5814a00944fc810913ee51944fa81db13c90426084802513f227bc4f582852b2a279c99596e513d9042601a80a593e200144f24025883600940028719141d00960128a63004a106c03982c3140e29dc0b5886f0a8a0294380801d0dce28f4084970e82d70294012841b0e0200740fb8a6314b201cc50392b305850296012841b10d21c0400e857b004a27c4380841b003a21bc0aa80a528021b6c31e8093010a07b2052c02508361a74039802513e221bc05283a71436064c50340a5804a27c44378155083629dc2c986ff0d3a07343f180ef014a286ca018a62814b0094032c41b00e5009601a802500ca16a400084ef075e2812032c0650836283a032c025006a106c2774025814a00d40698061004a27d45078a6b02d61b9c5288a0d143e0fac179402580c2029401a87010e2a009419d80651422500431f818b036316c43424065804a019448e81b314da432c4fb416b93ea283c1118a6a8283194c34240a5814a0504006857a814b05042af95db09e600d40fd800d0362283c54684ef0d6a0744030833b070629ac20986e7078205ac0be933f040a2944bad931f10825d8c3828a830cca51d4a9680a5055505ae5078a6b037600d41dd8a5d27da52fc9928a1f02d60f54a0a834108d506c638081412bb61c540128a1107ba06cc5108175232e29b20a0c1b11dbe050438a81b110de283c5468035261e1f8c3d18a6b04a629420d8c0350ad60bac76f84ef03a2018442d839f03610bae1758edf141d0bae01a85a9004a01941768a05075e00040d8806080a301446a040fbaf4e08ba023c2f5008e13cc2c384f90a6603ec06997a7006a08b4270849508ce059c8d9820d1ba903ee2c486fa81af0bac44080fb0096035c3c042f589be161c2484289905a051c144401b8676006a16acde11b9e0b046ec4293a2920ac477a41578526055a15fce291b6e0afc6fa429385ea3bf415f907c818f0a4c16a9247018d0bb62b591d2839f5ea40eb800b039d0b4e0768f22859317343a1407f88564b4cb6684310d4e1204188407580fe01d419a40db8b8a036a120c24105c101f6406807c81fb139c18040f981fa03e2163c1f1079d0aee00687368263086c0984297852e0b3a15bc6eb001a0d44a7d86930bf50aae2d183b2823f1b0c08f41078e2e2cda07fc0ff020e0aaa159c38116cd0aae7a08e7701fa44520eec673233a46fc9a5842d077e0772033c0f3010a001403342a79ad600145d14085810a0bb2135d57704d6413416090ec84d70a9c157907c84af095c6f38df5057637ba12bc25705660b0470a42579c520adc70642479366380471482ab1bdd07d6002955103ea2dca07fce3d01fe39da112c021168507e6690809117e107265cc80211af9062e1698009018e0f944a9417782b2380a098c60b07a1033668e802116ed01ce53b8021140d00a6069817e802f005c039803507e6250480e4017806a1aa43558073002e1a74014822f2d0e01541188105000e55a41f98941222604947418257215d00a60668028824b098c184800507d9033601a80d3159a082a014c03501a6082c07980732e62062c00b824707e6250462c819f20ee454c7418bc3215e013401440738ad6005c0be80b90d4a1aac37a8131006a034c105930302fa1b042b58073024a06b2039c17d006a02a403980ad061a0e4c45c83f9019a25a2098d3030d82) (ReplayFast.packedGroup 6 0x1bb491080311b0235f4602859d0b2a0f84a188739041e1d4c28e852102e6082c07787a3107a1fc407981d9074a1c1425080d8806300d401e8029005a1bdc376922103ee034c0ce800d009601b470180310abe17dc27387350046094a036c0d3033a378c0a487ae809f0e9ca84404b806a00f4014802d0dee1bb491081f70b16034c0ce8de30f5e06ec00683a7092a02c40dc8a4919b2380c39b855f167900f601a80d3033a378c3d78029001a07240108d7f009e1bdc97a803d00961bb41d18357159a35c46b486e9044e0072027c6810097034c01a80291bee00b400686f725ea1bb41ab9221195600f439b860f0c2218343188303217208d40cd83d2807b034c01a87af0042067401486f70dda003497a83571ad200b491081c91afe1ad430f85f70c720c0c3e68e03006204541e9806d1cc23a2c1af8e7c805300b401a800d01a60e9c37a8131016208ac01e89bb005206743d78de30376012c2d381c922fe29241b48e030a12141ca268359009e19eca22404f83721a2432884908097034c01a8029033a00b409889bb007a06e437a85f5001a013c00e820b1bae45fcb9f859108fe036cb5d8cd903ae0c441d5804b0d1e0d94291404f801e04c2014c131005200b44dd85a50dea45fcb9f9273007a08ac0dc923b0bea1a7401a800d01a60e9c1bd804f0c8a0e84007820b233a0944b5d902106a21c241f980ed030e09bc64882cd058609fc4378091037a56d4503404f806a003cb9f92730b4a26ec00680d3041601fc06d81631986110c2914029805a04c44dd86f50b4a45fc939803d045606e491d85f5006a0034948836902161914aba833f02c201fc26f95050aee05140f38029009e03fc06982cd03c60fa43c381a882c30034276887d0952058a085c9bb0dea16948bf800d007a0da42fa822b037248ec0698641074200349488035233a042c1288351155e54142bb8573028a05fc0f34131805a04c40aec58d028a0e62098c13102ba17d400686f503e619f4128415d826200b491d803501a6187c0ce87af159a1a040ae83f9039200846bf86b50f9a380c284849882bb00d40ae8213030a0e2c91e81ee82bb09cc2b2901c826300b491d8035137a04c42d385390b4a14dcb3b85a50b4e556c1fb8e1e82631bd42fa80ad1bca5b2c2c8411fa6d604c4056811e81eb05740b0402d81ea00b451d414d800a076c38d8bac82931a8c2a4970e81eb00b400680f50c7204fe318837681eb00b40698035033a378c04687af06660d0c006813f044607b407a84391c0504fe01680d3006a1ebc0ce8de3013a0ccc1a193131c0603d411d85351b5a487c005908f021503d606988d90391023606980350f5e06741998343159a053411d931303922364701402d806a17d4016808d01ea21ec34989b92e62477c3588149027e053601a80d3033a1ebc08a8acd02a2052e1068f7081eb034c01a808d005a0e9c30f819d0f5e378c4ac8acd03761ba418182ef04b605e40e480211afe1b9c1ef86b5188231643e684291c064cfc27981e1027d023601681f30bea00d4006808d2e621bd4939867d12b22b341bd870b01ea25a4322825b0a5614fc361831f09124a1466b81ad0d6248cc3af408d8d9200b433e936a805b17d4006802d0d261bd41a7808d0b4a49cc0a6964a811b00d4016887b0bea1a4c1a786b11372487c0a4813f01a60234104819d0f5e16e408ac4bb16050236016887b0bea1a4c35889b9243e006437a85a703be221c4de808d2d7a19142458cd8811b00b42fa8693069e00d443d85a70d6226e490f8149027e00640ef89bd0dea221c0058013091a14342ad81150296023208ac5a70d26487c0a489b90bea1ac41a786f510f6003413c8611070a0d6417c81e906a604540b2413f801a034c0118193128a157c0d68fb701b6169c019402d8bea1a7401a80d30c3e2d4409f819d0f5e1bd46f181bb005a070c3588e030d1e080cb6981688407034c0e3c3a72a120722016c0d3006a1ebc0ce961904b603cc15a803501a60e9c1048021039235fc58181510aae3e1418e85ef105620cc932924b038e0634016825d0ed9070e2798035001a25142af81c30b4e4a140bc819902de51340d6875f00ee3eda0e1c55f01a605a40be803300463edc0d6416984720fdc62c413f8dd61694006813f137a05a4344866d09ea070a0b4c13f137a17d4006837b0dd6169401a867b0e161b0c18f86b10cae10bc6f281e1056904fe375800d027e528433684a90e16123cacf413f8bea00341bd86eb24e600d40698311063e0d64385867b027e080c0b482b484071634375870b0cf6169427b80350886124422f86f2827f1bac2d284f7033208ac5a89619006a00342c88203018a123400182ef10364a44942877d0ebe096c09f8dad00ee58dc15088810181096e069820d0569094e06983f70472082c2a3423b81a60ba20ccd17f033108de0af8222846746cc0d584652ab21ed20ccc1991379052e2d380190296077c4de80a90531089619987cb053507de06981f68447034c10682d8813b0ccc04e83bd02fa07b210ec1792d2d085e5cd8b7720962d9a0d9c209200a409475a8ff704da06cc7f54213800a034c066802104b231c467441b38c9202640d9420586ea0d141fb8239226907ee069800501222cdc38d842683670b9c19340c9819206cc15e8dba836706cc75241f78412)))) (q (q (ReplayFast.packedGroup 6 0x34c1d3806d007a378c03a84271afa35fcb2086b50dce0bc498f802910825be4016407581a60024036809d0032005401a8de300ea00f416781f305060e9c041871507925404a8481f91c0600cc014814f0d1a12f43a2408381a60024036809d0032005401a8de3007a0b3c0f98283074e360460283e105e21eac014926905021ba4bb78083005501d60048019002a027401a80d30f5d01b60048019002a035a008c09d006a034c00c80150606002600c8015013a0b3c0f980d300fa0024008827b100a04f404e803500220b3c00481f300fa006404a817907ce09ec0f880d3100a025c38d818e8023002403685c301ee01f404e82cf03e60044402811e8023002403e809d059e07cc13d400980da170c07b85c700fa0254aa386eb001a54dc8cd801100124e3454e824d2aa6027c3648103071d01b603e80952a8e194c37585a5001a01d4056919b002200240558de5153a01b4aa9809f02064f02036c141013a0b3c0a5806d012a466c05686eb0b4a02ac6f28a9d0ca601d403e92910206047a0a5c09d00fa0b3c0f988048283027404a919b0dd6169400c8015059e07cc0188198823f006400a809d006a0e9c15c8263012206d462b950918a5040e00c809d059e07cc01a828104f6020c1c282ee81ef0254329800d020e28ea04ac019002a02741678029005901f604e8019002a0b3c0144019813a006404a92910b4e0b3c07b807d283a1aa40e68525020503de04e80ad0032025494886eb0b4e0b3c11581f300521a14aa380f7075a38247108dfb1b820cac6d94095813a00d400b801904560a0c06983a70f5e067437480210392378c6bf81bb0d6a11b498f88412ec65b046b8402d813a07cc3424019813a00643e581632e7e13cc06980350412375c0ef401981a6027401a8209059e07f400c80170b4a50740e681ec8033034c04e803504120b3c0168095003202740f98ae482371ebc0ce8176813b0274085c01b1ca102763fa8e5080eb0034085406d823601d408f923700d901d601a807503ee48dc0f640758236129c6fb82a500fa00a40f98035028209ec03a87cb03bd01d6006809d0666088c91180748283046c03e802903e6050408fc11f0665050661283d3006e597c045411b823600d41f989410aaa48dc368411f869a0d3c00c9620823707cc03e8029050200d40698823101204160c7813d0e3601c203ec035002a005c375941b0ca60a6c00c834d0449005e03e80d3002a005c0b181830296003472880c2802f034c00a8163000a02cc06881050eca0554006801501a63dc410680171f560c840614017802e05d4566410581a600540688005016605540b18f71002a18fc069820d067a3272068c005154e1c6455540b387862eb203ec015123901860a082e080b7191c8824043aaa64daa00bc30f045d00560218061002a005a022cacd0d19005602d8043008a00540bc856b00c25cc436093030d2648844dc82330165016e00a8045040207c402d4015823e0054406856b001a034400b807d0672051494240d1808a010c2b586c1260605f41c886111c220c343558370802b005408f856b23a6011434e804301a6018400b86ab0e422abc0a7824904ce0344082811b07ea03a410b90af0e3209c200ac56b23a6010c708804300c2011400b801500aa047c069826701a20fd462c411f808a00342be41038d7a047c3f24017808a394400b401582f2169c02280430ad600340cf80372e6a040c26380150dc1055e105820e8293034411c410581a6001401080cd1afe0964be08d7681a30e1c0028021019a35fc1ed8258808b1b6c9c486bb001a0cc2021c56b008601144e793890db630b435d81ad04ea0d3c19940458086326c0e88043285614fc274863f1936034c10583790d0a010c31f8105010250ac29f84e90a6e14c42b5845719365c346528157001a0ca48db83f52a1e0c4a021d401008615ac35586f501a2057402186ab0ad61bd40688157001a0ca424084970742011453e97352b9d010e0ab800d285614c429b816102ca1b5435583290502010c0a4416582ae00340b24161a856055c006808102c2059636d863b06ed058629b8531001a1aac194814982ce051406d41318a2a5162085c6eb05a1041e35386af062103260c580c9052e254a07fc0d30636109a079c0911821035e0488005020e2ce205ac49d19d202d46a1409fa7820fc40c2831280ff137c03f4027901a281401a8b650632009c06b92bb003607448024027804e50040798027067618fc01a868505960902013c061168200d44068a050646027c01a8221004e4182079c33b006a074434c818b0515035e20d82de80ff156c03f842b0c5e5bc204cc0d3039202bc2ab809925221a741d3861f043e035c01081511afe0dcc3f4831c81af034c04c92910f5d0266728869d01a60e9c30f8029043e24fc04c81c9019a02bca4a882b0f260db41b9834502a22e0a057ca9f00422c0a04cce51045a0b3c117973101a6001404c80af0e362a9a057c0050d3a034c06b8325015d035e38d8428815f034c38d94950d6e31ec12c4099800a074c06980e1015e2dfc884913b1dda436c73e89812022026406b81e51e8d00c627996ca805300a451d803080db067c107404b80e20edc01081ce807b00f40dd8276807b05b45964031807a00d4069819d1bc61ebc0dd8029005a053c1d386f70dca) (q (ReplayFast.packedGroup 6 0x6c001803900210066001801904d2044cb9b4019800617e4025801900561ac48e886f50d1e00c4004c04b006a006c004803325220134002805f0e3654940248b7080bf006c00480d316de02fc024404d8036002406981c9019a00a45b38b83068a012688490a905ce436a019c04b006a034c0fd96550722110c0b1818304123dc2018c03501a606743d78de30376013401883f704724c6c03e403187220614024402b8032000c025822d006a006c004800d01a601a40ce86a700be01d41278631020e01dc0158031244200cc0d94031809600d41fc838a8057000c069819d1bc61ebc2fc8031001a00840e4809902f235fc6b4855f058e06b40d7802b24760e2c1c886e903ca078429d8227105e35c203bc003006a034c03a824f033a378c116801b001a5cc403b807d068a0204163802b221239f40808eec810300d403e80d3033a08146f1407d81a60674260842880ef000c1168035003600240698099036501d606987af033a1a7400197370f920fbc005811523be0544b13816a80d31bac00185f9001a006400482b704a10136069819d1c06071c3d74019809600640348a3b009300d40fd8003045a006c06983a70f5e0124701804d09e2165c60280e11b0235f434b859f28621b9c1f087390ea64994290817301de1e8c41e87f1100207641d28705094251b407c80d8803301a400c406b8c621cda034c0030bf20034a77813f0461006602580351476034c0ce801880bf000c2ad86410f91015e06980f31aed0136001821f01a60e9c026404b8036000c025805701921f04346868500060b6c2e285c30f61015e00197a700360c5402b81cb0905015e00d800912a5012e001801b031628ea00dc01b00063944117404981a6005c08d404587f209cc12582d28087001406983a70e360f745b894b3175100a6069802104b24d9c6bb40038006010c03480350012034c0258017060600a45668045137a04d409680ca8007000c034803501a60124014804b033a1bdc6f186ed00ae488411d808d0021015e06980490096067403480351bc6000c37b87af00520024091821500ae004401081c9037226a4431913924260e6c1af834b0cfe4584908916480af000c034803501a6055a025c003147501260018069006a005400b82230d7a09f2021c00300d2010c01480351476005a021c06900be000c03480350012034c02180a902fe08341058333010201dc0bc8069001200344ac8685137a09ec3468a2502320c4a021c043000601a401a82d9041e00dc0a3823700ee000c16c820f028e01a4004800d12b200ec4de404380d2002409a8044800701a400180750052139c022400380960124021800300d201d401486eb0b4a01a401a89590d0a1a3413d82810cea19c42d884630d921c340cd83b905dd012e024804300d201d4014929112b206c2024c043000601a403a805700d64a44024973100d200d4948802901a65f2c4028095033e38940258005064a03a4041871b024201f45b8406b80d201d40218057000600d4069820b009301a401497230e225f2c37580492c96554c4ad836e80af1a7401a8057024a0adc217405781a60412021c07500d200a4021805700bf25641404057808601d40698069006a1ebc0ce8de3037600740018029074e0c0c39786e900ae05e401081c91afe02d4a8486e7012a380c62084f30abe0334390805f0a1214ec1c484771d0601ac6b4404380ea034c03480350f5e06746f181bb000600a400683a700860c0c37480570b4e05e401081c91afe02d4a8486e71c063104279855f019a1b8c0c987110106078406d4083a0ee42bc12a915080af01a401a80d304160fe4139901c808701d40698069006a1ebc0ce86f5003a000c0148009001a0e9c4ac8081011201dc4de801106ca02c410580432e56380c2af81ab017a03d2021c069006a034c0ce8de30f5e30146be82a712d61ba2001c069000601d4014800912b226f434684df0271000e03a80830b4a01a401a802901a61bd41069023204a3f7c6ea8003103e478c40a864d1caa024c22789c91fd6015ca9b80430a561b24b1d408380d200d401480d30606083404187112e46024c4ad93a8812b3a1c04a81eb1cc1025613088548107408c0938e5480fb002415080c105fa389203ac069006a00342be801680d3042c0048e5103a20a7a016c0d31afa00545814023856e28ea008c01101a6007434287af033a07246f18665004202bc6bf86b50dce008c05a870480470544069884325d6063403494e91ad10046069819d0022034c00cc3a71c061ebc0e48bcd1bc5004606987af080a034c0ce87af004235fc0bc816f0abe13cc2d3800d0d0a1a346f18665126a10a4011801107de154c39b8359236e07040df875f2d9e08fcb6e83828023034c3d78021033a35fc6f18665126a10a40bc816f0abe13cc2d38009001a21fc008827b050208fc08c8089062606241c4835c8023034c18181d5100a169c05a810f0dc60e24741400980320024008809d059e07cc03e802d0ff62022036c20b026d006600480110032005404e82cf03e600a4402888d005900260048019002a034c0ce806d01a6027400c8015006a072400487af1bc600846bf86b50dce027401a800901a6006400a87af037601b401082cf05060e9c014802d0dd202d4332893108d901b60048019002a027416780350506) (ReplayFast.packedGroup 6 0x6c6b6401d80022e440138d19003a0a5467180012d561d8498f926507c6266c2bd8d670b6634f2013c00100c22e4400e8295133608642bd8d67004e58f457f40278002266c4e793030d5218b401340618002266c47d40058002015c38d8719000a2e9417d82a680af000402b8d6880bf000420d80b7002901760008ce900422d9a00ec0010039016e01c829d005500d6095803480b3000409d4057800a2e82022c0452225000620d80008007000c030405380060212027c00304ad0136001812e8097000c16a40498006091a022c0030451010e0018194807f000c07e403d80060d6a01dc0031ce100e600182e4806f000c6d5403580063742019c0031bd100c600182e28057000c46140018006000401a402780061d0a00ecd6900422e42007c00304d6003a00cc0030df5000600084ef075e009a009c2d70729003e20d80030dfe4aec00e801305c6003c01a800d06aa00640c08029a3be008a00cc0030002082c00c8f7506c63f8a011c0032a71007620d801d000600341aa401d80061bec37785830b121bfc95d82e3018a02f400780b1118600d401186210cf20fe41fa85c30ba606144ac867f06d6534c2829433010e15a43d7819d129e00741818de3015e06ec0a9402380064aec01a83f90046016401082f68047000c01a92bb07ea0b8c0118013001e230c014802b060a0bfc000895909be00c4019803706c63c3201bc003000204a40908037034e019a01bc3631c8500ce16e81211fad00c600183852a7100ae24780c512b2137c340802b2126425c84c80e30c92206c40f877d23d25c2c7348053014e3cc440790468057000c000802b06c63f52015c8ef103e478c1b18fd31f9a19341088e4d04aa029c7ca40298006004c00080291f4e0d8c82d402980060004171848f00260314461895909be1a04014905720a641642f186470cc2207c8f4970b1cba014c05382dc805300a41b18fa4805317bc323866106c6207c7d18f9f23c6084432682551c8a029c7c6402380061bec37686ef0dfe4aec00982e3001e00d4a6980230d060fe401487af033a0084039808f06ad008e0018e5f0dfe230c171803512b21a0c1fa8dfd06ea008c84a905520860bfc3748029a71e18f4a1940238006000401183631f9d008e2f7802310361dd43be83631f423e4c7e8828d051e182411e402391de016c330401f97e60ec4596401380060b8c009801f0006003401d80c502ce1aac01186fc803f000c01a801f05c6230c009841b018a059c915855f01e202f400683692e6a169c95d895900fe2d4c004802b00e200a408886fa8053169c014805d07ea020a015c00325760672011c6ef0b06059c915855f01e205ec01f8736803f000c1718013001a00ec01a800f0836082c062801f0012057c8d883a0803f000c4618959001a00d4171800f0836082c00980c502ce48ac211855f01e2007c1648192803f000c18540138836000c95d8003028e050c27c801311860b8c05e800f006a00ac2d3803112b2008c00f80eb030201bc1fa820d03422b14144815b07121b1435885f5012a0c0a00fc003003e0d52011c143028a13e400f801302fe05c4011806f09be535c0ee84ca8063000c0a2801f09f20b8c00780bd0026051c01585a701b600d4018839d041900c6001801f00260b8c007806f29ae00b600183548057000c01a820b01ce0fe41cb82071ff63f8c8198f230c92026c1484029864a001401080cd022e0162011c0370346022a00dc0032575006600180fb0729005e00182bf05820b146d7401580060002008c0031291002637f8003801200a400a8003003224fc00840099476006c0018019127e1a14336800d0dd619c41ac89ff005217f48e8831f0011005600c8063009600d406983a7002a109c07f809100461b3c00b802d0dd60394bc180568047034c0258035002a109c048801b0006006449f868d1afa00ac02b84cf004500ae07f80d3084e06d402740238036000c00c893f0d0a008c01540158096006c0018019127e1a3425e86850cca00c400a80430cea00f433686710dd600d40fd800d01a60d6401c8032807b1bac01a81fb066e2cb45b380d5007a090c28a81d88087006c0018019127e1a342678031002a000c00c893f005500c600d8003003224fc34684bd009600d4069802903f600c43d7811510b2378a018c01b0006006449f86850cea19b433886eb009600d401481fb01a6199434684bd001a0d6401981a503061a8c4054019803200a6025803505f6005a00cc04b006a006c06980190d0a199401886eb0cea00a40fd824300862e5c596833711d63274503404381a6012c01a801b00321a3425e86850cca00c433a802903f600cc375866d001a19c41ac8039809600d401e80d3074e542408e403381c235f46028d7319d6035409840298036006434280310cda1bac006867106b2012c33a86650d1a12f401a80d3252200e40148005029a00cc192804500862eca022c035000a0c94001821f01a60e9c38d86a316de2e9c05f842906ce0db406780448053000c10f80d3074e0724066806500520acc1928b930cd62e0c351834506da01163c8931d032e53dc98440398072000a019c0d301c21c6c12c403180360064342868d0006012c116803501a6004401584db095e01b2015c0110096034c01a819d0056082c022402b80363272008c04b006a))) (q (ReplayFast.packedGroup 4 0x378a008c0011725003e0008b968017000454f400780765e9c0038031006e106c00a8017018d001e003800b0176003c151801104be00aa008c12b04be0042007c00b067a003c2e285ff00b5003e0058007091e0cf4346805300d5002ebd3804100860104234800e800f0004246848f008226bc003852f09f213cc011804f0092002c10d80a1001204cc3af943300f6537a005c0070016008e279804723e5002e027812b0095001e246841b26961644bd38033006a0004bd385a701da00541da824b1b8a0b046de40038002000c00486ab05f6058c01f841b041a3dc40008183014a03440aa80b28007008c0008007000615ac00486a905f600340ff8acd00725a1c118800b01be07d405c821d0089001e000800300be15ac00486a905f6008c0ff8acd00725a1c118800723a602e4124817d043a052400a82171f76071477b402380121aa4006802305da0642011c001000615ac017802300521c84001802f004600241d0804c8053002435581710f0a00a40044023801218f4b7e805500f200f4b988022807b4bb4a08803c80ab017c98186ab00aa2abc122809480ab00040db402f8002000c2b580092d0e01543904003801a18fc1ce8959000500760008b9b004235fa002c01d08360012013c001005a00ba00ec41b0002015c00e82a70e2a) (q (ReplayFast.packedGroup 3 0x540008005076200840144005802e0094000805d05f6007400d800d0026003c0058005004e15142c985ad0ffe065c016838d0021002e00d8025001e15142c980170002017402c80090d3a000c058800d002600b400884c3021a5bbc02f80a30015000600d805900121a7400b80030162009417d800d00260054000801f0046003caa0802d0021008e1d88159005250248d495448037005c006857b004a0bec00a80b30762014200bc01b002a008c0ce83b1002d00665668007800e139ca698018804b00541d480dc8027006c084802480030004009401f8002007a012c001004900a60008258804700043d740178002) (ReplayFast.packedGroup 1 0x20d80170006000400c8009000a014c0614005865a0f940154003802e000400380028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38424 : (runProg 6 (evenMask 217) (s38424,get4 s38424 0) p38424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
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
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7329 u16 16),(R u1 Z3 1)⟩,⟨Z822,(R (R Z4754 u78 78) u87 87),Z822,Z822⟩,⟨(R u64 Z1634 64),Z5271,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2574 u118 118),(R (R Z6410 u28 28) u92 92),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z181,Z4056,(R (R Z7451 u28 28) u92 92),Z181⟩,⟨(R Z1041 u92 92),Z4873,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5445,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u120 Z2885 120),(R (R Z6839 u28 28) u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z365,(R Z4258 u87 87),Z7609,Z365⟩,⟨Z1162,Z5015,Z1162,Z1162⟩,⟨Z2177,(R Z5574 u87 87),Z2177,Z2177⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z554 107),(R Z4528 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1385 u28 28),(R Z5137 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),Z5787,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3524,Z7190,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R (R (R Z7356 u16 16) u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u26 Z894 26),Z4781,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1745,(R Z5316 u93 93),Z1745,Z1745⟩,⟨Z2648,(R (R Z6550 u28 28) u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z226 65),Z4110,(R (R Z7502 u28 28) u92 92),(R u65 Z226 65)⟩,⟨Z1097,(R Z4912 u78 78),Z1097,Z1097⟩,⟨Z2012,Z5468,Z2012,Z2012⟩,⟨(R u26 Z2956 26),Z6905,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z387,Z4332,Z7653,Z387⟩,⟨Z1212,Z5055,Z1212,Z1212⟩,⟨(R u43 Z2224 43),Z5671,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3321,(R Z7059 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z604,Z4564,Z604,Z604⟩,⟨Z1488,(R Z5160 u78 78),Z1488,Z1488⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5867,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3578,Z7221,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7402,(R u65 Z68 65)⟩,⟨Z971,Z4807,Z971,Z971⟩,⟨(R u107 Z1815 107),Z5358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2673 120),(R Z6748 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4152 u78 78),Z7534,(R u102 Z286 102)⟩,⟨Z1113,Z4947,Z1113,Z1113⟩,⟨Z2056,Z5502,Z2056,Z2056⟩,⟨(R u107 Z3035 107),Z6934,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z405,(R (R Z4380 u87 87) u93 93),Z7697,Z405⟩,⟨(R Z1248 u87 87),(R (R Z5077 u78 78) u93 93),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2241 107),(R Z5711 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3394,(R (R Z7108 u28 28) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u109 Z659 109),Z4652,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R (R Z6130 u28 28) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R (R Z7254 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z4002,(R (R Z7424 u28 28) u92 92),Z139⟩,⟨Z1005,Z4848,Z1005,Z1005⟩,⟨Z1867,Z5405,Z1867,Z1867⟩,⟨(R (R Z2759 u38 38) u62 62),(R (R Z6783 u28 28) u92 92),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z333,Z4208,(R Z7584 u118 118),Z333⟩,⟨(R Z1145 u118 118),(R Z4976 u87 87),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u102 Z2088 102),(R (R Z5541 u87 87) u93 93),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6972 u28 28) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4474,(R (R Z7761 u28 28) u92 92),(R Z507 u78 78)⟩,⟨(R u26 Z1317 26),(R Z5101 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2273 107),(R Z5746 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3462,(R Z7141 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z753,Z4726,Z753,Z753⟩,⟨Z1588,(R Z5230 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R (R Z6278 u16 16) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3696,(R Z7298 u16 16),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7337 u16 16),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),(R Z4759 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1654,Z5279,Z1654,Z1654⟩,⟨(R u49 Z2588 49),(R (R Z6454 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,(R Z4068 u87 87),Z7456,Z187⟩,⟨Z1056,Z4891,Z1056,Z1056⟩,⟨(R u109 Z1936 109),Z5451,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R (R Z6844 u28 28) u92 92) u118 118),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z374 u16 16),Z4276,(R (R Z7633 u28 28) u92 92),(R Z374 u16 16)⟩,⟨Z1166,Z5023,Z1166,Z1166⟩,⟨Z2201,(R Z5585 u87 87),Z2201,Z2201⟩,⟨Z3255,(R Z7032 u118 118),Z3255,Z3255⟩⟩,⟨⟨Z559,(R Z4534 u93 93),Z559,Z559⟩,⟨Z1404,(R (R Z5142 u78 78) u93 93),Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3540,(R Z7198 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R (R Z7360 u16 16) u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z925,Z4789,Z925,Z925⟩,⟨(R Z1756 u38 38),Z5321,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2653 u56 56),(R Z6586 u118 118),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4124 u78 78),(R (R Z7512 u28 28) u92 92),(R u65 Z233 65)⟩,⟨Z1101,(R Z4918 u78 78),Z1101,Z1101⟩,⟨Z2021,Z5475,Z2021,Z2021⟩,⟨(R u126 Z2983 126),(R Z6913 u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z392,Z4344,Z7657,Z392⟩,⟨(R Z1223 u56 56),(R Z5061 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2228 107),Z5679,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,Z7068,Z3328,Z3328⟩⟩,⟨⟨Z613,Z4571,Z613,Z613⟩,⟨(R u26 Z1520 26),(R Z5175 u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2435,(R (R Z5991 u28 28) u92 92),Z2435,Z2435⟩,⟨Z3594,Z7227,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z7411,Z87⟩,⟨(R Z985 u87 87),(R Z4814 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5367 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z6755,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,(R Z4166 u78 78),Z7543,Z300⟩,⟨Z1122,Z4956,Z1122,Z1122⟩,⟨(R (R Z2075 u38 38) u56 56),(R Z5523 u87 87),(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u107 Z3044 107),Z6938,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4394 u87 87),(R (R (R Z7737 u28 28) u92 92) u118 118),(R u65 Z446 65)⟩,⟨(R u26 Z1258 26),(R Z5083 u78 78),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2245 43),(R Z5718 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3433,Z7120,Z3433,Z3433⟩⟩,⟨⟨(R Z693 u16 16),Z4672,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1576,(R Z5211 u93 93),Z1576,Z1576⟩,⟨(R u113 Z2509 113),(R Z6170 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3652,Z7266,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z159,Z4010,(R Z7430 u118 118),Z159⟩,⟨Z1019,(R Z4853 u93 93),Z1019,Z1019⟩,⟨Z1877,Z5416,Z1877,Z1877⟩,⟨(R Z2809 u56 56),Z6790,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z348,Z4220,(R (R Z7591 u28 28) u92 92),Z348⟩,⟨Z1150,Z4993,Z1150,Z1150⟩,⟨(R u120 Z2092 120),(R Z5546 u87 87),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u45 Z3125 45),(R Z6978 u118 118),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4490,Z7773,(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1327 26),(R (R Z5106 u78 78) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2277 107),Z5756,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3467,(R Z7174 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z773,Z4736,Z773,Z773⟩,⟨Z1592,Z5248,Z1592,Z1592⟩,⟨(R u49 Z2526 49),Z6304,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3713,(R (R Z7303 u16 16) u118 118),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R (R (R Z7343 u16 16) u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5298,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),Z6464,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z191,(R Z4080 u93 93),(R Z7464 u118 118),Z191⟩,⟨Z1067,Z4902,Z1067,Z1067⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R Z5457 u93 93),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R u113 Z2924 113),Z6851,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4302,(R (R Z7643 u28 28) u92 92),(R Z379 u16 16)⟩,⟨Z1173,Z5036,Z1173,Z1173⟩,⟨Z2205,(R Z5657 u93 93),Z2205,Z2205⟩,⟨(R Z3262 u128 128),Z7042,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4544 u93 93),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1410 u92 92),(R Z5148 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5840,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3563,(R (R Z7205 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z7371 u16 16),(R u1 Z44 1)⟩,⟨(R Z933 u90 90),Z4796,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1771,(R Z5328 u87 87),Z1771,Z1771⟩,⟨(R u120 Z2661 120),Z6716,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z247,(R Z4132 u78 78),(R (R Z7525 u28 28) u92 92),Z247⟩,⟨Z1105,(R Z4926 u93 93),Z1105,Z1105⟩,⟨Z2041,Z5488,Z2041,Z2041⟩,⟨(R Z2996 u90 90),(R Z6920 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z396,Z4352,(R Z7683 u118 118),Z396⟩,⟨(R u120 Z1240 120),(R Z5066 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2233 107),Z5693,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3359,Z7079,Z3359,Z3359⟩⟩,⟨⟨(R Z617 u92 92),Z4586,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1525 26),(R Z5182 u78 78),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6044,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3614,(R (R Z7238 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3978 u78 78),Z7415,(R u1 Z101 1)⟩,⟨Z990,(R Z4821 u87 87),Z990,Z990⟩,⟨Z1850,Z5373,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z6765 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,(R Z4178 u78 78),Z7570,Z314⟩,⟨Z1127,Z4961,Z1127,Z1127⟩,⟨(R u102 Z2079 102),(R Z5529 u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u64 Z3063 64),Z6960,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4402 u87 87),(R (R Z7743 u28 28) u92 92),(R u26 Z471 26)⟩,⟨(R Z1304 u90 90),(R Z5090 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2249 43),(R Z5724 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3439,(R (R Z7128 u28 28) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z697 u16 16),Z4690,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1580,Z5217,Z1580,Z1580⟩,⟨(R u113 Z2513 113),(R Z6236 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3660,Z7280,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z163,Z4028,(R Z7440 u118 118),Z163⟩,⟨Z1027,Z4859,Z1027,Z1027⟩,⟨Z1884,(R Z5422 u87 87),Z1884,Z1884⟩,⟨(R u120 Z2818 120),Z6801,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4234,(R (R Z7595 u28 28) u92 92),(R Z352 u87 87)⟩,⟨Z1154,Z5001,Z1154,Z1154⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5554 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3143 109),Z6984,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z525 43),Z4502,(R Z7787 u118 118),(R u43 Z525 43)⟩,⟨(R u26 Z1332 26),(R (R Z5112 u78 78) u87 87),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u45 Z2300 45),Z5769,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3495,(R (R (R Z7178 u16 16) u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z808,Z4741,Z808,Z808⟩,⟨Z1617,Z5257,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z6316,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3724,(R (R Z7316 u16 16) u118 118),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7350 u16 16),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4773 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5306,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z6484,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4098,(R Z7483 u118 118),(R u1 Z200 1)⟩,⟨(R Z1093 u93 93),(R (R Z4907 u78 78) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z5463 u93 93),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R u113 Z2937 113),Z6892,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z383,Z4324,(R (R (R Z7648 u28 28) u92 92) u118 118),Z383⟩,⟨Z1204,Z5044,Z1204,Z1204⟩,⟨(R u43 Z2214 43),Z5663,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3274 64),(R Z7054 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z592,(R Z4552 u93 93),Z592,Z592⟩,⟨Z1468,(R Z5154 u78 78),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5851,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3570,Z7216,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7383 u16 16),(R u65 Z64 65)⟩,⟨Z959,(R Z4802 u93 93),Z959,Z959⟩,⟨(R u102 Z1776 102),(R Z5335 u87 87),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u120 Z2667 120),(R Z6727 u118 118),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z276,(R Z4144 u78 78),(R (R Z7529 u28 28) u92 92),Z276⟩,⟨Z1109,Z4934,Z1109,Z1109⟩,⟨Z2047,Z5494,Z2047,Z2047⟩,⟨(R u43 Z3018 43),(R Z6924 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z401,Z4368,(R (R Z7692 u28 28) u92 92),Z401⟩,⟨Z1244,(R Z5072 u78 78),Z1244,Z1244⟩,⟨(R u107 Z2237 107),Z5701,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3382,Z7092,Z3382,Z3382⟩⟩,⟨⟨(R u45 Z627 45),Z4604,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1533,Z5193,Z1533,Z1533⟩,⟨(R Z2486 u128 128),(R Z6088 u118 118),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3618,(R (R Z7248 u28 28) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R Z7419 u118 118),(R u65 Z118 65)⟩,⟨Z996,Z4839,Z996,Z996⟩,⟨Z1861,Z5381,Z1861,Z1861⟩,⟨(R Z2731 u118 118),(R Z6774 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z323,Z4194,Z7576,Z323⟩,⟨Z1135,(R (R Z4968 u87 87) u93 93),Z1135,Z1135⟩,⟨Z2084,(R (R Z5535 u87 87) u93 93),Z2084,Z2084⟩,⟨(R Z3099 u128 128),Z6964,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4418 u87 87),(R (R Z7754 u28 28) u92 92),(R u26 Z478 26)⟩,⟨(R u26 Z1313 26),(R Z5095 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2269 107),(R Z5738 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3455,(R (R Z7134 u28 28) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z748 u16 16),Z4705,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,(R (R Z5224 u87 87) u93 93),Z1584,Z1584⟩,⟨(R u113 Z2517 113),(R Z6258 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3684,(R Z7294 u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z176,Z4040,(R (R Z7447 u28 28) u92 92),Z176⟩,⟨(R Z1036 u92 92),Z4865,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1888,(R Z5428 u87 87),Z1888,Z1888⟩,⟨(R Z2839 u87 87),Z6820,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z357,Z4250,Z7600,Z357⟩,⟨Z1158,(R Z5007 u93 93),Z1158,Z1158⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5567 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R Z6994 u28 28) u92 92),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4514 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1372,(R Z5131 u78 78),Z1372,Z1372⟩,⟨(R u45 Z2309 45),Z5776,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3501,(R Z7183 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z812,Z4750,Z812,Z812⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5265 u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),Z6356,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3739,(R Z7323 u16 16),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R Z7332 u16 16),(R u1 Z8 1)⟩,⟨Z823,(R Z4756 u78 78),Z823,Z823⟩,⟨(R u64 Z1640 64),Z5272,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2575,Z6416,Z2575,Z2575⟩⟩,⟨⟨Z184,Z4062,Z7453,Z184⟩,⟨Z1042,Z4884,Z1042,Z1042⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5447,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R Z6840 u28 28) u92 92),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z366,(R Z4270 u93 93),(R Z7614 u118 118),Z366⟩,⟨Z1163,Z5016,Z1163,Z1163⟩,⟨Z2178,(R Z5576 u87 87),Z2178,Z2178⟩,⟨(R u64 Z3220 64),Z7003,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4530 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1386,(R (R Z5138 u78 78) u93 93),Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z5799,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3525,Z7191,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R (R (R Z7357 u16 16) u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z906,Z4783,Z906,Z906⟩,⟨(R Z1752 u38 38),Z5317,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R Z2650 u56 56),(R (R Z6552 u28 28) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4112,Z7503,(R u65 Z227 65)⟩,⟨Z1098,(R Z4914 u78 78),Z1098,Z1098⟩,⟨Z2017,Z5470,Z2017,Z2017⟩,⟨(R u26 Z2962 26),Z6906,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z388,Z4334,Z7654,Z388⟩,⟨Z1213,(R Z5057 u78 78),Z1213,Z1213⟩,⟨(R u43 Z2225 43),Z5674,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3322,(R Z7060 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z606,Z4566,Z606,Z606⟩,⟨Z1489,(R Z5162 u78 78),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5972,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3589,Z7222,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7405,(R u65 Z69 65)⟩,⟨Z982,Z4808,Z982,Z982⟩,⟨(R u107 Z1818 107),Z5360,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,Z6750,Z2674,Z2674⟩⟩,⟨⟨(R u102 Z289 102),(R Z4156 u78 78),(R Z7535 u118 118),(R u102 Z289 102)⟩,⟨Z1114,(R Z4952 u87 87),Z1114,Z1114⟩,⟨Z2058,Z5507,Z2058,Z2058⟩,⟨(R u107 Z3037 107),Z6935,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4382 u87 87),Z7703,(R u65 Z434 65)⟩,⟨Z1254,(R Z5078 u78 78),Z1254,Z1254⟩,⟨Z2242,(R Z5712 u93 93),Z2242,Z2242⟩,⟨Z3395,Z7109,Z3395,Z3395⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4656,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1573,Z5207,Z1573,Z1573⟩,⟨(R u113 Z2506 113),Z6140,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R (R Z7255 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z7425,Z141⟩,⟨Z1008,(R Z4849 u93 93),Z1008,Z1008⟩,⟨Z1870,Z5407,Z1870,Z1870⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z6784,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z335,(R Z4212 u93 93),(R (R Z7588 u28 28) u92 92),Z335⟩,⟨(R Z1146 u118 118),(R Z4978 u87 87),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z5542 u87 87),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6973,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4476,(R (R (R Z7764 u28 28) u92 92) u118 118),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1324 26),(R (R Z5103 u78 78) u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2274 107),(R Z5751 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3463,Z7142,Z3463,Z3463⟩⟩,⟨⟨Z756,Z4728,Z756,Z756⟩,⟨Z1589,(R Z5232 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2523 49),(R (R Z6280 u16 16) u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,(R Z7299 u16 16),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7338 u16 16),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R Z4761 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1659,Z5280,Z1659,Z1659⟩,⟨(R u113 Z2602 113),(R (R Z6456 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z188,Z4074,(R Z7457 u118 118),Z188⟩,⟨Z1057,Z4893,Z1057,Z1057⟩,⟨(R u102 Z1973 102),Z5453,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z6846 u28 28) u92 92),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4290,Z7635,(R Z375 u16 16)⟩,⟨Z1167,Z5024,Z1167,Z1167⟩,⟨(R Z2202 u110 110),(R Z5653 u93 93),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3258 u128 128),(R Z7037 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z565,(R Z4535 u93 93),Z565,Z565⟩,⟨(R Z1407 u92 92),(R (R Z5143 u78 78) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2325 109),Z5808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3545,Z7200,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7362 u16 16),(R u1 Z39 1)⟩,⟨(R Z930 u90 90),Z4790,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u102 Z1768 102),Z5322,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2654 u56 56),(R Z6588 u118 118),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4126 u78 78),Z7519,(R u65 Z237 65)⟩,⟨Z1102,(R Z4920 u78 78),Z1102,Z1102⟩,⟨Z2022,Z5476,Z2022,Z2022⟩,⟨(R u126 Z2984 126),(R Z6917 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z393,Z4346,(R Z7663 u118 118),Z393⟩,⟨(R Z1224 u56 56),(R (R Z5062 u78 78) u93 93),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u107 Z2229 107),Z5687,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3337,Z7069,Z3337,Z3337⟩⟩,⟨⟨(R Z614 u92 92),Z4572,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1521,(R Z5177 u78 78),Z1521,Z1521⟩,⟨(R u64 Z2452 64),(R (R Z5992 u28 28) u92 92),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3595,(R (R Z7228 u28 28) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3888,Z7412,(R u1 Z89 1)⟩,⟨Z986,(R (R Z4815 u87 87) u93 93),Z986,Z986⟩,⟨(R u107 Z1830 107),(R Z5368 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2693 49),Z6758,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z308,(R Z4168 u78 78),Z7567,Z308⟩,⟨Z1123,Z4957,Z1123,Z1123⟩,⟨(R u102 Z2076 102),(R Z5525 u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u107 Z3045 107),(R Z6942 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4396 u87 87),(R (R Z7738 u28 28) u92 92),(R u65 Z449 65)⟩,⟨(R u26 Z1261 26),(R Z5085 u78 78),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2246 43),(R Z5719 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3434,Z7122,Z3434,Z3434⟩⟩,⟨⟨(R Z694 u16 16),Z4674,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1577,Z5212,Z1577,Z1577⟩,⟨(R u113 Z2510 113),Z6190,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3653,Z7269,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z160,Z4012,Z7432,Z160⟩,⟨Z1021,(R Z4854 u93 93),Z1021,Z1021⟩,⟨Z1879,(R Z5419 u87 87),Z1879,Z1879⟩,⟨(R Z2810 u56 56),Z6794,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),Z4228,(R (R Z7592 u28 28) u92 92),(R Z349 u87 87)⟩,⟨Z1151,Z4996,Z1151,Z1151⟩,⟨Z2093,(R Z5548 u87 87),Z2093,Z2093⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6980,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z512,Z4492,(R Z7778 u118 118),Z512⟩,⟨(R (R u26 Z1328 26) u28 28),(R (R Z5108 u78 78) u87 87),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2278 107),Z5758,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3488,(R Z7175 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z774,(R Z4737 u87 87),Z774,Z774⟩,⟨Z1604,Z5252,Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R (R Z6310 u28 28) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3715,(R (R (R Z7310 u16 16) u28 28) u92 92),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7344 u16 16),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5300,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),Z6476,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z192,Z4082,Z7471,Z192⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4904 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5458 u93 93),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u113 Z2928 113),(R Z6852 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,Z4310,(R (R Z7644 u28 28) u92 92),Z380⟩,⟨Z1201,Z5037,Z1201,Z1201⟩,⟨(R Z2206 u110 110),(R Z5658 u93 93),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3263,(R (R Z7043 u28 28) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z589 u28 28),(R Z4549 u93 93),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1411 u92 92),(R Z5150 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),Z5842,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3564,Z7209,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R (R Z7373 u16 16) u118 118),(R u1 Z45 1)⟩,⟨(R Z934 u90 90),Z4798,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1772,(R (R Z5329 u87 87) u93 93),Z1772,Z1772⟩,⟨Z2663,Z6719,Z2663,Z2663⟩⟩,⟨⟨Z261,(R (R Z4134 u78 78) u87 87),(R (R Z7526 u28 28) u92 92),Z261⟩,⟨Z1106,Z4927,Z1106,Z1106⟩,⟨Z2043,Z5489,Z2043,Z2043⟩,⟨Z2999,(R Z6921 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z397,Z4358,(R (R Z7688 u28 28) u92 92),Z397⟩,⟨Z1241,(R Z5067 u78 78),Z1241,Z1241⟩,⟨(R u107 Z2234 107),Z5695,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3372,Z7084,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨Z1527,(R Z5184 u78 78),Z1527,Z1527⟩,⟨(R Z2483 u110 110),(R (R Z6062 u28 28) u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3615,Z7239,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u78 78),Z7416,(R u65 Z115 65)⟩,⟨Z992,(R Z4823 u87 87),Z992,Z992⟩,⟨Z1853,Z5376,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z6767 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,(R Z4180 u78 78),Z7571,Z317⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨(R u120 Z2081 120),(R Z5531 u87 87),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z3076 u28 28),(R (R Z6961 u28 28) u92 92),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z472,(R Z4404 u87 87),(R (R (R Z7744 u28 28) u92 92) u118 118),Z472⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5091 u78 78) u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2250 43),(R Z5732 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3451,(R (R Z7129 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1581,Z5219,Z1581,Z1581⟩,⟨(R u113 Z2514 113),(R Z6250 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3680,Z7284,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z172,Z4030,Z7442,Z172⟩,⟨Z1028,Z4861,Z1028,Z1028⟩,⟨Z1885,(R Z5424 u87 87),Z1885,Z1885⟩,⟨(R u120 Z2819 120),(R (R Z6808 u28 28) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z353,Z4236,Z7597,Z353⟩,⟨Z1155,(R Z5002 u93 93),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5556 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3145 109),(R Z6988 u118 118),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u43 Z530 43),Z4504,Z7788,(R u43 Z530 43)⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z5114 u78 78) u87 87),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u45 Z2301 45),Z5771,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3496,(R Z7179 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z809,Z4745,Z809,Z809⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5258 u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),Z6332,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3733,(R Z7320 u16 16),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R (R (R Z7353 u16 16) u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5311,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6494 u28 28) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4100,(R Z7484 u118 118),(R u1 Z206 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4909 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2003,Z5464,Z2003,Z2003⟩,⟨Z2942,(R Z6901 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z384,(R Z4326 u93 93),(R (R Z7649 u28 28) u92 92),Z384⟩,⟨Z1206,Z5046,Z1206,Z1206⟩,⟨(R u43 Z2216 43),Z5666,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3283 64),(R Z7055 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z593,Z4554,Z593,Z593⟩,⟨Z1471,(R Z5156 u78 78),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5854,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3572,(R (R Z7217 u28 28) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7398,(R u65 Z65 65)⟩,⟨Z960,Z4803,Z960,Z960⟩,⟨Z1781,(R Z5339 u87 87),Z1781,Z1781⟩,⟨Z2669,(R Z6732 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4146 u78 78) u93 93),Z7531,(R u102 Z277 102)⟩,⟨Z1110,Z4936,Z1110,Z1110⟩,⟨Z2048,Z5496,Z2048,Z2048⟩,⟨(R u107 Z3028 107),(R (R Z6928 u16 16) u118 118),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z402,(R Z4374 u87 87),(R (R (R Z7693 u28 28) u92 92) u118 118),Z402⟩,⟨(R u120 Z1245 120),(R Z5073 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u107 Z2238 107),Z5706,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3388,(R (R Z7097 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u45 Z628 45),Z4612,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u26 Z1536 26),(R Z5194 u87 87),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2490 49),(R Z6108 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,(R (R Z7249 u28 28) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,Z7420,(R u65 Z126 65)⟩,⟨Z999,Z4843,Z999,Z999⟩,⟨Z1862,Z5383,Z1862,Z1862⟩,⟨(R (R Z2756 u56 56) u62 62),Z6779,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z328,Z4196,(R (R Z7578 u28 28) u92 92),Z328⟩,⟨Z1138,(R Z4969 u87 87),Z1138,Z1138⟩,⟨(R u120 Z2085 120),(R (R Z5536 u87 87) u93 93),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6967 u118 118),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z489,(R Z4420 u87 87),(R (R (R Z7755 u28 28) u92 92) u118 118),Z489⟩,⟨(R u26 Z1314 26),(R Z5096 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2270 107),(R Z5740 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3456,Z7137,Z3456,Z3456⟩⟩,⟨⟨(R Z749 u16 16),Z4706,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1585,(R Z5225 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R Z6260 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3686,(R Z7295 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z177,Z4048,(R (R Z7448 u28 28) u92 92),Z177⟩,⟨(R Z1037 u92 92),Z4867,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1889,(R Z5430 u87 87),Z1889,Z1889⟩,⟨(R u120 Z2872 120),Z6824,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z359,Z4252,(R Z7601 u118 118),Z359⟩,⟨Z1159,(R Z5009 u93 93),Z1159,Z1159⟩,⟨Z2155,(R Z5569 u87 87),Z2155,Z2155⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R Z6996 u28 28) u92 92),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4516 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1381 u28 28),(R Z5132 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2310 45),Z5778,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3506,(R (R Z7184 u16 16) u118 118),Z3506,Z3506⟩⟩,⟨⟨Z813,(R Z4751 u78 78),Z813,Z813⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5267 u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),(R (R Z6362 u28 28) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3741,(R Z7324 u16 16),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R (R (R Z7333 u16 16) u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),(R (R Z4757 u78 78) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5274,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2576 49),(R Z6434 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z4064,Z7454,Z185⟩,⟨Z1044,Z4886,Z1044,Z1044⟩,⟨(R u109 Z1930 109),Z5448,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R Z6842 u28 28) u92 92),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z369,(R Z4272 u93 93),Z7620,Z369⟩,⟨Z1164,Z5018,Z1164,Z1164⟩,⟨Z2195,(R Z5578 u87 87),Z2195,Z2195⟩,⟨Z3237,(R Z7005 u118 118),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z557 107),(R Z4532 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,(R (R Z5139 u78 78) u93 93),Z1397,Z1397⟩,⟨(R u109 Z2321 109),Z5802,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3531,(R (R Z7192 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R (R (R Z7358 u16 16) u28 28) u92 92) u118 118),Z35⟩,⟨Z921,Z4784,Z921,Z921⟩,⟨(R Z1754 u38 38),Z5318,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2651 u56 56),(R (R (R Z6556 u28 28) u92 92) u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4118,Z7507,(R u65 Z231 65)⟩,⟨Z1099,(R Z4915 u78 78),Z1099,Z1099⟩,⟨Z2018,Z5472,Z2018,Z2018⟩,⟨(R u126 Z2973 126),(R (R Z6907 u28 28) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z390,Z4336,Z7655,Z390⟩,⟨Z1218,(R Z5058 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2226 107),Z5675,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R (R Z7064 u16 16) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z609,Z4568,Z609,Z609⟩,⟨Z1490,(R Z5164 u78 78),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5984,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3591,(R Z7223 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7406,(R u65 Z70 65)⟩,⟨(R Z983 u87 87),Z4810,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1819 107),Z5362,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2678,Z6751,Z2678,Z2678⟩⟩,⟨⟨(R u102 Z292 102),(R Z4162 u78 78),Z7536,(R u102 Z292 102)⟩,⟨Z1115,Z4954,Z1115,Z1115⟩,⟨Z2067,(R (R Z5521 u87 87) u93 93),Z2067,Z2067⟩,⟨(R u107 Z3041 107),(R (R Z6936 u28 28) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4386 u87 87),(R (R Z7733 u28 28) u92 92),(R u65 Z437 65)⟩,⟨(R u26 Z1255 26),(R Z5079 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2243 43),(R Z5714 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3399,Z7115,Z3399,Z3399⟩⟩,⟨⟨Z688,Z4662,Z688,Z688⟩,⟨Z1574,(R Z5208 u87 87),Z1574,Z1574⟩,⟨(R u113 Z2507 113),(R Z6156 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,Z7257,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z149,(R Z4006 u93 93),Z7426,Z149⟩,⟨Z1016,(R Z4850 u93 93),Z1016,Z1016⟩,⟨Z1873,Z5409,Z1873,Z1873⟩,⟨Z2787,Z6788,Z2787,Z2787⟩⟩,⟨⟨Z341,Z4214,(R (R Z7589 u28 28) u92 92),Z341⟩,⟨(R Z1147 u118 118),(R Z4991 u93 93),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u102 Z2090 102),(R Z5544 u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3105,Z6974,Z3105,Z3105⟩⟩,⟨⟨(R Z509 u90 90),Z4480,(R (R Z7766 u28 28) u92 92),(R Z509 u90 90)⟩,⟨(R u26 Z1325 26),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2275 107),Z5754,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3464,Z7149,Z3464,Z3464⟩⟩,⟨⟨Z758,(R Z4733 u78 78),Z758,Z758⟩,⟨Z1590,(R Z5234 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2524 49),Z6298,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,(R Z7301 u16 16),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7339 u16 16) u118 118),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),(R Z4762 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1665,Z5282,Z1665,Z1665⟩,⟨(R u113 Z2603 113),Z6458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z4076,Z7458,Z189⟩,⟨Z1064,Z4895,Z1064,Z1064⟩,⟨(R u102 Z1976 102),(R Z5454 u93 93),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),Z6849,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z4294,(R Z7639 u118 118),(R Z377 u16 16)⟩,⟨Z1168,Z5026,Z1168,Z1168⟩,⟨(R Z2203 u110 110),(R Z5654 u93 93),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3260 u128 128),Z7039,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4536 u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1408 u92 92),(R (R Z5145 u78 78) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),Z5810,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3546,Z7202,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z7366 u16 16) u118 118),(R u1 Z41 1)⟩,⟨(R Z931 u90 90),Z4793,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1769 102),Z5324,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u120 Z2659 120),Z6620,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4128 u78 78),(R (R Z7522 u28 28) u92 92),(R u65 Z239 65)⟩,⟨Z1103,Z4922,Z1103,Z1103⟩,⟨Z2028,Z5478,Z2028,Z2028⟩,⟨Z2986,(R Z6918 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z394,Z4348,Z7664,Z394⟩,⟨(R Z1227 u56 56),(R Z5063 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2230 107),Z5688,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,(R (R Z7072 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z615 u92 92),Z4578,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1522,(R Z5178 u78 78),Z1522,Z1522⟩,⟨(R Z2457 u16 16),Z6012,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3596,Z7230,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3935,(R (R Z7413 u28 28) u92 92),(R u1 Z91 1)⟩,⟨(R Z988 u87 87),(R Z4816 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,(R Z5370 u93 93),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z6761,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z309,(R Z4170 u78 78),(R (R Z7568 u28 28) u92 92),Z309⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨(R u102 Z2077 102),(R Z5526 u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3047,(R (R Z6949 u28 28) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z455,(R Z4398 u87 87),(R (R Z7739 u28 28) u92 92),Z455⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5087 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),(R Z5720 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3436,(R Z7124 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R Z695 u16 16),Z4676,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1578,Z5213,Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R (R Z6194 u28 28) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3654,Z7275,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z161,Z4016,(R (R Z7434 u28 28) u92 92),Z161⟩,⟨Z1022,(R Z4856 u93 93),Z1022,Z1022⟩,⟨Z1881,(R (R Z5420 u87 87) u93 93),Z1881,Z1881⟩,⟨(R u120 Z2815 120),(R (R Z6796 u28 28) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z350 u87 87),Z4230,(R (R (R Z7593 u28 28) u92 92) u118 118),(R Z350 u87 87)⟩,⟨Z1152,Z4997,Z1152,Z1152⟩,⟨(R u120 Z2094 120),(R Z5550 u87 87),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z6982 u28 28) u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4494,Z7779,(R u43 Z519 43)⟩,⟨(R (R u26 Z1329 26) u28 28),(R (R Z5109 u78 78) u87 87),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u45 Z2298 45),Z5760,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3489,(R Z7176 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z775,Z4739,Z775,Z775⟩,⟨Z1605,Z5253,Z1605,Z1605⟩,⟨(R u49 Z2528 49),(R (R Z6312 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,(R Z7311 u16 16),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7345 u16 16),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4769,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5302,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R Z6478 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z193,Z4084,Z7476,Z193⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4905 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z5459 u93 93),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨(R u113 Z2930 113),Z6853,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z381,(R Z4314 u87 87),(R (R Z7646 u28 28) u92 92),Z381⟩,⟨Z1202,Z5039,Z1202,Z1202⟩,⟨(R u43 Z2212 43),(R Z5660 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3270 64),Z7047,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4550 u93 93),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1412,(R Z5151 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2333 45),Z5844,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3566,Z7212,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7374 u16 16),(R u65 Z62 65)⟩,⟨Z936,(R Z4799 u87 87),Z936,Z936⟩,⟨(R u102 Z1774 102),(R Z5330 u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u120 Z2665 120),(R (R Z6721 u28 28) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4136 u78 78) u87 87),(R (R (R Z7527 u28 28) u92 92) u118 118),(R Z269 u38 38)⟩,⟨Z1107,Z4931,Z1107,Z1107⟩,⟨Z2044,Z5491,Z2044,Z2044⟩,⟨(R u43 Z3005 43),(R (R (R Z6922 u16 16) u28 28) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z398,Z4360,(R (R Z7689 u28 28) u92 92),Z398⟩,⟨(R u120 Z1242 120),(R Z5068 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u107 Z2235 107),Z5697,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3373,(R (R Z7085 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u45 Z622 45),Z4598,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u26 Z1530 26),(R Z5186 u78 78),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6068,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3616,(R Z7244 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,Z7417,(R u65 Z116 65)⟩,⟨Z993,(R Z4825 u87 87),Z993,Z993⟩,⟨Z1858,Z5377,Z1858,Z1858⟩,⟨(R u113 Z2725 113),(R (R (R Z6769 u16 16) u28 28) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,(R Z4186 u78 78),Z7573,Z320⟩,⟨Z1132,Z4965,Z1132,Z1132⟩,⟨Z2082,(R (R Z5532 u87 87) u93 93),Z2082,Z2082⟩,⟨Z3080,Z6962,Z3080,Z3080⟩⟩,⟨⟨(R u26 Z475 26),(R Z4410 u87 87),(R (R Z7746 u28 28) u92 92),(R u26 Z475 26)⟩,⟨(R Z1306 u93 93),(R Z5092 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2251 43),(R Z5735 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3452,(R (R Z7131 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),Z4698,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,Z5221,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R (R (R Z6254 u16 16) u28 28) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3682,(R Z7287 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z173,Z4032,(R (R Z7444 u28 28) u92 92),Z173⟩,⟨Z1031,Z4862,Z1031,Z1031⟩,⟨Z1886,(R Z5425 u87 87),Z1886,Z1886⟩,⟨(R u120 Z2821 120),Z6809,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z354,Z4242,Z7598,Z354⟩,⟨Z1156,(R Z5005 u93 93),Z1156,Z1156⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5558 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z3191 126),(R (R Z6992 u28 28) u92 92),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4510,(R Z7791 u118 118),(R u43 Z531 43)⟩,⟨Z1360,(R (R Z5127 u78 78) u93 93),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z5773,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,(R Z7180 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z810,Z4746,Z810,Z810⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5262 u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),(R Z6334 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,(R Z7321 u16 16),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R (R (R Z7354 u16 16) u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4778,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5313 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R (R Z6496 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R (R Z7491 u28 28) u92 92),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4910 u78 78) u93 93),Z1095,Z1095⟩,⟨Z2006,Z5466,Z2006,Z2006⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨Z385,(R Z4328 u93 93),(R (R Z7650 u28 28) u92 92),Z385⟩,⟨Z1207,Z5048,Z1207,Z1207⟩,⟨(R u43 Z2218 43),Z5667,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7056 u16 16),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z596,Z4556,Z596,Z596⟩,⟨Z1477,(R Z5158 u78 78),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5856,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3574,Z7219,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7399,(R u65 Z66 65)⟩,⟨Z962,Z4804,Z962,Z962⟩,⟨Z1784,(R Z5352 u93 93),Z1784,Z1784⟩,⟨(R u120 Z2671 120),(R (R Z6738 u28 28) u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4148 u78 78) u93 93),Z7532,(R u102 Z283 102)⟩,⟨Z1111,Z4937,Z1111,Z1111⟩,⟨Z2049,Z5498,Z2049,Z2049⟩,⟨(R u107 Z3031 107),(R Z6929 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z403,(R Z4376 u87 87),(R (R Z7694 u28 28) u92 92),Z403⟩,⟨(R u120 Z1246 120),(R (R Z5074 u78 78) u87 87),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u107 Z2239 107),(R Z5708 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3392,Z7098,Z3392,Z3392⟩⟩,⟨⟨(R u45 Z634 45),Z4620,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 Z1560 126),(R Z5197 u93 93),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2491 49),Z6112,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3620,(R (R Z7251 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u87 87),Z7421,(R u65 Z128 65)⟩,⟨Z1001,Z4844,Z1001,Z1001⟩,⟨Z1863,Z5384,Z1863,Z1863⟩,⟨(R (R Z2757 u38 38) u56 56),Z6780,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z330,(R Z4200 u87 87),Z7579,Z330⟩,⟨(R Z1143 u118 118),(R Z4973 u87 87),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u102 Z2086 102),(R (R Z5537 u87 87) u93 93),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6969,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z500,(R Z4470 u93 93),(R (R (R Z7759 u28 28) u92 92) u118 118),Z500⟩,⟨(R u26 Z1315 26),(R Z5097 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2271 107),(R Z5742 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3458,Z7139,Z3458,Z3458⟩⟩,⟨⟨Z750,Z4707,Z750,Z750⟩,⟨Z1586,(R Z5226 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z6261 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,(R Z7296 u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z178,(R Z4052 u78 78),(R (R (R Z7449 u28 28) u92 92) u118 118),Z178⟩,⟨Z1038,Z4870,Z1038,Z1038⟩,⟨Z1890,(R Z5443 u93 93),Z1890,Z1890⟩,⟨(R u120 Z2873 120),(R (R Z6829 u28 28) u92 92),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z360,Z4254,Z7602,Z360⟩,⟨Z1160,(R Z5011 u93 93),Z1160,Z1160⟩,⟨Z2175,(R Z5571 u87 87),Z2175,Z2175⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R (R (R Z6997 u28 28) u92 92) u118 118),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4518 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1382 u28 28),(R Z5133 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2311 45),Z5780,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3517,(R Z7185 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z820,(R Z4752 u78 78),Z820,Z820⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R (R Z6364 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,(R Z7326 u16 16),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7334 u16 16),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R Z4758 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1653,Z5276,Z1653,Z1653⟩,⟨(R u49 Z2579 49),(R Z6436 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,(R Z4066 u87 87),Z7455,Z186⟩,⟨Z1046,Z4889,Z1046,Z1046⟩,⟨(R u109 Z1931 109),Z5449,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R Z2889 u118 118) 120),(R (R Z6843 u28 28) u92 92),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨Z372,Z4274,(R Z7628 u118 118),Z372⟩,⟨Z1165,Z5020,Z1165,Z1165⟩,⟨Z2197,(R Z5580 u87 87),Z2197,Z2197⟩,⟨Z3252,Z7006,Z3252,Z3252⟩⟩,⟨⟨(R u107 Z558 107),(R Z4533 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,(R (R Z5141 u78 78) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3536,Z7193,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R (R Z7359 u16 16) u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z922,(R Z4785 u87 87),Z922,Z922⟩,⟨Z1755,Z5320,Z1755,Z1755⟩,⟨Z2652,(R (R Z6562 u28 28) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z4120,Z7509,(R u65 Z232 65)⟩,⟨Z1100,(R Z4916 u78 78),Z1100,Z1100⟩,⟨Z2020,Z5474,Z2020,Z2020⟩,⟨(R u126 Z2978 126),Z6908,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z391,Z4342,(R Z7656 u118 118),Z391⟩,⟨Z1222,(R (R Z5059 u78 78) u87 87),Z1222,Z1222⟩,⟨(R u107 Z2227 107),Z5677,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3327,(R Z7065 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z612 u92 92),Z4570,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1519,(R Z5173 u78 78),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5989 u28 28) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3593,Z7224,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z7408,(R u65 Z71 65)⟩,⟨(R Z984 u87 87),Z4812,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5363 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z6754 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4164 u78 78),Z7540,(R Z294 u78 78)⟩,⟨Z1116,(R Z4955 u93 93),Z1116,Z1116⟩,⟨(R (R Z2073 u38 38) u56 56),(R Z5522 u87 87),(R (R Z2073 u38 38) u56 56),(R (R Z2073 u38 38) u56 56)⟩,⟨(R u107 Z3042 107),Z6937,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4388 u87 87),(R (R Z7736 u28 28) u92 92),(R u65 Z440 65)⟩,⟨(R u26 Z1257 26),(R Z5082 u78 78),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2244 43),(R Z5716 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3432,(R (R Z7118 u28 28) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R Z692 u16 16),Z4664,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1575,Z5210,Z1575,Z1575⟩,⟨(R u113 Z2508 113),Z6160,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,Z7263,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,(R Z4008 u93 93),Z7429,Z158⟩,⟨Z1018,(R Z4852 u93 93),Z1018,Z1018⟩,⟨Z1876,Z5411,Z1876,Z1876⟩,⟨Z2807,(R Z6789 u118 118),Z2807,Z2807⟩⟩,⟨⟨(R Z347 u87 87),Z4216,(R (R Z7590 u28 28) u92 92),(R Z347 u87 87)⟩,⟨Z1149,Z4992,Z1149,Z1149⟩,⟨(R u120 (R u102 Z2091 102) 120),(R Z5545 u87 87),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R u45 Z3121 45),Z6975,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4488,(R Z7772 u118 118),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1326 26),(R (R Z5105 u78 78) u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2276 107),Z5755,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3465,(R Z7173 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z772,Z4734,Z772,Z772⟩,⟨Z1591,(R Z5247 u93 93),Z1591,Z1591⟩,⟨(R u49 Z2525 49),Z6302,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,(R Z7302 u16 16),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R Z7340 u16 16),(R u65 Z23 65)⟩,⟨Z830,(R Z4763 u78 78),Z830,Z830⟩,⟨(R (R Z1673 u92 92) u128 128),Z5284,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2604 113),Z6460,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z190,(R Z4078 u93 93),Z7459,Z190⟩,⟨Z1065,Z4897,Z1065,Z1065⟩,⟨(R u102 Z1982 102),(R Z5455 u93 93),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2921 113),Z6850,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4296,Z7640,(R Z378 u16 16)⟩,⟨Z1172,Z5028,Z1172,Z1172⟩,⟨(R Z2204 u110 110),(R Z5656 u93 93),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3261 u128 128),Z7040,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4542 u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5147 u78 78) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2327 109),Z5815,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3547,Z7204,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7367 u16 16),(R u1 Z42 1)⟩,⟨Z932,Z4794,Z932,Z932⟩,⟨(R u102 Z1770 102),Z5326,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u120 Z2660 120),(R Z6715 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z244,(R Z4130 u78 78),(R (R Z7523 u28 28) u92 92),Z244⟩,⟨Z1104,Z4925,Z1104,Z1104⟩,⟨Z2032,Z5480,Z2032,Z2032⟩,⟨(R u126 Z2989 126),(R Z6919 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z395,Z4350,(R Z7669 u118 118),Z395⟩,⟨Z1239,(R Z5064 u78 78),Z1239,Z1239⟩,⟨(R u107 Z2232 107),Z5690,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3357,Z7073,Z3357,Z3357⟩⟩,⟨⟨(R Z616 u92 92),Z4580,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1524 26),(R Z5180 u78 78),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2479,Z6042,Z2479,Z2479⟩,⟨Z3613,(R Z7234 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,Z7414,(R u1 Z100 1)⟩,⟨Z989,(R Z4820 u87 87),Z989,Z989⟩,⟨Z1837,(R Z5372 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R Z6764 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z310,(R Z4172 u78 78),Z7569,Z310⟩,⟨Z1126,Z4960,Z1126,Z1126⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z5527 u87 87),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨Z3052,Z6959,Z3052,Z3052⟩⟩,⟨⟨Z459,(R Z4400 u87 87),(R (R Z7742 u28 28) u92 92),Z459⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5088 u78 78) u87 87),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2248 43),(R Z5722 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3437,Z7125,Z3437,Z3437⟩⟩,⟨⟨Z696,Z4684,Z696,Z696⟩,⟨Z1579,Z5216,Z1579,Z1579⟩,⟨(R u113 Z2512 113),(R Z6234 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,(R Z7279 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z162,Z4026,Z7435,Z162⟩,⟨Z1025,(R Z4858 u93 93),Z1025,Z1025⟩,⟨Z1882,(R Z5421 u87 87),Z1882,Z1882⟩,⟨(R u120 Z2816 120),Z6797,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4232,(R (R Z7594 u28 28) u92 92),(R Z351 u87 87)⟩,⟨Z1153,Z4999,Z1153,Z1153⟩,⟨(R u120 Z2095 120),(R Z5553 u87 87),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6983,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4496,(R Z7783 u118 118),(R u43 Z522 43)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z5110 u78 78) u87 87),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u45 Z2299 45),Z5768,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,(R Z7177 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z776,(R Z4740 u93 93),Z776,Z776⟩,⟨Z1608,Z5255,Z1608,Z1608⟩,⟨(R u49 Z2529 49),Z6314,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3719,(R Z7314 u16 16),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R (R Z7349 u16 16) u118 118),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4770 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5304,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6480 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4096,Z7480,(R u1 Z195 1)⟩,⟨(R Z1091 u87 87),(R Z4906 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z5461 u93 93),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R u113 Z2934 113),(R Z6885 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z382,Z4322,(R (R Z7647 u28 28) u92 92),Z382⟩,⟨Z1203,Z5042,Z1203,Z1203⟩,⟨(R u43 Z2213 43),(R Z5662 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3271 64),(R Z7053 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4551 u93 93),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1467,(R Z5152 u78 78),Z1467,Z1467⟩,⟨(R u45 Z2336 45),Z5846,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3569,Z7215,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7375 u16 16),(R u65 Z63 65)⟩,⟨Z941,Z4801,Z941,Z941⟩,⟨(R u102 Z1775 102),(R Z5331 u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u120 Z2666 120),Z6722,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4142 u78 78),(R (R Z7528 u28 28) u92 92),(R Z270 u38 38)⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨Z2046,Z5493,Z2046,Z2046⟩,⟨(R u43 Z3009 43),(R Z6923 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z400,Z4366,(R (R Z7691 u28 28) u92 92),Z400⟩,⟨(R u120 Z1243 120),(R Z5070 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u107 Z2236 107),Z5699,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3375,Z7086,Z3375,Z3375⟩⟩,⟨⟨(R u45 Z625 45),Z4600,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u26 Z1531 26),(R Z5191 u78 78),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z6086 u118 118),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3617,Z7246,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,Z7418,(R u65 Z117 65)⟩,⟨Z995,(R Z4838 u93 93),Z995,Z995⟩,⟨Z1859,Z5379,Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R Z6770 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z321,(R Z4188 u78 78),(R Z7574 u118 118),Z321⟩,⟨Z1133,(R Z4967 u87 87),Z1133,Z1133⟩,⟨(R u120 Z2083 120),(R (R Z5533 u87 87) u93 93),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3092,Z6963,Z3092,Z3092⟩⟩,⟨⟨Z477,(R Z4412 u87 87),(R (R (R Z7750 u28 28) u92 92) u118 118),Z477⟩,⟨(R u26 Z1312 26),(R Z5093 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2252 43),(R Z5737 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3454,(R (R Z7132 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),Z4700,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1583,(R Z5223 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2516 113),(R (R (R Z6256 u16 16) u28 28) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3683,(R Z7293 u16 16),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z175,Z4038,(R (R Z7445 u28 28) u92 92),Z175⟩,⟨Z1034,Z4863,Z1034,Z1034⟩,⟨Z1887,(R Z5426 u87 87),Z1887,Z1887⟩,⟨Z2827,(R (R Z6819 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z356,Z4244,Z7599,Z356⟩,⟨Z1157,(R Z5006 u93 93),Z1157,Z1157⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5566 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R Z6993 u28 28) u92 92),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4512,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1371,(R Z5128 u78 78),Z1371,Z1371⟩,⟨(R u45 Z2308 45),Z5774,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3500,(R Z7181 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z811,Z4748,Z811,Z811⟩,⟨(R Z1621 u93 93),(R Z5263 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2551 113),(R Z6336 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3737,(R (R (R Z7322 u16 16) u28 28) u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R (R (R Z7355 u16 16) u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z883,Z4779,Z883,Z883⟩,⟨Z1731,Z5315,Z1731,Z1731⟩,⟨Z2628,(R (R Z6540 u28 28) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z4104,Z7492,(R u65 Z225 65)⟩,⟨Z1096,(R Z4911 u78 78),Z1096,Z1096⟩,⟨Z2008,Z5467,Z2008,Z2008⟩,⟨(R u26 Z2950 26),Z6904,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z386,Z4330,Z7652,Z386⟩,⟨Z1209,Z5050,Z1209,Z1209⟩,⟨(R u43 Z2223 43),Z5669,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R (R Z7058 u16 16) u28 28) u92 92),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z602,Z4562,Z602,Z602⟩,⟨Z1487,(R Z5159 u78 78),Z1487,Z1487⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5861,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R (R Z7401 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z970,Z4806,Z970,Z970⟩,⟨(R u43 Z1789 43),Z5357,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2672 120),Z6739,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z285,(R Z4150 u78 78),Z7533,Z285⟩,⟨Z1112,Z4942,Z1112,Z1112⟩,⟨Z2054,Z5500,Z2054,Z2054⟩,⟨(R u107 Z3033 107),Z6933,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z404,(R (R Z4378 u87 87) u93 93),(R (R Z7695 u28 28) u92 92),Z404⟩,⟨(R u120 Z1247 120),(R Z5076 u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u107 Z2240 107),(R Z5710 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3393,Z7104,Z3393,Z3393⟩⟩,⟨⟨(R u109 Z657 109),Z4650,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5198,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2495 49),Z6124,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3632,(R (R (R Z7253 u28 28) u92 92) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3996 u87 87),Z7423,(R u65 Z130 65)⟩,⟨Z1002,Z4846,Z1002,Z1002⟩,⟨Z1866,Z5403,Z1866,Z1866⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z6781,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z331,Z4206,Z7580,Z331⟩,⟨(R Z1144 u118 118),(R Z4974 u87 87),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R (R Z5539 u87 87) u93 93),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R Z3102 u92 92),Z6971,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4472 u93 93),(R (R Z7760 u28 28) u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1316 26),(R Z5099 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2272 107),(R Z5744 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3460,Z7140,Z3460,Z3460⟩⟩,⟨⟨Z752,Z4708,Z752,Z752⟩,⟨Z1587,(R Z5229 u87 87),Z1587,Z1587⟩,⟨(R u113 Z2520 113),(R Z6264 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3690,(R (R (R Z7297 u16 16) u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z179,Z4054,(R (R Z7450 u28 28) u92 92),Z179⟩,⟨(R Z1040 u92 92),Z4871,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5444,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u120 Z2876 120),Z6830,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z363,Z4256,(R Z7608 u118 118),Z363⟩,⟨Z1161,Z5012,Z1161,Z1161⟩,⟨Z2176,(R Z5572 u87 87),Z2176,Z2176⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z6999 u28 28) u92 92),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4520 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1383 u28 28),(R Z5135 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2312 45),Z5782,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3519,Z7189,Z3519,Z3519⟩⟩,⟨⟨Z821,(R Z4753 u78 78),Z821,Z821⟩,⟨(R u64 Z1629 64),Z5270,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2558 113),Z6372,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3758,(R (R Z7328 u16 16) u118 118),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38424 ok38424)
