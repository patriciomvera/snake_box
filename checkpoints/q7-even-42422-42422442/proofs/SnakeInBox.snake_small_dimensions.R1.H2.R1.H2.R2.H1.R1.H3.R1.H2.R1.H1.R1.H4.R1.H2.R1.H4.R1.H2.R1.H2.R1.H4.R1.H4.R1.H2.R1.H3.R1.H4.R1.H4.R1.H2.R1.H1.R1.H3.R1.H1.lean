import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32759 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3228003) (lf 8781713119864653971494) (lf 90119)) (node (lf 131404458746027) (lf 1008919572671741976) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929465414) (lf 1080966173472718906) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 6272559592575707807752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476787339) (lf 131952334995480) (lf 1071953475719888944) (lf 11476787339)) (node (lf 31339772698647) (lf 7822320294045380313118) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 8855392030659290234956) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 1071931485487333384) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 918841539252813888) (lf 127550328799292) (lf 10671579275)) (node (lf 35738356244527) (lf 1117002666804314152) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958095064) (lf 1153044109683851278) (lf 123709958095064) (lf 123709958095064)) (node (lf 115457138711704186634747998) (lf 1098956382189092878) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 26940786647049) (lf 109955994943512) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 8265096203806836424750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 1044957720908464176) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 8781478931584518651940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3375473) (lf 7231952432688632627242) (lf 1597587)) (node (lf 3288719401) (lf 131949851967512) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 9150503900445091135552) (lf 5436465225) (lf 5436465225)) (node (lf 70926084202577) (lf 8781388844198808289288) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 113811198697607) (lf 927848736225869854) (lf 9445777897618454413360) (lf 113811198697607)) (node (lf 9076626847213796245654) (lf 8855392005370522796062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 9150593983432754987092) (lf 15101272265) (lf 15101272265)) (node (lf 70926621122617) (lf 1098953083654373384) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 4362330137) (lf 109964250038344) (lf 1044939574134571070) (lf 4362330137)) (node (lf 69823216672799) (lf 1080987063388209192) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 1062972118612672548) (lf 1990887) (lf 1990887)) (node (lf 70926889590897) (lf 8707628896098669903892) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1053937981793255562) (lf 1008901980485435416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893165191) (lf 8264979114614571089974) (lf 13893165191) (lf 13893165191)) (node (lf 1117024664621465828) (lf 1062972119954849848) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277107) (lf 9445615761434799013924) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 8560145027595900534826) (lf 13221666949)) (node (lf 16107700401) (lf 86869874638878) (lf 16107700401) (lf 16107700401)) (node (lf 1728707) (lf 1008911877969543232) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 765686707470549000) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 663601) (lf 136352529055784) (lf 1044936275599523896) (lf 663601)) (node (lf 11511308769138242404376) (lf 1008901980485435432) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1826971) (lf 1004380791356112904) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 8560027918612425900046) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1466531) (lf 113262784921678) (lf 9003074085033454960744) (lf 1466531)) (node (lf 864796144030826654) (lf 819750798014988334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693637) (lf 1062972118746890278) (lf 7315693637) (lf 7315693637)) (node (lf 141303889002688) (lf 747687702123823140) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 26941189349391) (lf 918836583665713176) (lf 26941189349391) (lf 26941189349391)) (node (lf 119310502109321) (lf 927841587118587958) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 140746078969916) (lf 16846250155) (lf 16846250155)) (node (lf 3375433) (lf 9002776811174164250662) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2751668233) (lf 107212987154456) (lf 9445795908718429044778) (lf 2751668233)) (node (lf 12013838485) (lf 7084387480700872769566) (lf 12013838485) (lf 12013838485)) (node (lf 974937) (lf 927851482723237960) (lf 974937) (lf 974937)) (node (lf 111830139851395719213236274) (lf 801715504489578504) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546515) (lf 1008906383028650038) (lf 8781713129760258621496) (lf 10671546515)) (node (lf 105015911211163) (lf 954865381221548072) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1071979315988381704) (lf 15101305037) (lf 15101305037)) (node (lf 8523833403) (lf 792711603769704462) (lf 8523833403) (lf 8523833403))) (node (node (lf 819750800901554310) (lf 819741997224149016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 96718788228421268288241712) (lf 7527172397661583638574) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 9445498667844487168036) (lf 3457297) (lf 3457297))) (node (node (lf 91277957943850287122169870) (lf 918844280247222296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 1153049062921994344) (lf 130307833233612) (lf 130307833233612)) (node (lf 3490133) (lf 9002839861568947552294) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 792726996932493354) (lf 1106053)) (node (lf 131403384938639) (lf 113258154016792) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 102263038115898) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 8707529810309797806088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1679499) (lf 10939760664) (lf 8707718983484380266544) (lf 1679499)) (node (lf 65425170161703) (lf 900806795214782494) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288981) (lf 9150593979034708475980) (lf 6510288981) (lf 6510288981)) (node (lf 1117027414004498644) (lf 855758701360300040) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269909) (lf 954870336271843392) (lf 140746078945340) (lf 1269909)) (node (lf 69823350956087) (lf 1008918473160097832) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 8707908115977032499214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112224777) (lf 123151745089560) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 954858786970566702) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 1153037514895786032) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244331) (lf 882795691481989156) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 8781478934883053535274) (lf 4630585349)) (node (lf 401449) (lf 783713199668396062) (lf 401449) (lf 401449)) (node (lf 53331750395977) (lf 8265069192104676802624) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 6494001586253917896712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927837190347636870) (lf 1116999920575774750) (lf 9445804919216218685488) (lf 927837190347636870)) (node (lf 35737953558569) (lf 1008893186406088734) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 1117009264142909524) (lf 1007709) (lf 1007709)) (node (lf 113643749955258445950943288) (lf 9445777875628221857800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6510092319) (lf 1008918479804039244) (lf 9445795919713545322558) (lf 6510092319)) (node (lf 106115691405487) (lf 1117024657037197352) (lf 106115691405487) (lf 106115691405487)) (node (lf 1925315) (lf 1099000915631702052) (lf 1925315) (lf 1925315)) (node (lf 70926889525313) (lf 8707655917696434176020) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4094042155) (lf 95665967710232) (lf 4094042155) (lf 4094042155)) (node (lf 57729259987013) (lf 8265006136212335362102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449416) (lf 116011227922492) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309881) (lf 1153011673150914596) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 8560172049193664806954) (lf 2617368583)) (node (lf 11289920815357025861650) (lf 7600842271570151194654) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327403610181) (lf 1080969472141819968) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 8560054936911655288840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 927848737299611694) (lf 1153022668267028536) (lf 12013707411)) (node (lf 136902151184567) (lf 95665967710248) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 1004396184519131144) (lf 2056395) (lf 2056395)) (node (lf 141303956054201) (lf 747675607495917582) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15369281669) (lf 1080987068958376032) (lf 9445804952201567518828) (lf 15369281669)) (node (lf 35738356260913) (lf 7527109347266800336942) (lf 35738356260913) (lf 35738356260913)) (node (lf 6778560549) (lf 1004399485335765034) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 8707610890496253411364) (lf 3162371) (lf 3162371))) (node (node (lf 61026184060943) (lf 1116994970222805016) (lf 61026184060943) (lf 61026184060943)) (node (lf 972888033719779464) (lf 9150593966940080570422) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742797) (lf 122608297836606) (lf 7315742797) (lf 7315742797)) (node (lf 3375437) (lf 7231916401692590342182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9195012228) (lf 107214061027352) (lf 8707664940288851722288) (lf 9195012228)) (node (lf 16443187365) (lf 8855274911780210950174) (lf 16443187365) (lf 16443187365)) (node (lf 1777875) (lf 8855446071655795523656) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 7010591485112017682440) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 107214598537270) (lf 882809985133166652) (lf 12282159239)) (node (lf 855786745484361882) (lf 900825483422728232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 1004393985898496014) (lf 1810637) (lf 1810637)) (node (lf 70926889607229) (lf 828740400788733966) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 8486322024707295297670) (lf 918821190502694936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 900815591307804718) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 1071979318270083114) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 7231916400593078714404) (lf 3195157) (lf 3195157))) (node (node (lf 97318524510351) (lf 1080973869248479256) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386436) (lf 8265042167208377647162) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574767) (lf 1153051261139943532) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424599) (lf 91264834306086) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 8560081977201117233194) (lf 1597573)) (node (lf 8781442908838841073806) (lf 116556554731544) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770998018190) (lf 8265042170506912530496) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 6567779555349635563528) (lf 1974385) (lf 1974385))) (node (node (lf 3154370575) (lf 89620801191966) (lf 8707746005082144538672) (lf 3154370575)) (node (lf 105015777091751) (lf 9150503881753393463326) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 1117004866096398412) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 882780299124572168) (lf 16712130803) (lf 16712130803))) (node (node (lf 4228112399) (lf 1080971125838446656) (lf 1153049056546455612) (lf 4228112399)) (node (lf 34638576148527) (lf 112158642372648) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 1004403882979688484) (lf 942187) (lf 942187)) (node (lf 70927023841377) (lf 9445795893325266255886) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 57728185999369) (lf 8456044568) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 1008901982499110958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 1071979318806954034) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 1071946878650122276) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122437) (lf 3309941) (lf 882798990016872490) (lf 1122437)) (node (lf 925745) (lf 900806791724859422) (lf 925745) (lf 925745)) (node (lf 6510223437) (lf 927847084810944576) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 747672310303211528) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288457225) (lf 105564055535656) (lf 1044932977064640562) (lf 3288457225)) (node (lf 66524279136297) (lf 1116979577328959518) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608356753915930) (lf 1080987064327864416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300021) (lf 9445831918823750402056) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 794689) (lf 112163273293900) (lf 1062977062656868432) (lf 794689)) (node (lf 106115691307167) (lf 136347898544168) (lf 106115691307167) (lf 106115691307167)) (node (lf 1597603) (lf 1004396186532397094) (lf 1597603) (lf 1597603)) (node (lf 70926620958785) (lf 81369229656084) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7315365931) (lf 954863182198259736) (lf 7315365931) (lf 7315365931)) (node (lf 57729259970569) (lf 864791192469504054) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 127557509644348) (lf 7449960491) (lf 7449960491)) (node (lf 3522881) (lf 8781713118765142343716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 1071950177185169450) (lf 13355786375)) (node (lf 12550824083) (lf 783713204902936606) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 7600977402648716738632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 6789194527430081380360) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981044251920580612) (lf 1116999921649516590) (lf 8707746009480191049784) (lf 10182981044251920580612)) (node (lf 34638710399027) (lf 927841584031383592) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 122604673794056) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 6789167509130851991566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88859811120685952419553314) (lf 123156242088032) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592305) (lf 8855274920576303972398) (lf 4362592305) (lf 4362592305)) (node (lf 15638241445) (lf 116009885728810) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 6789167521225479897124) (lf 3285391) (lf 3285391))) (node (node (lf 34637770743823) (lf 918839882200645656) (lf 34637770743823) (lf 34637770743823)) (node (lf 1044953874296242312) (lf 1080963974449463350) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8389501005) (lf 1153044112905076798) (lf 8389501005) (lf 8389501005)) (node (lf 3359055) (lf 9002803832771928522790) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13422895238) (lf 107215269134360) (lf 828759093828583472) (lf 13422895238)) (node (lf 134152768077988) (lf 7527136360068471586846) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777815) (lf 1080973870054113352) (lf 1777815) (lf 1777815)) (node (lf 68727329415253) (lf 8781478916191355863048) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84628054252196339615170568) (lf 918841538850160698) (lf 1071961172301299772) (lf 84628054252196339615170568)) (node (lf 1126002723126591642) (lf 1008911876090232872) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 1004403881503293454) (lf 778271) (lf 778271)) (node (lf 70926889492541) (lf 8781478919489890746382) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 57727112241189) (lf 1080950779503951896) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922736) (lf 9150503890549486485550) (lf 140750441922736) (lf 140750441922736)) (node (lf 16577847527) (lf 1004403883784994864) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 8781442902787499622436) (lf 3522841) (lf 3522841))) (node (node (lf 131403519221927) (lf 927853678659469336) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980293) (lf 8265069188806141919290) (lf 13758980293) (lf 13758980293)) (node (lf 110621361578709332567834670) (lf 6051171642093026263048) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3375457) (lf 1098969576328626214) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 9445525692740786323498) (lf 1597575)) (node (lf 1450033) (lf 123153624596504) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 900825487046672448) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 7231862342004387381256) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938911371) (lf 878304192522305566) (lf 1071953475720052784) (lf 96217938911371)) (node (lf 105015642841255) (lf 9150512888952648220702) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 9150593980134220103758) (lf 8120901657) (lf 8120901657)) (node (lf 16577781943) (lf 9445615746041636225032) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459918) (lf 107215269642304) (lf 1153052355081388092) (lf 999903581552459918)) (node (lf 69823216705583) (lf 113258154016808) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990885) (lf 116009483239460) (lf 1990885) (lf 1990885)) (node (lf 70927023808577) (lf 747678906030800916) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 102816082649227) (lf 900815587817930776) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893181639) (lf 1116988373421981742) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 1004407182856798264) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506479) (lf 8560145024297365651492) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1220741) (lf 3424633) (lf 1071950177185005610) (lf 1220741)) (node (lf 131954281685166) (lf 1008893184392364062) (lf 131954281685166) (lf 131954281685166)) (node (lf 7583965257) (lf 954868682440998976) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991998988336) (lf 9002758780282980319240) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5436219407) (lf 123156241842216) (lf 1153019369732309042) (lf 5436219407)) (node (lf 66524816023577) (lf 837765192095219752) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 1117024657305698416) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 6789140487533087719438) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 417827) (lf 1080977173353726030) (lf 1153051255569743952) (lf 417827)) (node (lf 105015642808479) (lf 7822239238048180518958) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852597349) (lf 122606687060006) (lf 7852597349) (lf 7852597349)) (node (lf 141303956119745) (lf 9445795896623801139220) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 7315365925) (lf 100063880069144) (lf 7315365925) (lf 7315365925)) (node (lf 99135754527527676485877768) (lf 8265060179407863906358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 130856044576828) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 6789167522324991524902) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 9003056036550084984874) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 7822239229252087496734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406036) (lf 918844283468480584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731804336) (lf 8560081958509419560968) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1220741) (lf 878307492667850806) (lf 1153022668267192376) (lf 1220741)) (node (lf 94905178124558541550600218) (lf 100063880069160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 74773166686216) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 8707628892800135020558) (lf 2056315) (lf 2056315))) (node (node (lf 100617059360903) (lf 136352529105016) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575997) (lf 8265006131814288850990) (lf 8657575997) (lf 8657575997)) (node (lf 16443547845) (lf 950367284923760682) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023))) (node (node (lf 61027123585063) (lf 1080969471201902616) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 100064014860342) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 129757338239056) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3375445) (lf 828753594928267302) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1269899) (lf 116559171977240) (lf 882802288551755824) (lf 1269899)) (node (lf 1499191) (lf 8855301933377975222302) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 8265069198701746569292) (lf 1827015) (lf 1827015)) (node (lf 13724936101522781798484) (lf 882780298319200264) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 1116999922454822970) (lf 1044942872669356092) (lf 1269907)) (node (lf 8389107771) (lf 105561572507688) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 122605076611086) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 78070694772750) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338833174537) (lf 95660598951960) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 8855364992568851546158) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 950367285326413872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 7010591500505180471332) (lf 3309861) (lf 3309861))) (node (node (lf 105015105904807) (lf 1117004865827602456) (lf 105015105904807) (lf 105015105904807)) (node (lf 15906611405) (lf 9150593969139103825978) (lf 15906611405) (lf 15906611405)) (node (lf 110621361574202983892762670) (lf 7231763262812585050120) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3490145) (lf 1044926379995037734) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3309923) (lf 9003074048749571244070) (lf 155655)) (node (lf 131403384971407) (lf 1080977167783411736) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 1080966173606936634) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 6493920521460625080328) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13624270987) (lf 131954482479128) (lf 1098975073886765104) (lf 13624270987)) (node (lf 65424767508519) (lf 8265042151815214858270) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023575) (lf 9150539935839179931724) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 1098953083654209544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550660251) (lf 927847087293972544) (lf 129749620490300) (lf 12550660251)) (node (lf 35738356244511) (lf 109959484866600) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564942040) (lf 950352989795991572) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 115457138711704186634616894) (lf 1152999578522845198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727649128485) (lf 112155286634520) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 8855392014166615818286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1062965522348212272) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260711) (lf 9002839860469435924516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 828755795293700138) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 136347764326424) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192783) (lf 918839885421969472) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084202545) (lf 9002749773083725561864) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 113811198828687) (lf 954870333990141982) (lf 8781713125362212110384) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 8855446048566051340318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 1008922873085821012) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 1152996279988125704) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6509813785) (lf 927853686511222860) (lf 8707908142365311565886) (lf 6509813785)) (node (lf 69823216607263) (lf 1117015860944044072) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892547) (lf 1071972720797663268) (lf 1892547) (lf 1892547)) (node (lf 70926889590881) (lf 792714902304587796) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1053944578863022218) (lf 1080959575597105176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503777927) (lf 8855274924974350483510) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 1071972722139840568) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522871) (lf 1044925280483409956) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 8707718980185845383210) (lf 13221798021)) (node (lf 11289668611578869858322) (lf 6715398556030482104350) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990867) (lf 1008911878103760960) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 7010528434717234380808) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1225023082331226120) (lf 10939760680) (lf 1062950674377441336) (lf 1225023082331226120)) (node (lf 11511308769138242289688) (lf 1080959575597105192) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1728715) (lf 1004392885984198664) (lf 1728715) (lf 1728715)) (node (lf 136905641107641) (lf 8707601871202370748430) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 9445795942803289505896) (lf 1351717)) (node (lf 860289795624386718) (lf 819750798149206062) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315693605) (lf 1071979318001647654) (lf 7315693605) (lf 7315693605)) (node (lf 141303352131776) (lf 7010510435711887654948) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 61026184060971) (lf 954865381221548056) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 8855392018564662329398) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 140751649374268) (lf 15772246187) (lf 15772246187)) (node (lf 3408201) (lf 9445498668943998795814) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899151881) (lf 10939072536) (lf 9003083058147849257002) (lf 4899151881)) (node (lf 16443138213) (lf 7379535385880762466334) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 927851482857455688) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 801715505831755784) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 9003074058645175894072) (lf 12282159251)) (node (lf 138001528610987) (lf 1008908577555300392) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 1153044109281198088) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 792711605111881742) (lf 16846315707) (lf 16846315707))) (node (node (lf 1035927981531652258) (lf 837756396002066456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115691389105) (lf 7822320302841473335342) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944167) (lf 1062965521945559082) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 6789194542823244169252) (lf 3490065) (lf 3490065))) (node (node (lf 91277957943850287122137102) (lf 927851479636181016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 864793391358541882) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302001868) (lf 1071986468652433516) (lf 131957302001868) (lf 131957302001868)) (node (lf 3539285) (lf 9445561719338782097446) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 7010555475006696325162) (lf 1138821)) (node (lf 131404458745999) (lf 1008922871206674456) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998051014) (lf 7527172407557188288576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080995317913600174) (lf 6125057697579801018376) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1679493) (lf 13087244312) (lf 9002866888664269963312) (lf 1679493)) (node (lf 93696104730989123407757334) (lf 900806795349000222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1008918475039309900) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 8560145008904202862600) (lf 8523817079) (lf 8523817079))) (node (node (lf 1810581) (lf 1008911880586788928) (lf 1062977062656868412) (lf 1810581)) (node (lf 35738356146207) (lf 1080976068271767592) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 950356289404665892) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 8781695092272004923406) (lf 2105473) (lf 2105473))) (node (node (lf 31339370061833) (lf 131948911853592) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 8855446057362144362542) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751456828358694338600) (lf 1153044111965552688) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260715) (lf 90165322678308) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 9002839863767970807850) (lf 2483200005)) (node (lf 7583703081) (lf 819741997224230942) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 8855365002464456196160) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 6789149491433807593480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927837191354310794) (lf 107212987924510) (lf 9445831940813982957616) (lf 927837191354310794)) (node (lf 35737953558553) (lf 9150666011339979096094) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 116556689277012) (lf 680011) (lf 680011)) (node (lf 113643749955258445950812216) (lf 8781713103371979554824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 532505) (lf 1080976073842098252) (lf 9003056050843736145988) (lf 532505)) (node (lf 106115691405471) (lf 131949717749800) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925283) (lf 1153037514090479652) (lf 1925283) (lf 1925283)) (node (lf 70926889394241) (lf 828743699323617300) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 7315267627) (lf 837769590141796376) (lf 7315267627) (lf 7315267627)) (node (lf 57729796874309) (lf 8855301946572114755638) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 122608297689148) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 8707908128071660404772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 8707746001783609655338) (lf 9597689991)) (node (lf 12550856883) (lf 8264925058224903012382) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 1116998269026631744) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 8707628889501600137224) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013756563) (lf 954870335063883822) (lf 855785089639366712) (lf 12013756563)) (node (lf 16711688377) (lf 837769590141796392) (lf 16711688377) (lf 16711688377)) (node (lf 1663131) (lf 1004399483054063624) (lf 1663131) (lf 1663131)) (node (lf 136904835801273) (lf 8707610878401625505806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125355399856260) (lf 1117015865977405536) (lf 9445831973799331790956) (lf 125355399856260)) (node (lf 4362592317) (lf 7600896323561772761134) (lf 4362592317) (lf 4362592317)) (node (lf 15906709733) (lf 950357389318963242) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 8781397866791225835556) (lf 3187075) (lf 3187075))) (node (node (lf 34637770743847) (lf 102262903357464) (lf 34637770743847) (lf 34637770743847)) (node (lf 1044945627757707400) (lf 1008906380411404342) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 1044957721847988286) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391821) (lf 792724799251415078) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109960357789828) (lf 107214597963800) (lf 828759092486406192) (lf 109960357789828)) (node (lf 16443187349) (lf 837756400431480862) (lf 16443187349) (lf 16443187349)) (node (lf 1827033) (lf 1008916276016054344) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 828737103596027912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893641) (lf 107214598553654) (lf 104458973855804) (lf 1677893641)) (node (lf 1126004372998078634) (lf 918839882200645672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 950352989393338382) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 828740402130911246) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26940786663461) (lf 927828389891653656) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624272048) (lf 900815591442022446) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577798375) (lf 1098994318964588586) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 792723699739787300) (lf 3277077) (lf 3277077))) (node (node (lf 131403519221931) (lf 1117002666804314136) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249124504285802504266) (lf 8855337977568157040698) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856700463) (lf 1153051261945249900) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473751) (lf 1044926379994873894) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 8707655929791062081578) (lf 1138823)) (node (lf 8781505959783715651726) (lf 116556688949272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 8855337980866691924032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 6789140484234552836104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301854223) (lf 107212987236382) (lf 9445615768031868780592) (lf 5301854223)) (node (lf 135802505339063) (lf 918821193724297246) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 112158642765900) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 8560172030501967134728) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014032031887) (lf 1116999922857476160) (lf 1071986461069115452) (lf 105014032031887)) (node (lf 34638576148511) (lf 1008919572671741992) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 116009483075620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023841345) (lf 6272631656766815633428) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1400875) (lf 819750793317302296) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 9150666020136072118318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 1153044112099770418) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506477) (lf 1098968476816998436) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 93463857561642) (lf 10000343173)) (node (lf 7583703081) (lf 918821190502776862) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 8265096213702441074752) (lf 7583965261) (lf 7583965261)) (node (lf 70926084153425) (lf 8560036922513145774088) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5435940873) (lf 109962102112296) (lf 1062947375842558002) (lf 5435940873)) (node (lf 66524279136281) (lf 1116979577463177246) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 1117015861212676192) (lf 1827037) (lf 1827037)) (node (lf 136905775554793) (lf 6125057700878335901710) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 303139) (lf 954876383787122766) (lf 1071984262045827152) (lf 303139)) (node (lf 105015911309487) (lf 8456732712) (lf 105015911309487) (lf 105015911309487)) (node (lf 8929278100447367282850) (lf 1004399485067329574) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926084087873) (lf 1044916484390223892) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 4094042149) (lf 1008906378532012056) (lf 4094042149) (lf 4094042149)) (node (lf 57729796874249) (lf 8855337975369133785142) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 127558314950716) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 9003074047650059616292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 1153014971685797930) (lf 10134610055)) (node (lf 16308986035) (lf 783713205037154334) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 8265060189303468556360) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 792708305234821128) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243039678052057092) (lf 95668451377198) (lf 9445615772429915291704) (lf 1243039678052057092)) (node (lf 34638710399019) (lf 954863182198259752) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 1004407179635572744) (lf 6510321749) (lf 6510321749)) (node (lf 9187586568371679461560) (lf 765690006005432334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811084653856798556166) (lf 123158389571680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575929) (lf 9150422825756193669166) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 122606955495466) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 765702100633337892) (lf 3318163) (lf 3318163))) (node (node (lf 61027123585067) (lf 927847081589604376) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 1080963974583681078) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623630630988) (lf 116011630723140) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440975) (lf 9445525690541763067942) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13422895236) (lf 109964249595928) (lf 8560118009296671146032) (lf 13422895236)) (node (lf 134152768077972) (lf 7600923336363444011038) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728711) (lf 1117002667073142856) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 9002839845076273135624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1098982770468175932) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1080969471201902632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 116008006680590) (lf 1843423) (lf 1843423)) (node (lf 70926889361469) (lf 9445561706144642564110) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 31339370061863) (lf 1116979577059786776) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441873584) (lf 918829989817319470) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911015) (lf 116010288382000) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 9002803831672416895012) (lf 3178789) (lf 3178789))) (node (node (lf 105015240155279) (lf 954875276826345496) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480331) (lf 8855364999165921312826) (lf 15906480331) (lf 15906480331)) (node (lf 110620845065368920025317422) (lf 6124958618387998687240) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408225) (lf 1153012772662378534) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 8707664936990316838954) (lf 1204363)) (node (lf 4362477615) (lf 123153758814232) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 7600977398250670227520) (lf 5436465229) (lf 5436465229)) (node (lf 70926084202601) (lf 738665111048454152) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 113810124955787) (lf 878307491057238046) (lf 1153018270220681264) (lf 113810124955787)) (node (lf 7010591510958326464662) (lf 927828392979054622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1008919574685155406) (lf 15101272277) (lf 15101272277)) (node (lf 1117028513516142774) (lf 1044909887320621064) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 999903581552427150) (lf 918844288233209928) (lf 1153055653616320572) (lf 999903581552427150)) (node (lf 69823216705567) (lf 1080980466318344232) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 122606553006116) (lf 1876163) (lf 1876163)) (node (lf 70927023743073) (lf 6494019607249497178132) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 129205167055019) (lf 918829986595848216) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503794375) (lf 1116988373556199470) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899593) (lf 1044951124375568440) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162419) (lf 8707718976887310499876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1351813) (lf 3449251) (lf 1098971775351881770) (lf 1351813)) (node (lf 16107577518) (lf 1080950779504033822) (lf 16107577518) (lf 16107577518)) (node (lf 7584096337) (lf 954868682575216704) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 9445480638052814864392) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 401417) (lf 123158389325864) (lf 855785088431390776) (lf 401417)) (node (lf 66524279021593) (lf 864786790262095912) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 1117024657439916144) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 738668408241160206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351843) (lf 1117005970372755534) (lf 1153052355081388112) (lf 1351843)) (node (lf 864796144299327662) (lf 8264961095818015064110) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7047258181) (lf 1004407181648838694) (lf 7047258181) (lf 7047258181)) (node (lf 141303419248833) (lf 6272640672762163413028) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351139265865973802) (lf 100064014286872) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 99135754527527676485861384) (lf 8855355989767643299894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 130856849883196) (lf 16846282987) (lf 16846282987)) (node (lf 3260741) (lf 765703200144965670) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 9445777894319919530026) (lf 13356032135)) (node (lf 12416606373) (lf 8264961087021922041886) (lf 12416606373) (lf 12416606373)) (node (lf 9002984002601856041108) (lf 918844283602698312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011597586608) (lf 8707655911099364409352) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295408773) (lf 918841538581725238) (lf 8707908139066776682552) (lf 14295408773)) (node (lf 105015911276715) (lf 100064014286888) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 122604673957896) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 8781415869095107444750) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875364007) (lf 13087260796) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 9150449847353957941294) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 116009885892650) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 8707628904894762926116) (lf 3514795) (lf 3514795))) (node (node (lf 61026049777679) (lf 1116998268757737496) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 7527136375461634375738) (lf 15772278987) (lf 15772278987)) (node (lf 131957302051044) (lf 140752454680656) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391829) (lf 828753596270444582) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1400971) (lf 116561319460888) (lf 96762392444976) (lf 1400971)) (node (lf 34638441930803) (lf 9150449838557864919070) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023647) (lf 8855365009061525962828) (lf 2023647) (lf 2023647)) (node (lf 13724936103172250566740) (lf 74772159889416) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1269899) (lf 102265521143866) (lf 1062957271447273532) (lf 1269899)) (node (lf 8389140541) (lf 918844280247222312) (lf 8389140541) (lf 8389140541)) (node (lf 8657838161) (lf 1044957718626762766) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658288700) (lf 1044913185855340558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57728185999399) (lf 100059182333976) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 9150512897748741242926) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 116010288545840) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 828752496758816804) (lf 3326245) (lf 3326245))) (node (node (lf 96218744414351) (lf 112158508154904) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 1008908579434659898) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090831) (lf 639585919246123016) (lf 132507192090831) (lf 132507192090831)) (node (lf 3514795) (lf 1062940778772955174) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548883) (lf 3342691) (lf 9445795906519405789222) (lf 548883)) (node (lf 105015105872015) (lf 1117005965339246616) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 1116994970491748410) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796814) (lf 666607515668217864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476885643) (lf 136350381572120) (lf 1153018270220517424) (lf 11476885643)) (node (lf 34638307680295) (lf 8855337962174994251806) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 954875279644983372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114405) (lf 1152996279987961864) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 130849266335804) (lf 12550627475)) (node (lf 69823350956091) (lf 109959619084328) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668572) (lf 1004393987374891044) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186097745982) (lf 1098956382189256718) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31338833158153) (lf 113254932480024) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 9150539919346505515054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820872) (lf 1062972119417978928) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 9445561718239270469668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8560118005998136262698) (lf 1089541)) (node (lf 7583703087) (lf 136347898544152) (lf 7583703087) (lf 7583703087)) (node (lf 6510223439) (lf 918839885556187200) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 9445471630853560107016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 783713206178758790) (lf 1008913529518686238) (lf 9003074054247129382960) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 9150593953745941037086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1008922873220038740) (lf 16711885001) (lf 16711885001)) (node (lf 70926621024313) (lf 8707908112678497615880) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 532511) (lf 954875282128011340) (lf 9003056047545201262654) (lf 532511)) (node (lf 96111964126363120197550110) (lf 123153624596520) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892515) (lf 1071979317867429924) (lf 1892515) (lf 1892515)) (node (lf 70926889590849) (lf 7010555462912068419604) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 837769594705231926) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1071979319209607224) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211577) (lf 1062939679261327396) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3375485) (lf 9002866885365735079978) (lf 1105927)) (node (lf 11289920815357227327522) (lf 6862972508620426952734) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728659) (lf 9150666030031676768320) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 7231889363602151653384) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 900827139535339566) (lf 1071957873766400056) (lf 3422724115)) (node (lf 12953526455) (lf 1116988373152940072) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 1004393985495842824) (lf 2056403) (lf 2056403)) (node (lf 141303956185305) (lf 8781388847497343172622) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2751766533) (lf 116561319805012) (lf 9003083092232709718120) (lf 2751766533)) (node (lf 1581121) (lf 7084387489496965791790) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1153044111294464038) (lf 7852564549) (lf 7852564549)) (node (lf 1157561459784024256) (lf 747687703466000420) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 26941189316623) (lf 1008908577555300376) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 954863185017077814) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 140746079068220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424585) (lf 6789194543922755797030) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899282953) (lf 13086556184) (lf 9445831937515448074282) (lf 4899282953)) (node (lf 16443138197) (lf 7600896314765679738910) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 8855392028460266979400) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 1080963977066709046) (lf 9445795916415010439224) (lf 10671546503)) (node (lf 102816351084699) (lf 1116994970222805032) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 950349690858405902) (lf 14832804045) (lf 14832804045)) (node (lf 16846250171) (lf 8560081961807954444302) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035923583015338118) (lf 864777994168942616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744825) (lf 8855337970971087274030) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 1062972119015325738) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 792723698397610020) (lf 3522833) (lf 3522833))) (node (node (lf 97318524510375) (lf 954873077803057176) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 864793391492759610) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1099008065611399276) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 855775192826740774) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 7231916403891613597738) (lf 1204357)) (node (lf 7010555477762724118670) (lf 1080980466318344216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999912930287337614) (lf 7600959383852160712768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1080995317645164718) (lf 6272631650169745866760) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13691338884) (lf 10939777048) (lf 882802289357127728) (lf 13691338884)) (node (lf 105015777091763) (lf 7822338308443889827870) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 1008918475173527628) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 8707718961494147710984) (lf 8121147447) (lf 8121147447))) (node (node (lf 14765211796) (lf 1008913531800387648) (lf 1071984262045827132) (lf 14765211796)) (node (lf 69823350956079) (lf 1117004865827602472) (lf 69823350956079) (lf 69823350956079)) (node (lf 876647) (lf 1004399484933111844) (lf 876647) (lf 876647)) (node (lf 70927023841401) (lf 9003056021156922195982) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 57728186064937) (lf 136347495235608) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172896167502018) (lf 9150593962542034059310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751488355205487591464) (lf 122607492366386) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326251) (lf 1044925280483246116) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 9445561721537805353002) (lf 4630683653)) (node (lf 532529) (lf 837756396002148382) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 9150512907644345892928) (lf 5436448841) (lf 5436448841)) (node (lf 70926084186193) (lf 747672308961034248) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 927837191354310790) (lf 107212987940894) (lf 828760191998033970) (lf 927837191354310790)) (node (lf 66524816023607) (lf 1080950780309930014) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 9150666047623862812768) (lf 1007691) (lf 1007691)) (node (lf 113643749955258445145505848) (lf 9003074032256896827400) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 794649) (lf 1117004870861127756) (lf 9445795923012080205892) (lf 794649)) (node (lf 106115691372719) (lf 131949851967528) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990851) (lf 1153044111160246308) (lf 1990851) (lf 1990851)) (node (lf 70926621089889) (lf 8707691946493453205524) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 4093992997) (lf 864791188308672536) (lf 4093992997) (lf 4093992997)) (node (lf 44535120437257) (lf 9150449851752004452406) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 14160625724) (lf 7449976939) (lf 7449976939)) (node (lf 3244351) (lf 8781695104366632828964) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 1044928579018293290) (lf 10134560903)) (node (lf 12282388627) (lf 8855220868584682405918) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 1116998269160849472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347121) (lf 9002776794681489833992) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 8560145035292481929272) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 864791188308672552) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056347) (lf 1004403881100640264) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360920) (lf 8781397854696597929998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30239724216359) (lf 123156242071648) (lf 30239724216359) (lf 30239724216359)) (node (lf 70922862583869) (lf 7822257252446690033710) (lf 70922862583869) (lf 70922862583869)) (node (lf 16443580645) (lf 950360687853895722) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 9445480653445977653284) (lf 3219847) (lf 3219847))) (node (node (lf 25841409253391) (lf 102263037575192) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 1008906380545622070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389533805) (lf 1062972120357503038) (lf 8389533805) (lf 8389533805)) (node (lf 3457357) (lf 8560081975002093977638) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109960357789828) (lf 107214866432024) (lf 7010591507102250238000) (lf 109960357789828)) (node (lf 16443023509) (lf 837756400565698590) (lf 16443023509) (lf 16443023509)) (node (lf 1777863) (lf 1008916276150272072) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 864793393975787578) (lf 1044939574134423612) (lf 3825410069)) (node (lf 1126004372998078618) (lf 927847081589604392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 1004396184921784334) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 8560117990604973473806) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338833174565) (lf 954849988058529816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 7600977388355065577518) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 1153037514493132842) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 8560081973902582349860) (lf 3293461) (lf 3293461))) (node (node (lf 105015240155303) (lf 109959484866584) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153092) (lf 900822188511789114) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61029808201775) (lf 1153052361456877678) (lf 61029808201775) (lf 61029808201775)) (node (lf 3391835) (lf 1062940778772791334) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 8781442906086034505770) (lf 1204359)) (node (lf 8781505959783715618958) (lf 1080987063388209176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523156041) (lf 9150485886046581620800) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084202605) (lf 738665109706276872) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5301985295) (lf 819744752982736926) (lf 1044931877553176624) (lf 5301985295)) (node (lf 101717107859607) (lf 918821193858514974) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 8265096221399022469198) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 8707745983091911983112) (lf 16712130743) (lf 16712130743))) (node (node (lf 999886538786652302) (lf 105564056027200) (lf 1099008059235991612) (lf 999886538786652302)) (node (lf 69823216705591) (lf 1080977167783411752) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 122606552842276) (lf 1892581) (lf 1892581)) (node (lf 70927023808625) (lf 6493992585651732906004) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 3959808043) (lf 837765192095219736) (lf 3959808043) (lf 3959808043)) (node (lf 8412670172895966150788) (lf 1080959576402952238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 116010825252920) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359023) (lf 1153011673150750756) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 1044928579018129450) (lf 11074084997)) (node (lf 132504104607919) (lf 927828389891735582) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 8855392024062220468288) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084153393) (lf 8707610875103090622472) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 401423) (lf 109964249595944) (lf 1153019369732145202) (lf 401423)) (node (lf 35737953443865) (lf 86869875327006) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 1117015861346893920) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 6272631653468280750094) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 319523) (lf 1008919577168183374) (lf 1153049056546455632) (lf 319523)) (node (lf 105015911309471) (lf 6863008546213539004462) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 141303956250849) (lf 1062930883168141332) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 7315267621) (lf 1080963973643681816) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527527676485877828) (lf 900819989488533558) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 129756532932668) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 9445795905419894161444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 8707908131370195288106) (lf 11208351879)) (node (lf 16308920467) (lf 6863008537417445982238) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406084) (lf 8855355999663247949896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 7231916385199915925512) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1243039678253408260) (lf 107214061666350) (lf 1044936275599687736) (lf 1243039678253408260)) (node (lf 33539064487979) (lf 1080963973643681832) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 74772361379848) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302006923448) (lf 765690007347609614) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88859811120682653817520134) (lf 1117024659922944112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862567481) (lf 837765196524503086) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 950363986388828202) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 61026049810447) (lf 954868679756480536) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 1116992771468492854) (lf 13893214411) (lf 13893214411)) (node (lf 132507057873101) (lf 127557509644368) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457359) (lf 801731997163995174) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885804043) (lf 112163272884248) (lf 8707691961886615994416) (lf 2885804043)) (node (lf 134152365310100) (lf 7822284265248361283614) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023635) (lf 1117002667207360584) (lf 2023635) (lf 2023635)) (node (lf 13724936103172250681444) (lf 9445561702846107680776) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 1153025966801928252) (lf 3959676955)) (node (lf 4362575931) (lf 1116998268757737512) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 122605076447246) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 855761998687207438) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26940786663433) (lf 86869740339224) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 918829989951537198) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 122607358148656) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 9445525689442251440164) (lf 3195173) (lf 3195173))) (node (node (lf 131404458762415) (lf 1008918473160097816) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738501) (lf 927843786141843514) (lf 14832738501) (lf 14832738501)) (node (lf 110621361578709332567638062) (lf 6789041405042750504968) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3440993) (lf 8560145025396877279270) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 828755793951522858) (lf 1335435)) (node (lf 401455) (lf 1117024657037197336) (lf 401455) (lf 401455)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 8560027915313891016712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 8707908134668730171440) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 927828393113272350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 113258154393678) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 1062924286098538504) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 1080973874818842696) (lf 882809985938522174) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 1117009263874179112) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 1044957720103157796) (lf 1876131) (lf 1876131)) (node (lf 70927023743041) (lf 6789167512429386874900) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 837765199679471754) (lf 927837185984806936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13490512007) (lf 95665968349230) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803273) (lf 1044957721445335096) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195187) (lf 9445588739837034741796) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1613957) (lf 3473785) (lf 1153014971685634090) (lf 1613957)) (node (lf 131954281685166) (lf 1116979577059868702) (lf 131954281685166) (lf 131954281685166)) (node (lf 696403) (lf 8855446067257749012544) (lf 696403) (lf 696403)) (node (lf 111225898279994892218925104) (lf 6494019600652427411464) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 663561) (lf 131954482479144) (lf 882806686598266936) (lf 663561)) (node (lf 11511056563710617518104) (lf 900815587817930792) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827019) (lf 131949852065904) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 7010501416418004992014) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1368227) (lf 113258019799107) (lf 1153055653616320592) (lf 1368227)) (node (lf 864796144299327646) (lf 8855256906177794457646) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258149) (lf 1044957720237375526) (lf 7047258149) (lf 7047258149)) (node (lf 141303889133792) (lf 6494001601647080685604) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1433647) (lf 864793387331960856) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8265069186607118663734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 134154579509308) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 8560054953404329705510) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 8781713122063677227050) (lf 7305658333200028598407)) (node (lf 12416606357) (lf 8855256897381701435422) (lf 12416606357) (lf 12416606357)) (node (lf 9003002017000365523092) (lf 8265069196502723313736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255348851) (lf 9002803816279254106120) (lf 8255348851) (lf 8255348851))) (node (node (lf 1745045) (lf 927848737836482614) (lf 9003056044246666379320) (lf 1745045)) (node (lf 105015911276699) (lf 864793387331960872) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 1044957718224109576) (lf 8389369933) (lf 8389369933)) (node (lf 8389615731) (lf 9002776797980024717326) (lf 8389615731) (lf 8389615731))) (node (node (lf 127005338427527) (lf 86864103194648) (lf 127005338427527) (lf 127005338427527)) (node (lf 8657575993) (lf 864786794288775214) (lf 8657575993) (lf 8657575993)) (node (lf 15369543845) (lf 122606955659306) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 8781415881189735350308) (lf 3547567) (lf 3547567))) (node (node (lf 61027123585039) (lf 105561438289944) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893197963) (lf 7822284280641524072506) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152652) (lf 1062977069569114216) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424597) (lf 8560118003799113007142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1663115) (lf 123156241842200) (lf 1044931877553012784) (lf 1663115)) (node (lf 31339772796967) (lf 864777998195752990) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 927853681746493516) (lf 1826967) (lf 1826967)) (node (lf 136905641320661) (lf 1044909887320457224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1532059) (lf 900825489529700416) (lf 1071964470836232252) (lf 1532059)) (node (lf 1564735) (lf 954873077803057192) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 1062972117136277518) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672121417788) (lf 1062927584633257998) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241161) (lf 102258474024984) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 927837189072076846) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 122607358312496) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 8560118002699601379364) (lf 3162407) (lf 3162407))) (node (node (lf 131403384971431) (lf 112158642372632) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 1008908579568877626) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 8559928836122088685576) (lf 132507192090799) (lf 132507192090799)) (node (lf 3162467) (lf 8707908129171172032550) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 6789194546121779052586) (lf 77978150488493595035746308)) (node (lf 131404458746023) (lf 113258019799064) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 1116994970625966138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796782) (lf 666607517010395144) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13624500363) (lf 136352529055768) (lf 7231979457584931782704) (lf 13624500363)) (node (lf 34638307581975) (lf 9150485867354883948574) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8855446073854818779212) (lf 1777753) (lf 1777753)) (node (lf 16712114389) (lf 7231979435594699227144) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627467) (lf 954868685058244672) (lf 134148203872316) (lf 12550627467)) (node (lf 35738356211743) (lf 954875276826345512) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668568) (lf 950352990869733412) (lf 140752589668568) (lf 140752589668568)) (node (lf 115457138711701987074490430) (lf 1152999578523009038) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57728185999397) (lf 116553870016536) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 954858786836348974) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820840) (lf 1071972721602969648) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195179) (lf 855774093315112996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8707691958588081111082) (lf 2483101701)) (node (lf 4362477609) (lf 8456732696) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 7822347334334842257472) (lf 7583965263) (lf 7583965263)) (node (lf 70926084186217) (lf 6272640657369000624136) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 927828394254614662) (lf 1080971123556745246) (lf 9445795912016963928112) (lf 927828394254614662)) (node (lf 1515577) (lf 1008893186271871006) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1080980467258097748) (lf 761931) (lf 761931)) (node (lf 113643749955258445950943320) (lf 8781695088973470040072) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 794655) (lf 954875284275494988) (lf 9003074061943710777406) (lf 794655)) (node (lf 106115691405495) (lf 123153758814248) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 1098994318561935396) (lf 1990891) (lf 1990891)) (node (lf 70926889525345) (lf 792714903646765076) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 3288686629) (lf 95665833492504) (lf 3288686629) (lf 3288686629)) (node (lf 44535120453701) (lf 7600923349557583544374) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465800) (lf 1153044112502423608) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277113) (lf 1071946878650286116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 882798990822244394) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 7084333437505344225310) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 1080969472007602240) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 765686708812726280) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 918841538044854318) (lf 1098979471933276216) (lf 10134659219)) (node (lf 16711622839) (lf 95665833492520) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 950352988990685192) (lf 1728667) (lf 1728667)) (node (lf 141303956185273) (lf 9445471634152094990350) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10773348921001831055364) (lf 1080987066810892384) (lf 9445804950002544263272) (lf 10773348921001831055364)) (node (lf 35738356260921) (lf 7379535394676855488558) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564517) (lf 950356289807319082) (lf 7852564517) (lf 7852564517)) (node (lf 1157561459784024256) (lf 8560036937906308562980) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 61026184060967) (lf 1080966172666970136) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258756) (lf 8855446061760190873654) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 140752454680636) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 792724797909237798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 95668450738200) (lf 801737494722134064) (lf 40134926082057)) (node (lf 12416491669) (lf 8264979101420431556638) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038938879508502) (lf 954873080621727816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 828737102253850632) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 1080971125167358006) (lf 9445831945212029468728) (lf 12282224791)) (node (lf 138001260109995) (lf 102263037575208) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 1004392886386851854) (lf 1810645) (lf 1810645)) (node (lf 138004951548090) (lf 8781451897892126474254) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1035927981061849222) (lf 900806791724777496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744817) (lf 9150485876150976970798) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 1071972721200316458) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 7010555471708161441828) (lf 3178773) (lf 3178773))) (node (node (lf 105015240155307) (lf 1008916274136809496) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249052440094493458500) (lf 7600959380553625829434) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826572574799) (lf 1099008066416705644) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408215) (lf 882796790993616934) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 792726998274670634) (lf 1335429)) (node (lf 8781505959783715651750) (lf 1117009263874179096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998050958) (lf 7822320312737077985344) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1076488969238724782) (lf 6493992579054663139336) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1171471) (lf 13087260696) (lf 8560172052492199690288) (lf 1171471)) (node (lf 101717107957927) (lf 8855355976573503766558) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 9150666036628746534988) (lf 5973385241) (lf 5973385241)) (node (lf 8523800631) (lf 9002866866674037407752) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 1080969474624847936) (lf 1099005860212703292) (lf 1302559)) (node (lf 69823350956063) (lf 112158508154920) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 950360687451242532) (lf 942183) (lf 942183)) (node (lf 70927023841393) (lf 9003074035555431710734) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 57727649128457) (lf 8321826840) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 1008901982364893230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205353373736) (lf 1062965522482430002) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375405) (lf 1062939679261163556) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 855777391849996330) (lf 4630814725)) (node (lf 7583834161) (lf 864777994169024542) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 927847084676726848) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186161) (lf 7010510420318724866056) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122889) (lf 100066497314856) (lf 8707691962986127622194) (lf 122889)) (node (lf 31339772715033) (lf 1080950780444147742) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 1080987064193646688) (lf 614427) (lf 614427)) (node (lf 113643749955257345633878072) (lf 9445795890026731372552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6510092313) (lf 112163273277516) (lf 9445831951809099235396) (lf 6510092313)) (node (lf 106115691372703) (lf 136347764326440) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990819) (lf 950352991003951142) (lf 1990819) (lf 1990819)) (node (lf 70926621089857) (lf 855765297222090772) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 7315218469) (lf 927841584031383576) (lf 7315218469) (lf 7315218469)) (node (lf 57730333745221) (lf 864791192335286326) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 14965932092) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 9445777891021384646692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 1062942977796210730) (lf 11208302727)) (node (lf 16308953267) (lf 9150368773764572102686) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 105561572999232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314353) (lf 9445498652451324379144) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 8707718987882426777656) (lf 1220629)) (node (lf 1531963) (lf 900819985864507432) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 116007604027400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360888) (lf 6494019603950962294798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88858040197222780681601030) (lf 123158389555296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592313) (lf 8264979110216524578862) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 1004403883382341674) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619))) (node (node (lf 61026049810471) (lf 900825483422728216) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258696) (lf 9150666024534118629430) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584194637) (lf 1071979319612260414) (lf 7584194637) (lf 7584194637)) (node (lf 3490125) (lf 8707655927592038826022) (lf 3490125) (lf 3490125)))) (node (node (node (lf 109960357789828) (lf 105564055535640) (lf 7231952435987167510576) (lf 109960357789828)) (node (lf 101167016476820) (lf 7379562407478526738462) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023641) (lf 9150666034429723279432) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 8707691939896383438856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825410057) (lf 878307492936286266) (lf 1062953972912341052) (lf 3825410057)) (node (lf 1126004372998013082) (lf 954868679756480552) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1040479) (lf 950360685974847502) (lf 1040479) (lf 1040479)) (node (lf 70926889558077) (lf 8707691943194918322190) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 22542605918217) (lf 1008893184392282136) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922744) (lf 8265060175009817395246) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 1153044111562899498) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 8707655926492527198244) (lf 3490073) (lf 3490073))) (node (node (lf 97318524477583) (lf 109959619084312) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504260) (lf 7822338323837052616762) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826438094895) (lf 1153055659991761012) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 1071947978161750054) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 9002803834970951778346) (lf 1335431)) (node (lf 8781505959233624260750) (lf 1117015860944044056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 900825486912454720) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 7010501413119470108680) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863667727) (lf 878301993499017246) (lf 1062946276331094064) (lf 43433863667727)) (node (lf 135802102669479) (lf 8265069173412979130398) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 8855446074954330406990) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 8781532959386884407304) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459926) (lf 107215269625920) (lf 1153051255569743932) (lf 999903581552459926)) (node (lf 34638576082975) (lf 1117005965339246632) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 1004407181514620964) (lf 1925349) (lf 1925349)) (node (lf 70927023808609) (lf 738671706776043540) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 90068884532267569981440010) (lf 864786790262095896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 1080959576537169966) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803301) (lf 122607895019576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 855774094523088932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 1062942977796046890) (lf 13221568645)) (node (lf 12886352046) (lf 954849988058611742) (lf 12886352046) (lf 12886352046)) (node (lf 6510223433) (lf 9150539929242110165056) (lf 6510223433) (lf 6510223433)) (node (lf 62129454063665) (lf 8781397851398063046664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 663567) (lf 113262784528424) (lf 8707718984583891894322) (lf 663567)) (node (lf 66524816023593) (lf 819750793317302312) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 123153759043680) (lf 1810635) (lf 1810635)) (node (lf 141303956299961) (lf 6493992582353198022670) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 352291) (lf 1008919579315667022) (lf 1071986461069115472) (lf 352291)) (node (lf 105015911243935) (lf 7084369475098456277038) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315726437) (lf 116009617293350) (lf 7315726437) (lf 7315726437)) (node (lf 141303956250817) (lf 1153002877057728532) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 7315365937) (lf 1116992771199516696) (lf 7315365937) (lf 7315365937)) (node (lf 99135164195684672269221896) (lf 7822338321638029361206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 129757338239036) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 6494019617145101828134) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 8781695107665167712298) (lf 13355835527)) (node (lf 133603213631667) (lf 7084369466302363254814) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117540287063797563540) (lf 9150503904843137646664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837104) (lf 792708306576998408) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220755) (lf 107214061682734) (lf 1062950674377605176) (lf 1220755)) (node (lf 34638576115755) (lf 1116992771199516712) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 116007604191240) (lf 8389402717) (lf 8389402717)) (node (lf 9445854496202495295672) (lf 8560054940210190172174) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88859811120685952352403462) (lf 131954482577520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575921) (lf 837765196658720814) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 1004407181917274154) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 765702101975515172) (lf 3449251) (lf 3449251))) (node (node (lf 34637770711055) (lf 1008911876090232856) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1116992771602710582) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 129756532932688) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539279) (lf 8707664934791293583398) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1171595) (lf 113262784528408) (lf 855780690384879664) (lf 1171595)) (node (lf 134152767963284) (lf 8265006123018195828766) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728663) (lf 109959619510344) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 855758700152324104) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302683) (lf 1080966176089964602) (lf 107757508788284) (lf 1302683)) (node (lf 68723839311931) (lf 105561438289960) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826975) (lf 1004407180038225934) (lf 1826975) (lf 1826975)) (node (lf 68727329235005) (lf 882783596854083598) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 57727649128487) (lf 86869874556952) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 8265069182209072152622) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1004407182319927344) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 828752495416639524) (lf 3260709) (lf 3260709))) (node (node (lf 131403519221903) (lf 1080976068271767576) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 8855446063959214129210) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332299202606) (lf 639585917903945736) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473761) (lf 8707718977986822127654) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 7010591503803715354666) (lf 1597579)) (node (lf 7583703087) (lf 131949717749784) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 8265060184905422045248) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 8707601867903835865096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124955783) (lf 918841536971112478) (lf 8781695110963702595632) (lf 113810124955783)) (node (lf 9076653869361651925142) (lf 8265096195010743402526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 8855446078252865290324) (lf 16711885013) (lf 16711885013)) (node (lf 70926621122665) (lf 1071931485487497224) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 253977) (lf 109962102538312) (lf 8560172060188781084734) (lf 253977)) (node (lf 69823216672815) (lf 116556688949288) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 1062965521542905892) (lf 1925351) (lf 1925351)) (node (lf 70927023611969) (lf 765693304540315668) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1053944579064422562) (lf 954858784151683096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15503843527) (lf 7084387493895012302902) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063176) (lf 1062965522885083192) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227955) (lf 882795692287361060) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 855777393057972266) (lf 11074183301)) (node (lf 131954281685166) (lf 86869740421150) (lf 131954281685166) (lf 131954281685166)) (node (lf 1745107) (lf 9150593972437638709312) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 6789167505832317108232) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5436219401) (lf 136350381572136) (lf 101160438956088) (lf 5436219401)) (node (lf 11511308769138242404392) (lf 927837185984806952) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056415) (lf 136347898577016) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 738668409583337486) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1400995) (lf 113262784905294) (lf 8781713156148537688168) (lf 1400995)) (node (lf 864796144299262110) (lf 9150404811357684154414) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7852630117) (lf 1062965521677123622) (lf 7852630117) (lf 7852630117)) (node (lf 141303889133760) (lf 6789149506826970382372) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 26941189349415) (lf 900822184887795736) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 8855364996966898057270) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 134155384815676) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 8707628905994274553894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3539327) (lf 9003074050948594499626) (lf 1122313)) (node (lf 16443187379) (lf 819742002056183838) (lf 16443187379) (lf 16443187379)) (node (lf 729159) (lf 8855365006862502707272) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 9445525674049088651272) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 954870335600754742) (lf 9445777902016500924472) (lf 3691192343)) (node (lf 138001528610995) (lf 900822184887795752) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101305045) (lf 1062972116733624328) (lf 15101305045) (lf 15101305045)) (node (lf 8389615675) (lf 9445498655749859262478) (lf 8389615675) (lf 8389615675))) (node (node (lf 127005875298439) (lf 783713199668314136) (lf 127005875298439) (lf 127005875298439)) (node (lf 8657575985) (lf 864786794422992942) (lf 8657575985) (lf 8657575985)) (node (lf 9003074085041038983332) (lf 1044951123436044330) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375377) (lf 9002776810074652622884) (lf 3375377) (lf 3375377))) (node (node (lf 91276186993368266130636814) (lf 105561572507672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8634004080183119200394) (lf 8265006138411358617658) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957302051020) (lf 1071984269629177960) (lf 131957302051020) (lf 131957302051020)) (node (lf 3473749) (lf 8707691956389057855526) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10403045515) (lf 123158389325848) (lf 1062946276330930224) (lf 10403045515)) (node (lf 34638441930791) (lf 864777998329970718) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 8265096220299510841420) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 1062924286098374664) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671579283) (lf 900827140743299136) (lf 1153029265336860732) (lf 10671579283)) (node (lf 35738356244535) (lf 1008916274136809512) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564942040) (lf 1071979316391034894) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023726655) (lf 1071934784022216718) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 31339370061861) (lf 105557411561496) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 927837189206294574) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 1044951123838697520) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 8707691955289546227748) (lf 3211559) (lf 3211559))) (node (node (lf 105015105904783) (lf 954876376337989656) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806735) (lf 9150666026733141884986) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 6051198663690790535176) (lf 132507192058063) (lf 132507192058063)) (node (lf 3195235) (lf 8781695105466144456742) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p32759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f2367c6cf08de1b5a3aac8331015041e2d985da820b041c08280228ea716c474f4751820a0bb23a7c5570bb51d361bb839587ee0e523a5c3750a8a112c1c24003827646740018e570aae3a740db8e7a8e9321043cd46798eba1dc2069c67901a61d4c418467786ee0e5233ac5690b4117e602a81648b1705840b180130a3e069229fc8410ef90ea63a787808583144c3aa8804848716d42db84ce800f210c3c3400380060b0474481ed0276467429f8e070ab63a84001918f0aa20f2c33a87671cd63a6c35185350a2a19ec72383a91d2200b41ba813b02c6059402280551bf601d412185f91d120a6473180c50cbe001c33b858b0e91090e13c853f1c0e156c7508003231e15441e586750ece39ac74d86a30a6a0ea41608e890532090a33dc13b03ca19740a585150a2e46621d4c13b026e04e47238e6303ca19740a585150a2e058c12583a88cbb002400581650a3e06822fcc2d31cf50ea60f2819e858314fc8c78e91048e3a843b38e6b027600ec0a585510aae3a6c74e86a307520b0473d42439cc6197c12186770f36162e420882a8583381c22585451cd60d1c37a867b105a1d343d2914d05810ea62ab8e9d0a2a000c09d827902c6079472381b11cf5090e0628242850703f417642818276052a001c0031d42091e2ad823d82764672001ce310276000c11e91a11d3508f63b38e6b04fe3a2473d81350aca05ec12386f50dde3a74751855706ce19342ed85ab0b6616e474f8e47039e08f46fd8075015a1dfc3a6878705f2065a11ec1f30479091e3b38e6b02f6159435185390a7e381c123858b074a19d433d882b0e961df43b38e6b0d4614e429f8e0702f61594123858b074a19d433d882f0ea21eec2c38283050209fc3368769075e0ea474843af86ee010c2ae8390875314fc70383a50cea1d9c735817b0a72336466a837506fa00b41d783a9070a119c3f487570fa621642fc85cf1d3917e640b87fd0c22159429c813519b2155c2ee85ab0b6616e42898e9f1c8e3a5c32e861b015a1c0c2fc83d308051da629f8e0707c21da47488375005a0e123b4c7671cd609fc744853f19ae0ddc021855d0726139422c849f09361da41fb8e9c8ed318443138ea306ce1d1233ac44708963a4415fc377008615741c942478ece39ac351853904fe3a241238e630a7e381c09d88090e9a204c416867b0cea111c22585111d220ddc021855d072a0f8473d83f71d3a174c0d886131c8e3a7c03d82db03ce183211cc5b90345000e0018e3081a3127c22d40038a7e381c3b38e6b231e3a441ba8545005a112c8d18e9b0d4615940bd91a50cf6000c3be874b0f6a201c1c2858707c218442e585df1d39000e735817b0aca04d4703815107a206f400182390c22161c404874d0ed2453406842399c0e39ac11c8345057e45343d480d10ea71d4c3b651a582f6159409a882b105a1d2c3a6877d0f4a20240a882bf0b0e06f41a286110471468e09d91a18aa2467601d814a848f04d429f8e070ece39ac062865f04fa091c3cd874b0f6a20ac8c78e9106ea1514016844b0cee0e0c34e86a30d420e9474d8ea30c9e169a29fc13b007e14fc74e85570295466e3bf88430f3914fe01f87671cd604ec130826d1cf6398c75086f50272197c29f814b0a2a145c2a88e9b0d4619d4415874b0efa1e6c8cd8e31233a091416782d51c8e467e03d81a2a33b09e413d816303da3a228cdc13902f609f41e88003048d46660b280130341465e23882a2a32b12748c8c4e708b11ee641987b88ecf04ec8c78e912322002c012803f1c0e096c1348e631d4239ec09c80c50cbe112c06987670e961e6c12482cf05aa0b447238e892327079c0ce5191a31e3a4409d814b04ce096c13485170a6a155c7038e631d4239ec74e80c5089604e432f86f50cf220ac3a5879b04920b3c16a82d11c8e3a240f3819ea31f04ec021855d029546362e180870345461e2df81a08bc7137c24d85008bbf177c28b85e2815b04dc02481cd02a502ae0558013015931468c38c5118aa106c62f4c518866109c628518b856e0ab415c897aa3130ac415d89aca30f10e4216842118f51f1e34f87c6a30b011c2b28152907b2cac594867316351f1e31386ed19711dbe235846901f61d6e04384ce8eb3199c2a686888b5316a45188a870afe2a12232c83d107e1d643ad87c70ede0ee423280f0a307209c3e35181803200242ac83929d2f46040e78e9f07563a5a8c0ce47075639122d4c5a9147a15f451d45a98b02160c55545a78b5214542d3517f82ee05ac70e517d89e6128c39a8502a2cf13cc8b3517b81ee04528b1c4f522c545e62e081a0a2ef16ec302517585e245ce37286e30a6545c6080802287a315940aa43cb87a211b41e545bd86ee114c2ac83948b7716f42dd84cea2df03e407d80228b1f1fcc2c6c8490fb514262c785090b1945b642487f2a2d70f4c1f3516989ea0e648b3c3d5081945962799163873210428b0c39909e610328afc4f309c213fa8aec3d507f518362df81a48c17183428f860a85d706740d080fd0b82170c26742e985d61334174515b8ac616c42f951598a9a167a8abc103022d455624c82b30d55454e30e86172215453e8a78a7b187e048c4ed514fa29e2a940908a16a2a303dc08b514f825e04a44b9514d9c0e03b4735407d89aa13ac218849309f901e603c807d099d) (ReplayFast.packedGroup 6 0x113a8fdc4f30a051e5e413879703c547e631e88391076208a8fbc13b04e147d61bf83b4829709c40a58272a3e7152c29951f1832238920a5c03f02951f8621c90948f671fec3f047658f661d9271bcea71c4205c471b47d190aa1f4274ec13f1d390a2e18f828aa3df39ac4104455887e11522bac43f0ae920964138824a2af13dc8ab428b829a0a2a8f6c85b23d7209c3cb51df8d56211e8ef8846a3d3476435551e781ae46928f2c4f701ce040c08e51e387aa133a8f0c4db0fb5477e4248836853b079414dc29b09060a723edc6db0d1610f424686730fb546f68de86a6a3bb12e425d82eca3b710f433984508f3b13dc3ce47db88a21f6c3f088490ff620dc42b884f0d4e1c0430986f8a3b3163441b47818d161e028cac43f2329475e21e837f0899475636d8832a3a700c404651d184d604328e7c0d70045473673588348fcb21543f28466a32310fc8c844ff89e6128427f47b18f661ec28e5c0cf0219472642d87d5904e1f528e3c4950afa1ab212bd17304ad45b6277832322d94716193836aa38703dc75048318886133a12bc33305da0bbc12b8830a38315bc2d151bf8132008a416c4f3094620b28dec463077146e627b91b8a37713dc19791bb0096046a8ddc4f7065e3a843a980ff004546e6195915699ab10fc66a51b78b96452a8dac6930d2214ca8d9c54b0b45034621f80d0a363075484051af887e116222ac38708a946b62a585da8ff310fc22a40738ff61fe2038c071001201ca3abc5690a961d5a8d5c67f0d0a14ca8d3c24b05d1467e36f82f70df5466e165836ea30f092c176516d8bd21c12750c4f7065e039c08b47a38f661e8a74fc4a50b3a1b523c4c7890fb51fbe27984a30fdd3a762dc81a09cd721544294e6384960a7a66dc4ef0d1e0c243814cd786e21afc1b5483389de1a3c19087029063066c299482d89c6140a415c399079d200642488468fdf138c39c85028fbb0eec3d0c7db10921f0a3cfc83b0fb91e7619a80e722ad1e0627786db0e261e04381878b908e1e2642488568f0f45b442347838ff21fec41f47818e261d9e36d86fa8bc713cc2f1475d8d0e127c36847538202045a36bc49d09ce115a2bac4e5070e115a2b0c07b03fa461a2a3c5770aea1212288c5bf0c0d143e29c869f0b0d0f4609e85770dad0e56295851f009e0592000c0031c3600043b342458a9616820a7c54b0bb9001609f919e800320c474487691cc61e1c3b48e63029e3a8432f80031c36151c4188e89037a04cc66b8cdb07a2391c0008e31027a07c40f783951d3e37ec03a81970f1220cc3cf8801048a092413c827b000a39ac28981af0ac2158c74e81671d363a5c02d80590d721b2c242400187a2391c3b48e63029e3a8432f80031c3620c474481bd02660a1412287a1103a1e0c3c5850f1bf607dc74f85b10ace0002287c075009220ac0cb43d18ed2398c0a78ea10cbe000c70d88311d1206f409981e903ca07ac6fd8e311d3e0a140248567048a466c0ab414f8006386c1e8814f0a6a15242a1853d1d223a7474d864b105a16e41fb85dc87a30f4474f81eb10590f463b48e6310623a243c381bd0006386c09983951c6214343b48e6310623a2414285b11c8e07a46fd804902ae1dfc421879d0a2209121cac1e503e21d4c723414f90623a243b48e630006386c1ca814f050a09ec7188e6b03ca07c47238e9f0ac63a6c3608e97234d053e2b088311d1206f43b48e630006386c09983d11d3e07ac0f881f71c8e38c46fd82d70aca012403a8e9b032e1534322878910661e040a7816d0eba16821e8c50f10623a240de87691cc6000c70d81330ace38c40f281ef1c8e37ec16b8075032e1e24419879f04890e561ca83d11d391e1e1688e7a87a3000c3c38e1a872b0e543f78e9b07a239ea0a3c133028d46a63c086ff1066206c2f843d190623a243b48e630006386c09981ad1c8e07a40f28dfb1c620124142817107a21dcc0a347ef90623a240de87691cc6000c70d81330c9639ec16881ad1c8e07a40f28dfb1c62012414281570f0220cc3d687ef048100060ab8001032d469e0d78e9c906339ec8d388311c8d469e0018e1b03ce1d9e3b38e56a34b00e4011514d8ade45328d0c085099d464e03d919288a70504229519d801202328ccc5730c86181a3f7c3450fdd453602a81689d2f192c2a5856f0b41381e0f7856f0bf133662b4860699ab137c22c482f810220ba418c003035a386a415c50d02ad1fbe08883248ed3000c70d87691d3a1e1e0dc8e7a8ed31e1c3f780fd0ed11fbe3c380031c360b9c415476999ae336c40287688f7b1fbc3de482f83d206823b4c141105a16e43b4807b03411da63c38e7b0b720b6c3b480031c3604cc0de81e503d607a47188e9f1bf6159c024882f0bba14d42aa854b1d223a6c0178171028e054c3b9c53f0ee520be74f8e890006386c325864d046a3a6c7518171069a1bfc57c482d8006386c415ce47035a39ea405c25d021920161f983f9099d1ea60b88e308f4b1bfc627479b87e2133a3c3c1410006386c73d81ad0372391c74e823980f608e23bec37508960e0a3b8c1410a3e149c0b4801504b11db6147814102cd114e009801b02d2148412c43958aa6000c70d8025005e00ac7488e0706ee114c1ca47699cae000c70d8767836639ea3aec6c11cd51d5e31f85a28daf016c0b345bd8082)) (q (ReplayFast.packedGroup 6 0x4bae34789b6a5d3123424c8a0a8adb15b42b58484a5cf134c2284493941e124c65052e5942a047c55152d18d164b4452f52e39442048c55752d58e2e4b52970c1ad0366406296fc4d30876214a96ec68f10a7214c27552db9366047c52d52d994ce047c4e252d789ee0d0a96ac4d324d14b4e6f586f51bdd113e1bf844e8f671ecc3b352d1823e4b32967c11f1425485e36d92170e051e0e355878309d54b36345868d13754b2e9648973024e285a964c12d023e2a92963c2ed22f20ba2962ca192587047c553528586fe4a1242fc11f15611e8e3d1885ea583123495fc67309b649a290dc4cd24354af68aa92bba39a480236bc38901b61b5a95cc46d23f54ade2ce82cb251e1b3c23f8685079e4a4e94983c6a56b0b2434a928e90a7214c3f852b38ce61aaa958c4a50b3a0f1a957c2cb0d9d4ab6005806aa557020401152a98146104a953c08122f14a9628987b4a54716fc0fe81a0a54316e43a7529f8d2a0b24731824b0da609cc138803f0aa20a0294ec6030cb14a6e37083190e054a6603d81a0a52f180c2075295809e4852949c0370ced4a461bd84cea51f1cdc74f528d846a0ca41b652578632495a731c47108de0c9c731528b8d161aaa944c5530b6614ca943c29b04e219ec17447ed8fda1ef41c0460983e218223dfc7bf0ef50406080809b02294906226924107dd4a1626c916b248211328ecd1d90d4d1f263e483ea871b15641c65283807a115a940c399081549fe348866a871f00f41c7527d807a15641c9527b872e215204ec11d0133026404e8022a4f313a48b7810ca37b01942c191bca4ef1a3c91b527587aa104a939c55d0ced49c625a810c8eb309bc3ac8276a4df1f543fb526d807a19da935ce6b0fa21b6c2f3870108c6101a3eec37f09b21f742275269a3d21142933c0dd08ad499601e8390a4c71134930c7b30df14946928885aa4bf01dc046525d87d612b437c525b806e01aa92cc04b00d5495e2f48704a4ab11fc36a46978d2e093c3355253895a1c02233c07901190ee623391830771207e24d881e87b70f6c2fd840aa4a31f54202524f8db61a2c380524d85ce133a3d0c833239a45521ddc03300d509361dd87a10899038e071824ca49700c4046801300d547f615991fca4930e642064403872e100a923c5530bb549161eb84cea4871204206481d89461cd428340e981d220722c7c58f089949063e687dea47f101c8e48704a47b0374344523b81c2008a91cc68b246f1b6c38152358b9618e2919c47122f5093612680cca46315641c8522f87aa102a916c4a32457138c28051e189a61c8c33984eb0b1e11428ddc45d075e09da8bfc6e10e050ed61da86a68f8b200c3e2917f06fa19b422e51898e4646163399154876b118c1da517f8afa1cb435747c58f8a200c2be872d076a118c356485587a61002424c24b0535210e2f4831f0e0d210634a86d290770144242483987161fe2414c5530aaa1b34413c47f078d207e26f91fa903b038c01147db8e2a1f6a40bc0e72375119624b846485d704fc175428b8d1e0a2a409c71523c1162e09f858a8ff70adc8c4465d82ea45fa27ec17d2309092609f865c827304e41244153826a054a0abc13502ad054609a8150832f04dc0cb438186ea0e021c1c37507050e161ba8384880713b42014451887a1142226c43d089913ae27584fc8e0713bc381470589de1c12380c4ef0e011c262778708880f13b4203440189da1002202c4ed08091d8e3fd87628fd7210c3f547b790861eda3bac8430ee9204642188128f9b209c3e64791904e1e423b0c8270ec11fa641d87e8900720ec41c466190921982258c84909611f2e42487ca8f5721543d5479590aa1e523d7c7af103d1ffe3d788108f7f1ebc3df47a7903a1e9a3b5c81d0ed5144e42085128ffb210440b466190521982289c7fd0a251fb640185128fd71ffc28944b18fda12c2233c7eb08cd1fa63f484668fcf1f9c2334155826a055222ac49d09ca1152383c4ef0e0d455634691548ea713dc3a946d7887e1b5a3a5c02d0e95453609e914c905f04fc41745f9827a17e22b0c13f0ac145ee27b917aa2f304fc8bc460d827e18321c6c37707190e4e1bb83928cd7110c33540cd888a03320b3c13d02cd05a609e8168833b04fc0ce450589e61412280c4f30a01059609e816482c704f40b14161827a058222ec43f08b9115e21f845688b710fc22d43df86f60f7a1c7c377071d0e461bb8390881b13d4206450789e6141a0d2c13f0349067e09f819e834704fc0d141a1827e0682207c4f5081d102e27a840a882313d4208441389ea104a70dc0031c3509660a08258823713dc08d411589ee045208bc4f7022d48a6250920aa3cb0cd48f24239827e08e2703c13d1c0d463609f918ca44f12848af522589c613fa281c4f30946140a911c4e3244313cc2508500a43f012c034800b014d487601b8068823b13dc08e515189ee454222cc49f09ce10fc06e8458a43712e408644598d0e116290cc103066e046627b8118a42f47343555215806201a2909c54d0d1214842d0521182fa3d02907c3bf0909482e279920aa41b213c3e7c7fb0f9d1ece3d9884ea4171384280520985621a343555207908e1bea902c4e107f5480e2c186ac8f8b20ec3e2485390aa13bc4298702a4031b8427783150d1e1c0a8ffc2b123fb1a34356444f887a) (ReplayFast.packedGroup 6 0x3302698cd3103b6073c6764d3199d20754698539188f611f49c8541380aa0582a08c26906e55006a0893c5a78a5002a08c4f727aa2984a07c32317c9500ea018d33199605bc6865403a80605ac0ba8cc2a80733140c08d04a7ab13dc5af93d527f2500aa06d405172d502e52994098bce2922a03ca49024e2dda5bcc4f509ee29340498b78a80b1c443878b8aa8072cdc523830914852cde1878321166d500627b940116ae0c3c522540189ee0c0c1828a52a75f13dc97a8a53275e2d0a8adc3ff22b54ffe395871317214ff627993fd17221c8c5cd53fd8e224fee3868b8ca7f3130425f9186a7ef2d643888b5ea7eb34546ba816b1a714fce9f98191030a34729f9ccdd030e330a9f8c56f27b14fbe9ba93f327e235c40b6818527dd4fce9ba8d0d1a2205cc0c58d0525a6330a9f8c16b02fe060469a92d319994fbe9ba8d3325a6332a9f5d3eb1a59337e66f8cd0a7db013c0b24da19b42365a9f5cd150de234829f4c16302c215bc0278cdca7cf013c0b04cdf99be1bc467152d3809e379e2b781649b7f379c6df8dc70dda36da6d0cda10de2369a6f3d2d30de21bbc6f353e5a7ca4f9c68281831a794f9e0bb816b1a394f966868d8102e234ca6c8c2d51b212b0e561871127c71c345914ac3965e1c5c5924abf8bd2179c55f4a29958617bc58a431d89ee0c749f18a2906422ada18ec4f714822b2418e8adaa7c70c8c18f8a2aa7574eac9f18323062e2b9a9f1c4f714820c64516538f96461c4459847e789ee0b149c787e714560c6c56d53e18ee64ed29efc4f3164e1c4c59253dd89ee4f7452ac30f06120c1452a53dd89ee4f745d2830314bd4f7627b82ff060e29b29edc4c1097e11ec23e84f705da0a841a053d982ca00642994add89ee2b7427b93d9145e0c6c57c53d989ee0c0c1828a40a7af0c8418a8a60a7ab13dc5a28a4706362d7a9e9c04727454f461898be4a79f1b4c3a053cd862e0c6453f53cb8ae605929e4c33f067a07b415053c78e661c743948cb6a78b13dc186830b060229b29e1c4f30e324f063988725196d4efe2798742a77b13d427b921ea77713d427b80aa98bb10c420d842d18b94ee630f93b78ac616229dac04903b64e8a9c4c4f727120d029d9c41710a54ec61a98d70a75f0c4c5ab47e789ee0c541898a408cc319843f353ad863628aa9c7c4f7145a4e3c57353ab89ee4ea655c8ac9063628a256ecadd145a4e9e1878ae6a74b15a427a85b30c7e18123a2c7451a594e8e2b38152a7134e2419f539789ea13dc9cb52f589ee4bd29d0c4f509ee29140498b4aa73f01dc053539d809215940a9539b8e2e32ba9ccc4f50b7e15cc307539794a64e560498b7ea72713d42df85690c1d4e4616282a2a71f0c84565538d884a10ec58a5389898212fc9c4538b8daa1b442c891aaa713092c178538782a64e162c493838ffe1e129c0c04b014d4dfe9be8a39025a25729bec127023e26229bdc26102194de616a92d8a6ef15cc2fc5375a6ea36746b881831a214dd69ba8d81030e34329bac17f031a3472037c4a500dd4dce04081fb03414dc62dc882ea6df080c0d0536d8bde1c129b5c927124a008a9b4c68b0e2a1c029b3c5ff073e102a91cc70d24714d961e1854f006e0e4a920c48b24814d8e2a585530d99495e3709256a6c3039c197811aa4df108c2f3845f0e02118423184eb24de100222fc85b10ba1f54039840108be13aa971d2e319614d7e0938960917725244a588e31176233c2bf82b1029a3f729aec1eb03414d6e9ac8f7d1e8e05e470e5359a6b205b40c28e32a6b339b40b78fdca6af22ec9aac12d10c94cfe41287f69c5338a40c18177031e382a714d33f031205c4714533fa67e383a9a9d353206a3e340d3907ca6a74d4c0d481b31eb14d4e7b681ad20214d462df9298a69f09dc0648258a69b416c0d68faea69705c40bb8f64a69318fc1224f67a0163d9c0d69076a68f4d1c9a48f9b036e3e1a9a4c1b3036a43ba9a3cf67211206e483b53458aae0a029a1d34305ae0b4481a5343a1da0b54820534183fa058a96cd2d9262f04b498b533f82fa3cf2975c56b0d354b3696692eaa67b10c421d89f6a2ff1a2c8bf533b89aa13aa99cc4d5085e13aa99bc09f0136008a99ac4e726014cce2568400a54f046c2658481082546fe95382ec81b703fc994915101ee046406d80e5237d4cc625c84bb05dd4cbe1d0840c87bb0f740114575893a15d2941c03925054cb671e80eb1e354cae10e8195201145c607f811b023203948b8532989ce454407f80f708e2039408c845700ee00f401153278dbe1bea992c07701514c8e07b84e902194c861958370a63f13241fd531d8656040c176531b8206046298cc47109020f3298bc12712c54b5634592d481ff03fc0708116a62b1c44512531386560462988c0f702194c3e1e98404a61b1c5c4bb523b81ca48ea985c48d092a2792276c4e10a090ee6276839707714c2636f85cb0df94c1e0518118a60b29ac08f89caa60703e4086530181fa0432920c4d906fe490297fc68d25814bf62e886fca5f74bec604871717f54bee386872317f94bbe9778bfca5f3069c0da81b3206d4bde0d681af20fd4bd697a92f706460c6452a52f794860c6c59a52f5a5e60c541908a44a5e70c74188831f14d94bc650d811f15514bbe1898aa8a5d3124497452d18d1a4b42976c0410ced))) (q (q (ReplayFast.packedGroup 6 0xc7426081b919d237346df82f90de24fac680826305da4e82674d3cf19ce19ec9a88ce903b233fa9e7c1dd03ae4d44692867b1a85373627b941914a22e749fc831b16a934a625f831d19be130423d846b1b5637346e886f1037201ec9a893bb1a2e06746e78cf70cf60bb469d826304b6076c368941a863b337c26084bf0966043403d819d05da098418e8dab1b9a06e468b431d99be4b4c25984c1021a12fc03d819d05da098413293f927764d441b493cf1a524fa418e53cf89e613dc67e8de303ba0444525895f825a257a694c1b919ce349469481dd0dea508a9e4c4f7275e4bcc97a8a5ea77f098417652d399be130425f84b300f63a740ce82ed25a64efc086825d04ca4f3a969c129098213cc27b84b3021a09946df93d4985b17bc6164da189ea190c3054d11833a067c005945a99bf0d7466f8367046d337e688867b25a64fac09f812900f6464c0d093c9072a0c9c1488cdf1b420614077897ea5a734449cc867b027e04a403d919327920c9c148940115ee4b4c692544589ea13dc04893db812a2a6a9b2c4f31b4f2b0c5994d11827e464c16d93bb1a220d9c9ed8da69a2301ec0d08517027e464c16d8e9d097a11ec259846b288a4f6c1b1814b0daa1a1c8d1826f007234449b294529a2311e423e8d10a7b713dc1a082c727b55116a228363046d5116259807b0342149c28b813f23260b6c235814b0d124a0c14094449a230174688544d995a32e4a23c7111975511609f807b2326068416d85170a4e09bc91e8270a39f37ac6e381b91a59344609f807b0072068429491ce9a0b0bbc1aec07b1d3904a6094835d276234441a282371a0a5164a23542f8cd614caa10d4211aa606bc6db5421835a06e46b244fd826a13f2405c80b05d933766688d1502de34e23b9c773028d04a60948d111a3a3372682c4c1097e341269ec4c1097e096c6824d1d898212fc259810d04ba341617681e705e133760948345046d331617d8b02998733146828d1d02fa330a662cd3d198a05c466e4d3d82de062469e537984960d02094c1291a220d1426084b310164de29efd421285d4f260b193c38a3e06829bcc4c1097e13dc17682f1052251326a2cd7d036636ba1afcd8b1a5a06cc6e3412986be351409484c109661b1c9f28de184ce0432094c4f309ee04a451c8121131104a627b8129025e25726d3c4f30e8135161a284f30e820d7a671cd451b1605ac0ba81771a5a338ca278de09b2704fc0d185290045344627b834528aa0cf468882c709e61d046c94d9d834e34526c9c4f7068a515419e8d11058e0a3419f84f306be079c9e18d931b8e4de46b7435f86be0d5c1ac8d8a86bf35d41af8dc686bb0d741ac83531b4d0d766cb835d1b8d344668893b09a6b36dc6ba81b51a29344668884f7068a515419f81e71a6a36749df93df1bdd4efe32793be9b3b34d41a294409a6b13dc1a2945527920cfc0f38d111b3a34d4a2293df1b8e35bc0d68d2ca8b3099426084b3021934d623d945509ee0d1419f81ed08f207d42bc93c90282344469a945509ee0d1419f81e7097a12fc0fa85c509e612cc9ef8def0e8246ac00f801106ee514e1fd808c9bdf371c6b781b11bd534d61a2847b08d634d26cec34508f611ac01d828104c6155c69ac6d3288e4f7c6f08dbf1b4e37bc3518b2e9a2313dc1a29455067e11ec23593b1279207b469a8d1104c61b4ca294d35a8aa0d149d893c9098211ec259846b0482043432782650da2514a688cd111a6a34740b68d3c9a6b05ec0c38d049a2334d46ce81711a215156a2a945928c7518c6e682391aae06b468b946580764d12a31c1b10372355c68b946180f6517e0d1945d8076516e28b8280a8b30d2ca2ad4551b55515e03d819ca8a70d1427984f727861d04a298da6a8ab13cca2a945702520c3c50d545789ee258c1828976a8ab13cc27b812f0242299c1828aa8a8a70adc8a754518ade058a09cc65f02714f7e9ef871f0e562ccaa27c55127e551360fc8340a79f11ec279846b279d4fce01a8280a79311ec23e84f7279133369f98ccd1a21512e3fe8806999b33340c48d9ca893147c2ee544788f613cc23587410e86193c369544589e6510e3268742a883192c120543f997a1c7c657543d89e613dc6e38d6f05a64b62a10d42119ba060468e542183065082a1dc56f1ae319241224ccb9ae250ec6868185199550ee0c5817f198535c66b88d1103023332a1cc2bb05624d7e9af92daa86f0f0c0385435a5f63012a19c32d06d550c6291815d004550be6868ccb03123602a16c04f00d150ae23c846b0ade0f242d253b1a8560d5c9d8542b9aea0d6c6cb541f809e012c10853c389e64f0ca0f872b0e2632d29eec4f727ba50ac9eb93d1a7a229faa15d3dd09ee295c5d88b9f86362e7a699d42b1ae234340b68d32a85750ac682817f1a6950ae0b9816b1a2150a62b79427809e059aa12c71b1729508e27984f7171e294409189a6a843063c66153e99b2e34540b68187030a4fa469c541f89e6507c9e18cbf0e3e32caa0fc4f3189e310438b8c4aa80313d45ae8c4f0bde30ba9eacc41024e29f29e6c5e716f94f1627b93c528024f349ea541d8ae6058aa0dc4f3173a2e3c38b8b98a83313dc5ce8a5106422d02a0bd2cb0dfe4bc439692e2a82b1bfc9cb52d39b4a061c0c28ddf25a63382660ccf119ce061c0c28cfb25a6) (ReplayFast.packedGroup 6 0x4a427984f7072a2d2e53b812d12c90e560e8831d03ce07cc09481d709ea13cc04983948e8b0c740e881f303ce075c05b8d1b1aba06b46d7431d82521d1427a84f309ee0c745398395824e30a218ec31d03a20e540f48cf703d6373c1ff8dc88e8b326418e81d1046a33046668d9916961d1469d81e507292d2e5a5839503d6373a666c4f309ee0b2c1b48dd125961c5c38a8aa29983074418e8dab072a07a40f28cf71a76518c66087451a3a3662660c4f509e6024c0938b12872b36ac26084bf0729326627984f7199a13cc27b812725e11d160bd816d02f2372c68b944f19a5075e0eb8cec872b0bbca31431d82520c741ca84f3188613dc0938a7e872b0c74094839509ee2594279812d14ed0e5618e82fd03a204a4279831b072a4fe45ef812313790e5619082fd09ea130425f84f327ba2e9c5d482ef03d2024c2128cf8863b0c740e883950e8a33840938c9905fa4e44673812d1981339e27984f7062a4b62660c4f712c1326611a84f703e207bc0f28d6919da044464c85e7198133861ca812709ee33223a2c39509ee1d14664812707291d160e884c1097e0bf417781e503d64fe41ca8235024e1d125dec17902da05ec6708d25289e377a3a2c74516f313d427b8b788e8b13dc3a28add825a25823a2c4f70e8a3302568c4f719811d1638d85e71bda350c1b4827f1b490e560e88235063a0bf427a84c1097e13cc27b839527f20bbc0f581e903ca1d145688aa3152e296c2f38d4304fe36941658369154a1c546f64ad189ea13cc1908bc7177a179c0498cfe8e8b13cc27b92f0872b0bf427a84f309ee0e5455492ef19362f34049939103de07946764395846a0bf427a84f309ee0e545338aa3152e0c542f38a5b272207c40f28d68872b08d417e84f509e60c6c1908bf717e22e842f38093272207c40f78cfe863b0bf40e884f5098212fc279819305de0c741ca82d30e8a2b745fe8bf10642024c5d08ad103ad337e38d8dda95bb130425f82fd03260bbc1ca82d3024e1d12568c1ef27211d1627984f714ce04b44b1439583a20c7426084bf05fa064c17784f309ee2b443f3874525b236ec16b81f11b1a096c1ca4ad195a233d46cb8add022213dc2798ccd95523326096897695bb2b4467a81d1063a08d426084bf05fa064c17784f309ee2b740f88dbb022232642f38cc3954633060968970993313d427984f7152e2de6096896a969713d427b8a3b146b179c51a4add85fa13dc9c88d3904fe2b749d68aca95a3074418e823505fa13d40fb81ef1b764e4469c87451b2e09fc56e8ad515b6179c5684add82f205b40bd8cd11a2a513c6d9474583a20c7411a84c1097e0bf40c982ef09e613dc1658369282e50f218ec1d1098212fc17e819305de04a423d847d27ba2b7418e82a3054a0b1c12d8745042e2d2c9de8cdc969706b40d88d2128824ef46614745898212fc17e819305de13cc1ca81ad03620b4c6908be517be2f8432187170e890e5669c8d15284205c49d28db2863b04a40e884c1097e0bf40c982ef09ea13dc0f881ef03ae0c741698dbb072a0c6c53983ff1b5d0e5627a84f714fe024c618431d89ee044453041d799ea06b40d88ce728ca33f20e8c31d098212fc0eb82fd05de4f1452782c527224eec09e847b08fa0a7c12793ab16f233040e88d4f1a120614a108187199235841ca854b27e1074626084bf05fa0bbc9d581d11b9a2d2c02781650ade326416993a09933365c6d981871a292d2e6668b4b035a33440c28d96969713d468a8d2503620b4c6908b571696192c2f38b5096f30c7426084bf03ae0bf417793c5149e0b1423d847d053e12cc9bd4a4f89ee4bd49d793c925e60c5c5d2431d83ae0c7452793bb19d9293e18e8a4f19be2de49dd8d0119f213ec6748da119fe3264678c64b047532666808cf109ea11ec279846b19f61b543528b8d196a17bc64c4ce999ea06c467e4a4f863a293c66fd3bb19ed0c760eb84c1097e0c7452782ef28c636aa527c1d706c64e2218ec08f03ae11e423d846b149e0c7466f8ce903aa34c46a78d6f1a523594a328d091a821b549b1864b0ade176c2ef85a3072a0fdc1e44d41825213cc27b8e971ac2158c30d86a5030e14f42c3880d0f4e34b696482c29a53075c67481d51aa634a46b74cdf949e0c740eb8da1284237bc66f8d531aca34a6378944499bf073469481b11a72337c68a4d299b42350466f8d20863b075c5bc8d57063a13d4323860a96f3075c1b39388949f075c6e68d29149e34b41ff93970bce2de43268dd91aba06c46d74d2d89ea13cc27b9406949f075c5278dc71ade37bc0d694651a59293e5278de309e62e3ca128b9c9bc713cca028b910e4e2e5a527c1d71b9a12fc25e847b09e611ac52786d10daa16442a6867f0c9650842e2939711a64fac388813b119e14ca469c8d311aa14ca527c4f509e613dc9cb8a4f0e2e292c5bdc09316ed293e27a84f716f6024c5274dcd89ea11ec235860b1b42191c3228def0daa4ff4a0d4d2983ae33a66b48dbb035a06c469294651bc5337e27a857302ca183c004945a863b07546e741d786ba4b4c66f847b08d60c7469493bb19d233d46e381d71b9a4ff416586d5272650546dd41d783ba075c6dd93991a7133a69dd8d29063a4b4c66f8ce919fa37ac0ee81d71bc64e646a04deb9bd637348cd93fc99d34eec66f8d29097e)) (q (ReplayFast.packedGroup 6 0x2f4497b807d0cda465441f5309938e480451052ef81ee4bbc8a852f780fa4bd633992f3825a287a977c11900ee031a5e8c0dd107f04b4506407da3864bbc50f8bd122aa20fc039807ca5df12445d287f30862330a96ac6db10a512c6027806c87c720042c684dd091a19cc22683e30961163e214837f0b1e13aa92ec4e7235f49748d743e387c61be292ec49d2375330e40087cb09ba174492e4ba588624cea52fc13b04dd211e4238cc285b3065416c4847824e4b92354c8470d510c1e18383031749295652a8a5f14d94b4e250882aa3f347e435652c9819e03749608ae0a5770ccc42452b18d4e49be42386f8a0273dbc6e69012a4d7417c88a81ad1f6542de53e811f13b942ce77e8ec3035a3b6280dd01b208642dc16a90eea03742cc81b82d1203542ce16b82d32165499e81386a320bd422e1bc84410909421e4de811f14c141be122854b28913cbe0f381e505450d5e28b851f0b490d461ab835106963c9683c908308963c8a1abcf2f06ae422c792844b210d3cbe79790e9089643ca836d0ef21d20f94875435ba0ea41bc1f29070869f41b41a9834f06b641da836d26720da0d5c85d526786a20d2c8354a5f8606297a930c3cf0792153c33b5241809648d6018806ca173414c85c82d52211481607c814104b214b48b746af824a04c454f44b1887a136425846a98d52118435751fd8c064a028f4c5e723931c1c8e4930e9a431234690489784ee09bc3338258912b225444b8022a3c30cdc8ab4d4390021f2c3398d42a3bf139c07e919381ba0432899c60322c544ae26e837f1aed3ffe0cc808c9e1704944ba4e6388da140271bc0e706724542719c4d9089d031e07280c7004538a62bf857d1301297e17f830514bd37be092813112dd37b609e93d89bd71c6c9374de389224b526efc4dd2611376e387926a8fbb122c3ee48298a9620a26e8c13d2861373e18493d6966f0c8c59b48438d1e210a6e6c1a725ed124e97484929b9712648fe4ce789a6339a669c6db19a537262b493489b6715cc9a04da58b7e4d726d0c499261536761628e629b3304fc8c94d9789de204a66dc49b19b536462f393330e093636345870287bb104420783a107b935de33991e9089935be34591df0ecd35a613b826f0cce1a226b2c103022935861bb84e724cd355e370926e9aa70bdc9844d4f8416181a6a4d04f212e06a48814d3b89061b4a4abcd3b125e173c4ab4d458afe45026a1c4dd24b934ee2e885cd12552486118907e9237215c40086f88fb70ddc296851b0fde34ec6a187ef1a4a148c28d92230b3e23c448d892f1a9e35243ed491ba446351408f888a91e30ddc1bd92048fb71c841bb8d3d0022008400f801909e2138c6a9936b1236136c246857d2256248434587db0d4e033c41a93011cd623c418d92389aa70ddc1bd83fa9a9f0ddc1bd9205125935163f78d45023e221a6a2cd451a930ddc69e8673023e21ea6a2c7ef0a36148c2cf8d430b9634948a0857d116b15fc45a4d43823e220a45ec5831179350619682149a7b126c26f87f89a7734cc3444d3586ee34ce24d84df24cd34c60fa836e99fb33f471b817d03123d2a694c6e7099d349628d85290bb534863398ce29a3b44c484a86192265346e093811f10fd345e2f380931e1533f67538fff02de3eb232ece2919fa19747a381811c65345643b812d126d343617084ce9a1310b49204d058e8a0dc2680c0f7099d33fe3e687f692b333fc398871f12b133fe4898717123133f67148e591eda05bc7e64cfb86ee0de49584cf98a6633e4393871b12b533a6674887e99f314cc4a9870f129d33de194837099db1cb438a895299d3047c4524921926224841bf894499cf12242754ce389b649842284ce1886648d266fce2926b2337c7be818b1c39337e9ac8f6c99b7137c22b4cd38e26336a666c2311997173431c4cc189224782568c0810b7e4dba561c499257647f2527c39307f5202e3a2836a896707440948bbd0fce1d14259836a8fcf1f9c4058d5303663422405c1a91b391f9e6ba8d0d035a35223a2c07b1d3a0ca411c44b3949e04a40e882cb09660d7c2798ac326ca2cc43918b268967293c09481d1098212fc25983650e8a202c3f34a4f825207445688d3328064f941628cc106ca130425f8bbd0e8a4ef49d282151a0a293a660c1d115a234cc9f2940319c62ef41ca84fb0a9600c409482cb098212fc23d84f309ee12cc038806925964bc4009801700321c5404692e50baa04348e8859304ba50ba568c12903a22ef456882c527de332c9ba832d277a4e949fc823904252b460e88bbd02524a549ef8ccb0ade0b2c0b38ad119330024009808c977b34d45de81b3037236125decd0d036e3482568c54b07ee50aa094c12915a11d3601e85550e992de660f8b4b885a3042568c4f309ee2d2c093811f13ad1d1668b8dab036635da1cacd451a350c7630085fd0a65075e57a8aef0ce62bda0e8c74503a20c740fa8c9903ae36ec1ca8ad103ea079c6b4812909ee0d8c69e825b1b222982568c1ed03ea350c09484f509e613dc6d28bbd145e28e411a8367271a337c568439583a20c740f681f503ae350c279839506c636945de937c83af2de409381d1063a079c0f98b791982024c0eb4cc189ea13cc08f8a0096f333040e8823519322de427a84f309ee2a8c2f38a9696f32b442f38b789983) (q (ReplayFast.packedGroup 6 0x1a740468009007600c413a82590a3214842d08167261235141b486730cba047c4c34d459a8a46ba653c04b00d1246e1f0808c87c71b6c48d40f381ea138c98086a91e720a9c08680f3058a4eb465383e29e73087c07a8c9f89c6043407d83e1193e09da653c673023e283210fc0f509c64c0435493ad07c21a7433693c5021a03cc10f82c504d2484c65385cb19be4c241b48f38a61313fc8a1811f1c513ce6271810d01f64c0479c51afa1aa46bc9a4848d0932261a86ac68d0d162b6a79cc1a30462404a66fc5170a4e1a22653c2a707c7337c278933516361aac41b83e3178628343d08ca699bf123424c8a0c96371a34985421f81ea138c34e86a907c24eb49e2821f2426091c6b48b1b0a2e172c66f836709fe43948a18f3901da38a266fc4e3260200142e5810d01f60f8486a8cdea35f1b7c36d8ae6a1ab0234018866321aa15fc7d581851d4943564c8897d1c130be418d90ee99bf430c81381ad1efd2c6e34e84e326024eb4909810d01f603cc1f093c5235e13c41f0808d0ba200c451c939116360aec18d89c69473436c7bf81891cdd198e07680ef1c110d6e0768f348543433c0888eee843f138c34e810d01f20f849d693c526020dac15085cb2426091c34e8d6904de145428b851904b20cb40cf860726fa087c2bf8fab02fe427210fd013043e4f3c55c42a18d3a0dac17e84e3021a03ec07c84cb098e03cc1f0926d275a4f1498084f1266a484c8d78cdf0276098c2ad803b0d121484293852d0cc645bc1509391057648e451c8a0c854346bc99a836b09e20a8408f8a0d136a28e498442a1827613cc1f0832d01d2181c15085f900b6013c242841309423144001835b031e435266fcd6904de146412c829923a6337a58dd33509ba4e4491c885710020f8c9cb82bb16354e4651082bb16594df683a90db0c3e438207ac345021e03d42e586a9275a0f849c893af27d24df42ef914aa6fb4fa49d783690bbe4294119937ca7d319cc9eec11f14154ef69989300a75f1a749e2921327ba4ef48a15391868a043c07a85cb0d524eb41f093af2722177c8728f39229603b43398a0aa723172c1f0869d0cda4f148728f3906de03b417e843319864e4450d53e5832a06ea9efc031240549b62ac926ca78b4f1498b53dd8d3a1cf2354c5e30d514f6608f89cca66b1b7c36d8c02a35f047c4c546a989ce4c041a2810f01ea172c9d783e109ba4eb48d785df054e1a749be86a90afe19b48a191950b4d46be1f084e7235e19b49d78345021e03d42e584dd266a0dbc17e92d925e21b7c48dc91b24714f5e23584ce8d53043c96c937d0dbe15fc35486f8a79f0be497c8f8ea793154c2aa845ca78b146429385d89e5b3cb40758e6ea77b15fc9be53bb85f227129d7c69d0e7a4eb61a2810f0c2201f603e93a58e764bde271850480fb01f407a92f7274a04b44ba53ab8b72067a9d2c12d019e10c466080dd12d94bde97b8aa6a733160c23252f792de033c06e8a9f15521a2c97b92c081eb049c07a536b882e4cea07ac0f500fa4a6c06784dd023e286c8ea88570b1a037497491db141503d609380f4a69349bc355520380f6023207ac07d023e26cc50d80cf01ea271407e832701ba092c50582ed14321b648dd40f589e203d418d86e11b1a215c06e8a0b07c628628ddc5d11a4128e61f1885680fb46ec03e9203154e25bc55484dd14724cd454f867322aa2a0e41b880117a128e65538a671552480442c88031b964554336867314722a7c2c191951505480e03e91bb2406047c50d8a1923aa215c40084dd266a2f4450553178aa61a22901d2032537047c50c525da07a40640d98f60a407047c4e28a1b09ba475442b880126f529ae1d0841280fb46ec03e920314b629ac193824b23ba4c02535caa7058a25bc24c83e125360bf4554868b14d62164401925d0d564bde15d8a38a4bb19b4339925d153d4a6e1628aa90d16299c26e937b108a39ac94d936b1495482627384cea40746ec08f89b314320f8497b89c514361b7c26e831b2472215c4009348a3774c5c9cc8127092204b44b384d5085213ac4ba868d12ce1fd4401920307c24824336867312da139c8dd5203854e480a9d0c4e708b94e6698b8127025a124426a843109d625d43fa880327324826904895ca73319b4339919512d94e5e9bd89c2a727132c0865203a40625729c8c85724714e361cd8578a7130bf491c5317a62e01f29bdc6df2691465e237919681c703e40715317a62e20fa671c0ed19c54dd6933905494d7363491c86e114d54dbe096896ca62f10c498b536b846a0daa98bc3e125ee0b1424884d509d61fc4735812726ca1a2c98b86e12536363417e836b046a257a9b2c12719914d7618d917ea6930be497e52f7858a0c9c97ac24b05d209bc895c07b193f00ec0464bd18ce64bda56ec23506e120fe0938adc889f17441f5407d908e01f461e812d13b101f68e1807d107e28545e38c6909320acc5e880cf23862f1c4a3894901ba036464f84d9089e1f6473592ef065632c49008bf697a3470c5e3868d01ee32bc8958c9f09ce043241fc83f25ea2f42985c68b17a520fe97a80f7021a139c41f52f58922135498592f50b1d4c2e09689e880fb01f450a930b193e4d0606e84e726214c3e92f917aa617470c5e384d9195e19cc8aa8837100232bc65892f78db6174437c407da5ee) (ReplayFast.packedGroup 6 0xae415b8982a87b434c1d890dea86311c4152542f88762e0a948c441252150ae2128c0ca22b445481d81ab21051d9e26b876694bf056495d47bb8282297a3b5c76b0f755096222844304b11a5e36f85cd0d2d46960cc91a4a8470f5420751e389ea478aa10d0c921ca06c481651fd87aa47f2a0dc4f507aa4d9c8ae85d70baa20c294bc3d5252d50660f282e8a82f01c42d3865ca82b0fcc205540782b60852a02c5890702500e3db88089ddb08c4776540181d20a8a071c0d701c54ff633986a6a7f30f5494053f189ea4d9c418c53322e620c29f7c21d032a07829f5c59307954f3e2bf93cea7d33a6c7d1816f1ff147668ec8450a3ff15fc8ff53d98aaa19da9e7c22b1dd90ab615682b913654f263d78784a74f0c0c9d353c5902220629d7c775028d0c1e1878306a75b0c0c1878beca73305d49e9539792f2025c4c25391828204fc174534980aa059a958c199042d2fce36d868b25612fae2ba826b08a92d7e18b8b5e97cf147c2ed4423884610d420e8bf288472f9c2118bea9aef200c3534789a4721e2494146fd8a56176a34bc2f90df91a0634086968f071a2c36d8d770f060f949a4537d8c9215e29bdc04b00454ace24692b2876b19cc1da537983aa065a9a7c3a122cd458625b9160a66b00ec03d945b03414c2e0498b7ca613138c98052fd80aa029293dc41524f54a0e26d930aa46311cc267519f89b6467a585d23118aa160c58552318afe15f457d4e6389c2398c917438b871634f22e2c5330baa0f5c0cd85c4a3eb135c3c1c4910f05332e213843913c527a64f48421140508be1178cca876b10ac1da4ae18afa2b825cfc321173d0ed626c837f0afa0ed21f3c7d90fbe39ac3e683e70e050ed624a83b4a37b137417d92fc80fb01f48de9230a30710ac8fa43b5889a1f7c2c69183106e0ed28dec12523790f7e2e183dea2d7106c8b551bda446047c4ee84dd139e1254216928313aa0dfc339844d0fbe16348c18837237a25fa941c3e125050fae42787cf07d54b3e250839907914b2623b847300b94a0e06e89b189c6126c94189b0a5270e64250929325a54a6e2aa854b078d4a1e3018654a4e7069c7ca475b8eb60baa934c68d055a1aaa918c11f00fa275c0878deea42713749bd51db84ee154c6b451d585e24de417751af874615e2892c0fb099d434628d85230b4143367d590db02da3ff234dc5230a5a1a6c8454d298a5a14a41bd8d288b3f146c291859e8fbb019421685830fb942be28e85250b413ce624692689e1f01dc2de4d8d8fb21f7c73587cd1b1a0f9e25683e68b7b012c05240f380ca261a03ec0f309c6488403e85bd01e6047c5088f0f0c220f8434e89ed0afa0dfc1c7898f0b4e01c40328e928087010c9394f2d819e4c02787c11f09c6087c50f4f0d8a2e147c2d04eed8b9e18f2704d3011a8b00e49014cd5a69e09c264fc0770149319e28b85190dcd2f16273845d232a4f249324b1f8c221cf22dec5bd01e5151e0b0816300b2151a569c11f131d270e88a90a503663eca4d8c49b19aa48c466d4813a19a044477645bd81ba16f2356c109099d16f624d84f309ce10fc1f0810d2506133423343ef8ab249921f6c1b31f690fa689281111e190e0e2dc81a286270fa425383ee85430a8418d831317990a865fe8321174108ce3318f2c81e74a6c03ec0f307063ce41f682a109c608cc01c867300fa033c1f0825d058a42bc15382fd06ca47ec27f84870d5a16f2150c233007219cc336807d250e351415086a9993e0aec1598ad28543172c1f090e5011a01dc1508eef06ce02d483a45bd94262c7c5e28c670afe372c2158067273108ce03e80cf250e08cc2e586110d52204c33985bd0476047c64f89c3065a3822409c673102508ce16286730b96047c4c38a13136210cc119857f23aa47bc31e46a986d60bf433985cb0d5248e442d8825023e261c21982330afe18f2356c68b2472216440191c70d5a2b862bf8afc902743941b391af219e047c18d89c287db3ce49f4838381e601f42e583e11e7243441c183ed007246ec8a5836906ca429489381111e1e329c05d8eac89e3097417843ed870601f42e580cf09ba0f8494390e309e200e41f683e30222497c78743ed89c6033c6a283ec89e3172c26e84f1102516f658f82bb14250e0e271807d0b96184406784dd07c21a742de93c524260364132826d04d62b8485782fd064e0f8c1f690db0afa15fc86a8382a15f480c1744ae18b96033c26e8ae105fa4b3a570c5cb019e137427890af10271aa440983e30636270c15d8ae0a15f430c86790af21b60b442bf8ae70d164b221f6c4dd07d91aa62e591ae87db4c2424691db1a421f7c2c684ad0f9a20dc1f6837f24421aa2985c48d23b54c2650982b317894b3e1f191afa7b21b7c69092cea1a303cc03e85cb0c221a7486891af01e64a1e03e83e1237718442ef51af8e7a452a868cf3901e601f42e5861109ba0f8434e93c5242609ac308869d0e7a0dbc8a182fd0afe0f8c5934383a1a23dfc96083829e7303740794779823e2642354cbb522aa27ba1c1c02f0a920e0c3de8779028d01f606780dd00fa047c51086db0d51351619391c504964a1a64fc987056226c2354d1bb141901f61a2810f00f9087e39d850481eb199437340f38d5203d410f80f307c24eb464f84dd0b96177c16282a709c6043407d80f92602))))) (q (q (q (ReplayFast.packedGroup 6 0x19e67b28f8f03563d4a078d4c901e2532c59d40f1971e03c44d08279059e0d0c56082af158226841b182f900c2399c3e9932323a503c64d080df21ce2e34678866d019e1a1c5c084db091e11443f1867915820abc03080f0a96b43247ca816d1fe5439e5c889a1298a0d9c17e8219023e292c1958b4f171e0be438694b499e3439c11e8cf0a1cf0d9c1b194c30d9e2e34678855721ce5334a6850e7971e535c86490e70dea4392a6bcb8f0e1a2e42a6ac00d04b1534e195832f04b1530e8d18cf199e22b044d082af16760cbca6154d1a9a21a94350910ea9a3446c3519110a99f06140bc8f40a98f3fa40b68f8a9f071c3c5c74cf19f060d8c1b3821905fa52d4a6390c729a233c486054c7a98e431a7c1cf8306c609c41b394cf0dde2e3aa68c57b0d3e1b3c5c654cf9f0a06b40dc902d299e43927c1c36304e23e0c0d681b92056438ca67c2db275553365c782f929932d3c19594c8a98b532ca628b3aa9970cbca64ca4b023e2682a63d0c30dda2e3aa62c2b11581530e08f8a4a849b10b41bf824c806700cc65352518bde02549288700a983179c21386db19c2208442ac7d11cd621542318700853b0da414e54b789c652daa5fc67b06d552f6193824b05d20b1442481e506d5466e193919aa9770cac1b751c78566471a56ec33115b952e639d84eca96f0434977c0d925dd4cee3c3933a85b31b7c17c82d8a96b4324842836321e94db62f783d308be4db2922d2450a6552ce0739150a9630cdc17654afa22e3e54a56c1af207952ae8ae83db26ce52862eb8532a8b71a142a586cea8331b6c3878700a7c3039c08b47ed86ea1fb2986c1a10652068a287c6270a1d4c1e0fd856f0bf12bf6a2d8c3d18861c3c62040f381e6018457e40f381e627921c9c54f072532b6238829525d51cbe656872f29421cb438a8c42a5d70f440b3805909094b163258244852707cc0fa829292b32564956c90d129e1c944a54b17962e4ab45c6872516b14ab6395872316b52c5e5cc8b8f0e622d72572d3e1028d28f6608842118511f0639191f48ad7004c956429385261ae416682970f821ae42b582450c961d1410848c1954a2a9c3868aa8917f286c50c870d142d210e3918717144d1fa63f492f10e1a4b123f4c1270fcb04b498647d38026002c03447c185261ae43e082cd05261ae42b583650cae4bac28c85a08f830a4c35c836305990a5e14b94288ebf14f40a344ef82da051a24bc327058a4aec125941906d90ede2a785a4843f2634a558b230256047c57a8a3d09c6470c07b8b3115ae0edc58b8401158a087c5948497104239ac42184ab8e164bda24bd4ab164626342719221160204ac57a821f165210e424b94ab25ee2c8a24bc98d02562bd408f8a3d01ee0edc58b8401158a52ac5918b3109c6087c59485e9044a1c2c31c85cd165d10061989306876f0edca568b00876f26340958af529562c8c08f8a3d1662470c56b868f01be13bc07b84e3118222fc24b8063072e108420087e50fd21f043af8859076e12ac58e837f161a043401c808925de031c198917b158a023c10e80c2895726340958af5023e28f48e18ad729562c8c59891df103e2b943859200880310841cb87d3131a04ac57a94ab16462cc421e84ab163a100440f85e70e762ca23e9c98d02562bd408f8a3d1662470c56b868f01be13bc3e994ad1602125c1cb87e9087a4d0458e54ada956488c59154ab825a26328f4c04b2649106620c91e8a95305bc0c08fd29bdf37bc4b2812713ad529e74283b121fd529600f80110119528e00e800f0119518e00a801b0151452630f862b229132b6a318cad0e3a1ccc65a4cad995a1c7c65d54a18e5e312438b8c3c8e5f1c6439787311961518ea318c3ea93b527439687231655527e1e881670ade0f32a4ecb2929371c9c597549995661c4455854978e461c343908cb0a92b02040ce5135a26a428430e909aa26b189430f9134a92714dc2b283b30c521622a48c53b09fa523e1c0948d8f6e1dfaa45c549275d5226032842d0005464e2739192a90f138c98854858b82068a62fc42518bd520e27b80f7252110163e88e6b08095206162836e83c705340f1547f8b7216d4177547d8816103c1d080a4a8f73d8c7be81771e7d51e607b8118a4a717040cf4405880e10142319252a8ef152c2d2547587620e02306c2db0c1951be2e181a09aef135c248868b0e4248e442983e310b218a46bb546da39a334aa2ac0fd01124b1a973d2e70e3e1cac65552e798721c4461d5205a8de1c443958c18a1a35154395946c90731a0c24f883894ab03f49024307860e29526a9c7291aa520a625288289c6712249734771891638ca229c29903f20b6c2298771034922ee86888ba8f8b12543e252b7894a4ada126c48b0499355e38d8d569aa713746a94c5f887610dc62f547380e20002a38c06115bd49562369254a8935124513546f982e1c7c63b546d98961c7c65f4afd80c62bf2a35c5950da951a60318b009b231c1c2318d90a8cf16442995463989a1c6c622545ba8b6313c3938c48a8b71c6c3888c46a8b31c444ee5455989a1c446255453a89228843938a26a8931c6c3888a1e85170abc1455447a2d207dc9fc5407a80e1c9ca23540799721c6c65f4a6b87aa29aa04bcabb012e2bb2918c6e50bf613d41ea9231245d095e199940704ad51060d98fa8856f) (ReplayFast.packedGroup 6 0x4b44d143b581be0cc41da94fd17210ed6195832f06620bf41da871b16aa2d045c386e10d1e122496f43b581be0cc45c74113900647fc56440dfa4460ed408980df233a0cc417e8b6516d62d8438a8b690b9613741f1867329ed0ed606f833124522da417e8b4701be0cc49148b6b022646745b2871522fe215c40085e317062d8a089c0df06621fbc271922116cd037e19889a701be1fbc5cd40df866246744d38b971672037c5ba8b9d0e420ed206fc331134e26a4270832f0662269c5a1868d233a2e5c2be84391672122c21e80df00c60acc1dc8b7f0a0a1404385846d1b96459c23281132395269e8ce8331134e2d343f78b930e1a2e525a6c9a706621c3c38a8b4c934f2ce48ce832f06620bf44d3876116822d443f78b3e96a348e434591cd1691269e8ce8331134e2e54198919d134e2d1c900885910062ce43f78b930ce645544d149a7968e480442c88030d1e269c8e38b5110ae20045a38b391707136c34b4b5186622d363f78b98934f0cc44d38b4724022164401868f16722d2419887ef13492d26245857d27f92ce69a08b47233a0cbc1988b8316722e245a68b49133d2d363878b8696931a3c90088591006471c3f78b84968f4674195832f06620bf459a8b5716a21a3ca80870b0e722d545a9923710b2200c5a48b470afa372c4ca4b49a4522d242e584dd07c619cc2f18b4caa030cac1978331166a2d5c8ce8b5105fa207c5a68507090e128c4ca8b530e2a0acc59e8b54a9f709a436652cd9ca6479e05a8df6a33b1d9c4cdc73b133313b4271850708e24c3a4bcc077233a4c92433c86712f2018c55e486780c201944cc476786560cc43b38b4f06620caca7f47678ece0cbc19882fd29f253d409689a9134e21a443389a5259a1b8426b849110a6109421b8431133a26644cd91692646026c04f91e6a9f30cbc19882fd16762e445c689a129f22e3a3b3d4fb0ece0cc409689a68ecf0cac198876729ff04b44ca4767a9fe1c44197833105fa264c93b812d10ae25e440082f90ece19b439b82cb0d9e51448d194b4932704b44c954ff866253f609689a8a9f71cdc19880f126d153e624c82b30e1a2cf45c0d341170153de9a08b62a9eb53d438b8723173953d65cd87111731052e8fb814aa9e71c3459e42c1826a159c16054f19c2a05d47a0536985960dca999d3331e5603bc702533381da03ac733527b90b61f5493d4397872e107c2f3933326d153be0519296a9030cb4a40507382da41ca8c8c4cb07f5364673587d10bce109c6c84855893e46423e4c6db09ba172c21983d30bce21543e454ed81464862a75c1f703ea51e2a74c0ed167951d60f49494a5131a542425071865a4fb27eec6930d223f727edd28920e23f6c0b58f7aa5134a247b581731e894a260b6817f1f953f7632d92890cb10a2e06f828a9ce300a4a3a4df59ce238fc0ea8df49f8b3f740c18fc4a96f533c71654919f8e3b840e69008a917081ca0e5387852250729c2c0e522f5036e19880da99ef08d467b530f81ee4c3c01c810c9d270dfc0388e92849b13641265383a97217829b6c54b0c7e176a97ec53b075618741c094030b094a162d98643248d17762d986430bb901fe089807f24a351f4055524d958e2aec3958ac08a9f153c932523f83e24f2a8cac5652329485e2b2817d232b16249c180ac8f3700f43cd846689fb05f427e5047a7f2023227ec565076200a42a0949109fa173c9c2477d805a1df206ac74b005a112c06a42938c8a0a4a5e9c04d00d10a4e1498216827305c42b28049270d03160628138872300f41c891950ced2f3ea458808978f15948234bc388fe1b325dfd4030a111dae29385e081ab1dac06a4bbb874a01aa5d9c44b005a034e062865f01a52eae09589fc974707bc97e44ada4761212189c5d10625101e1cb8421080d12a62f7923e889f0f4c227445f884a17bc92887070952117a253c4910d1612b42538852967b19cc34592169637012c90a4a5d85ca49324dac6f506251c262f7870891cf1ce42814495892a19cc94248e581ba46423eec4a30e7d1d864da876102562eaa3b0c0c714ba047c4da40c7936a031c0968bc683c3135420b936c818f03dc4da88e511ce1fbc5e78bd316362b545d186e10fba2eec9148bb3264652dc045808905fa0cc40638063167a45ec10e8195011e078442d94e5177e1c220f0d22917661d848f580c303c210845dfc5e51cc62efa3eec4e324421f7256ac0f7065652da3eec4e301ee04345d987ef179e033c3ee934117851f763ee8ad4a9cf40241b3903ca9cb0c642f786e10e1124ae48e9489125528b625283ce862f28b418b8319148128b6516832315cd538e560812d12f153860a0813d0535537e38a87171641537638d870f164951d629d9474a9b711e4236848108e615b41df85a2a9b353647a2817d27d153660a1818927d1411e0a993830b0d391e82383b11c8d3e7e0c483b11f3d0e1e272838707f5535e88c903d039e3fca3c0c4db0ce61e020f1c22103c5533604c81ff01fd532e8c685b92342068aa64c37f0625531600b801d01510bce0a0813f05e5530e2c69282a2a708b4114823115e52c2e58585a8a1cf13742274b0b80fa2c2a5f3c51517cd3d4e66f92469b9b04f409f821099e30b5c0e5828516691f8e3f191532202184c88147e3a20a443431491128cf319e497c8dcd2011)) (q (ReplayFast.packedGroup 6 0x167e9898b5482d3221c09589128227044c0b4859f0f07252c09688868b3f044c0b4888702d2044c2cf886509c60b3c294852d0dce520c3c1459f822605a42cf8b548f071f6c45444a78ce6250a089c865094e044ca5c94a48ecf1c344a944a7894e044e68d8112894f044c3ed886483c307842be88bc83c322d448e41a5819e037466088a28227044c0d2886502d22184253886106ee148c28d89411a6a52e444e88a3113e018c44985a50b063a4a089c1a510ca05a416785f70882007c00c84f701ee470c2cf8767046a02a48bd947908e2044c6b08d2909d207823b3d1c301ee13dc16784411a5224ec26884e709d24ba40f0876706d60dc4153870b11761a2c3c188e9129e24bc18a93b28f071e0c4718943062a2cf23c1c8eb062a237c3c188da91d71a2c59e8853082e249a45dc8bb12b5078649d88eb03c2254c39188ba83c31a2c38694e50632216442e880300e6248c47181e111b5248e974892326d621fc8c28942924721d4496915491d724ec474894f125e256c18a871703c122ee4758953111e24c44a2868d0566105c33991f490e740e480a81b31eb91f26819900f03663d5a2cfc86500321cec3e48506834b0b3c22081a509e6138c491859e8f9311c459c459f82d2069469a85f70a5214b4291851b114e228c45586890ce61f2444e859f0afa181445685e722891f2645388ab0e4248a444f87c9115906960d2869b90e62292253c12d1149117ea6f899e834b21948e18169059e0084296825901ee13dc2948441003e146c00c873d1a5213a42ec81a528f20dc405481e912ae406a0d2c52908820b3c07b84f71a5213a443291c302d2117c296873d0a4600640b38b350d36008412c801f06620d8c0d281690a36148c2d0837700220064034935726321974628892b19da42e222fc8652386148c00c816702d217dc39e836f05fa044c19888bb084a129c38b845e894f04b4447445f8d16129c22f4b3590ca007c00c847122f62cd48a8494186ee00441bc801909422502499c12b111d2416095888290cb24cc482886496c719cc758490589c614b416785290dce520c4824b55823e22a25a6d03d210a06ac88b486590ca2d32496c66d06ee24b4339892716a303749d04b4d92662d1e095887e9687019474d494180d20f22499c419128213dc16789329283250444d49a7893a358249cccdb04da34f220cc58f121905a60b48419127204b443a4939934e05a468d852d059e14a437384e9290621ce096886090cb24e42c7441982d224e420c858f825a21c220cc1690bee269c5a384d507a6355c20c812d1105031e8e180c688330b2c2fb8169084a269c5a3801100321cdc20c86cf00d21674096888b10ca21cc38880651d4510660b489a7168e19b43438cfb025a1354445887b10e61c44244858e82d3269c29682cf0a521b9c49c890d059617dc5a38021169a520c07b91c309d2096447189290d1e0c540b4811906de023c3858737083225220b4c5f70a52007c291801901be0cc404a85ef0c1e02a40b48b42969b269c6744b47911e04b44a94b439dce3bc413e8ecc9353059c10b49a79272269c3f782cf126e226a4d3c9390fde250608f8870927f047c43a493992722416092890492771b8436f895a927304c409582cf10fe24de27b89338882138c491c0f71a51241609588609193128c39a915e916f019c73648a186ee0dec27483fa90ef13cc27180fd252117de2fb8905025621da2fbc93f0bee24ec49c893711920a9c45089330ce622dc0678de3128122de46482a7114217dc49d8933127224dc45b80fd021a13a449189410f0719cc26b872309221e0a450c939126e22dc6b0887708e2048c8dc88a0919322dc8ef88b701fa2324067810d09d25292464c5f7127624cc49c8937198226a42fb893b126619cc49c89371c661f647358cc10a5a146c34487230a52007c00c89410f12493c17e836b046a232405481a1016e074c76e4939916e17dc49d83770a5a146c27193011282033c91e868b0e1a34f449992c10f12365c15382fd1272237639d836e916f23744509341116d237643b8b43024624da45bc93f0bee24ec49986730a5a146c34489a711ba008412c88770022148c00c88b702ce01a40308e651c720a140a6811f1d1e232419888a0968724fc2fb893b09f22504386807d0fb652e44914b39a2a245ec1989324934f269c162837710ee34cc8e18933114224fc59c836f0e761f6a59cc5f71276126417e89410e1a53a43c44b35866202a24d4c43b1271269e8e18d1b114117de3f78d148beb1a5427b80e7211514362fa850d0bed264e4c990d11969267e596872d164d264e9e08c4f0e46310a3c6ceeb1d7e06146fd469783de17e2232c7af0f1910f612191ac876b00fc14040df865e0cc406f89930662037ca7e82fd06620ed406f9341233a1c4493b885d00e610f409680de887b268c4cf843b19cd037e1da80df066210f426d8b80887b0bf41da833101be2e448ce8b8b0e1e0cbc59d868f246e215c400832b0d2e2d3a089c0df0d3a53e421e80df233a0ed4a4b832b065e0cc417e849109ae044c59a8b5708761a3c96a4113876a135c248843d233a037ca4b832f06621b7c2328b43087613ac08987f488cb135c248919d06620bf43458d7710a619cc9a0942e887b037c8ce833107710ed69a080df233a0cc41da83b99716) (q (ReplayFast.packedGroup 6 0x11cc23b81f103de07b42098ceb1aaa047417788e90222238c53248e9857a34bc0f681ef1aaa33ac08882bd1a5e131c0f68d5108ee07bc08e8473098607c420988e305f22a6a471c2bd1a5e07c46b381ef19d60ffc6ad48df8d46087a46dcd4711b602ec66348db9a8e0af4697813d11ae02d467544ef87622c0215ec2bd04fa352c0a084ef11ae331c05e8d5a88bb35b4153847508d211746af44ef99d602dc6ad445d8daa1a9469642bd9aa213bc3bb87a702da0d4c22e82bd1a0603bc01c88db198d23762a6923c91b7131c23b84b508d2329c08a850126fd11761a9845c89df10fc277843f0a92150c6ac874d1ac513be277802f1ab21d3446cc8d11aa1235e0188441088a01dc9bd48d591a2347c0d88d0691a306e40d68d62919f11a49eb48cb82de231e2b393b5118b4f242f948bd9756309245dc5150a2e181a45acdd307623752456c43708763152455c43f2411229e34e88a69153006400f80a4914f264c43487170e1a3102451c48b23ad227644d8cbb0e5232fa44dc7130e3a32e244cc4330876314a434c9930e3e1c643898cb290b30b8c68646a78d4e427c31390a28d4f185430d909c8c1b0244985452390d200841bc837b0a46102c2f288d70a3620742f188d111aa232c345870d0db61834246867309b6215c42c858d1002200c22686f90d4e171c2bd88f1252622a2291c02106f20dec29485230c0e102a434c8cf025a21a244ac64b0bbd222e38794c0910f120c656429d86ce0a72436c70d10d9113e26e844e8a8b15145d948838c6a45221c2c549070921ee103938690ef16cc9b6477d8a8a1df2306c70d249d0f7e100860c810f021c1ef4839810e51ba3e2c4e5107117e60fd85f90a3e4dca12bcdcd04ad10d621a87c490eb12348ec486d89ba2f42435c737256d21962198eec90c3332c4f443e38e1a0f8a3fcc30f173d0e1601783848fb715bc83894288547056c151478389d2139c33b4767809e48fa104c20926ed1c1e7be817d1e7d1c060e781d9203d1bee37d87011ed605dc7d1470182e205ac84a46fb9ff23f2c0c18f4482ff05fc37d947b02e605ec7b6417f8e023f140bf81871f991c0679f8f3d031a3d1a37dc16b02e241ca2fbc13f0016007c04091708beb10c421689e68b4b03ac793444f8836113a253c0350465117607682bc88af2a7c55386731549078653e8a750ce629ea089c47f145901ae253894e804301ac01081131a35046603e89288227004400f891b004224fca5c87da80d7008408781190d3a17dc296801f0a3600640358113122e243469a8689121219cc05380931e0a250421088fe82270494010406b824e0086010811300d6078449b88f4880b110469441e180d6008408c81e110fe253c20291c32372238c238868d056635844a18457019e1d9c960445780d6078408c8021080a46e42388d611286470c471894f10fe4c8c49489530e1a0acc26d868d15064aca202c1e100d6253c08c887f09321a7448692ad05721014471868d08ae11744a185a5256511764a7837709ce117433692690b4b51b44a9445790fe238c346890d05721a74956894f019e4b0406e8942880b1e7401041e183c211c490594a4845f193428341e18042007c00c91e101523592035c021113a044c0358782834b1fe4136845680d70cac98d879d034a007c00c80a9002201ac08c869d0bee148c28d822f046a07bc2d2935503c2109414093e8845f004400c806b0d3a148c28d81670b4a4d54140865c834b269c432832b023217dc008812d111621ec0d28875082e3304067930124064cc20d2c88b2646033c2128cc082d317bc1868706804304640b48113113217dc01080110032007c4528861115608bc44a8425080a0694980440589ae1c8c24884eb0fe239ac12591dd271222b2117c4d70e46124421284eb0fea200c1bb918922aa228c3368b5082d322ac69a811902d2226c0898899114619cc26d872510ee1b64456868b045e4acc41b880105f61bea117c2b910c105a60898899023234d427188a3260222ac24680cf115a1e24345870d1b2e0bf495f88a7054e237208cc169045e1fbc2028119045e17dc0b48529103a148c30288ad1156229c44d85e705f622ac45385290a36176c2e69112880b04942028919045e1fbc0b44405845e138c092822f02d217dc20285f50e161cd448b89110bce024c21388868beb05a4281822e880b05a4473822f910633a408cc883045e21fc0958118845f04640b48933094617d42fb8405045e04ac445422f8e3a179c213812b10d60c246c88821045d1016271917d120904660b481190fde207425185f5022617dc47788d91222109c48b88770a0e1b6438589190e02179c42d882519990466441890d1106044c47a816912a60cac08185f7003e006408c80a9080a179c43644058656040c08c808f12a61014436c86d12911016294852d0a62148c28d842719f210144108ccd129d22a6463837f1189227e25283c6913b04b40988870911f13541e986db1bd5220e0b488650bee007c00c8425024e04b4098886110e20cac445888f26361c4404780a910da220c2f388879bb62084666486d8e6e2b72380c5e70d1e1c02432c1130f0704b4436459f88963cd20b4c11311f205a443283290f0603f42718887003e00642cf80a711274544238850090cb05a408988f901fa221c00f80190152) (ReplayFast.packedGroup 6 0x28a6514900703663d42514c1ad03523d8a4f4cf3b1e7a06a47a049b7936e3eec0d38fc6936f06cc0d68fb68f5b0ea43d649a78c06008418e41c5838a3eea4cfc07b1b25264e04c9170931710aca64495b92b603ac0768e3e92b738040778f1c92af0674a4a80850229254e24884ea928b0f549b349438b6618fc66c418b83163dfa14fc47708ea0a7a4a0c063146124fe595857d160524ee3939448926f24dc52049339266047c49bca3b147e365c51b49339316263c6cb8986926309bc44b810d002a295218bc317275124be4978ab715720c54564492f925e0c641888ada925f2b2c18f8ae68ef31de4520492d8e4e2cca22fc45f1652526c591492b92f6047c515492393060dfc4c3491d8496056414d466b84a619aa254c09509511f7628087dd0a09044e947859d0225246e26d86db0e260ae43458673240e4aca48ccdef123204b408f8a76923304ac6f742a991f2462c1544911a05640b434f902485530ad415489b6920b039c19c809c91ff020405448f991f225fc8c5898c91f323e456682b315e923e6155918b15ad024e6318093151523d62a885a091df12941e4449389264ba4244848f142d23a639388e891d73a0c74286ed1cfd0b5e87a90b505ae40f2474c42f2676377a468c8d11c591e1e3c386f891c714dc2d68587289617c2468c8d11fd5236e0e681d51fdd2366729817d20f923460c48f40914f0cdc04e489b83fe5252434c6550e852036914873c8f4f3124623870d18891dee38c889a8eef09e416644ef9bba37943518d9e888304fc22184410b7247ca1e6c5b3248d0816148820528250b462398469079d025e04b8d07048e0b446b58777012e341c01f8d6b198e11cc23a8469231e099c1408d591a9a15446af86d3079a1a8c0c884ee8eef025c68387772346357a3bbcd03012e341c8c78d59089611cc23482d10af60f346638d59076210fc07589e485a31ddc6a680971a0e131c262847508d21dec1368d6b27e6513c28a855704c2357c3698d511ac6352c17886a30dea2cbc602817b05ea0b446978c4b1aaa013c9f6832d02cd1dee68187771a9a025c683843f08ea11a49f9944f231e156c6af8d591ad61b4c22586a3163a05ec94a8d2e8eef025c68382691ad6099c68193f3231e155c12d8d591ac635446a586f50a891dd601b93d88ebf14f40b885650b1117b62639270857b0e9403841c7838e4e62087c7750ebd025e04b84b508d2140204bc8d9021e025ca2182bc8bcb229c43490d1187d0af615e8d5088bb05bc57242c388d247ea15ecd6d012e0af4336810f096a11a437788d123f635b41ac88a708ea11a457e8c4b0c961b3204bc2bd021e025c6a684c7098a12d4234836306d235541778d6d23f635443778443088a0b1416582591a960b44a1a42bd9ad6025c6a684c7096a474208bc4b508d219348fd410f821e351a04bc09711b5043e0d98d50812f0af4697813d0886110404b8d670ae61d9c6638027030a043c1a288d90b6614cc29a854b0aa6051c6af8d6b0eee1a8c3d380ef0585043e6a88353057a34bc04b8d670ece331c2b9813d054e110c220847308ea11a408785b30a66152c2a985551abe35ac3698d59079a1a8c1d88c14821f238c15e8d2f012e359c3b38cc7030a043c323823e821f35b46a88d630de22bda04bc8e3098611cc2f28117021e025c20580aa812f117408b85e511c6354415e8d2f098611cc67584130bda357c2b793ed198e061404b45ed88e6130c2f2841319d6117408b88e31aa2061c04bc353012d117622e8117021e0af469783671aaa04444758cea88bb045c2f288e3057a34bc26184731ada17b437f8d5511d2117470387db19d6104c663818501de4e5a22ec469096a35b48fd8d5106aa045c0878d5f0a7a061c2b186a50c36161c40687a708b917b62f685e5057a34bc26184731c0e104c47745ed88ea35b4153846911e9045e23984c30bca102c08b88e311de23e4663818516322b242f685eb165a1dec3278d5e91f3045c47182bd1a5e013c9f6856f1abe061c58c8d5b07fe4c9467548ef91c60af469782a708ea11a46b688ef27da15bc47acd5f0daa061c3528b3091df35444718473096a11a4663818503722c645648d630bd62cb43258d5b23f60f3c210842515fd045e2f284c308e6102c08b88e91ada238c6a888ef1abe061c47a835315751dee29e843f0ef523d64778d5f0bde17a447a477b998e009c3af877b0ffe161c2c486a3074a0ec46b5927d1ab123d60c38d5111ea2c52477c8e3057a34bc2b7864f27da331c0c28abf145123a64718d51057a34bc1aa88e911de15bc9f68cc7030a2aec2f78aec91df1c2c153847508d2357c36a86a5185a2d6a474cd5106aa1c2c2f282bd1a5e0a9c261847308ea12d423484131c0e357c36a91fb0a7a061c35285630c36161c61f880d025a1e9c16141178bca0af469782a7098611cc23a8469022e35541b38d6d11d2104c7038d5f0daa061c352821e91d3238c15e8d2f098e11dc47481151d42504a474c1171aaa11a425a836723f635b447188ef0bde23a454b48ef88d212d41b391fb1ada03c4474c4fb1ab5045e2f288e31aa2131c262847705fa1bfc1778d6d022e23a418c88ef1492179c52688f58c9a2342477c2bd1a5e130c239841311d701dc5d148e98bca130c2398a450bde102c53248e3857a34bc26384c50986)))) (q (q (ReplayFast.packedGroup 6 0x1fb487f41339f2a13a403d8dc31b8e0bac0f28ff30ace07a4781804903ce43d40de85430b5a0f846e08dc515ca0514884861707fe17cc40d881907521ee440881570ba60a1c1448285026650dc87f413382660dd41c283810fd6122c33883a70dba1982572c5430b5a1fb487f8ddb0c2e44223f6c02f15c900a688c91170b5a359c1f08e851bbe378c81e81372346444429b8563231e43fca538d6d00521fb40c882472192446c12d865f2169378e74291170b5a34546b383e10cf63fcc8d191110a6e184c0be8d6d1bb7370c6e38dda9bbf3a147ca8ddf1bc63fca6edcddb2212231c7814de3a23205bc88b81af207a009c2a18de315ca3c0a6f1c13f1a2a359c6e18dc703d220bc41c851f0a4e14a46ed823b09d218ea6edc1e900f6376a6efd1171f2a06bc81e807b0a863a1488c8d151ace0f846e18dc703ca377c8888ad71bb635b67428d6d21fd377e68a8e071a99376e1fa82ea9bab329c7814dd383de012c99293f92481373685a874b0cbe4a926e5c3ab0271364e01a93449b230fe41f9823910b20d740188257194e085212bc54b027e0d740279429260e00c411c810504ad35de01a942c9adb529c73894031ac1359e61e8d669ad704e47f94d67a21202f47424d65a67e4ce26b1c57303fa1442456c4311159358630993b69abf0eac1c04d5b8aaa49926acce851f2a2b5c0b7854b23823fca6abc6b925d535561308f369aa301ec1754d4d815e3c0a6a5c2351231351e60f8c3306fe304269ec44b01e534360308d0c987b1f4c8e94bc381c6008a3b5cc3d0256285217fcbc317fa0bfc5e645eb8bd617a43b545eb993617ac5c84d3397fa2f341888b909a5f05bc7f94d2d939e01944bf49419282259c032895c9a5325a42168966928301844a04d15a10a03048844d0d80c62bfa683c06513cd340e4e8807d13b5298e19682c906dd29065fc819517190c0e6818d0714c60c1452080610605298e6488a629a0f331c4b24d039a064e9c9d6830f00ce0c0a681ccc713be0c6c4de4b0180fa2c0267dd0c91f2a52d40c287671d09336666c8caf0b9e322a67cc5190a4e176a676c5c10dcd33ae5ee8be10ce62f8a674c3d7231a4c3459e4cd98b9a17446434b7782ea3d323b5c5e716ed1a6628c876a85471a641514ccd999a287c2e889f6999b17342e789fa999702449ca4cc780c601845744cc18bde106c04a91c8997f1cec40f4cb18662100405192a6995b0d941b3906a914f394c83d83ad20f117c608188a682a7054c9e485f0994b1a8c83e441f8b4e41f21cbc41f0afa0e5a160c2c10f0918ee56183fa872f179c31d88210fa239ac1cb4ca380c601944c84c9180c601944be43dd94aa0f72154c3450551321630e8c84970b1234a79488788ee221a57ecb8515f92ede0be94928cd70de45db43cd8dc619aa14bc64107990a4e14b8292979f0f54a55402b80562f3a5a4c721169104e629e8138990b07548ad407f899601fa641c05f29b1125620a849499030ecc7cf45c5827e533218ed173063a1712340c6e30d010c0e4e6830312ed231e1ff81db118d0bce91d82f282d317bc93d8168880f17bc203440387a6100a5dbc51b0a5a2eda209c37906f6104a62ac3d10cb9100e20a840296ff3154973871319451f162f78b7e85e7040c19b82f3114d139621f87c509ca31fe8b9924487130e2422d4c638d2a0b1c3694c55a5ce32925dccb6f177205345844c51881a00825b2c5cb16c930b62c88658983b04f409f820c8ebb1a54163875c97e3090c2ed4befa36a4e2a5e8c69509461cd43684a43861a290a5e1c309060a2e825dbc9a706f64aa40104bb3a2023e2c0b88fe8973f11c424186cc972f2e5c389871f17952e5e5ec872b17992cde513872b1435290e1a28309166e290a5c9d16109fd2e26050934e970f0ce49f047b38f6611425c2d3c7287e1cac3898cb09707173c2e68c9097033b848d8900896ff02540f14b758ac64bf25b5cfeb0c4e3fb2211c42317ee108c5f48423083e2fc25b2c42f0c710406080809f00452c662348b18880f02542034b5b82d63e2a5aac42d00012cf626484cb05d92c1e30e907c95871754a504a8d8aa2156c36949f386ba296a209c4130041249e8da8484924b249463f812d13e5249697b870b16aa2a344938925190a2cf460e87390e76320c64091c315aa27cc5db8bef158615fc5834b55823e27ca48ec333058e038c48e92f5234a469a59ec12b13e52ce617e94b29247248c4c0493f927e2cba59ac5cf161d2cc60c881871c3d2c8e0b88e2a963b2c7464e85eb17392c762f493cc963313848f14ae7827604f41e5865d116610dc45c4adda422385256dc1711fb12b5e7428f9503124442566ce7302fa3f82565c9df28b2275a55fd2e718652ae63988719164d2ade4db816b02de2a9a533c4bb05e129960d3903a8f931f2453381ad14c9299e5338f8a955306b48064aa79ca606b471e4aa59e46069c78f4a8388da11bc2bc41c9a07207247694a678f9206a47b54a65a066069c83d4a5ba4ba296c939908494b74b840d48f7494ab0de41bd840b00411d4633c875114aa06a40db8f5a94ab3dbc0d88f4e8ea319e497c81b9202509461288750949b0a8452d8a67062a2aa2524c6010b26196251bca37081528ee2368bc2946f2b443018839081928ae03d930c914713644514a2994523ddc80e81a720d5) (ReplayFast.packedGroup 6 0x20b441e4b2993b21c4c50f48c58e224bca41ecafd05963452069cb95032e41fc01490810c2a00ac069907d07231f1c841941116520e443528c45056a28723d3c7c72822420a1c8c26920d5034e5ca80d3244a169a069c197172a00ac2a8802920fe1e9c13380d304d20e4483c47a786e61cba2a0cc9311890ee6134908281a7099c7918541005a09a412d908301a6419a0a9c56702a5065e5ca8cbd22a60b2c014802b07722e5465e9153032e1e9c40f83710076022413482810a2e4c3488a822910791e9e0cb82290f4d32f61b99153172b33ec0154b2b86fe43ea44ed40d1729072659581c916411e9ea4e8b208ef71e9c3bd889d0e4a32f26a6d2051821324e6498c8d0e26322a649c72b0e3e324a462cc23184a1c4460f487b918a288a1dccd4d10f600ac0148653032e00ec9018d5500d2329ca0f80ad0771355691280709a9b21eca27802a96532cac5798725165134561b98afc9a1b063c0ba8fea8a8b1fb47418e050a8a3982069c44b0dda034a67dd1a30ca52f0ea7a8b9127f62e3a5dbd44d292e4e6c65e4b5d95ca34340318b158e222c12572c9890e222642462d315142d21ee01587b70e9520be37685448fdb39fc3768e8282b305645e147eba7ee2d723dbc03b24bd1d2e05d91e683931c4459641c38ade1b2c6ab40ad8392070c0e08efe805702b4015907b16361d2605b8ee0805702b472980ad0cf23d94015816f1f8e06243a5907c8cc306d488540ad815a1d24330475f9d7602e47c54749805605ac58d92951d9202e47f4450f8a1e38540c78f8c8a1f060c0c08e7c815b143c3a480ad1c291d26287802b0302479a287c02b07de17e433c43efa9e206040b58e2c805700a401583ef20fe420472986150e92195c83d850f1dc2508c1ff8b148a1f195c3a4907f210218546b98d750a1e19e23a4c031240619e21f7c0290cf2065c32b83ef0e921fac6898f8b0f6e1d7a3f5c749005219e432b83ef032e06d46da80c50f6f2ef4287c07b021e07fc287475f81723aea330c0c11f15143e9a386ff16590e062a4802f0702500c3af43ef805619e490180311c2a06d473f40c5816a3bf2015c02900561edc83f908120f6185c6b98d750cf201ec1c280c5021f13a417540c5a0fe16b433c81fb0cc23f1a058c85928ad00ae01480b100563d9483f908120fa009c2a180c50ac6358428783a507620fbc84140c5821e2022015c6790e9200ac0568f8f1f1a14dc901803d1f120ec49dc88070a7e071c2fc80c4805719e40da910b0a7a06d49018039007a3cd487d83b100564ee21f7c3ef20f102c6014867900f6195c0588bbd0f6e41ec83f8d732102185c2d688c71dc2198417584e309f633623dbc7b70f7302fc88147b7836a02fc7c540b18cf202c47e3874ba0f64c1c0598ee081631d2c05f80b11df11d2e01486570cf21d2c05f8fe88e9701ec0fd8055229a02948e192f715f91d2688981b51f211b762ce85e48cc3159c0de81ff27a646a49a346098ace23149e943a7827e45cca4240c5818a3d021c2c0af1dc1065e3178623222503167e381b51fd902b60588eba80530314a3280291a2a03143218d671b86371c7ca80ad19f6065c74287671fe605c4888854b29b61d5c6e483c50d721214143c03117a5065e7ca85b30c86017c0b78ad71ab23fcc2b48e0722d21822056c0c5005234546b382871d0a065c81e87671fe63e541f983851e0619848888565074e523405646618b66190c2a5856929b6103430243858c8607dc11d4287817a44220cbc0c5005234540f5835c818b00a468a8d67222e1984888853707c2051481e81370b5e0e147ca8197048e463c88d90ff06ea031474287671fe6159414340c5a31e43fc0be81911ce23fcc86487b510f6099c12d87491e6e42d416b80c4832f0e147ca803b028a40f42d7853707c21b7474287671fe6463c2b290ff032e08ec3089109075646546ea4197a31e43fc123911b0ece3fcc0a2903d037a2c6c0fa8f0300ea02b43bf80070f6e065c3a58d5505ad1b761c28f9507c21b747f99109176e20243db8e71231e43fa36ec2091a9919860148d15222e468c7ca8385a95a05160f59350805300a4a3280292232359c7ca814522220e147f983f7074e442487f87bd0c3a0eac407875e874f14f41f083f7221243fc0178d5e870b44640a291110ac63e5429e80291a2a359c1f08385207a0fdc88490ff0c3a00bc1d583810f6a1ef43fe880f190a16247818dd315ad0e161c28028828b3e5401491191a2a359c1f0864b0a9619847f9814529ae0fdc1fc910921fe19c474294db245e0a24a5a8b1b1e060ffc28283a68ce31524017816f008e0eb4a4793a28cc3381c781910901664a5474243a7962a10ec58943859a2a07941ae42898476090458d8363042d051668a8029026b192c099c5b9235900a688c8d151ace0f8488b85ad005204cc81e8137035e3e548d1824727e6444488d918f0a6a158c87f8375026a4a541438ff2826b43fc1ba91172232444488d83e1252a3fcca6b814500922c6c7814133a22e16b41f08133289e4fcc33d918f2222145c29a855b1fe643fc2b1882f223604d41ba8f030092076c0a2828782f64324133825b1b9a3cda0a2c1350c26158c2d693a3178e1dfc40887eb0cde174a099d1170b5a370c6e38f950a8601ec27482eb03d207947818ff30266444430981711bb6)) (q (ReplayFast.packedGroup 6 0x2db433e92150ef62bdc05987ec8cfb07dc0a28b6d294606f42a085e50c8a184434189a70cfa49b45954683837a15042f286110ab21a0c595cdcd157e2cac6294d5f9c2a39fc0d78e40962f2c5c2a74d159aea440a646cc8d1f1a38540c88f76991b32340c281871cf9323686081891ccd322e05780b700012dfe8178f87035e43ba5aed2150ef52c5e0bd81711eed2c365888b0f0e1a2c320b1c16302c214540048280957f2dfc55f4ac5958a2b043918ac684930924417d1a30ca115162e48545162e05f4885910f1e6620bc8584b179fda3fc478c882f1fa9234658b8b5d15ed1dee3bd88d098db05840b18013278531766b38fec98b73e340d7903498a7442c7c781391fd91dee3bd817102fa38525b7c60d14a12db65998efc8ceb481433a871318d92cce75d81af1da52c5e0328061240a341a57bcb2516661c7c57b4ae59c823a040ea8df68fd71fac9ff8b8f0e3e2e7247fc1cf1c59232e096897e8ef73e3473e816f1fd5172687c8e7902fa3f9a2c9c59315ca04ac0968af08b272c940988af6877f164c1df8fef039640e22c9d02f21e2073c7f2454f9fd63d040c38fd8877f07640e98fba849300a43d382490ca10a4e08d891880a720e4a3a808111fe014c02b840b237202aa124c6110a9e444c8818f8f049240dc2d88293046a32646f38fed039e0efc77e83ff1196485473f43bf993208d488191131b82327c8e180f701be0bbc87784fb0dfe34ca149d0370b62440c6db8db50c22164c0de8c990b923fb43bd8efd07fe231c465816d1cfe430c018806d077e0f14143829309091dee0de8b1b03e639fc877816f008e1bfc0a945c9a206381c77e85e50b3a02cc91a8e7e8b27440c2c98fed039e2c5c926859d02de01c473f45939c0e15bc9f68efd016639fa124c54f1f1e440c889861100f6480c64c80311cfe164c11a82492532515c41c8fed0b5623fc0b788c71df9164e73f9103046e07a40598efc8a9f17243bd82351aea32642a7859d0b262f0c0b288db00ee25e464f808d250203dc01c8b61896e04322a7c54f1b7e0f945b6859102ca359c5dc8c9f11b62d8421b8b6e9773470c27d8bb896db315c21b8c8d191632223bdc5c9046e17946e6859d0a9d172662e861100f6480c64c8039006200f42e4823504924a64a2b88390b5623fc3bd859d1786248c62d8d6c92473fa471680b31d911dee20780fd0ef6248c62983e516da316e62d8eff01663a0262dc1d903b63bd475d8df7065605bc9bf4c539f1243f473c8ef702de231a47fc8ff014a102c24091b8924736bc7c590f71cf63cc4455816f01d6248a3bdcfe91c5a3f9c3bd83ad18a631643888c5a8b93480c01e80310c2208dc0de81e903ce07942a085c90ba241b43bd8d1507ca3e2487e8e791dee0ffc4654d15a20a00047c586ff02de2cca62ecc5d0b3a16642c98d1491b7236c7f78fbb03aa3b2268acd150bca08d464c8dc1178605946e38d669a2b133426484bf0972170468a4c5da946153c52a8d5f1b9a317246dcdc511b6073c77f4dcd846a15046ba83e51b7d317652a8d5f0a9e132462e8dc1081e35d46df83e516da371e6e281cf035e3e426e2d03903b63b4a5b6cb6d084a2dba6dfcf89035e40c26bad033035e3e2a62eca551abe31742c88c9902ca359a62ec4c90bca08d45e18dbf193205946b38dc1081e35b462e8d749b83326426484b9264a01dc052840b09024c3a6dfd3670ade25e46b38d6d1aea10c42e8842d18d535d662b8437084231e26b6d10503b63be26b3cf41035e3eea6afc5c12532001411a86e30bca165ca334d57876204e2594cb290e1e1c744ee47c78d3e1bb463947a7a5ee00aa1c8d06b06da05ec1038fc680570e449b4802b0cf32bf4014402b8056196a33ad20518d5150e7708fc7292207060248bc68057070401583910052468c33c87c70402355c33c87c703fa3f1c1018ee1009206f483f8f650a861a746af86110f4e19d483e47a7a6962f1a33ac60300421804100807b0b7e165c29981a301fa45cc288c25305d9107e048894087230704014802b083e0e44397907f0cea1e9c83e43918e5e19e41c885109ac305bc72945118cf241fc2888bb70ad2189c83e441f8cb600ac6b08d672346107a6b3c65b0056468c3e34d618bca00a2645c70d1915315e6298c570e4631626afc13b027e19e20c1c18302d605dc7c641839e82060c7f54d598dce03d433482729927468c14082cb0d0a1b3a3bdcfe907ca3f9a0e0c0290382324c3bd4d1580f604fc0d194a5106133eea7d86d48ef7070401580291a2a356433a8cfb0ef60dc41058bb71aaa1d2a33ac5510ce9356633c81fd040235642718d5f19f60dc43bd4d5f89fe169a6accbb70c5e117c7c7816b1fd9355e1b88afc9a2b22ec33a8cfb25ee2eda67dc62f0c6a442a0e0c1c100552aee116821d04522aea65ec281231e140e28a851722ba183a0e0c5030cf22b440e04b9598621c4461744ad89ee12b241ed23b22f51f1e9a886788ebf48ec08e4503a346196a20fc3910cf1070606281b50ebd06fe0e08ed3037e3b220e2c20b06e107060e081c4877336fca228cf4872308041b84197a5ee1792069c2e70cd20962015c0d307721384014802b032e2e54281922720fe420430a8391083d0ee65ca8029107a2e540cb8029005641fc3978373234641f43e383b881a700a45ca80d31927) (q (ReplayFast.packedGroup 6 0x28b433a4385a59a1d2c1c248c587622efc738404d809a20ea0dfc1bf2921209e2ce80708e5b369c9c787230e1a2c9a365c6b90d962f4c90780708e5723640bb81751cf9186e0b6816b20d5185625d91908b7b0fbc6b08f648b774fcca27855b0d9d0e1e6128c1f0e2e30820e4c387039116ae5798af10e362be20e0c1c1176d15c62dd85710c09166e5608ac70e222b222a2c6ff188512f605e88fe870f53744968b2682c715bc47a40338aa21b3a015c02b006615140b182410116324c0148387006607021e1c12712e10e1e0158029006615140b182410116324c5db416382c600cc015838703ca08ea1c3c163252a357c019802b0476058c01581ef1589092649d8a190e1e286a0e0c1c1280e32d43878cb283831c543968721196d058e015803304760e1c0198029005616ac0e08163028a092430d85bc8493107c0e441c18b5600ac2a28089011600cc0148163027e05140f4841307860704124883d26fd0f0e274921500e2013402884a50b360f0c1fd84c3097a0f5c49341c1907a4b9446292e282c7058c30a802a82c707040b18028838300ac0e086158b560e1c1658d30838300cc014802b039218545bf82171636357c0e080610dfe288230ac1f3162d16f68858615221916ae0158033005216ac0a288268b5700ac01485ab02c607dc58b45458e5600ac2de854503e200ec01980290482324c413c163176d15162de803b0056468c0198029048e32641208c9308be2edc90a8b6b0a8a209c0bd81791cf9209e86186272181186e30d8627222516f601585bd104e1caa44cd41323862e8a413c1e503de2c5a258c03109611f1ea6390be8b7b16f4395c033047600aa316d01d218606bc7bb45bd8b7a00ac64c802902c605140fb8b6d242a18b22dec387193216f40198029242a072433cc2cb051d18b60578d5e8b7b00a42d58163005605140198c9908be345462e862d1f1e05bc90a8d5e8b5700cc5db802889cb345405e8d5e88133fa481981cf22090ee621c8898870f00cc33c428f851e52dc7ec428f851e05bca678f76851f38540b68e668493070430a8f8f1fda05bc73f41c19fde3e440b78e8082c7058c88286152205058e310862d222500ce01581630492070401991a3231e19443b383ca838309240e0816300561cac11a808909d200a42b081a11072515c63685f90a2e149c1c38327256a1a245e183b905d636e467981dd1b5109260e0802b0e5608d404584e90492468c8c782810a061942124c1c102c600ac39582350052022427480331b4a068441c80530ca2145c293838707f6167434483c317860ee45868249016633cc175403380560704044872b046a345414784090b7a00cc991441f8596153a147c1c1011200ac3958235104e2c320b1c02b0e5608d40e08089011613a401485ab09620a3c8d181630cf6324c123918f0502470c8ae85150a2e2e8c3078bc315ca107c77b8efb1e021f1c77e428f838200ac39585ab046a139458a945718da0c9ca2a828f06dd2c56044808b096208d4586865104122b12272c1c10112022c015872b0b5612c411a8b0d027a13a4322856f1c0e51444508ac5034220e4a2b852706ae0fec07e8327072613944338dbb19ea07746d545ab80561cac11a81c1011613a42d58cbd005616ac0a286450e5608d401481c10112345457b8b152482102258ac77b161a0ecc417caff162a2c0a2d5c82f005607043958651046a184403885aa962f102468a45ab8112022c2748b0d104e068441c945722f2014c2d583fb01fa0e4c4558d3919ba36ec6d788c719e9209e05e8d148e5700ac395882703e208da413cb1700561cac322802917721794252918f104e33ea5dcc029038200ac3958645011608dc2c981f703ea1dec5e9829296bb2d745dc46758cea353258bc02b0e561914014823703e22c5c12385930bca1b3c0388544962f1cac015823703e21914014859300e21dea395c0290e561b7432848ff9c8223fc740454f8a9e2c5c860816d1f191cae3958650961b3344667810f1abd2b1668a80b316d91cae015823700e21cac46880288f4f3e440d790388e5700ac8d1802903823a040008d5f03ce07a473b8df7252e1bfc1ff8c31193a1cac64d467d95f6018c4c142499ada3fa20e6c0552649070630887a70052092432281c10cfa08d40e645c996ba316a0e6d18f028a00ec64c808d19260a0403b85150a6a059403485c92202000c8818fe920663be487b81cd09f917261e58b0d20623f9c2e48ef7039a2b12586cb5d18ae2c341f290371dfa3fb490b8e7e98b743e45dcc3b31cf12d761d583ad1cf919f60e080290f4e0924322867d03e2058c12385e516570b1c36747c787621f1a586d10b07ca43e233ec1c10cfa09222a2d18f04ce096c2a2467d8f4e00ec8c782470c8a00a464c85e50b261b3c133825b00d215120e0c0290f4e092433e823519324f2c0a282350c8a18445ae8d15165607045864b2b8062023403b8409816e2db20e0c69d18ba345464c81c112f2102464f8a2d17721fb6216843115fd070662e8af716562db43f681c0961b2c342188b2527c62c9a5aecc9916b919f601487a70cfa0922629cefb02e23aea595c5370a7a3e3a57bcc5b22151fb662e8b6d039a02cc7204683a2023e2c0c48e7a8cfb19142f285930cfa1d9c0f8941d058e323233ec237028a19140fb8c991a2a) (ReplayFast.packedGroup 6 0x72402a8de7037e082401594650a1e196428441c9837e01bc0b9802b03f651942f2859315fa143c2ce88d1072106fe037817306e608141b8418d8b9206fa0b9c06f252a01bc0158173070a3a5c3969465052905ce107817300de00ac1c2818d0c96184434e81c906ba519414a859b15ca0a2464c816506db14541b642958d0602f405b8df6841f01bc1c28173005616cc8cc41c99df639f40599100831b05cc11d838482e701bc94a81c90bca00aca32818d0392164c341817307ee0f2c2e4867482e7063401583bf28ca072403781ed0b261a0c0b98c8d0bc2326428f8167052a0a4a0e4c06f252a0efc11a806f03e2063401585df07e6103c01582350bbe0fdc1e5946500de07c40e48683041e317c1c0445f8aae178212bd45b236a3a7a0c6c2570bca117c0378543009e00c40c6454388be00ac325838484af00ac22f863f0826192c037838504ae1f6c109445f877e0904015806f0ade091422f802b0bbe01bc2b782450a96168c1fb88ef14c60f4222fca6328510efe037929507090e460bb8e5285930b2464681c88703172463441c5838a307a1b6c51f0bc10a261f083f7118a43f477b81d5206107161df8429082e30320bbce41034e38520b9c02b0aaa05cc2e488d882e711b423f936282a7106c2188c28829f275c1598ba8826b40c478f844b207501be0a9802b026a16cc1c08391029e117c0e2817302ee012c03782cb0d26353c1b64177805604d40a98391029e117c0b981770391071622f814f0722054c09a802b02e6150a0dfd1011cf60ec487b4173838a250a0a7c153039200ac2d5814f08be0e441c08153026a0b2c0b992a1037e0a222d5c14f07221b722a1c1830391053e01581350b6615a40a986050eae45a40a7445f82a62bf220fc071194e129401b83c68723054c01583810722117c09a85b30e9e107c11d94eb26fd117e0a982408723054c01581350b66152c4a185690eae1814a2385dc870300ac09a8dc902a6117c1c0946503050e0622f8dc9047607dca3288ff0b5505ce0b9839120f9054e01583811b2600ac09a85b30c8618fc0a983810306150c1fb872d0b7b01c490a84a500a20f1a2a1c5e10aa64abc3964381897a04d4015863f0c8605dc2a183f7079616f401583f707c204d431f86430c221d2c4918f6520fa229c1c090788a8704d4015863f0c8605dc39685b30bc2155441485430b7b2b449a987c916ba20ba2a1c153026a00ac31f864302ee1cb42d985e10a6a1a7430885bd0e96150c9a94153805651940a94621822a24622b6c37906f631420a9c02b026a18fc32181830b2504d60a981350ada00aa09ac13515f9054e0a9802b026a16e431081c10d96176a33cc4e92601188609a8240870f0e1c45e87190e3e322209ac02b28ca04d432c81530056188433c82350fa63a7233cc1350cf11b760c1872d26d2164a365c2cb28b519e633c85928c43054c01581350b721dec31085928cf3054c0159371124e16aa310c235253111062a585b9027e16448da82810a6646ac00583cd070504d60159465026a054c099802a87df0c9c196819e826b00ac09a85bd02a504d657e85e5026a054c2c9802b0c964fd42dc854b0bc21644220864b14aa364209ac13507de054c0158d050b25186e2dc85da826b054c09a802a8b7b08e467b835c8adb34140a9406f806a01ba0c6c59d00d905de3958fc70e563434716417382e63fac0c68fd882e705cc0bb90c082a7054c25ed4650055102627d890a877f304420a8c2885132274144871b1f050a265c887271739083e31986212219054e14483bf02a61cc4a71415382a60a241df820f037a10221dfc289077e08ec0a9845f0596054c14481bd06de102606f937e877f0a240a983bf046a00c420488db248247a403b9046877f054c14483bf081308d4a7143bf897a1022144c28907de00c40c193f5077e00ac5e986790ada186c3658d3702d6344a2b6c18307de4fd4857856d0b7a235c67980b91ae519e60a9828906e515b612285a7078a15b2144c3bf02a600ac14491ad0a3e4b1436e867885131dec144854e8dbb0a2458d87c7016e3b2475d816d1dd10efe1df818307de209c1df83ef0dba1ccc5e146dd8062329c10843bf8056054c32582350ef6153c47a8bb306c60efc27d80b700622e4437f8ca71de9054e36e850902a61b7439783ef0062454c30dc18307de4fd46b98fc71eca1b2c30d46dd82a61b74496924d0e630874398492d82a61b743f5873384421cc67e39009039e420236ec6dd0b2516f683d8b5b1fd1060e0c18fc7269641f21f7c5bd07de3f1a36ec15304221cc492086dd0cb11cc62de8ab71e811c76578843115d5054e12081530b2600ac3258b1b0ef5054e0a982368b57314c76445098b561424399871d164d1426590871f1659054e120802b0c96054c7648ebb1df605c42c941538056192c30888db124e24b40a98fef221a3e44024853d15722f1a0a9c61111b614247f48f8b2066440402485b10a7a2f1c38c81528a1318441ff850916264a5c8b18b09085a2bfa284c3ff0e3e1cc421b850d10361d541d48509276a3faa496c61111b62bc44968fe91f1640cc88080490a7a2f1c38b91050b62054a496c431084a2baca118aec924f00ac32588ff816e2eca47acfef221a05c47c840ad815a2e02287c50f1eca394c0c4907c80df01bc67d48d98bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4400f808d06ee0084274915d004213d4294801f0a3600642f085db09d22d3439b856d014a2d5e07b932108092d36010860314a92d166288b4d203206c48534a4586b2264a186c3d704860fea185c30b148a2d5c1878b4486170c34185940e861b29b41868a6081b703dc200802101b51e1e3c083531709134e24484d30f0d03fe07f809928f1315e33992bc83fb469c12582c703fa0a6a179c19905e518be10c862f17b1314e0db81ab206a40ec351901c98a32d340d481b720c10f061de83c10909304ea578c131f6a06c47b04c13835a06e48304c099dd23bec3518f009807109c2108c1298033ff40b78ea4839f073c79d81d51d65073e0ed81cf1d692ff689a90a9228e18dc89d4a6394c6425484e8617213d298e53186290c3a428a531ca63212d2f6668e86250c6244fa317c61f0c6e44da311c6230c5e44fa3d4cc8327d21ea470d41c5958207125ebc1b11d692f560f4823a92b720e417288ce8467256c11981b1266529968418f9328ae29925e6d4570ea106968c781a496771b6c93b87050ec217a459d4b7b81222dea456cca7270917be2f789a2877322b41dc4b2d8b0231ca395cb2d0e552ee6a708bb897930184a394bc781fa0bba1dcc3b918d210b46434bbf8e6e00a25dcc15928012ede510878914192ece08f85a88b1708942f48a2e80cf0abc033814d00e239a4715858b2916504c6fa4bad9fc638ec0c28f4c973b4fe492c47878b961e1c99c4b918c5241f21f1c67307c52e0613b80c904e11a4e34984a528d50c66699831506322cea5bbd24104292db60b68e2480db507c0364b5b9f5e437c0c28ea88493092450a4ad39a662b4c18a8b4e8e1f2d6c3878bfc89ab13542698924937304b44dc4b6b8b3a19625b2c12d10852d7609689ca935704b44d5471b82461c6a5adc93b17ed2b266598ab3825a288a54cca99025a4b0a54ccac91431222e54c888b15652cb608f82ac962f264c8884b15825a2732589c6f11d592be697d8bf8914f229c5e44ad3863e34ca0b5c16b15f252a45bb4a3f95a628fa512c68b0e1a4b023fdc7fb14492c36250926082d72be4712816b1c752be672f94a91ee920ee5e9883b00d12bce9988ae585d209749804ac9824e25d255ac12712ed1e8e34586db0e1a19cc93792b285170a2c18f87a324ed229e5e6870d17951cae39588a70e421c5455a4ac786ba0fea562c5b30c091c6e5628ab50e362ab2209c329059621248d3815b1ac64a7c2fc819b082646aa562c7270e222aba3f2c7e529311f1665690c88e131f148f68708958310dca154ab9828247da391c4f925f630143888c068e2f1c5c39187170e222f5a398c3310e61298e309909890f7050428e813b0a5e1a24138471797b21c5c5ea484389f2210c43d47098d1e0c7c3844a578e222ec2468c3350206469c8f2824b237d2276a6890c88edf11ac3b742ad913a2342124c6110491053e156814e93d30f6467448e38076324a443c48b23051f6e2b188e2856b0ad43ed406f8e1a01ba2a1c70d0a850e5e38a8396839b07bc0e6447d88fa221a335c3f71ab514c6298866a92634c0449846b38d663f72471c61311c51f1618f87c4936f26dc4f440998146008404c4a4785960702517c72716c927f61b5837105961cf24e2cc090e363002015c02b2109264e385802a82d31a2c0b44973845a0d824b1c603196125762128c1a8ae715cc32c420b83e6082c32a4757860a1d5a4a1c12b138924ee393871118051eae7949091089642923c9c14d032a3f0a3c7c12b143112be620812d13b90b660ca85d103761e3c3c987ab0f9e0b6425790e6925b10dc2188c0a924f33fc2274389893a0e223b7c46905d6494c3b74923823e29c247fd00502de3aba47ac12b13d5236e09589fa91b331d43878c6e91a3287444e8a230e1e2892453c8a715611cae5558aad0e1a2aba394c729144d0c1e183872a918b2ca44ef48a795661c3c555489d913a289c38a8a1e913b1c343908a208b37136c2cd47f98ff2288a449c5cd0ba22a3a417c12113f115ae2b58019246915ae91a856b0012005c025883c9053276439a89da8ff725dc03e89fc8ff325d403e89fa8fb71fec1578bac8f6726f490089ac8ecf48ec8a8475786360c645234753945e047c4bf472b8e564f445d8472b8ff21caa3a5c9bd06362592399c68d25651cc607f89928e57373c52b46dd8256258a2f7c5ef14051b2e092812b12e11a5e63e922918c11a0e478864114a91776909920d089d16ae0958a228b4704ac4ba459b89ba24922bbc12b12d9150e246867309b61eca284c7fb11f112f66818964896f04ac78543bf89c6224a1c8c4e3246614021c0c25501990b26095812512b90a56095812512e5081610284108513047c5174209841237f2107cc15085a3082104cdf302e237c2102c40f08da12dc28041bf80c201944f54173a8d22632041cca3160901be26d8673091a35ba014c029005701bc0b981bf03de08dc03781bf005605cc0f793ed0aee4f9c3b38205010647a49b384cb1d4107260e490ea810707bc0558ba30106102a102c06f02e606fc0f7823a805701bc0df817303de00ac11b41c9a20a074c819402b82e600ac0df806f03de01540e486430d2e504c28a851f0aee178491780ab0152039c1978752839312f40378173037e07bc7039413059207020dfc1bf163605ca0dfc06f02e6) (ReplayFast.packedGroup 6 0x4b94657876b05f2264c188894701ee10042c78c970bba321a188ccaf0ed62e2c10e8c5f154631a45fb945705f20c441bb4c69865608ec4fe4c5f823e285262ec1892081316e4c9903c97f3031c9724bef821601e2150c12705412fa67968a6886ef06541bb902e8953106c660846309512f3e04b8bcf0352069c6894bcf9ae606b4685459f9fca39dc87490ed09fa43ba09acf25026a06ac2cf90fa9393272417c8a22977f32cc17c8bf8883303f407c8418977300e4084880508cd26fe125827092fb25f403289be975b06fc0b94b6da1861a8c8854b5f8362402a5abcb5f16ae42725afc1a9036e4152052c0a516be06c488a8ca520d52d7e80b90070d4640425aec1b11c792d6e8919041036243b25abc1b12021212619382c5234e52fc4244b4d9326445a356c10b0d5922fe8818f8b036a41ea421c843117d0bce2df8532802300441794b4780222ee2596c011266d1cc600887308883004422042578022095a0acc01102b10e9e00883a6895b0044256483d802220f23afc0110ebd2be60088bee95b7004463f463b802218ea18ec01106390406008810095870044561491d8022247256ac011236924160088904813b004404e45f1802217c2359c0110d652a360088ad494ff004491d45c58022171252ac011179d28e6008941a906300444184a2f80224fc24e2c01125dd03a600880e8820b004408249b980224ca24d5c01124f1262e00891aa902f004440b495f802245ba4acc01122e5255e00891748a67004429940238022008a4a7c7cb131501be03780ed0a85252e2e48e7a8bdf17bc51045819c5227ac2c0898c92930aec3d1493b925232e42c18c70925315fc59643e389b60f8a48bd2010f16484a489c26105d124360d49374814b427405290748dfb147437e49099c1a3cec0bc8f50920306e44808e6f02da38d2480c18502de3f7a47bca8d076923c67098e67035a06e471f835d147122a67f58ffd03624a647de470f835a1c3a453c8a71f5606b482a48a7837206c47ac48a5914a061c56d48a59e8205ec7bb48a1a2623fec0bd90d691270b6c138488d96b622340c381891ce922368f88f848cc322347c6866120f9223644681b303724272446cfab036e3db243fc1a91c1921c60d8900c8e2f1c5c453479986da51da3c9cf931f6606dc7b947238e462be23b3c2db06d50de61bc87508ec71d5c5af8a7e8e1f0614724458f8112022c20fc0110ecd0eee2c7893b13890d0e23a86d083bf11ac23d86d080cf2eb4033817916d9019e73a816f1f09007e39b8373003e0d0c3f780670e1e21c2033c73706e61fbc00f841f00ce0be44dc873706e61fbc20f82f900ce077c096898e83bf1cdc1b987ef00ce107c06f801f25ae0bf4096814d05f2065439b837304320eec4ab917b011e504c0ef8f3b0f263ee43cc818509f61d8c06143bb88e211dc24180e501c2151c9478897077627b403284371c6121c65ae8bfa8e1f1fbc5df82f928ae1cdc1b987ef003e0bf403384d7162a1c4436d8c130b8e192c367866d0df2211473592771355019e00f841f00ce0d0a20fc3670051019e078801f06ce0d8c17e841f00ce1a6e9dd8a18883f16740898e9f24aa120c20f917a80cf1a6c17c8ba115c6019c5f445f58bea27d234dcbcb164a019c635401f864e0cbc00f87ef0d07264c2ecd2d905f22a622c7c70f17f5007e1968327065e0d9c1b1821928ae304c00f858f1ec208ec325881d20b6061c9bf458f865a0c9c197823b103a4b640ca80f10adb049c4af4531912614c2124d453049114c655685cf152514b6298852d083610946434531884e10cc21d8c788a5b325c2188c7a8a5304ac44645238d7e1d0228dc4fb129913d6295813f027614743a893830bb513b6479843b11ed0b5e4c982d686f7173480d437986ce304a1bbc99329cd088e25c931e8437004409f92aa80d74d348884021932643d200fcf850f8a06b4816401999aa052ca6a82808023007c0088d3500322d1c48640198262007c2c74011a94a0044294851b11e2176c34184ec8023006400f801100d6245c4898909120219cc3a08019003e2564296851b0d1244f4218802082333594517406b82620082008c4f514aa22843218b4d06ee0dec2748ac7003e00643a089590a3600441408a5a8043006400f89590a5a146c344894b129e01ac01089490e8e04642e6914a82333494010c01f023213a400c894b00d624340108377169a4574291821b06f1046600c801f12b2252c035890d0a5a146c3448119125215b4298852304460de42ec874106ee44bc1f2913c86f3006400f89590a5a146c344869b06f242aa34dc0190e81176600c801f12b214b428d86890e82452a2b6c9290032252c035894f003e2564296851b0d1214a44a485d90e8e46da27ac5290a36176c45040a58d46429200fc69b0022007c046802109ea2d34274856d14aa228445480a50c822d5a34dc5290a36176c45094a488330b1412c41198032252c08c88a480330064438887f0d36207420c487f825a21c600c887108322074098887e98a30eac745469b8256243220cc5290a36176c00c94a511e21064a5288f102622d1a202c1b91ee90de63218a5480331fbc1bc8019004213d4008801f01ee1014274808c80330064a5284e9014a03f4010823b08021fbc1bccd1b0d350296010837706f2457432194148033)) (q (ReplayFast.packedGroup 6 0x28cc7a881b9204d28ce0d681b11efd28be1738cec9443288485b82f52609288617d82f9210d287e1668a038666469a4dac9b51a16347c0db8d12936b26d40d981b91b0526d66da81b51ae523ae46a80971b6a06bc689413999e634dc09c8db08f5f23e415485090f5d22966938d1f0dea344a451c4f300f6043c234920a905323ac4148b131d6120a637786f51d5d1efe611842d182d1ebe15a88288f3710b41bf89b5114518be41c862f28f91e664c583cc81031e64040804709e6138c3cd477f8efe2e6a205ca0308151e6e41c82eb08e628da3ccc04710724d44207477f94a601f45d5477782561fea304c06516a9011e30180470409051e7078e551c06397472c814707561efc3be417382e6425a2d8c1c707fa10b40928a328a1b036406b80228a17038c16643a9a6b622941d4890102fa064479f43b784960b321d4c90126b6384c0bd8e0a8437086c1db83a91c1d0ede0da81b71c29086e72d8e1f036639fa0b9c1b91ed5011e301813f010202840ff81fb03d216c450f84e3008e05cc542850d274a0edc7ed8357059a068c10d824b01fa2cf413a854d145d0ede30181e90b62138c0b98a850a1a011c00080a303fe02042718a1f027e0d5c0d180fd0a1648bc1db8a388a17142c33e450d89e64a0496784c30992132c3cd450b943e13e44a080830f32195c9a3870b061e01f457a4173808e138c30181e9143e16c405181fb0142020427c813f0caa4a7437d85b907061c2c07e8a6902ea4b4c00089410cfa01f40b9404789c6180c0f485b1014607ec0508081027e011c32a929d0b720e0c39d80fd14d2197496981750bc215540e383fd085a172417d8b0e87fb28c40908980838f2ba42168aea82eb0f542eb8a2e808f180c542804702ea06cc0da8a63017e39fa0bac0471442298c30181e9150a0ff40e381751cb60ea60dc8e52838f42040dc90a282eb05bc01381bd0c224f4c304877f0a164eba023c60303d216c45428a21143e06f41fe861102ea383c7b880470ace4bdc39d86491ede16b42f98609103605e41d48f630eee055a0bac6030b622a1451081ff037a0ff43088a571c2a3e1c7c88175038e18243c285ad0f5e3e3c28686490dfe3e52542c031173a4f7a52bc1b714c602fc70f4a218b6207a40fd8a2114ae2a147a08f3d036e298c7a44a85950a3f1c0dc8a631f9d2a160d981b51fda298e32492f694af3f347a381b31fd52886271860303d2287c2d880a303f6028404084f9027e15ec32a929d07061c2c07e8a690cba4b4c5318a5714420eac5808a3094d316e4534925b0aaa4fe42f04a6981fa138c09f8a3927bd298e2bd865d25a6295c510837d075628e457d4a579c1602fc79e4a21944219ac7e44a21836619ac7f34a1f8e6a232432b86590b7228762a585e08437035c06c821a942b3fdc7cd816f1d190ede1cf83b6941b096413a4a0388da48aa2d8c6031cc644aa03ac5b100ea4de24fbc07700aa008a4f1cd7f1b02133a2b4c46f28610bce2b482f293b3432c0f39022938f19a43734415940227d420a89e693732494218841b192910a632e8592883b2ebc52b8ba8882f04bc20b89e1083a27c220bc429082e278a4d1c7630615267e27b8d0092e3026441e495588622d2a357c6af14ea049c61949479c2e02bc75e492783d2079ca3c49178b9a2a62440c0cd0045214e2df81a28f8b1f1442990890352410a429c1b716bd1f16877902f035641da3c5c1a302061d7a317c5bf034117be2ab81068a77298c317862b17b1135e9a282810aa219521e1c64b0c9a1b3a1adc9931b850c8e29d83ab0ac65012063c0c714410c6e58c920a818f0c6c0638311063f138c3ee431b8636031e50f806f1102031c18f83c306430cac2c7431f818e01bc38889c7063e1d84900831510b647ac1e188812646022c2c7808901ae20f404c802301be023c04f85ef27dd0c7e190806e818f01bc18f80c707850c7e4fb806f0e220c7c48b89c6863f01bc1e1806f267a27dc38884d70db61a3c07e888106560c8c4d1831f10a612244e289b914190c8e44080db08022834501892719cd0c868e183c2863704c44ec406f862212ac188831b00de0c844b888811442287c0639487151a271c06783150bc62eda16cc2f905b10c863f78a1c80df1fbc037832112aa32e45558cbb191e2a34063891717fd0c8603785df09c60c845568531155e2a3c36d832305661d843c58a6905f20d6c07680dd1a422a823c5d3011a8a1daa191c4dd0f46178c550432189c6031ca43930f0566528c64c803908e2038454689c5133e141c06f836706ca087480387c5036241d2037c7ef245201bc6378a8518e2031ca4382b3019e4bfc2f18c6480df018c91484e30fde4bdc2808471064601bc4aa8aab151a45448bd8bff01be0d9c44d82f9265501be3f784e32452018c97b850108e20c8c2f18321155e2a843c587611b3a29a417c806e8f170acc62b8be925fd0c8e5568cb90643031c8a8856b0566037c1b38365043a394218dc11f06221fbc50e8a21143e138c18d93010bc628344e384db0ce60be49ae878b264d0c6e06785e3176e0c8c190831b13461d84a5e89c685b3087416c476b864e469a188c76b06222fe21bbc99321910c46188876b128e0ddc19492e529da478407f858f142a11c42408031007a14b459083c917910dde3b5831106ee0cc4972437797ee) (q (ReplayFast.packedGroup 6 0x83e0f7889882b304f40ac41bb8d621aca0c9c7df0f9a0dfc26c916a82d3064c38c8101103a05a20c9c1250256040427184ff00e226640228d2912823a8a0b4c999052904063858101041e064c0b486db237a0bec2e8884d0f2208b40dd4169841e020439a82b7011e04043858045244605a215cd3eb07961664418416981fa138c08680391ffe04945588a51153605a4544420f89f21c2c080830f00fa023c2d1808f041e0c3c181810109f21c2c03e82b9056e023c184831301ba4c22189ca0314b10c0e18782b701fa138c8e5830285730adc04782b9011e083a187c735011e0a5215cc2fd234e290a15bc08f02021cd438584f9052a01f410783050db9083e27c870b02021cd414a807d0b46083c2f182b906a61e044b6420f82021cd438584f9052a01f42f185a3170a15da090c4b914cd040604780450bc6249439a810115222a4c4b482fb1235040602285e3124a1cd43858101061e13e410781210ff1083e15b8b848203011439a882e811f023c271917d244604044cd88f5041d0406080808f26822664385899b041e488c1f39487019e19cc941848d0b1a1e7c41b884b24d2467c1818bed0f3a2ed2181c7890a860d1c5124101811e266438594870072138c8be9223008a31cc48f8c5918ee271434582fd01ae0e4404c8b2d16d23304630408f811e4d044cc899b041e138c8be85ab290e1c2c022810102562842080c10102562222080c0cf138a0bf446d84d9085a1dc41bf812b1b1a289a047d34113321c2c4cd820f290e00e406784e322fa0114080848b011e19cc941858d106e0ff406b8313060620f2189c87b054e4a2c29443038072033c4e28b2d05fa1e245d584950625023e080899b041e023ca4380d70072138c8be8391165a04ac442408fa90e033c271917d008a0e440478302820304041fec0770721040608083fd09c645f42f18a0e87fb266c095820e82032664385899b041e04aca4380f7008a464c01c892510f2284c4e28a7f107a1a2c17e808f246e216c06b87d50202100c4ff43e78256279219dc12b13dd0c4e0958a0886070c0c09589f886071dc43ec87d1080604ac502420f89c645f41818c4b09c645f418180f7041e464c61b420f89c645f402283031842488c60a820f290e033c3b8837f0fbe1f341894303a90e033c271917d06060cec22383e70f12289417e82a710f627121f3c045184a488c181833b0ce630641a7c5d11a110cee07b833b232630ea19dd487008a4d044928907138a0bf491c88570f96113c613839100ee027c286430381ee0c0c8c98c388607313c9118c170d162664a4380cf2446011438587bf1846245426c877106fe271417e83e6856b306460b8c150f12303a151caa71c1d07e628482a903f223e2113c097044e06a40d88d82844f35cc0d58db4840f33f41038e171d16082e0b88e2e840f07640e98e2683f30ad44ed415b82b62dba0afc1ad1d6d056e30693da817f0174011404591921384a5c920b094201c402280bf09360afc044815b037a11bc045946523460fec11184cb02be0efc5a381f9040e4efc984420794420c1c2cf41f9877e0114905849b094202fc15f84e128ca0fec26582232346022c46494b900e202240ad861103f219ec0f882ef0ca2288418387af217507e626b92a305de0c1c3e2415fa8ca468c0458089027611c4236820b02be017410381ed09ad057e28689aa82b704ec238846d0a160b3412d808b28ca468c011815900ba082c2b440bf808a482c238846f29722324308815b017e057c09f819903f20b341db8333054a022c0ac41f9808a184446494b902b602fc0af8199027e482c23684a100e211c411382a314664c24286805d03ca07e41a742a388e211b49848199027e03f406c80d70a1a01740f281f91ba2086c56186e30a21089e46484e12972482c022846d0c22056c05f80fd02be066c09f84a100e211bc2798ad10bf207a41138a330436175c1f992f726fa20c2113c04502be07fc0f4834e82bf022446494b9008a18440ad80bf143e03f4905849b09c24bdc086815f0c9a18b43d7887b14be14320afc8c929720114308815b017e287c07e920b08e2138427987510a06175c2ea83f306665384151883082b738dca438391077e4bdc01c85c503e6140a05fd20b094201c424d94b909c2288404580bf09ca00148c68517149d02fe04494b9241612845108071070602fc70a8e41034e055472940bf811201141c1920b094219ac46494b9144201c4519830302aa1f2405f82270a1e3d947b39477156e056c19e40bf817e41e41d683fc82ab193497b40ad8ade15ca022d20b094201c423694b909c2232430892f7046e022404588a3015a1d443e483f30c8250542818649008a03f43ce88cf021a0cec371865d02aa04f40af850c8a070b343d78a2886770ff4164842115d905562ea85d7297208dc5618ded298a19741c888b1024a2242056d18f047a519428184d6808b52e411b84e124161284451808b25ee01c423684690c2213cc3a893530f9217543358641282a02b4a438391077e2ee4a319325298a27dc19d80f5008a26dc32e82790aca05543c287ff0b1217241d583b31c8a06b470c45c995be2c0c17b8ae88b13172453285390b1102b611b807101562884056850f0b922af2534c17d1d650ff61fe8ae894af39bc0d88e3e9467331c696462d8c5a) (ReplayFast.packedGroup 6 0x5c47ef4345894a1ad46ec8dd70099055e1a2828f12020be47bf81571e910c9615b81e9053a0d9ca3c832526fd159ea4284ce817f11dc2398445017d142e28590be864b058c1b487c706d20c94285cf7b0372435a192c163064a06e40b68ffa864b0da41b381bd046a058c15b81eb03d20a7428583250116159c0028f0d0d5651e436e8f991d823eb4965807102220aeca23896f12d6179c55a4567a8f24b2c03482bb0562297c9af4325851e0ea44808f0d000a0c9470980af1d710c9616783451e8a055e0bc8e171c4237c4088827f0ace01240ab87ad0649142e15b8163046a0da41ce920327be00e41d485a70dae1d621cec29d056e0d9c0f4839c853b0adc2858739053a087a285c23509f201bc39c82b703d6058c1b4850b0fc61ea445093df0372173491489291f451b760bd81871e92184c7a544d789ae2dfa2d5d0b3166606e42b744138c5a0a3c48085c5121205e40d88f48856f345414fc29f036206e47ab429fa09e06b47d241638b56058c15b81ef06ce0da42099479046a172454c937f1aee326411e91a30a2a0a7c0b382f910924b62355d479108d16ae0b182b706ce0da4209803b1aee463c0f2813d046a0a04398855126fe211c54c85cd053e0be41118bc725b1104e15b81ef03ca104c2d5856f015e4a542e245ab83ca07bc0d681b91db24a542d545c59c1a06c470f456f97ae42ca209c36903ca0adc316816303de0d9c20985890ade1b7494a937f1abe06140578eba88270da40b181ef06ce15ec94a8c8d073b51e49bf4163846a1ce40b192290b4e07c41b48367056e4a5427c806f03de079409e9479073a15f45ad84130b9a06c48128e491dae03bc088897488273a940578f08873b169c3f1429fa21639fc0c890c282c71ce415b836906ce4a5411a84f900de13cc0f284e302c6169c14f862d0bf2162410f8b8316610a7e64c813d007608f44af8515021a059c1308849053e0b46633846682c7138c0f79479193208d427c806f09e607c40f2821922ca12841ce918f007608f40b182d1293e119c4248c66873b17e41ce8b830b8a0444859439d9522222c55842b7846a177c11a8be7073a07bca3282b7046a0d9c1b486dd252a32349bf87390bc63d4c10f8c8b18110e7611a8e970a96470494a83f707f204f4477847308f20e7421e808b12bd0c8e017818706450ed62ab83b4856f07bc0f881e5027a08d41b383690432104c27c873900de2f9c2ef943b2452398c038857d07d21b74355870f0bc60adc0df94651c391aae355821e8dbb4d8408d80e502cd1aae3bc86ab072f26141cb89808d5703bc08f8a351d4d15f62c0858f1765104e0f781e5027a08d41b383690afa4dfc39e8be715320be496c841305d22f1c372942728ca46b435586dd035a061c393c1891c7d1b7636e8191017a3dea36ec769016e37c2355c3e90e1e322c760457d83de0d9ca3c43e9a04a43040d694651ef90ade34e82bb0562031c15b93610e7a48a47318cf9262e0fa44bb8967072e25aa1f4c3e90afa345c5138673142515f6503867313fd0ade1e889bb24ea26bc68b947912c10a762fc80892452138409f829d06ba08e49b881e526021404038846d08e20174286429d8bf21aac14e93a5047607945ea9229027e0da4044808b00e20adc0748f2f08ea11fc3b7805d12bd0ade2fc922900e204fc044808b09c224c4084850d25921dba14ed3a5047607941b385f9027e163c1b4922909f201bc38584e10db2133415b810d053a033c2f1869d0b4e01c435483a921aa09c4336857d10ea136c51f46ab8bc61aaa2bec69d0b5215f47148acf0f422c12355c3670bf204fc2c7814506d248a49d284f900de1c2c270869d0476169c5ea81e50e4e1b74086876f019e0adc14e82710d3a169c33680711b420ea486a89370d56204c41b8ae129860c0a36ec0fd02121b723b7c13f0112022c91484e109e6043426789e90a020324038846d08e202fa393cd9f1b46184c6cd45f9a74a1a742fc86b325ee0da42ef862d2406138c01e803919b64c0436e46b3a74a1a742ef8751240601ec271803d007211bc66d93010346145c2938cdf0d661c6620c82748d67177c3a89203007235a22fcd3a5054e1acc271836b0bbe1d4423785f901fa03e4084832d112d1b7636e80048d674bdc1b394a30b46138c153869d0d6611bc901807b01fa042401e81a319b61b7628b8d688d67138c9d292f70bbe1c2c34e84f92442169c58585888c1b417488981ad1f6117e670494568b9314c408f8ccc8b8b135c87745ab815e392a2d1c9c5290d167e6658a9d012a294a058c8390161166693581b103723d7a2c4c8a715ed0b8623782e10edd15de4f6811f151115ce75b80af1c1d15a64c0811f1461137e34c9316834b126c26f81a48a872274a6890c10d3e431a294c5cd1669144641c925323420672285d2230b4d142691485de8a07087476780b70f91057e0af8ece89ff006c006808c89cb06c479d44d789ae06c40d68f9a89af3d540dc904289a74eac5e6449592be0432245c4a5105511be6a2810c888f1a8c876440387ae14ca1aac35513250b06160815687fb14bc3cc43238c3a0c8a1f3c72709a504663938118868f136c4a4433384ce23da008c13f00210c66173895a86270b3c18c430f84f22b4a181c93b127d07f619981fc85e7136c3d142b78cd228ba14ac13f05e5)))) (q (q (ReplayFast.packedGroup 6 0x4fcc28a85350ab64fb406a8303026e40948139023204240747dc902920560f941d587010dea2e3c5b98b69084a4fe45be4137a31e04dc0e590c1218642ec7ec90bf217a431c2d7856506ea0f941d581d30efa3cac130829b19e242b20e9c7b50f7a144c40a880f0ba619bc2c241cb8362438486781d305a653fc5a740d5a7e614549f6855b0a2e076418180d503963eec81d817b11bd072e8c781cb1fca3fbc7f38ff11fda3fa40e983e507561a8c5b38b8d16e24fe409684251339072e0bd821f29c6072c10b40d5a31e2d6c88090f91152443c885903503960f94a7180d5171a04b44d240d5a31e43e415d8995268642c413080d51e6507669f9851527da156c28b81d9068a2d6c45482d304fe072ca71834705760c0c4ca434796a6212459f434583620d140d88ff72006400416986a303a60c0c5a9434582f6087ca7186a30396449a0ecd3f30a2a4fb42ad81d920aa3efc933817b043d07669f9851527da156c28b803502760d145ad88a920ae416413f81d90dea2d045c788170ad90d161a28fc1208a418c0bd81d929c50d1635186f5159109ee8c78143079609ec70d8313068a0d1c7258e450756091c72686a30dea31ca1a3d18f03623a347558e9503a60eac1238b670d463ab21a2c27b231e0f2c73b8e411d02252c0e98b670d46091c741431394ae399a187ce351c5a06c4713427b9d4a39f40d88e48842f43cc22390ba83ef3264271849482f30c4c1878ba082db006411d4163a2ae17dc53f403f8a5a458c1dc4019803208d41b3803f02f2058c0b68325084e10cc21c869682db0d9c00c803f02f208d4296816d084e10ec49a858e82db08d40d74163846a058c0b681af862204b4063416d82c60d9c00c803f046a17340b641798146100408d84cb248505b6a3c8927014614b42c78141272213b437e901a82c700fc1b383be807f006411a870b007e1ce419285e302c610cc21c817902da06bc91484e10a02121c0fb811f13d627bc4f285810ce6136c5f941f795022a2c4b38347150d06be2f189250b3607dc54a81af152107de08f84e30a0212844f041af8afe12343398bf282db08d401f8325003210e4219816d244631620bcc5cd0b9205b6914857682c700fc39c821f0032178c11a8325086610e42b48509245217e42948b0f124a2c4413d82f2807f4dfc0bc803f02da463c00c8163046a0d9c1b48a9928ca08f42e685170a3215442ad81af03ee14b41dc8399113d07de01d822309d20d14002930101fa4efa0d7d19718c505e611a873c82db08d4423403f8032058c11a8369007e211c0d7817902d906be5ea821682db02dc7778ec302da3b2a0bcc617043206bc0fb8f4b02f2388458d80b71d8907de0f581f7071702dc2d541af835e06e40b68fef03d63eea10cc62d043207ac0dc90c4843318b40f58f80842f2c6c20940a1809a485202bc3a10142103201fc2350bbe00fc1ce8163046a0d9c1b4944700ad04ce05b8cee80af21dc8d685b90b6a085c5e3921f026500fe11a88470032058c1b383690a9e1cf437e8be70bbe2a6427482f925b203f4980947f07e602241fb85bd0a1a4d6c30e8cfd03ee4cbc3024019807e00642aa851d28ca015c0b1823506ce177c2c7821926fe1ea42de873c84330d9c00c851d007e08d42ef858f0aa6519402b85c702c60da410c870b0e720c94284838b00e216a42be935a8b531de410f868b1b42129c31e91f91046200c2d48981130e2d244c745a981da047c49b44a78b52047c2c0401986ce129c01f82350bb616d45e38163020e085c2ef84e919f251941b48b1b02661ce42f185011ea6465c00c44a7807e08d430d41338dfa177c2c7937f15324b6417c828e80af04cc01f839d02c608d41b386fd17ce177c43b8d710b1e4fe404483f70116085c36280a7194e015c1e44133807e08d4099439d846a2f9c8d943979b2a237c6de429d8e72055e5f38244807f055c14e816306d200fc01d82810aa22282181d33106050d16274813b0b1e0c0c96c901b04c2096400a89aa8607244c980403f86ce055c09d8235007e163c1818917108d0c0e1b4836702ae0a7401f813b0b1e0c0c12391a3068a08d439c9229064a01c42e68397168627b21cbc2bb10bd0d1686090dd03621bd48128a9903d248a44098071151222dc4ba403f846a0da466685c902761cc4493803f006a08ca181c13b046a0d9c2c783030b9a211c192c4f900dd0c0e54c873924520c0a159c1a30a2e149c00c429d82ae0da41b382350566463c49c8739043e0a7498484e3021a08f412380f90a3209cc1a28258853b04ec067803f01fe24cc3bc427b864a0a740b1823505661ce413d821e856704ec9bf803b0e6109ee13c918f0d3a0acc39e80c7131e264449c85cd0d520f8c13f827b1fad0c9614e827904c204ec1b3803b047a03fc28c937f2612138c9818258853b058c11a836706d20a74131823506d20c941a2c16306d20d9c8cb813b046a08640e88261109200ec14080ff0a2e15449bf884109f2138c10f80051ab201bc3bc810d098e257c2338b8924520e5c0388232864b04ec3b08ad904c21734495897b094e1cc214ec13b05361d8456c85cd053a09cc01f80ff12550a76136855b27e6198c4bd4157873a0c9414e82b703d207ac0b18235037a0d9c1b494790d562a642e6815700e2179c0188069068a43322f3c6dd1efe) (ReplayFast.packedGroup 6 0xd1c8a586a322850d1e35286a122810c0e181897c868b396c72986f11cbd0c5e2df85b30ea10c0e648947085db2c6c41e42d58096008a0abc715274a01ba08bc443087e045c32681570d1103562f683b501a909ce280891881ab035413085ec81ab035426384c505e20bb40f3933481ab0c5c04b827304da03540d8827f060636548d18db105aa11d4234826d0da60e5a16ac19102f6333c2588d3681ab11d4234830323461b4c18b8097087e363c2778db51bca0b5460282fb0dde33ac06a8de884e70c0c1238272862f00ec09d867b00f60014a3a851727e602fa181c4b5098e378213fd18f04fd0b7621f874d044d0b4e2a8814a852f096c369427f88e611a41e4944f078d083e4c9911a831f09fc6d78dad0485019e52d87c90c664d4a012d4a300ce00941b18369031e00e44e2920325ee092c0fdc25d05d1063e033802506c6177c11a835d277a019c012836925ee00a434c84ff28ca063c1659317268217620c7c2c51419009661e8025021604240c7846f00ce0d9401294650222069ea5189c4831f0094085810928ca0dc43a287e7179e090c0d3802902da00e492f818f26fe037c05d8503035a15ca0c7ca1d02da4d4c0c781890ae5069e012810b0a0a1cec2ef416d854606cc14b402582da16e403394650d3217842a98025041d051e69581b31b110096169806702da08e42dc85e10aa62f142aa854b0a6a177c1b6874506ba51948ee83710c823264012876d0429009603d91dd011a138c26881fb0cba00948e1937e804b197401283710e6e0a9c0d381470ed202ec2d241478cba0f2c1b88737028e258c9bf4147854e069c1b8870b1372051ca3482dd21aa03ac79c41478182051a16ed4690cfa19cc2188b2485a74f7c0b6cc3d02d90a6e59282f915c5083e38c810c82db13fc0339465179e12cc165816d0aa61a642ef93170bc24d042738243022203f465f824a82db3264033946502da09d416582c5054e0db434c816704b22f1498485df034e1974324884314b5069e4c7897b130e260c4c689890d1a19cc21887c082db51940d3820f02da03ac14bc87f1c1d069e14b81a701d62a920d3caa7034e390214bcf1701d63852107c1b3035a4cb20b6cf1503523c4a033c0670bbd05961b5801906dd019e03380191016019c00c816d06d651943f38bcf041d019e97b94650d320db464c816d04ee0dcc44a83c3046a05941b78c990072023400d827129a64854033921526fe4b2c9ad869f0d4a2b32033c06726fd09fe13d82431afa06a46ae427b812e06a46bd416d8aa61a642ef85e10b7216dc2da816d00720424085923d11ce233c39b815708ce0dcc23d88950da905b62a985e10b6a16e40b68cdf087e4d04273827b022200ec08684c108cd09ee2a985e102da337c2da85b728ca4d0425988ab01fa207c125c5d9005105b62d985b90bbe0db439b87ef08b20dcc1b78895046a3264a32925502ca21ac1ed932503b2120c0b641d986de0dcc3f786d508e205b6038917b02da4dfc9ac8187031223c20b6c07126fe019c3d48cfd09f6073c078415788d211d41ad80970daa06a40d6864b28ca342a088c15702da044400c86490e76477c0ec4157822205b432487370e76055c2a98019179e1f9c34484df0cca199c1fc8bb923b60d9417481d983b24dfa0b6c0190222055c2ef87c907ee491c2da8be702da0a5c5e787e7177209ec7a98cdb0aea4564125427b8222055c00c87c9052e1ce435d824ba6a6211c0eec6370c3a092a0abc01902ae04440ee816d179e1f9c1b582771772133413d8c6705be09c2125c8730496420213dc16d17e1092e0d68f70842f4b2c423857f26fd055e0ee801902220b2c10b92cb108e4dfc2bf815726a5085e16581dd022200641928509053a129c9a941dd80322f3c3f3811103ba0dac107c27704e2042c0848bb904860b7c4e341dd80320444324873b06ca077457981d9a6a61764287934b03b248520eec73b26fd076602789b683a70b7c16e880482db0fe42ef4123811605b2088c0190ea103ce0858d6880a714c4666812319b10066079811100a6035400c836706d208ec32684d7056e0c5c1c580771e1e2e8c20940f38222014c07980d500320d9c1b494792386026c11d8b1b041e193426b8413125d072e29786e6837f211c54c837b25b1044602980f300320d9c9c89331178e4c0426486e5138a0444099416d8112008a099c40d081e0e7c3238606822301dc11d864728f9014e00c8367028a04440299478822301ec00c862f01e706fc06a801906ce0da4088816d0e6e03cca3c81cb00f6515c07e92c728ae074c28592990a2e515c03d81d123be35a4085813305d5074e9bf92cb049650e20e5c38b056d03ce0798978822306fc06a801906ce19341ae85df01e61aaca3c860b022217ac0e581d303932dec5258095152d044630581d9022210ec88241118c1610ec77c90eb039204420ecc60b03b210ec0ee81ad1d7e3e5c0ea81118222502a0eeced5207e04440ee94090b3d07660ec81ad087641420ecc43b1f4d074e76281ad1db5072e77f80b7220906fe00c873b047503ce05594c50b1d035600c836706d205b4308873b0c9a191c327873701aa4cd402f81cb231e0f2c09d803b048e0c0c5a88867037e03cc09b92d91532065433982f92075072e09d803b26fe04dea3c858f24bd035699a918f04f6)) (q (ReplayFast.packedGroup 6 0x3f7c69f86b70141090e03890db1bba1adc2de8287078104e60dc813903ca30040c481711c6904e60dc81ad028616240c48e4a805b2074003814303a20aa40a8804d0c9a193c01686b70c9e001c0e881bd0c2201c494a83a50b7a2c6c1438139078105461bb864f0a9e4a54646404d932618441ad804d00e20e942ce8b17037a2c6c94a8d6b1e0501360a18ad71d0a070c697402d8ef607946af81890b11001e40e8235000e00b43278593009a08f47ca404d805a08d4003864f0b2608f47d4804980921252016c007055200b41ce804985f604c4592402d847a3e2c24a89930d3a06f43088f771f163e347ca86bf0c8e19347c98f911f1e14e42b185ad0fb6161c403853f0ffa17cc1ff8ebb03de07cc7a08f8706120542003c235047a001c06c8049005a192c0268017027a14ac03483b50556178448c8a4529de103a026c1d1000e042401682350092192c06c80d7009a11a4085824305261782026c04d08ea2b54160c5b502162ee2026c04d0da90aae2528a2d08fe4954026c26b0d9900b60248007055208f42688235009a167403882ab027e079c0168f791c2613b47c242ab846a304c2e284ed09dd00b6003825d04d6036411e8049009a167422c83930b2200b4274822307f649fc201402d855208f42688007009201342ce807101ae036464c802300f6304c01684ee809b013403a8650809b03640388069094a005c155826b0d9a1a444d386508093001c06c82a9047a134422c81d1046a1934327804900e2329c03484a52266005c02883c725da1e0c026862d03ce046a026c051009e005c327864d0c8e08d435f86b7009a15e42218d23114a3464672831d07fe2fd417a8c2e809308d4326864f077a191c06b80d909a206f425784b10ac60c1c7098e1f0b8a1afc12e85ad0a6e04fc0f481e5095a388c70883dd1be2382c37a865f050a0ffc024893d05810c1e11a864d0c9e0ef426883b902fa0974183830e877b162409f81e706f7271448c43078c9a08d409e81e503da135c17489c5060d0c3e326864f061e144c258430f83d207bc1bd4007855208f426883bd000e0c3c326864f0a0607a40f785c506f716241bd817d09c9140e327864d0a0637c42b78ec103ca29a2281c64d0c9e12c403a84af0d3a06f430883ff0a06384c70f8e1d0d7e16b429b85631c4617cc37a881b10321d5440885850ba60e941d583e124ca3862281c0b309630adc0f287a8895f33f47d881e503623d721dcc70703ca18b2187cfa91c4a0c3c0598ec6861f07a40f78c130c960ed2003c23d077a01d415484d108b208d4003834d09da000471083b90a8901d60f88645061d00b6154823d09a20d3411a84b1095e1bbc565854100c218247098e1f0002388c33a864b02a61b0c41540078d3a08d4281864b0c8612b428481ed03e61ea467e85291bfe38746f88e0d190a2064003874d00ea0f2c70c82f5005a25545ba45298f5214a40598ec08a5305f4289c0b31d6514267cc8e170e9a32041e58674895b079c0f284ac8a0713bc0f381e9128d13be15b85c509ae07cc059856e89db0d340308aca89bf1bc41a687a489631bc41a684ae895b12c47cc43bd855208f4268845903a201c4252859d09da343c1de925509de0f1a1dec7bb04ee01c425287d3046a137c3588919077a00dc25644ed847a13b4038859d055208f4268845903a216f4277c0710b3a129401b8069002e1d3432881eb0bfa235456a804c89db01c42ce84a508b2074432386bf0d6e09d40a084df077a00dc5e9867700d212140278443284a15e418e44df80e216742de44d183a2264c7bb8f8b1a263e54326864f0d6e1b240508f8d1c2a0e2c0f281ef016616aa25ac00321ee3cc469e910689633d0c0be8e16892b08d45788425086e1c7457691fd15d11196642846500e9111e3d3860c85530a9c15442ab8ca21b3c33f89a6855308f41548117055600e4901925f187a322c2d542ab855213fc44b93010556249c22342ab855213fc44b93091a950aa608b823d046a0aa4044808b2646249c06b8971002e04f490a8413115e0aac45842a9808a352a149c08912e2246208bc235022e04fc0f285b903f2190c325864d0786516c0e2d25515aa15e44c54117846a07e411a864d0c960f0c343874d24aa516c08b8643105a16f45168401038a1784a0a839e838b17541ed81c4822f074424a829306da13fca32864d046a0aa41e1945b105a262c08b84b10216225c2238918896316d427f8243177203f444b42938c86192c3268235008a17542eb82a915aa0f0c57c9255131611c42bc81ef03da0a4a24ac6430c96193411a851d027614ac29787bb1572178402283f7247a16f41e59255282a103c1aa888d115e0aae1558862891b42ec86781b91ef1046e316807b1232046c53f803d07f64c6c8c64387880228cc4aa83871ce911ee8c7803d240618b2233c1c50801111e19b9330873b08d41ce440f873e10060388a3300010efe4968b78877310dc21284310cea2e548fe8540876b3ebc7a6817d1c490e7e5608a3c873b232c578430f8cba190c0f58589073a06240b8830e873b0dec1ce817d0b8a38521cecf3b03620e2a1cbc17b0322382a1c5cadd031205c4716437b9e923eac0be8e1e86eb48945d6436f94560dc21b4c543068e06c448890590d42416a1b3c6f10c4e32e21a3c3472842438c34f90da868f) (q (ReplayFast.packedGroup 6 0x12ac397405b86161d8c18087570efd016602d80592512151a0acc13b027e1d42049c8bf02e606dc0d98fa4809b300c61584391819001e049804d000e01148954093809a035411a81d102b2024c48c804509c6038a0aaca3302d2020e0418ca300c227ba071c23d00760b42003c04d007604ec11a800701c6055448c41599406001a0aac0f7120904e6274939307f503fe3068447036206e47ae40e1811602240ac40a395fe10c457d404d846a013448c80939c6e001a026c235008a3264047921525ee1c2c326864f0e6a028c04c800103d207949018047007a0f2c2d8804d041205a45d5842d0125028e02284f9014612f403082888147011427c81690ff601843bc40999abe01d62e281b9035a392a026c071038e0134304842118350136605841b18190126588842d1609001e003808f00e9009e30180a30821001e03a80070a3a145c11a80ff004e01343a0804903ce07a404c807b0f150266003864f0c9a1a1401e855e8093193414f864f114e23ac27b80070a3a146428a86850abe065c01e86c90d6e20ec97581390b8a01240be830e809b01340f68074809b03fc03a80070a3a145c28a823508e2120c02680990bca165c4c586cc813311dc27b80070a2a11c424192eb01ca147411a81bd0c22304c90a807b03d229fc01e803902de165c2a68154809b120c2408471004e03fc00382350c9615542eb929b26c601c42f282cd03f2223473a8387287a3312013c0ff00ea13dc00385350a3a145411a8993038a0d6c02691e108e2120c07080e525d63fcc01386430aa615549b1809916a20b3406c91da804f3e54609921503d607a474291191e06009c22e404d9326001c28b804d000a304a026c9931f2a001c28c82350aa63354166804d0385071603a81ed046a1d0400385190a3a01d407f864f0d0a19342af84f708ee038407281c518ce096413a804117de008a0e2c0070a2a146428e807501fe193c11a87410d0a19342af819708fa0384323803d0133040c19b809925621d7a0cbccd504ee2e0402085f108e234ea07fc235000e01d40cb85510ab6463c28e81ed08e2120424180e10d9a0ccc323845b078e052403880ff01320f7419b932308ce07c40e282f50606000a0f8c071231e12d420b812b0be907b68a881f322f5065e2ab85e50e820b340fc89272841055616682768273001c2cb8139009101d603a8d4a810f0d6c69581b91bd101d6003851d0a2e145411a84f3008a07b403a8c99187a059c271917d03f20554316850b08f6011c0439203000a00e407e8277057215341d485b080eb01d497b8647000e011428e851509fe44ac01d925f07ba065a0f6c235103a0b320cbcc99273e26a203ac23505fa079c0f681f303ea0cf40f880751a96001c11a820f0ca2065c39a855b0415083e2cb8551041707e43164197800e14d411a86510e6a07e402282cf037a1844316820b231e065c61e90c11fb242f427e83128417409c87090db1dde119486b4197837a06c4812902b13b23b4481490210dea158c2d683ff07ca065a08bc98b0d9d01d600382350c9a516c2ab811725ee01d20f8c235059a352c251822f046a0b346a58735000e165c0fa865083df01ac1c583b5035a0aaa0e2c39f05ea0bec5fa842517f502ce0dc8fa91d8e02cc71241978be64f142e9416f82de065c0dc8eaf1e2240148a18d572259065e88b8b1721fe3fcc27e8e8482df3ebc7d08f4d1c4a13f47da40219f3a00840dc912882a304f46e8883082873cdc87f844b041d046e17a82fb11f501d61bb85e502a1001e003823503f20b3408d864d00ea4bdc1bb4075846a001c0fc82cd047a01d408d81430c9a065c0a8d02d035a3e120a1c23d0c9a08d40de861103d207942dc85e1008a0fdc2f290d321b23bcc7f190df1b963e1208dc02d03d2079c0f58075046a00b409f823d0286194408d83cb0e8201149018039136235a208dc47b07ea011408d4143987a0114274811a80eb08d4327864b0c8a00b40f381e903ca08f4285848d00ea050c87290e11dde17941a686ff07fe011c6184143843206e426f8f8480eb18441bb90c31fb2431477480450b5a30f414788c6805b08f4316400785520744003881d00ea082c0168151009a07140a1864b0b3a01c40b74143837206b40a181ef0c8607c42c481711f7d07be0d68235048607bc1e89295082228b42074243860e0a1c32841c5846a04fc0f581e903ca071432585b915aa090c200839f28461782121c4a5052507160f281e703d606e40a182350ca216743608a3300e23aac4148eaf0f4a28520a8c14302a206b405081eb03ca071432888271201071609f864b0b7207141e140a1828618b432582870e4e0fa2016c20b000e074415480a10059082e03a881d073901d640e8075026204ac4c441c393261a74308864b0c86446458b85630a7a0a1c2c38e851012009c9d74075800e050c0e882a9005a06e4050824300ea082c328816f03ce079450a834d11fd05be0dc81ad028618b446a8e4b038605bc7df420b835a192c10582ab069a0c1c0f68c5d1c850c1e1838fbd02de3922183c18902e2389a155d05b0312393a105c1e703ca0d2c1058ff502de3a2a105c1890415090e0dc81ad00e21674143824285271b349c6898a850f30f41fb85bc848719440f581f520c20d3482140a183721934327813900e24a54252824302e2) (ReplayFast.packedGroup 6 0x44408a8129031626d40c0818503fe0f5441e8093123201149148861025601320c5d44f01b6044408a810927be062c914807083174f7c09f80db031611dc46b8620831701ec087820110d1061642c8566822b04249ef84e907e608e41ae82db05c652c408a4181977a26d40874115919e09ca088c03100f64f7c09f841f01b6038e03892291231036e00c811102b2038c06d807b00624f7c2748115177a26d4087873103020dac0348071038648a407e82cb17d647440fb81ea8303006408880db01c604544da93df177a07944f48365145617040c240db81c6044400c811500f607940ac818103161cc401c827500320604071811503ca044403d818b02b21cc401c921b00320604071811503ca044403d818b0662335c0ac931d000a036c66f418b89a645e498e418181c604540f2818b06ca085410484b9099a47440718111003204540f2818b06ca085410484cd030207ac13a80392406464c0fb873b064a48a42d381ca842b2cf48c642098222045400c818b0302086c071820926fe085408880e3022a006410d8181031608241b289b5177a07940ac82830d5a176413a850f19be0d5c45585750dae32644af421581c604540c5836500f6079410f420986ca006403d81e50e760c941048215043f0a0c0d1421584560c5c786866103123dbc3098f7084131cec19283650032079410f82830d6600144068f0d0397129c330418b8032044408a80e306d628ac2e085c3003226d45de81e5030b1ab413741818222006408a87390e6e0b2c10d8a99030a06049bf41858b9a211a0c0c1850302062a0c2d075030a3dba08ac11504ce08bc0714139a6ca4bc208ac01906d6038ca2e8a2a81c7045400c813906d6038c08880df0032072c10e82088397006410e8121017a072a08ac0e30ad6044400c8751289e038c07b803b02b2085441e8115011211c424083c72326010a10ac7b7009608349914121a01e06c483d40e3803204e40718111024208520e5cb5d1ca5063e0db81b11e3504860718243108e044400c8751031e09b413181cb02424c020e5ca990b9a1764490418f803204443a8918f003204443a880e30486211c54c816308b2173409c836b05fa1c2c118907520fe42442ec86eb0dee0ca48e28235031e112413090690396089c096843b107e4b7455a4227a0ea4b6c4b7827d044e35dc7e741cb908e049c08f92db25e22cec4d0827d10b602442f4879682c7072c0b142438032044409c873701c6085605292ca83ef2a649658673042a25b40968456814b1d4411e91a30ab6029209cc01902221d4401d8159047a157413381f712be04e464c41f7803204443a8836504ce00ec0ac810d026e0064088875109ce0b141b2933104ce08f42ae855b0f8a038c52682a125b217646648315222a04d452c41bf826e06fa071c11100321d440fb826701c5052e0d48e4a81c70064088875103ee098413680e30295089e72d80ef20e908266a480bd1cb5038e08880190ea20dac0fb81090e760c9427184f3044e14542a882090652319c071831b22ee14ea104c11100321d442a8873b064a22ec29d41f789c60434265811100321d4401d815903ee178c10483fa84833c840d48f28841f07e45ab81b7036218a480741f983f218c45c841f9a20218ac83d40a5814a072c629890d16d9058e88a81632149072e88a81b70352417a0c7c7ab1e4a1bd40b1c1b1202d054619582e88223083c0888025264603dc27b808b011205441fc801901ae072c39b89fd0dfa0cac06f883d02c62cb45e7827f012e1d3c0ca8423031d072e07b84f7004a022c044815103f2006439e85d528ca2f3c402823706ca0ba40e5841e846f4d0443d8271064203d2088c151022108d610a936f153d085609393dc841f054401283f9003213cc39d84f50a0211a40b18111a8ca04420b1c02507f203dc190880518ce2fc20a8c20f04721d140fc8283097e009400c836b021204fc01c8163019e51942dc835d00f60fcc16582c50a1a035c06e805702a213e439d829d244601bc5f382150ef224cc10f421580e208aca0b93490afa322c772415187e60fe439e937f0c9219042eb8151042a4e0432e422f86ca08f428b800504334c0412d91dc841f00941fc930104710836044850c841713a4563405580aa327a104c04324520afa0fcd46503c907d63248641235e2b0a0f8c0611a0d079600c81e503f207d40f8825f06d507c600c807b03ca199c16d845311360f7c2698d4103e1032e25d80cb05ca1064175943304b107d600c81e503f207d44da8bbd00f6199c274808b021e09940868419286624c20fac667003200942a983f903ea1d140868cd7247907e60f280190ea204440128265264507960a0801903ca00940fc87e702222f3c07b88050b1e19a41b2820883f307942dc802509d2006411c825303da07e2104c32b065e33520fcc36b05b60fbc66a41f5899a130426384bb05ca532a0f5c1eb138507960f280190ea207b427480190ea2480c01881f3843602f404941f189fe09620f6c25d260204340028527083107ae3c981b9036a420a0f2c0190ea21d9c00c875109a60014293943319a90746096813112fd054e0a98c1e830f4d6c0c38396838b03f42748ada8023040c19b825100220bba0e1c04b009e0834429821481d303a41524197846e001c120417d8b6a1b9a0b9c61102df))))) (q (q (q (ReplayFast.packedGroup 6 0x2dda0c2ca5b04720fcc1fc819f07ee27cc2eb85d5011612cc07e81bd14b604fc03d804507c228e441882b90c0202b40c281bb037244247ca8e8521fe44643388ff28377424c72f8f7521363f4c33890a8837306cc7ce8fa906920e7a0a3c14706b5061609f818503fe02fa0d1c0fd1061067e0128a5b0baa0dba0ced441213503fe74e89f301fe192c03583b307563a620c4c4e922ba00145a280070c1e1942088c19f010b494c0ce8cdf010a22aa062c0db0e7d017e02f80c5163639fa062c7b920fe065c00c81cb1699017e02f80c520fd017e02f8e7f0222065a02fc05f1dfa02bc73f4111803235545a6410981b60dca02cc05904da04242ef92470fce2f3c1f985b50d590166088813f04da09ac51487c900b2296c29585530bc201141aa8373081104462a9826d0222056c08487e7058209b43f385530222056c299866502e32ee41fc85e082b7110c5e7813f0b7214ca088c5210aa648f402c836d015a0114136810914b61644135837302210166136855302121f9c5e782c10bc20624292815b02e21ac435e8059041905c613681090fce2f3c160817103110166292852100b207d20c4c26d02121f245e787e70c92154c2f083f707e6011435686650a66005c90a8ae682b714941b681710376056a0b8c5210aa648f2084c13f06ba16e42a982090bc20fcc1fc81710c920fdc022800504da042451c80db0e82148c0dd86bd02b620c423c839527620f1c1cf415b8a42056c106417182e214843008c2d247905c60028cf7021204fc094883082b705740fa41019a5606b46e140ff9f5244240d6905281a713ec15b40a38fda028c21b8b08819717943a08a5a81671d0c57e8a5a80830da41a386a50362244201ccc3f025a276a019c28104ce00ca005c0a90072002c02087408153032c05980a90ea2080432b40cb81521d4403d80d30196214c32b40d38152056401c800b06f609d2065c0a902b200e4005837b01fa2d84054875105ce03f403d89b5177a07ac01c800b00821ab426788ab04ee13a4046803d019652cc16640cba29e1abc339835127a902ce054875100f626d45de800b0082515c41c91790d5a09d41db82768153002c0cb4039a5ee023c005804509f201043858039097a02cc054811f14fa174427184f301260adc6eb80071aa102ce022800b124502a6005804109f21c2c0478045007212f4216811f244629ba01cc70b008a023c27c81010eed00761b182708017002c03d80db003a2ef44da8039240613a408780a9021233dc08a40a9801600e4901801d09d226d45de807b04ea02a400281150a4e032a054c00b007219e49014039801601ec06d801d001a00e413b827501a60dc200ec00b00f6036c0b88041000e0514a2b9299107245e41ab928103be0d8c911801d001200e40188389015200a498d92cb03ee1fa4059914a803b0d8c901828309d207b2005c0410ea205ec00c82b71826264c2cc86ef003a146c005401d856e00c40c4400b82e21d440038645003201040bd8c1313261664377800b011a007400a80ff238604dc41e945106c60a24209872c81ff01dc2d58a6b02b501de92883d5015500760b88751000e191400c804102f6304c4c985990dde002c046802317020d8c2c78a98801703fc15b80130016006c00e80771bce0f742d583ff16fa073c0ed81d503723efa0b8c041034605c40bdc751003201140f2417183461d4400c8c130b1201044c985990d3e1bbc5978259252a05ec0dc8171035a3efa0bdc751165e001c5cc80191826264c12e81b102f63d2212ec751165e001c5cc8f3b02f71d4400c8c1302f60534316871706c652cc9654259813202f415b41a381b6068c0a28650849f097414141df912605920d1c07b0ca64d4467b88528083068c020865b0e6e010440e81a30ea201ec32a8ad126a2214c90c89188347068c0168737032d00b601686ce808300b402081a38596065a069c28d05b6096429381a28083468c0208751005a034c40e807b0346149c13a82cb058e246412c932309fd034e8d187510b2e00b435c86c7079a0a5432b4041a3461d442c8859700f60e9c4da8bbd02b200b435c8040805b16442cb8ab9234609dc01686b50c9e2ef43a889b500f60e9c020c10902161ab408a85c307fa14ca016c02d093e2392016c1df234609dc0168751136a01ec0208109021626fc08a4041a34600b43a885910b2e01ec1d389b503be09dc55c82b304e2094c29985c30d5900b62ce91a304ee01040ef8b810b22165c003802d04e2093c41c945701a6042c35683190685093e15b8071031302f404c402d800e077c13b8ab90d2a2f44368846908da04240858271137e093c2888533182600b415b830d07b613ec20a80ef24960262020c0410725061e0c3935b03122c8c709418983121c1a147c5cd22850a26018807705a909f635386350c4508be117914722861864850427395962cdc389871f143109463f288c084872e5c20e422f9106429c309862b215108ae83d8b072101089e7948f2303723c5210fc04509fd08262a9861a83cb17e41ba8d550131072e06d92f683870f34299418b91da0be448a417f82fe3a2488e83b1224105fe0bf8e870766447a0bfc3ad18a10446385859315fa196ca32817e81c74f7c08880db2646038a088c0db032e044208ad18d0acd0446018807b02124f7c274813f01b6) (ReplayFast.packedGroup 6 0x44c0168687003202948cd928d28b62be4321867f0a662a0c0b09181282631b4243802924aa48bc1f0866d00de52ec9bf888d02ca01fc0678a99046a1bcc22887d90f2a020c09c806f11e22a6417e871125b6072407881e30f1a37c46fe83231bf1020e0f887110105029603a80250e6e175432580a1003201bc0a0813d027e05440c3937e8143495403884a504ae0f1c00b921c80eb1cdc0148737003200b433f868500de12cca5d928d014223ac3b580a500ea4dfa052c0fd00e230f490a869309d2005c56d40758c5a104c03a94510322229a050c737003201bc25980fd29764a3409f8839253201ec8cd85c118da059416d826f01b2042c356920308ea48c494780ab00e202fa037c23d0a2e01bc8958005145613a40b28267260101be050823d0ab6468c06d88e328ca034c0b281cb00320cac96587e90a860d1c0e7806f0149034e1b1825b05d202a60e58018814308f42ad80db11c651948c78373168a058c13380850142264c02f813509f206943768cab02ae32a2050d465047a156c0b18b452346238c5ab86ef0d3e288c09680eb19663554054406f8d460da2035c4f900de01ac390815718ed01ae46c8c7280830ca40b2402d8d9e192c0164021836a017a00fd4571825006600f9465003e009400c80210112022c06d87c914b6264c2ec8079017a05b2010c239003d006600f8239003e009400c8021011602241fb810109660104003864b00d603dc4028079079603fc050813d03de22ca050c0252646175404584b3026e271c1b180a1046d01e690a8b1b002e20f2035c0190495010600c8021003e0094045810117ce33e437e823b29021cc402082cb048a085c0354041804a022c1f984b309d224c40be86ac804300845b2801f00fe0b2c0b2804100f2008425980a1049208ec198871a81430064165945b004a17541e18af901ea11a40b8407f8596059400c802509d209dc137810d01164a1449894810d2a0a6411d807f251e192c0ec4079802e1474292813d001e14ac29786fd1112230c32180070c9601a4469818700c20d8c103404180421c444c982f9162900864c9801f004a006425984e90536008417c88f307761c8c2eb85d50c86001c32582cb15f249543678469245e03d40b580790bb2022c41e4021803e264c14d802106c61a6c020869b17f60a6c2ec836323860cc406f8bcb0476065415780a11ea101064a680251966070415d80070c96018408f8089011623c417688c0804325344c9801f004a163c961869a803f0444010801901a604ec01d801f06c6096c09b85d905ae4b6200fc02101a6044400f814b0032091c8d1803b027601043e98b1b107a06ea020c23d0a2e145400c88e3048e463c8d1803b00520104a10814301de27240578347031206c492f8ede808300640148041025a27220a5c14b0042034c8d18019048e06ea0a5c165039a00820a1c0291c9e06c475740d38042007c088801901a6304a088c02100323664a2b8005000e145c28f8165124e0b2c2d085d9042e2c5a042c08500be3c7c0d58f228043036c01040a98152052c72d40a9836206dc71e4085831e0902010c3730596036c00f8021010a1d4413480a8810b008416580db28ae518404283710662211a054cb450ea2058c4c9949d04ce468c8c786ef16ae08a45a8869f06ce1eac65440218596036c00f802104d251845a2816313261bbc0bc8ab28043036c0548750803f008400f831102220b2c0848143003e0c440108111059636640b24143828600640dc801f037e304c4c981650bb20736198823a837f007c18880210222050c0dc80190b7600a434d823304da098416986ce8373008400f8311059604420a1c0210212036c16581b8822332cc5df85cd00bd008600f80210222050c06d8311168a264c8d1829b0afe2d5a0a1c111004204ec00f8311003200ec8d182470286096c1b181be8287150c1b4857f05350446a30802181b6044434e801f06220084042c005062e3c3413e822e8043044404281e7033e0b144938683149a0082088c69d003e1d4400c8110810b007c0428bcd00321a74a2b81118382304a052c1b120c9021600f823b1a22029406d8178803f036c01481cd0286001c00f80851a22036c09d811105360ac401d91a3048e073c1b181370bb1073e0209420839b007c0a1800701b607344718bbe839b344462d88e3148106e65a28bbf1325050e00f80db0372042413482670596463c5a88bbf1942264c0a141b9803e036c1b9817984d208f48d1851706de2d140b189930d3e2d5a00fc0db010a007c0548751000e0d8c0bc84d68153515c0038005062e195a00fc0a9003e0dcc0039456803f1d44003801f02c904465e582f9174102a62598085015218b4609899305361a6c1578716815302a41b98007231a0442042c1b9039a021419682c5003d021619684b301b602a48e181cf231a02141f741cf8d06304a0e6c2c501b6470c11e85510ab606ee36792cb0bb2150a0dcc2c502c9068e0db8404833f079c0b2419d87b24492080c101012d0616148829904dd05ae0e691e9030d028e52d819f030a02b401293df02d6296c901803d033a0f2c0e380a302d201220cfca5b0b7202b450e419d833a44220c2ca5b0b7202b450e8a5b0ac21962056c18514b608e41fc83f313e6175c2ea8a5b027e0d7c022814710b2068c3008a49015a)) (q (ReplayFast.packedGroup 6 0x4b3c04892f70c9e01fa01cc4e3007101260039286807300e402287b68073023c0244019803200e20f2c019077d02ce00c80b281970064065416f803205ba0f1c0190485074600c81d0809b006402641e1803223120efc019073d05ce00c817283b7006421441d9803242da0ebc01922a5075600c874a839f00643d941cd803212f20e5c0190b25053e00c814e8393006455d41c780321faa0e0c019165106fe00c8d46837700640f041b9803215020dac019157d06c600c8272835b00643ee41a5803217920d1c01903ad068600c8914833f006448741978032240a0cac01915e1064600c890a831f006411f418b803221ba0c4c0191761061e00c8a70830b006460f41818032274a0bfc01914e505f600c8ba682f700646144179803230ea0bbc01917b905d600c89d482e30064619416d803230da0b5c0190e8d059600c8c2e82c30064623415f803231020aec0191845055e00c8aee82ab00644e841538032276a0a8c01913b9052e00c89d6828f00644d641458032277a0a1c01917c1050600c8bda827b00644de413980322f7a09bc01911d904d600c8740826700643a1412980322d6208dc019132d044e00c8a7a8223006453b410b803229e2084c01914e9040600c8a6081ff00644b240f580323132079c019188903c600c8c3e81df006461a40e18032312206ac0191885034e00c8be4817300645f1405b80322ea2024c0192346011c06a86550bfe17ec301805b027601140248399094249241e380430aba14cc340825306822cf2024c019012203548d1917d008a01c405c80490b06522461081691179012600c804501a6000c0248169038d02e60698e591bfa02e474d40d58032016c00380e101aa13cc1c880fd0eb64752070c4c90dca103409992b880b7016c10286470a09016e8d180470caa180c8be804524420ebc048804509f20e44038805a81bf0a8c0b68176808f298c023405b8032063419f805b02fd011e02392f680b7016c1a689a2808f190432680df25a60114335804700ea117c2db840a808f011c1ae40df81c21904018804501be497c8b140e181c2147410f82891726037a070c81f008a4a4c03840df808a492a005c0190016133426584c7097601144cf89188133006408d818a80ff026415b83b30b11002e8c780df07ee002c2ac80b10016199402281590ea201ec0c083a700fe269c2c8865481bf00641fb80df231e065c4da40df87e20fd426780db803204a2069c01902a902fe17d805e80eb01d405bc3cb012102c600c81968153040c19a918681470f549408090810700640228082810f177c17d80868123024419d80a28143172c02f409180320244050831e812302a404840a1814605a405040ad858e4aec070891c815705a406340a98262028e00c80a3012204b44e740a38032028c537811f139d028e91680a2814b0be402f40a3803223f42d182fd290e033c2f182b4814304c4048c019182204ac4f340878ba2017a041c4e10fb901fe00c85e50e82007203ac7c926a60ecc0b6818c804b061414c8291004901be002875080d70e8c0ae857880b300643a9405592be2202029c0fd12ad010600c81530862257201fc01915f900a600c8918804b0164138401d814601fa00cc0db0032009497b8a470051006697b8019003a00a40378cf706ba002c03d80fd0342464c1658cde804b4bdc00c80fd003a00a4037802519ee0d74005807f00f60d8c12f92c6804b4bdc0378025010e01bc012801d25ee01fc0a2804109d208ec5ea8927007e014c89c4041a5ee01bc012802900fe0d8c00e807b239e006409f930105d627140f488471532173489c80b71e21009697b8019003a04fc01480250b7213a41908a2b26020d7412782cb00e900760e580550052291c020802509d2006407e805500524c04278801d03f501560378029008201541b18025015a011400c87c909f60c9c67b806b027a22e447088cd029a26da035c029008201540128045003213a40378363015a03f43e484fb13260cac67b85d502ea02ac0e480c102bd01560128045003213a4572404180de00a43a8836315e602a2014c06f010601ac014804118260704041806f008201ac00c928d182600a4a5d825117861cb404885ab1e1e0154209404182ca01bc035810903ce00a494c85170082139c079404180d6006417180fd027e0104237406b810601bc0508c130a0e128c250817b00d60ab439580630ad60262050c0a10a0e138c0b2810903ce0b82050c4e10142059427982c3016102860cf81088107072c0148019004a01bc041816501fa464c43d80a105be0102050c2f104e21b8c98b40838e8a059203fc07f0043020c0108f948107068c1f6407f805601de0d190a680eb006427482a703821b9498080cf00ee0fdc9238b5100e901de0e08077108e085c1478a9880ef13a400c9301019e0a9c0e086e30b4e237422a807580324b2c54c8235092e4b44960401d80321b9403782e305be0de452d92470039010600c8321011213a407e802900de036c0b28329008204249808077096601d203bc019065200a4037843f00ee28ac66f81de80ef0d6c4758101012e190c1288bc3035a01dc0488ce480eb13a407e875b100a0bc4132800a8083070411d814706be1d6c52d402d820a2202014c02900320424020823a80531cdc1b98075004a1cdc2ea864b0142) (q (ReplayFast.packedGroup 6 0x42c09b81430202034c07b85cd022a05042c782fd07c6464c0bb41158b9a18441f084330bbe44e2087c11f0105042e0958082820b01fc28040cd87aa0332079c4db24c5038e0228028810f00a404b80e0810704f40718083027a02ac4e64083827a184404189c1010e272a041c13d0106038a077c603005103ae09780de81c704c406f40e1817e02ca06fc943027101de03b80b2818f01d405f80908053031c095802881a3079c19b93908053067c01480d101c206bc2d19487105a207c17e80cf01e603bc3c4816081a3031c0968311245a0312066c0bf0819030e2e3820e817b12e40e8408787c2021a05dc4e9033902d613d8dac81230f3c04840b3878e024204ec3c90121025e2ce8090812b16540484085893a024203bc39b012101d6252809080e307e402f406d824a047c0e6406b89f21fec08f8a6c80cb2d5c02f907d035640d2031c2310fc10136a27847304fe025c46b840d0122018c11681a9009a36b2031c4c7098a35e46bd83ab13c5017606d8182803b003400e403f9c8e0eac1d98e44806b413482483ad1c9100ce1e58091006600d40f68e56806b0eac1d98e5480670f2c04890951cb20eb4847402d8f924d4c1d581ef15523da2014c0c70d96047c08540258242352200ac175025a05c2009c05d05ea0bec5fd400d948a004c0f18025002a00340e381a5132600fc385815f0dde00cc014857b0b3a164404881cb044201943ae81b5049a06e40588e5d068a19fc5614029806600a401281a50026078c34a870b0362122c048802d00c61b3c36a849f006a07940df838d1d2100d638581a5005a49540148025002a00fc1ea83db26ce045a019c01303c6069416381a50026078c34a803f0e163a7c038402d834a004c16381e28053004c0f181a5058e00340e3802502f603540d2801303c61a5401f870b1d3e02440ef84070fae1d940e5800d038e025411080650185004e058800d038e004c11081ca802700940098a4501a9004e0e58993004a0d640af86e90de2004c01481b504f2005400681c7034a00fc0a6870902f600b4a0e85fb0bfe262c7e8402d801a069401f870b16d6024468481b909d2508c1ea800b04164574a329413136d004e0128013132500a622c81a4804b04b40d84015929a0644389895080271bbc522815e801b00fc0d2800d027e00cc2dc801301660012009c00d006616e409f870b034a00d44c58b9f004a00240098015070617c40144025807e001c01680350e16003401985b9027e06944c58b2b02ce076c002803f001a04fc0d280330b7200942eb93de806b00fc38580070c021962016c00d006616e409f803f034a51842208557004a2b54300806b005900ce006803f034a001c010807728c208040fe8034801b00fc003800d0ea200ec0d289930e16463c11e855b02c600cc0688085036a112c0db400da8ca00fc0d2800708b21d34006828700e9003601f8007034a00342a5859d0c7e178404881cb0116019403680de80ef00fc38581a5000e00843299461033601da02ec15f05f204e201ac03f034a1c2c0cd8077006a00b400482810aae156c3298b9f147636cc101805c80ef04ec2a8809c805b06640cd870b005a145411e402d8276045c4c5802504ce096c5cf8149005900d60cc819b02761c2c0d2803527e6513c28a855b00ee045c5cf8033020a008c12d80cc8167152c04ec591004901de0d2870b002e262c004944f0066086408b402593162b540e1401b9e0e02d484d400d8a3e009418b852b001a006c14494270421006e06f80bd0f9100363a885b50b6e145c28f815b0fce1ab42958015003600344d5808c80b31d442da85b70a3e145c0ad87e7099d0096012805909d206b405940598ea2177c012c751062e149c295851f158600943e484ff017a0a2406f40258ea208440128212804300840f9401181ee01ec06d810f01160042010c021136a1d4403d815901b600c49ef810f00b203f4014801194fe0cdc008809d138a0b9c06640598ea24f7c2748021136a01ec06d811501ee00a2010c9b50ea201ec0ac80db09c60bac05d8009002a32644b8804500b2038c416872b004201dc842405981763264914809102b2036c3a8807b136a138c1758015001225c410d806500b101de0b780c500ed02ee3a8807b02b21434a4384e3021a4c044af80310182086c05d822701d607a417d8f0a836f07ac0d481b7209507b684683b12129075e2a48772818302c406041d1898a12fc2668bf0830701ec0f6811480f301e40c181d0818303040fa41d1816230f41c287b7043602ec0fd407983ae0114014808b011202c403c81f5045208b40e8819483af07c405881d683f702f483d41f782aa172c0a841f180621f4c0388079005248a461e418383e202c41c280b128ca4854038804f03ee060c1e287d3006201e4915802883ef1f4c018807900b107c658d81f080b30b2402c41f1816207c40ebc1d703eb41ec05e8e528183030405d8e7a83e307c432681f5018202f458d8e5283eb07c4326907b01762c6c73d41f18c9a07c406080b51df107c63a4907a83df41ec83e83ab20f107b607d80fd28bd07ae83c8871212106361e5818d012107a60a882f90279079e19b85a2817f0e6404840818b9a02fa03fc4a1012100e601c8047a446024201cc3a500e202042f1804500720e3c01e8399161900e601c80470ea2) (ReplayFast.packedGroup 6 0x47c088401f8116329c0e48229000a02240718003011600a400f806b26fd007e00d82f900f1006e002800b01c6000c00d801f045a06840af8425086e059401280b6803f0014071801f0f1e057a012c4e9000a002c1ea808b03ea071c00180eb019a012c144895f01ae0e0200fc0050016000c019801b011213a4071843701d6007c1ea80e10146033405f81c300ea03bc025808b01963c3c09d8b2d0a1a06d412a8054803f006c212813102c9006e00280e300a6026400f84e909ee35ec83d808900360534175802528ca1f2200dc2f50036004a00fc22d02be006e0968150800f03dc063810c800b08c40038439000a024c01d802500f6000c04a81e326a22b440358141212d001e0018005012a001c01e801b00f64d4456881e300d6050400d8003000a025403d81e3000e00f407e8ad1019a4d44100856107e20fd40ac80710462361484b8d831f9e42240f9842720d207e414280e917820bec0be401b800a001c8c78750800f000c00280710462088c30a801b00ca00943a880c30c66109c853800708da11fc05f801f014a0bd40b2401f80060584131825b0da6031200dc0050462000c0198031044602540ac807b26a22b440f1820103da006c01180c91355006e001803300a2050c003800d2142429c314801a800b08c400181d907ee0fcc019800506ba007c0288057005a02cc08180e4805b08c400183f70066007c027804b000a0d740de81b90872018c7b5908d1dc61bec7e5802f03ae4e7200fc23100060fdc0198031177600142dc83f703b2000c00f80b301ca2b440668172803f000c00285b907f2076405f817301a60414006812e800b08c400183f703b20014033802d0f924d4c0ee8007017e040a003c003028602cc03a8b1e800b08c400183f700660fcc1fc81d103be07640f381eb0aae036c026830d022e071407b813c800702c40018005007e4bdc118800d0056426c21d80128007007c002800709d2011400184390209000e0f7823100050116003800503de007c118804500071f24771944f015e000a022c005007e10ec0098078803f001402c800703de077c022801e80b313cc099404588d211cc16e80b511ae045200fc007000a152c05e81df020e13a401f81b7017603e407b801f245e0e84091401f814e012c09e80c0800f001411884e9007e022402c81e3012201740104005807e13a4003800502c6002c1fd83d7234601ba002c00701c60034022816f003e060c0028b44808b001ca328044803f038c006816f26a22d12003c0e3001a059c003819b2346007a01fc0b1007e056c0b1809c82b713a4071801d28ca038c00e8551001600345a283fb02de4d4414a815b0402085201fc1fb007e02c40f7809da346008201fc03f016201668d18750807f02c42a581df03b206940e083f307f20fdc21c80fd007e079402c88cf01b6074ca278473013907ee11880b11afa35ec0fd87c9004a04ec2a881d103b207120fdc1fb03df152c0f741fb827e08c40588d7b212e17340088052828701fc05941398c22050a081c6111589039630880e480d7040c0354029827200a2022c045005107e63088570809b18440264097812e00a20fac9450051034e30880d280bb0b3c02e40ad815a01aa009c2cf002501260248028817b184405e40d181a201aa0f4c2cf03d107160e2806a83e729740354011802201aa037c2cf00dd002e0058028803b007401441d383a601aa054c0a900d5007e167801e83df184430d4027804e00a20f6c28300d505a60b48028811f023c01441eb8c2217ba0f3c6110e9d07965e3806a83c70b3c4294005859e00120f0d4ed00d5041e308810683bf184437e41db91a201aa0ecc61117cd075616781d4839f0b3c0e7418f8c22063a0e8c61119f1072e16782fe838f18ec01441c3946e00a20d6c6110359070630891ac837f0b3c1c141b98c224a820dbc611087906d652a80288363184483741af805228e403541ab906201aa0d4d1df00d5069e8be8028834b2564035419f8c22182a0cec5d50051066e32780288333190401441838bfa00a20bbc601005105ce308860482df195c014416b8bae00a20b3c64b0051058e324802882c30bc403540fd81fa01aa0adc25300d5031630880c482671844099414d866e01aa0a4c33500d5050e01481e103821ca20a0c5cd00a504f617c8052814b173405240e580fe01d400680e4806b030401981a90069040e19b8103183a1d7a09cc65b1b26007203bc07500ed04de23584790266002c059412f97fa049632c802881430bdc050412192de04940a54117822e08ac31b86252219014e25b81d8800f001c0144035806a02da01fc05300d500d601f803481cb00a40b58bfc818f069c04cc4e922a203942c7808b272202640608bbb020a031c096812b0321045e11591010c3e4412063c18b026221f204bc097018d045621c809c812335ec6c186171b0d010e05b80910086315201cc0390051043e596840c82170fac37c41018f3a01aa075c471090202ca06fc42d086e0612069c1ad026502e632d8028808b1924022801c812b14ec32a80288107025c0144077812a01da035c08301be48b4035810b017101ae04180d301d6034c0878029011e01140b48c070e4a01aa069c10f0052050c069870d022a13e40478045020201f40a041158106037e09680de821f18440628173021e)))) (q (q (ReplayFast.packedGroup 6 0x37404280270036254c02187f480531b7c26e802f0df221144278e6b00e600a40128ba519ce254c24388e502d900de0de8066802b0a9c01c4009800e00bc07b9193054e0024078817105e60352004c035005e03dc00f919309ba0a9c01e87f30fea1fdc4008803104a002400a816d02f2124401b81a325150056153801500e21b6436d80a903121ccc07a40158ce603d40968014805704d417c802a807b254c00c4029825200f4014805a807b0b1c71b800480731b7c17b8077009204c442288511cd61ec401c81cb12e500e600582a7058e01448888039164e00dc65a4039860a1c1401c8360804302c4134804d0041000e01e8002800304e4000407781420002001c003011901d600181f7000101c61f3800080df0464000406d929e0002035c58b000101a600181cc80cf063c0004065910e0002031cb1d000101860d6800080bb23a40004059911e000202bd3cf00010156a0c800080a3000400181b0809f2194000404d800646ec000404b99c20002024cd530001011692b8000808710d40004041a2da000201fcd97000100ee0cf80008073187c00040378afe000201ac231000100ce2f480008063173c000402f8b960002016c0030309009e2158000804b10bc000401f8866000200ec6390001005e001815c8027000c0aa4011800627ea007c2250001002e0998000801318f40004007800600048dd80808003001c09680030012005c0c280010cda001c006815f09ba174400580f1000a003c008804102f6330c1e985dd106e042c8aa86d90152016a007c2bd001d00460018009002e002c002818502be174426e80010cda003405f80270026004437c40138006005c0048129043a002c00280f1030a057c2e880010cda001c006884b109a200c3c8915500b6076c00993e48017002400b815f08b205c400880030012005c0c2815f0ba200043368d09000e123c26e800d0df203cc427837d0f9e002c227817a801f000c0048017030a0004336800d001e057c26e85d108b205c46848097008205ec1e980110215003e0048017001e05c400dd3410009003e0078009002e001406a815f003603c459c8b848037000c00b800901e206140a785d105e50006000802501ce03dc00d8009002e007c0b8815f01aa00b415e801d01e2003c5c282fd16360472016c0070036002400b819500c2007c0b8815f001a00b4078813516c500b6000802f00390096003801b0012005c0124001802e006c0048001005a03c2000c003005e02c400b801b0012016c0ca801f02be001c006807501060354145812900020104021800b0eea0122000c1f10036002400b8195000e0184000402f8006006c0048017032a08a4058800700c2037c15e8e56805b000c00480170036057c00f81710ce6001c2478185001a174406a86db19c60bca014d20101a9007e06e84e70012005c00d88552622001200ec0750106318a00dc12d000d003e0048007002e065415d80f0801304ac003c01b01ee464c0078003002e0024249800709aa003427584310039003e3f98801001d0056001815502a205d44368152801f000c0048029000e005c0988019002a055443681508013003c90a800f00360024456400f8006001c017801f02aa10c406081e9035205d401687f30f961634227879b001d00be0988150805b001c00b800d0262339c00a4029828a007e0988007802e286c001800d002e286436d814b13ea001c4d98cd310ae20048de4007803603dc9f08003002e001c50c801b14361b6c073869513ea21f427b800d05fa0ce44d084a91402007c05f8075012e002c2428037088a130c087401f82920bf421682d8800f001c00b8a170296006c07b94b305fa286c8c98a190f0e282a003c0171432005c50b814f003603dc00382fd14362e148c98a0a800f005c50b89b30d1a053c0a5800d000e139c50592b3003e20d2003c0070035007e7358cd31435007609881548037005c0908131024e03fa00bc003001a13e404784e3034e005c0e680ab0ff5005e00184e3034e023c27c800d00da138c0d3808f0256044c24c922b0036138c0d3808f00fe126c00b401b811e00e400d817f02d22a7200dc11f0006138c0d3808f007213e4006896b13e201f450240178006061c08484d906fe064c0dd844c801b12ac0064005800a0442008c6db01a9003e04b8180800b000c00680050309002e03a8086800b01f407840038162001400580030022003c15e8032801f003c002800b0006022427480e30036005c0b5819d037e03f400f8125026e04d403b801c803f006c0028089002e06fc07e8e9d033a05ac007801109d2038c006819902ee362c00ec3f30355005e00d800f000a002c00180110066038c04a80b9006216fc00b8135003a008200dc0050016000c0088033001e13a4071801b01720fec018875107ae005c09a801d800603ac0448075016611fc028850d13160a5c02a401781c6005a00dc0050016000c00880331b2600140ce816b001e13a400d800b01c600743f383f300f20be407e81ab002f01dc09a400f800a002c00180110066005c007806880230014071822d002204ec09f8159032200743e48199086e10940518196802308b4274801b000a002c0718003003e02dc0c6803503660be407e81af0052004421b842102f5004600180b71c3622d40084029800a08a4071937e804b) (ReplayFast.packedGroup 4 0x1dc40234005801213e4005800302ea003400086e103aa01a4251815100ea011c1a7806d0cda1f0c42b81cf0e060b1c42084630af60192001c0dd09ce002c08680fb01ee03fc093814b0006336a000c0090002002c006815100ea005436d800501fe003c0a3883310ae217422c807302ea01b4023814b004a339a00ac00103c2034400c400f831602b2002c009000a13e406880688003002400a80270016054408d800100ea1b6c019800f003a005c410868f1cd6051c020810101fd0066004800b02a2052c02c8180802b011c00a40178012012c8f78054802b002400581510236052c019800f00d601bc41084611cd60152008c0672145002e0098009002200bc006800b0012007c0269138802304b40af40098012005c004812b0021002600380090027138c0304009805a04b40094005802a002409a802f00320014078804d21ca4d040b8814b01da00fc06a4019801200bc09a804d21ca0d4c02f401589ba009400a89530fee20943f98009026a00bc026804f19861a8c872401582620062004c007002a002400281a92596009426e895300361fdc412805702ad006e26e802512a61fcc0178d42802b005401a80370055005600a80210052006c33980f1091200e200dc021002a006400d8171092200e617c805c8037137415388e509ce)) (q (ReplayFast.packedGroup 2 0x16000800302621e3a001c0070003004c001800101a9000e096814500030024000800b001a007c0018175000a052c0938ce701fe1fc407b8e6b008a073c5c3811a800b0024005800302ea00340008005290e033c00a811b1c6e003c0e7401580120014a4380cf0016000c0ba800d00020114007c8570b1a) (q (ReplayFast.packedGroup 1 0x401a800b000a034401d80110006018a000c2f5000100260188008801700040018005000e521c1c8812b01b2035c04f809b1112008a003c00300a5) (ReplayFast.packedGroup 0 0x1c026800900be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32759 : (runProg 6 (evenMask 217) (s32759,get4 s32759 0) p32759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h76 h78 h84 h90 h94 h104 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32759 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,Z7561,(R u1 Z8 1)⟩,⟨Z1189,(R Z5037 u76 76),Z1189,Z1189⟩,⟨Z2017,(R Z5748 u126 126),Z2017,Z2017⟩,⟨Z2820,Z6751,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u76 76),(R Z7657 u94 94),(R u65 Z232 65)⟩,⟨Z1368,Z5279,Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z5824,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2982 90),(R Z6853 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z659 109),Z4560,(R (R Z7782 u94 94) u104 104),(R u109 Z659 109)⟩,⟨Z1574,(R Z5387 u84 84),Z1574,Z1574⟩,⟨(R (R Z2483 u80 80) u104 104),Z6168,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3232,(R Z7143 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z1001,(R (R Z4943 u76 76) u84 84),Z1001,Z1001⟩,⟨Z1754,Z5572,Z1754,Z1754⟩,⟨Z2647,Z6476,Z2647,Z2647⟩,⟨Z3501,Z7450,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7590,(R u65 Z32 65)⟩,⟨(R u8 Z1207 8),(R (R Z5053 u76 76) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2056 8),Z5765,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2848,Z6790,Z2848,Z2848⟩⟩,⟨⟨Z345,Z4228,Z7681,Z345⟩,⟨Z1410,Z5299,Z1410,Z1410⟩,⟨(R u107 Z2273 107),Z5854,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3065,(R Z6872 u104 104),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z783 16),(R Z4620 u127 127),(R Z7803 u104 104),(R u16 Z783 16)⟩,⟨Z1591,(R Z5408 u84 84),Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z6336,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3275,Z7223,Z3275,Z3275⟩⟩,⟨⟨(R Z1091 u86 86),(R Z4974 u76 76),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u107 Z1828 107),Z5658,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2676 u84 84),Z6556,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3559,Z7473,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7607,(R u65 Z70 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R Z5207 u84 84) u127 127),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5781 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,(R Z6809 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4304 u84 84),(R Z7736 u94 94),(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1436 u26 26),(R Z5335 u84 84),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u109 Z2321 109),Z5960,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z7077,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4672 u127 127),Z7844,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1623 u127 127),(R Z5530 u126 126),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2528 49),Z6388,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7402 u94 94),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z1151,(R Z5004 u76 76),Z1151,Z1151⟩,⟨Z1878,(R Z5691 u126 126),Z1878,Z1878⟩,⟨(R u113 Z2725 113),(R Z6597 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3652,Z7499,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4056 u76 76),Z7629,(R u8 Z158 8)⟩,⟨(R u90 Z1341 90),Z5258,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2213 43),(R Z5800 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2916,(R Z6830 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z551 107),Z4494,Z7763,(R u107 Z551 107)⟩,⟨Z1506,(R Z5367 u84 84),Z1506,Z1506⟩,⟨(R u109 Z2357 109),Z6020,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3121 45),(R Z7109 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4925 u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1647,Z5551,Z1647,Z1647⟩,⟨Z2575,Z6432,Z2575,Z2575⟩,⟨Z3395,Z7422,Z3395,Z3395⟩⟩,⟨⟨Z1172,(R Z5021 u76 76),Z1172,Z1172⟩,⟨Z1943,Z5714,Z1943,Z1943⟩,⟨(R (R Z2785 u86 86) u126 126),Z6688,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,⟨Z3713,Z7529,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z7569 u94 94),(R u65 Z19 65)⟩,⟨Z1193,(R (R Z5041 u76 76) u127 127),Z1193,Z1193⟩,⟨Z2041,(R (R Z5752 u126 126) u127 127),Z2041,Z2041⟩,⟨Z2836,Z6760,Z2836,Z2836⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4114 u76 76) u126 126),Z7663,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1378,(R Z5283 u126 126),Z1378,Z1378⟩,⟨(R u43 Z2243 43),Z5829,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2993 u126 126),(R Z6857 u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4568,(R (R Z7786 u94 94) u104 104),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1579,(R Z5392 u84 84),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z6300,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7163,Z3237,Z3237⟩⟩,⟨⟨Z1005,(R (R Z4947 u76 76) u84 84),Z1005,Z1005⟩,⟨Z1772,(R Z5576 u127 127),Z1772,Z1772⟩,⟨Z2651,Z6490,Z2651,Z2651⟩,⟨Z3521,(R Z7454 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z7594,(R u1 Z39 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5194 u84 84),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2060,Z5769,Z2060,Z2060⟩,⟨Z2852,Z6794,Z2852,Z2852⟩⟩,⟨⟨(R Z349 u72 72),Z4244,Z7686,(R Z349 u72 72)⟩,⟨Z1418,(R Z5306 u127 127),Z1418,Z1418⟩,⟨(R u45 Z2300 45),(R Z5860 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3074,Z6877,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),Z4632,Z7814,(R u16 Z787 16)⟩,⟨Z1600,(R Z5412 u84 84),Z1600,Z1600⟩,⟨(R u113 Z2516 113),Z6344,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3279,Z7234,Z3279,Z3279⟩⟩,⟨⟨(R u22 Z1097 22),(R (R Z4978 u76 76) u127 127),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1840,Z5667,Z1840,Z1840⟩,⟨(R Z2680 u84 84),(R Z6570 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3586,(R Z7478 u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7613,(R u1 Z100 1)⟩,⟨(R Z1279 u26 26),Z5228,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2169,(R Z5785 u127 127),Z2169,Z2169⟩,⟨Z2877,Z6813,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),Z4396,(R Z7740 u94 94),(R u65 Z440 65)⟩,⟨Z1446,(R (R Z5339 u84 84) u127 127),Z1446,Z1446⟩,⟨(R u109 Z2325 109),Z5980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3097,(R Z7086 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u90 Z929 90),Z4696,Z7850,(R u90 Z929 90)⟩,⟨Z1627,Z5534,Z1627,Z1627⟩,⟨(R u49 Z2532 49),Z6404,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,Z7407,Z3317,Z3317⟩⟩,⟨⟨Z1158,(R Z5009 u76 76),Z1158,Z1158⟩,⟨(R Z1885 u104 104),Z5699,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u22 Z2744 22),(R Z6608 u104 104),(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3671,Z7505,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4068 u76 76),Z7639,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1348 90),Z5264,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2226 107),Z5807,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z6840,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4508 u126 126),(R Z7769 u94 94),(R u107 Z558 107)⟩,⟨(R Z1513 u94 94),(R Z5373 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6116,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3162,(R Z7128 u94 94),Z3162,Z3162⟩⟩,⟨⟨Z988,(R Z4929 u76 76),Z988,Z988⟩,⟨Z1669,(R Z5557 u126 126),Z1669,Z1669⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3413,Z7427,Z3413,Z3413⟩⟩,⟨⟨Z1177,(R Z5025 u76 76),Z1177,Z1177⟩,⟨(R Z1966 u6 6),Z5720,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2796,Z6698,Z2796,Z2796⟩,⟨Z3719,(R (R Z7533 u94 94) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7573,(R u65 Z23 65)⟩,⟨Z1197,(R (R Z5045 u76 76) u126 126),Z1197,Z1197⟩,⟨(R Z2047 u104 104),Z5756,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2840,Z6782,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z308 8),(R Z4190 u84 84),Z7669,(R u8 Z308 8)⟩,⟨Z1391,Z5289,Z1391,Z1391⟩,⟨(R u43 Z2248 43),(R Z5835 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R Z6863 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4576,(R Z7790 u94 94),(R u16 Z732 16)⟩,⟨Z1583,(R (R Z5396 u84 84) u127 127),Z1583,Z1583⟩,⟨(R u49 Z2499 49),Z6312,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3267,Z7169,Z3267,Z3267⟩⟩,⟨⟨Z1009,(R (R (R Z4951 u76 76) u84 84) u127 127),Z1009,Z1009⟩,⟨Z1780,(R Z5580 u127 127),Z1780,Z1780⟩,⟨Z2659,Z6524,Z2659,Z2659⟩,⟨Z3531,(R Z7458 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3848,(R Z7598 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5199 u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2064 8),(R Z5773 u127 127),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,(R Z6800 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z359 8),(R Z4274 u84 84),(R Z7700 u94 94),(R u8 Z359 8)⟩,⟨Z1422,(R Z5310 u126 126),Z1422,Z1422⟩,⟨(R u45 Z2312 45),(R Z5865 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3079,Z6883,Z3079,Z3079⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4648 u127 127),(R Z7833 u104 104),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1606,(R (R Z5416 u84 84) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2520 113),Z6352,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3283,(R (R Z7259 u94 94) u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u22 Z1104 22),(R Z4996 u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,(R Z5671 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z6582 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3619,Z7483,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R Z7620 u104 104),(R u65 Z118 65)⟩,⟨(R u90 Z1286 90),(R Z5233 u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2178,Z5789,Z2178,Z2178⟩,⟨(R Z2887 u104 104),Z6819,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z483 u26 26),Z4412,Z7750,(R Z483 u26 26)⟩,⟨Z1467,(R Z5356 u84 84),Z1467,Z1467⟩,⟨Z2329,(R Z5996 u94 94),Z2329,Z2329⟩,⟨Z3101,Z7097,Z3101,Z3101⟩⟩,⟨⟨Z958,(R Z4706 u127 127),Z958,Z958⟩,⟨(R u16 Z1633 16),Z5538,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2552 113),(R Z6414 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3324,Z7413,Z3324,Z3324⟩⟩,⟨⟨Z1162,(R Z5013 u76 76),Z1162,Z1162⟩,⟨(R Z1889 u104 104),(R Z5703 u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u22 Z2754 22),Z6628,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3680,Z7510,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4084 u76 76),(R Z7646 u104 104),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5269,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z5812 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2952,Z6845,Z2952,Z2952⟩⟩,⟨⟨Z589,Z4524,(R Z7773 u94 94),Z589⟩,⟨(R Z1517 u94 94),(R Z5377 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6132,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3173,Z7134,Z3173,Z3173⟩⟩,⟨⟨Z993,(R Z4933 u76 76),Z993,Z993⟩,⟨(R (R Z1675 u80 80) u94 94),Z5563,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2612 113),Z6456,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,Z7431,Z3439,Z3439⟩⟩,⟨⟨Z1181,(R Z5029 u76 76),Z1181,Z1181⟩,⟨(R u70 Z1976 70),Z5733,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2809,Z6733,Z2809,Z2809⟩,⟨Z3758,(R Z7537 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,Z7577,(R u65 Z27 65)⟩,⟨Z1201,(R (R Z5049 u76 76) u126 126),Z1201,Z1201⟩,⟨Z2052,(R Z5760 u127 127),Z2052,Z2052⟩,⟨Z2844,Z6786,Z2844,Z2844⟩⟩,⟨⟨Z340,Z4212,(R Z7675 u104 104),Z340⟩,⟨Z1397,Z5295,Z1397,Z1397⟩,⟨(R u43 Z2252 43),Z5844,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3045 107),Z6868,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4588 u127 127),(R Z7795 u94 94),(R Z774 u80 80)⟩,⟨Z1587,(R (R Z5402 u84 84) u127 127),Z1587,Z1587⟩,⟨(R u113 Z2508 113),(R Z6326 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3271,(R Z7206 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z1082,(R Z4970 u76 76),Z1082,Z1082⟩,⟨(R u107 Z1815 107),(R Z5584 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,Z6540,Z2666,Z2666⟩,⟨Z3542,Z7463,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R Z7602 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1249 u84 84) u86 86),(R Z5203 u84 84),(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨(R u8 Z2068 8),(R Z5777 u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2864,Z6804,Z2864,Z2864⟩⟩,⟨⟨(R u8 Z363 8),(R Z4294 u84 84),(R Z7722 u104 104),(R u8 Z363 8)⟩,⟨Z1432,(R Z5329 u84 84),Z1432,Z1432⟩,⟨(R u109 Z2316 109),(R Z5869 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,Z7072,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4660,(R Z7839 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1615,Z5526,Z1615,Z1615⟩,⟨(R u49 Z2524 49),(R Z6368 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3309,Z7289,Z3309,Z3309⟩⟩,⟨⟨(R u22 Z1113 22),(R (R Z5000 u76 76) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1862,Z5682,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R Z6590 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,Z7491,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7625,(R u65 Z128 65)⟩,⟨Z1306,Z5252,Z1306,Z1306⟩,⟨Z2204,(R Z5794 u126 126),Z2204,Z2204⟩,⟨(R Z2891 u104 104),Z6824,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4476,(R Z7758 u104 104),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1490,(R (R Z5361 u84 84) u126 126),Z1490,Z1490⟩,⟨(R u45 Z2334 45),(R Z6007 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7103,Z3105,Z3105⟩⟩,⟨⟨Z979,(R Z4728 u127 127),Z979,Z979⟩,⟨(R u16 Z1641 16),Z5546,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2556 113),Z6422,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩,⟨⟨Z1166,(R Z5017 u76 76),Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R (R Z5707 u126 126) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2781 u126 126),(R Z6660 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3707,(R Z7522 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4098 u76 76),(R Z7653 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1360,Z5273,Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z5818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2971 u26 26),(R Z6849 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4544,(R Z7777 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1528 22),(R (R Z5381 u84 84) u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2435,(R Z6148 u104 104),Z2435,Z2435⟩,⟨Z3179,(R (R Z7139 u94 94) u104 104),Z3179,Z3179⟩⟩,⟨⟨Z997,(R (R Z4938 u76 76) u84 84),Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5568,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,Z6466,Z2626,Z2626⟩,⟨Z3495,Z7445,Z3495,Z3495⟩⟩,⟨⟨Z1185,(R Z5033 u76 76),Z1185,Z1185⟩,⟨(R u70 Z1989 70),Z5744,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2813,Z6741,Z2813,Z2813⟩,⟨Z3762,(R Z7552 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,Z7562,(R u1 Z9 1)⟩,⟨Z1190,(R Z5038 u76 76),Z1190,Z1190⟩,⟨Z2018,(R Z5749 u127 127),Z2018,Z2018⟩,⟨Z2823,Z6752,Z2823,Z2823⟩⟩,⟨⟨(R u65 Z233 65),(R Z4108 u76 76),(R Z7658 u94 94),(R u65 Z233 65)⟩,⟨Z1369,Z5280,Z1369,Z1369⟩,⟨(R u107 Z2240 107),Z5825,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,(R Z6854 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z660 109),Z4562,(R (R Z7783 u94 94) u104 104),(R u109 Z660 109)⟩,⟨Z1575,(R (R Z5388 u84 84) u126 126),Z1575,Z1575⟩,⟨(R Z2484 u80 80),Z6182,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3234,(R Z7144 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z1002,(R (R Z4944 u76 76) u84 84),Z1002,Z1002⟩,⟨Z1755,Z5573,Z1755,Z1755⟩,⟨Z2648,Z6478,Z2648,Z2648⟩,⟨Z3503,Z7451,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7591 u104 104),(R u65 Z34 65)⟩,⟨(R u8 Z1209 8),(R (R Z5054 u76 76) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2057,(R Z5766 u126 126),Z2057,Z2057⟩,⟨Z2849,Z6791,Z2849,Z2849⟩⟩,⟨⟨Z346,Z4232,Z7682,Z346⟩,⟨Z1411,Z5303,Z1411,Z1411⟩,⟨(R u107 Z2274 107),(R Z5855 u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3067,(R Z6873 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z784 16),Z4624,Z7808,(R u16 Z784 16)⟩,⟨Z1592,(R Z5409 u84 84),Z1592,Z1592⟩,⟨(R u113 Z2513 113),Z6338,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3276,(R Z7229 u94 94),Z3276,Z3276⟩⟩,⟨⟨(R Z1093 u86 86),(R Z4975 u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1830 107),Z5659,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2677 u84 84),Z6558,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3579,(R Z7474 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7608,(R u65 Z71 65)⟩,⟨(R Z1275 u26 26),Z5223,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5782 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,Z6810,Z2870,Z2870⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R Z4306 u84 84) u126 126),(R Z7737 u94 94),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1439 u26 26),(R Z5336 u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2322 109),Z5972,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3094,Z7078,Z3094,Z3094⟩⟩,⟨⟨Z883,Z4676,Z7845,Z883⟩,⟨(R Z1624 u127 127),(R Z5531 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2529 49),Z6392,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7403,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1152,(R Z5006 u76 76),Z1152,Z1152⟩,⟨Z1879,Z5694,Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R Z6598 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3653,Z7500,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4058 u76 76) u84 84),Z7630,(R u8 Z159 8)⟩,⟨(R u90 Z1342 90),Z5259,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),(R Z5801 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R Z6833 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4496,Z7764,(R u107 Z554 107)⟩,⟨Z1507,(R Z5368 u84 84),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6028,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),(R Z7112 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4926 u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1656,Z5553,Z1656,Z1656⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3397,Z7424,Z3397,Z3397⟩⟩,⟨⟨Z1173,(R Z5022 u76 76),Z1173,Z1173⟩,⟨Z1949,(R Z5715 u126 126),Z1949,Z1949⟩,⟨(R (R Z2786 u86 86) u126 126),Z6692,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,⟨Z3715,Z7530,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7570,(R u65 Z20 65)⟩,⟨Z1194,(R Z5042 u76 76),Z1194,Z1194⟩,⟨(R Z2043 u104 104),Z5753,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2837 u127 127),Z6779,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4116 u76 76) u126 126),Z7665,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1385,(R Z5284 u127 127),Z1385,Z1385⟩,⟨(R u43 Z2244 43),(R Z5830 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),Z6858,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4570,(R Z7787 u94 94),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1580,(R Z5393 u84 84),Z1580,Z1580⟩,⟨(R u49 Z2491 49),Z6302,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3264,Z7164,Z3264,Z3264⟩⟩,⟨⟨Z1006,(R (R Z4948 u76 76) u84 84),Z1006,Z1006⟩,⟨Z1774,Z5577,Z1774,Z1774⟩,⟨Z2652,Z6492,Z2652,Z2652⟩,⟨Z3522,(R (R Z7455 u94 94) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,Z7595,(R u1 Z43 1)⟩,⟨(R u22 Z1214 22),(R Z5196 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,Z5770,Z2061,Z2061⟩,⟨Z2853,Z6796,Z2853,Z2853⟩⟩,⟨⟨(R Z350 u72 72),(R Z4248 u126 126),Z7687,(R Z350 u72 72)⟩,⟨Z1419,Z5307,Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R (R Z5862 u126 126) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3075,Z6878,Z3075,Z3075⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4636,Z7825,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1601,(R (R Z5413 u84 84) u126 126),Z1601,Z1601⟩,⟨(R u113 Z2517 113),Z6346,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3280,(R Z7248 u94 94),Z3280,Z3280⟩⟩,⟨⟨(R u22 Z1099 22),(R Z4991 u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1849,Z5668,Z1849,Z1849⟩,⟨Z2681,(R Z6572 u94 94),Z2681,Z2681⟩,⟨Z3589,Z7479,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,Z7614,(R u65 Z115 65)⟩,⟨(R u90 Z1281 90),Z5230,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2175,(R Z5786 u126 126),Z2175,Z2175⟩,⟨Z2879,Z6814,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z449 65),Z4400,(R Z7742 u104 104),(R u65 Z449 65)⟩,⟨(R u90 Z1452 90),(R Z5352 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2326 109),Z5984,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3098,Z7091,Z3098,Z3098⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4700,Z7851,(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1628 16),Z5535,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2549 113),Z6406,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,Z7408,Z3318,Z3318⟩⟩,⟨⟨Z1159,(R (R Z5010 u76 76) u126 126),Z1159,Z1159⟩,⟨(R Z1886 u104 104),(R Z5700 u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2748,Z6612,Z2748,Z2748⟩,⟨Z3672,(R Z7506 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4076 u76 76),(R Z7643 u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1349 90),(R Z5266 u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2227 107),(R Z5809 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z6842 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z576 16),(R Z4512 u127 127),(R (R Z7770 u94 94) u104 104),(R u16 Z576 16)⟩,⟨(R Z1514 u94 94),(R Z5374 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6118,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3165,(R Z7131 u104 104),Z3165,Z3165⟩⟩,⟨⟨Z990,(R Z4930 u76 76),Z990,Z990⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5558 u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3417,(R Z7428 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z1178,(R Z5026 u76 76),Z1178,Z1178⟩,⟨(R Z1967 u6 6),Z5721,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2797,Z6700,Z2797,Z2797⟩,⟨Z3721,(R Z7534 u94 94),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,Z7574,(R u65 Z24 65)⟩,⟨Z1198,(R (R Z5046 u76 76) u127 127),Z1198,Z1198⟩,⟨Z2048,Z5757,Z2048,Z2048⟩,⟨Z2841,Z6783,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z309 8),(R Z4192 u84 84),Z7672,(R u8 Z309 8)⟩,⟨Z1393,(R Z5290 u126 126),Z1393,Z1393⟩,⟨(R u43 Z2249 43),(R (R Z5837 u126 126) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3033 107),Z6864,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z764,Z4580,(R Z7791 u94 94),Z764⟩,⟨Z1584,(R Z5398 u84 84),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z6314 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3268,Z7189,Z3268,Z3268⟩⟩,⟨⟨Z1042,(R Z4967 u76 76),Z1042,Z1042⟩,⟨Z1781,Z5581,Z1781,Z1781⟩,⟨Z2660,Z6532,Z2660,Z2660⟩,⟨Z3533,(R Z7459 u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R (R Z7599 u94 94) u104 104),(R u65 Z63 65)⟩,⟨(R u8 Z1220 8),(R Z5200 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2065 8),Z5774,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2857,Z6801,Z2857,Z2857⟩⟩,⟨⟨(R u8 Z360 8),(R Z4278 u84 84),(R Z7701 u94 94),(R u8 Z360 8)⟩,⟨Z1423,(R Z5311 u127 127),Z1423,Z1423⟩,⟨(R u109 Z2313 109),(R Z5866 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3080,Z7068,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4652,(R Z7834 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1609,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1609,Z1609⟩,⟨(R u113 Z2521 113),Z6356,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3284,(R Z7260 u94 94),Z3284,Z3284⟩⟩,⟨⟨(R u22 Z1106 22),(R Z4997 u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1856,Z5676,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z6584 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,Z7484,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R Z7622 u104 104),(R u65 Z125 65)⟩,⟨(R u90 Z1287 90),(R Z5234 u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2201,Z5791,Z2201,Z2201⟩,⟨Z2888,(R Z6820 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4414 u126 126),Z7753,(R (R Z484 u14 14) u26 26)⟩,⟨Z1468,(R Z5357 u84 84),Z1468,Z1468⟩,⟨(R u45 Z2330 45),Z6000,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3102,(R Z7098 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z959,(R Z4708 u127 127),Z959,Z959⟩,⟨(R u16 Z1637 16),Z5539,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2553 113),(R Z6416 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,(R Z7414 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1163,(R Z5014 u76 76),Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R Z5704 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2755,(R Z6630 u104 104),Z2755,Z2755⟩,⟨Z3683,Z7511,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4088 u76 76),Z7647,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5270,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z5814 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,Z6846,Z2958,Z2958⟩⟩,⟨⟨Z618,Z4534,(R Z7774 u94 94),Z618⟩,⟨Z1518,(R Z5378 u84 84),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6134 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3174,Z7136,Z3174,Z3174⟩⟩,⟨⟨Z994,(R Z4934 u76 76),Z994,Z994⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5564 u126 126),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),(R Z6458 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,Z7432,Z3488,Z3488⟩⟩,⟨⟨Z1182,(R Z5030 u76 76),Z1182,Z1182⟩,⟨(R u70 Z1979 70),Z5734,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2810,Z6734,Z2810,Z2810⟩,⟨Z3759,(R Z7538 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,Z7584,(R u65 Z28 65)⟩,⟨(R u22 Z1203 22),(R (R Z5050 u76 76) u127 127),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u8 Z2053 8),Z5761,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2845,(R Z6787 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z341,Z4216,(R Z7677 u104 104),Z341⟩,⟨Z1407,(R Z5296 u126 126),Z1407,Z1407⟩,⟨(R u107 Z2269 107),(R Z5846 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3047 u127 127),(R Z6869 u104 104),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z775 u80 80),Z4592,(R Z7796 u94 94),(R Z775 u80 80)⟩,⟨Z1588,(R Z5404 u84 84),Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z6328 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3272,Z7215,Z3272,Z3272⟩⟩,⟨⟨Z1083,(R Z4971 u76 76),Z1083,Z1083⟩,⟨(R u107 Z1818 107),(R Z5585 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2668,Z6550,Z2668,Z2668⟩,⟨Z3553,Z7464,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R Z7603 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(R Z5204 u84 84),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2069 8),(R Z5778 u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2865,Z6805,Z2865,Z2865⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4296 u84 84),(R Z7733 u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1433,(R Z5330 u84 84),Z1433,Z1433⟩,⟨(R u109 Z2317 109),(R Z5870 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,(R Z7073 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4664,(R Z7841 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1620 u127 127),Z5527,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2525 49),Z6372,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3310,Z7398,Z3310,Z3310⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R (R Z5001 u76 76) u127 127),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1863,Z5683,Z1863,Z1863⟩,⟨(R u113 Z2718 113),(R Z6592 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3637,(R Z7492 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7626,(R u65 Z130 65)⟩,⟨(R u90 Z1335 90),Z5253,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2205,(R Z5795 u127 127),Z2205,Z2205⟩,⟨(R Z2892 u104 104),Z6825,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u78 Z503 78),Z4484,Z7759,(R u78 Z503 78)⟩,⟨Z1503,(R (R Z5362 u84 84) u127 127),Z1503,Z1503⟩,⟨(R u45 Z2335 45),(R Z6008 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),Z7104,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z980,(R (R Z4732 u126 126) u127 127),Z980,Z980⟩,⟨(R u16 Z1642 16),Z5548,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2557 113),(R Z6426 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z7419,Z3337,Z3337⟩⟩,⟨⟨Z1167,(R Z5018 u76 76),Z1167,Z1167⟩,⟨(R u109 Z1930 109),Z5709,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6672 u104 104),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3708,(R Z7525 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4100 u76 76),(R (R Z7654 u94 94) u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1361,Z5274,Z1361,Z1361⟩,⟨(R u107 Z2236 107),Z5819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2972 u26 26),(R (R Z6850 u94 94) u104 104),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4546 u126 126),(R Z7778 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1534 22),(R Z5382 u84 84),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u16 Z2455 16),Z6152,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3181,(R Z7140 u94 94),Z3181,Z3181⟩⟩,⟨⟨Z998,(R (R Z4940 u76 76) u84 84),Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5569,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R Z6470 u104 104),Z2628,Z2628⟩,⟨Z3496,(R Z7447 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z1186,(R (R Z5034 u76 76) u126 126),Z1186,Z1186⟩,⟨(R Z1990 u104 104),(R Z5745 u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2816,(R Z6742 u104 104),Z2816,Z2816⟩,⟨Z3763,(R Z7553 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3774,Z7563,(R u1 Z16 1)⟩,⟨Z1191,(R Z5039 u76 76),Z1191,Z1191⟩,⟨Z2020,(R Z5750 u126 126),Z2020,Z2020⟩,⟨(R Z2834 u127 127),(R Z6755 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4110 u76 76),(R Z7659 u94 94),(R u65 Z237 65)⟩,⟨Z1371,Z5281,Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z5827 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),(R Z6855 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4564,(R (R Z7784 u94 94) u104 104),(R u109 Z663 109)⟩,⟨Z1576,(R (R Z5389 u84 84) u127 127),Z1576,Z1576⟩,⟨(R (R Z2485 u80 80) u104 104),Z6296,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3235,(R Z7161 u104 104),Z3235,Z3235⟩⟩,⟨⟨Z1003,(R (R Z4945 u76 76) u84 84),Z1003,Z1003⟩,⟨Z1756,Z5574,Z1756,Z1756⟩,⟨Z2649,Z6480,Z2649,Z2649⟩,⟨Z3506,Z7452,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7592,Z35⟩,⟨(R u8 Z1211 8),(R (R Z5055 u76 76) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2058 8),(R Z5767 u127 127),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2850,Z6792,Z2850,Z2850⟩⟩,⟨⟨(R Z347 u72 72),Z4236,Z7683,(R Z347 u72 72)⟩,⟨Z1412,Z5304,Z1412,Z1412⟩,⟨(R u107 Z2276 107),(R Z5856 u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3070,Z6874,Z3070,Z3070⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4626,Z7810,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1593,(R (R Z5410 u84 84) u126 126),Z1593,Z1593⟩,⟨(R u113 Z2514 113),Z6340,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3277,Z7230,Z3277,Z3277⟩⟩,⟨⟨Z1094,(R Z4976 u76 76),Z1094,Z1094⟩,⟨Z1837,(R Z5662 u127 127),Z1837,Z1837⟩,⟨(R Z2678 u84 84),Z6560,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3582,(R Z7475 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7610,Z88⟩,⟨(R Z1276 u26 26),Z5224,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5783,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2873,Z6811,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),Z4388,(R Z7738 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1440 90),(R Z5337 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2323 109),Z5976,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3095,Z7079,Z3095,Z3095⟩⟩,⟨⟨(R u22 Z895 22),(R Z4692 u127 127),Z7846,(R u22 Z895 22)⟩,⟨Z1625,Z5532,Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z6400,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3315 u127 127),(R Z7405 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z1154,(R Z5007 u76 76),Z1154,Z1154⟩,⟨Z1883,(R Z5697 u127 127),Z1883,Z1883⟩,⟨Z2731,(R Z6599 u94 94),Z2731,Z2731⟩,⟨Z3654,Z7502,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4060 u76 76) u84 84),Z7632,(R u8 Z160 8)⟩,⟨(R u90 Z1343 90),Z5261,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),Z5803,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),Z6837,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4498,Z7765,(R u107 Z556 107)⟩,⟨Z1509,(R Z5370 u84 84),Z1509,Z1509⟩,⟨(R u109 Z2360 109),Z6110,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3151 109),Z7113,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4927 u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1658,Z5555,Z1658,Z1658⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3399,(R Z7425 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1175,(R Z5023 u76 76),Z1175,Z1175⟩,⟨Z1955,(R Z5716 u127 127),Z1955,Z1955⟩,⟨Z2787,Z6694,Z2787,Z2787⟩,⟨Z3716,(R Z7531 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,Z7571,(R u65 Z21 65)⟩,⟨Z1195,(R Z5043 u76 76),Z1195,Z1195⟩,⟨(R Z2044 u104 104),Z5754,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2838 u127 127),Z6780,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R Z4118 u76 76) u127 127),(R Z7667 u104 104),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1387,Z5286,Z1387,Z1387⟩,⟨(R u43 Z2245 43),(R Z5831 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),Z6859,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4572,(R Z7788 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1581,(R Z5394 u84 84),Z1581,Z1581⟩,⟨(R u49 Z2495 49),Z6304,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3265,Z7165,Z3265,Z3265⟩⟩,⟨⟨Z1007,(R (R Z4949 u76 76) u84 84),Z1007,Z1007⟩,⟨Z1778,Z5578,Z1778,Z1778⟩,⟨Z2653,(R Z6500 u94 94),Z2653,Z2653⟩,⟨Z3525,(R Z7456 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,Z7596,(R u1 Z44 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5197 u84 84),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2062 8),Z5771,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2854,(R Z6797 u94 94),Z2854,Z2854⟩⟩,⟨⟨(R Z351 u72 72),(R Z4252 u127 127),(R Z7688 u94 94),(R Z351 u72 72)⟩,⟨Z1420,(R Z5308 u126 126),Z1420,Z1420⟩,⟨(R u45 Z2309 45),Z5863,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3077,Z6879,Z3077,Z3077⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4640,Z7829,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1603,(R (R Z5414 u84 84) u127 127),Z1603,Z1603⟩,⟨(R u113 Z2518 113),Z6348,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3281,Z7253,Z3281,Z3281⟩⟩,⟨⟨(R u22 Z1100 22),(R Z4992 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1850,Z5669,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R (R Z6578 u94 94) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3609,Z7480,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R Z7618 u104 104),(R u65 Z116 65)⟩,⟨(R u90 Z1283 90),Z5231,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2176,(R Z5787 u127 127),Z2176,Z2176⟩,⟨Z2881,Z6816,Z2881,Z2881⟩⟩,⟨⟨Z455,Z4402,Z7743,Z455⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5353 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2327 109),Z5992,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3099,Z7092,Z3099,Z3099⟩⟩,⟨⟨Z941,(R Z4702 u126 126),Z941,Z941⟩,⟨Z1629,Z5536,Z1629,Z1629⟩,⟨(R u113 Z2550 113),Z6410,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,Z7410,Z3320,Z3320⟩⟩,⟨⟨Z1160,(R (R Z5011 u76 76) u127 127),Z1160,Z1160⟩,⟨Z1887,(R Z5701 u127 127),Z1887,Z1887⟩,⟨(R u22 Z2749 22),Z6616,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3675,Z7507,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4080 u76 76),Z7644,(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),(R Z5267 u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2228 107),(R Z5810 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z577 16),Z4514,(R Z7771 u94 94),(R u16 Z577 16)⟩,⟨(R Z1515 u94 94),(R Z5375 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6120,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3169,Z7132,Z3169,Z3169⟩⟩,⟨⟨Z991,(R Z4931 u76 76),Z991,Z991⟩,⟨(R Z1673 u94 94),Z5559,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2604 113),Z6446,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3418,Z7429,Z3418,Z3418⟩⟩,⟨⟨Z1179,(R (R Z5027 u76 76) u126 126),Z1179,Z1179⟩,⟨(R Z1968 u6 6),(R Z5724 u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2806,Z6708,Z2806,Z2806⟩,⟨Z3735,(R Z7535 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,Z7575,(R u65 Z25 65)⟩,⟨Z1199,(R Z5047 u76 76),Z1199,Z1199⟩,⟨Z2050,Z5758,Z2050,Z2050⟩,⟨Z2842,(R Z6784 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u8 Z310 8),Z4206,(R Z7673 u104 104),(R u8 Z310 8)⟩,⟨Z1394,(R Z5291 u127 127),Z1394,Z1394⟩,⟨(R u43 Z2250 43),Z5838,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3035 107),Z6865,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4582 u126 126),(R Z7792 u94 94),(R Z772 u80 80)⟩,⟨Z1585,(R Z5399 u84 84),Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R Z6316 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3269,Z7190,Z3269,Z3269⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4968 u76 76),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1782,(R Z5582 u126 126),Z1782,Z1782⟩,⟨Z2662,(R Z6534 u94 94),Z2662,Z2662⟩,⟨Z3536,(R Z7460 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z7600 u94 94),(R u65 Z64 65)⟩,⟨Z1236,(R Z5201 u84 84),Z1236,Z1236⟩,⟨Z2066,Z5775,Z2066,Z2066⟩,⟨Z2858,Z6802,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4280 u84 84),(R Z7704 u94 94),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1430,(R (R Z5312 u126 126) u127 127),Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R Z5867 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,Z7069,Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4654,(R Z7836 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,Z5521,Z1610,Z1610⟩,⟨Z2522,Z6364,Z2522,Z2522⟩,⟨Z3307,(R Z7261 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u22 Z1108 22),(R Z4998 u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1858,(R Z5679 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R Z6586 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3632,Z7485,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7623,(R u65 Z126 65)⟩,⟨(R u90 Z1290 90),Z5247,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2202,Z5792,Z2202,Z2202⟩,⟨(R Z2889 u104 104),Z6822,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4416 u126 126),(R Z7754 u104 104),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,(R Z5359 u84 84),Z1471,Z1471⟩,⟨(R u45 Z2331 45),(R Z6005 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3103,(R Z7101 u104 104),Z3103,Z3103⟩⟩,⟨⟨Z960,Z4710,Z960,Z960⟩,⟨Z1638,(R Z5540 u126 126),Z1638,Z1638⟩,⟨(R u113 Z2554 113),Z6418,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3328,Z7415,Z3328,Z3328⟩⟩,⟨⟨Z1164,(R Z5015 u76 76),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z5705 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2763,(R Z6654 u104 104),Z2763,Z2763⟩,⟨Z3684,(R Z7513 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4092 u76 76),Z7648,(R u1 Z206 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5271,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2233 107),(R Z5815 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2968 u26 26),Z6847,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4536,(R Z7775 u94 94),(R u45 Z634 45)⟩,⟨(R u22 Z1521 22),(R Z5379 u84 84),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6136 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3176,(R Z7137 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z995,(R (R Z4935 u76 76) u126 126),Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5565 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6460 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,Z7433,Z3489,Z3489⟩⟩,⟨⟨Z1183,(R Z5031 u76 76),Z1183,Z1183⟩,⟨(R u70 Z1987 70),(R Z5736 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2811,Z6738,Z2811,Z2811⟩,⟨Z3760,Z7541,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7588 u94 94),(R u65 Z29 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5051 u76 76),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2054,Z5762,Z2054,Z2054⟩,⟨Z2846,Z6788,Z2846,Z2846⟩⟩,⟨⟨Z343,Z4220,Z7678,Z343⟩,⟨Z1408,(R Z5297 u127 127),Z1408,Z1408⟩,⟨(R u107 Z2270 107),(R (R Z5852 u126 126) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3052,(R Z6870 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z776,Z4608,(R Z7797 u104 104),Z776⟩,⟨Z1589,(R Z5405 u84 84),Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z6332,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3273,Z7217,Z3273,Z3273⟩⟩,⟨⟨(R Z1089 u86 86),(R Z4972 u76 76),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u107 Z1819 107),(R (R Z5586 u126 126) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2671,Z6552,Z2671,Z2671⟩,⟨Z3555,Z7467,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R Z7604 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z5205 u84 84),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2866,Z6806,Z2866,Z2866⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4300 u84 84),(R Z7734 u94 94),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1434 u26 26),(R Z5331 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2319 109),(R (R Z5871 u126 126) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,Z7074,Z3090,Z3090⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4667 u126 126),(R Z7842 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1621 u127 127),Z5528,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3311 u126 126) u127 127),Z7399,(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z1148,(R Z5002 u76 76),Z1148,Z1148⟩,⟨Z1867,Z5688,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z6594 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3639,Z7496,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3885,Z7627,Z139⟩,⟨(R u90 Z1336 90),Z5254,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2206,Z5797,Z2206,Z2206⟩,⟨(R u49 Z2898 49),Z6827,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4488,Z7761,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1504,(R Z5363 u84 84),Z1504,Z1504⟩,⟨(R u45 Z2337 45),Z6012,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3111 45),Z7105,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z981,(R (R Z4921 u76 76) u84 84),Z981,Z981⟩,⟨(R u16 Z1644 16),(R Z5549 u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2558 113),(R Z6428 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,Z7420,Z3339,Z3339⟩⟩,⟨⟨Z1168,(R (R Z5019 u76 76) u126 126),Z1168,Z1168⟩,⟨(R u109 Z1931 109),Z5711,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2783 u86 86),Z6674,(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3710,Z7526,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4102 u76 76),(R Z7655 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1362,(R Z5275 u126 126),Z1362,Z1362⟩,⟨(R u107 Z2237 107),(R Z5821 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2975,(R Z6851 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4554,(R Z7779 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R Z5384 u84 84),Z1572,Z1572⟩,⟨Z2456,Z6156,Z2456,Z2456⟩,⟨Z3182,(R Z7141 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z999,(R (R Z4941 u76 76) u84 84),Z999,Z999⟩,⟨Z1731,(R Z5570 u126 126),Z1731,Z1731⟩,⟨Z2645,(R Z6472 u104 104),Z2645,Z2645⟩,⟨Z3498,Z7448,Z3498,Z3498⟩⟩,⟨⟨Z1187,(R (R Z5035 u76 76) u127 127),Z1187,Z1187⟩,⟨Z1996,(R Z5746 u127 127),Z1996,Z1996⟩,⟨Z2817,Z6743,Z2817,Z2817⟩,⟨Z3765,Z7557,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7568,(R u1 Z18 1)⟩,⟨Z1192,(R (R Z5040 u76 76) u126 126),Z1192,Z1192⟩,⟨Z2021,(R Z5751 u127 127),Z2021,Z2021⟩,⟨(R Z2835 u127 127),(R Z6758 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u76 76),Z7660,(R u65 Z239 65)⟩,⟨Z1377,Z5282,Z1377,Z1377⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R u90 Z2988 90),Z6856,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 Z664 109),Z4566,(R (R Z7785 u94 94) u104 104),(R u109 Z664 109)⟩,⟨Z1578,(R Z5391 u84 84),Z1578,Z1578⟩,⟨(R (R Z2486 u80 80) u104 104),Z6298,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3236,(R Z7162 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z1004,(R (R Z4946 u76 76) u84 84),Z1004,Z1004⟩,⟨Z1768,(R Z5575 u126 126),Z1768,Z1768⟩,⟨Z2650,Z6482,Z2650,Z2650⟩,⟨Z3519,(R Z7453 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7593,(R u1 Z38 1)⟩,⟨(R u22 Z1212 22),(R (R (R Z5056 u76 76) u126 126) u127 127),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2059 8),Z5768,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2851,Z6793,Z2851,Z2851⟩⟩,⟨⟨(R Z348 u72 72),Z4240,Z7684,(R Z348 u72 72)⟩,⟨Z1413,(R Z5305 u126 126),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z5859 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3073,Z6875,Z3073,Z3073⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4628,Z7813,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1599,(R (R Z5411 u84 84) u127 127),Z1599,Z1599⟩,⟨(R u113 Z2515 113),Z6342,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3278,(R Z7232 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u22 Z1096 22),(R (R Z4977 u76 76) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1838,Z5665,Z1838,Z1838⟩,⟨(R Z2679 u84 84),Z6568,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3585,(R Z7476 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R Z7612 u104 104),(R u1 Z91 1)⟩,⟨(R Z1278 u26 26),Z5225,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2155,(R Z5784 u126 126),Z2155,Z2155⟩,⟨Z2875,(R Z6812 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z434 65),Z4392,(R Z7739 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1443 90),(R (R Z5338 u84 84) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3096,Z7081,Z3096,Z3096⟩⟩,⟨⟨(R Z907 u26 26),Z4694,Z7847,(R Z907 u26 26)⟩,⟨Z1626,Z5533,Z1626,Z1626⟩,⟨(R u49 Z2531 49),Z6402,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3316 u126 126),Z7406,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1155,(R Z5008 u76 76),Z1155,Z1155⟩,⟨(R Z1884 u104 104),Z5698,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2734,(R Z6600 u94 94),Z2734,Z2734⟩,⟨Z3656,(R Z7503 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,(R Z4066 u76 76),(R Z7634 u94 94),Z161⟩,⟨(R u90 Z1347 90),Z5263,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2225 43),(R Z5806 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z6839 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4500,Z7768,(R u107 Z557 107)⟩,⟨Z1510,(R (R Z5372 u84 84) u127 127),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6112,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7125,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4928 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1660,Z5556,Z1660,Z1660⟩,⟨(R u49 Z2588 49),Z6438,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3412,Z7426,Z3412,Z3412⟩⟩,⟨⟨Z1176,(R Z5024 u76 76),Z1176,Z1176⟩,⟨(R Z1965 u6 6),Z5718,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2795,Z6696,Z2795,Z2795⟩,⟨Z3718,(R Z7532 u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7572 u104 104),(R u65 Z22 65)⟩,⟨Z1196,(R Z5044 u76 76),Z1196,Z1196⟩,⟨(R Z2046 u104 104),Z5755,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2839 u127 127),Z6781,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z300,(R (R Z4120 u76 76) u127 127),Z7668,Z300⟩,⟨Z1388,Z5288,Z1388,Z1388⟩,⟨(R u43 Z2246 43),Z5832,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3018 43),Z6861,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z724,Z4574,(R Z7789 u94 94),Z724⟩,⟨Z1582,(R (R Z5395 u84 84) u126 126),Z1582,Z1582⟩,⟨(R u49 Z2496 49),Z6310,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3266,Z7168,Z3266,Z3266⟩⟩,⟨⟨Z1008,(R (R (R Z4950 u76 76) u84 84) u126 126),Z1008,Z1008⟩,⟨Z1779,(R Z5579 u126 126),Z1779,Z1779⟩,⟨Z2654,Z6518,Z2654,Z2654⟩,⟨Z3527,(R Z7457 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7597 u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1216 22),(R Z5198 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,(R Z5772 u126 126),Z2063,Z2063⟩,⟨Z2855,Z6798,Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4266 u84 84),Z7693,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1421,(R Z5309 u127 127),Z1421,Z1421⟩,⟨(R u45 Z2310 45),(R Z5864 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3078,Z6880,Z3078,Z3078⟩⟩,⟨⟨(R u16 Z796 16),(R Z4644 u126 126),Z7832,(R u16 Z796 16)⟩,⟨Z1604,(R (R Z5415 u84 84) u126 126),Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3282,(R Z7257 u94 94),Z3282,Z3282⟩⟩,⟨⟨(R u22 Z1102 22),(R Z4995 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1851,(R Z5670 u126 126),Z1851,Z1851⟩,⟨(R u49 Z2688 49),(R (R Z6580 u94 94) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3613,Z7482,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z7619 u104 104),(R u65 Z117 65)⟩,⟨(R u90 Z1284 90),Z5232,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2177,(R (R Z5788 u126 126) u127 127),Z2177,Z2177⟩,⟨Z2884,Z6817,Z2884,Z2884⟩⟩,⟨⟨Z459,Z4404,Z7744,Z459⟩,⟨Z1466,(R Z5354 u84 84),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R Z5994 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3100,Z7095,Z3100,Z3100⟩⟩,⟨⟨Z957,(R Z4704 u126 126),Z957,Z957⟩,⟨(R u16 Z1631 16),Z5537,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3322,Z7411,Z3322,Z3322⟩⟩,⟨⟨Z1161,(R Z5012 u76 76),Z1161,Z1161⟩,⟨(R Z1888 u104 104),Z5702,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u22 Z2750 22),Z6620,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3677,Z7508,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4082 u76 76),Z7645,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5268,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2229 107),Z5811,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,Z6844,Z2947,Z2947⟩⟩,⟨⟨(R u16 Z582 16),Z4516,(R Z7772 u94 94),(R u16 Z582 16)⟩,⟨(R Z1516 u94 94),(R Z5376 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6130,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3171,Z7133,Z3171,Z3171⟩⟩,⟨⟨Z992,(R Z4932 u76 76),Z992,Z992⟩,⟨(R (R Z1674 u80 80) u94 94),Z5561,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2605 113),Z6448,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,Z7430,Z3437,Z3437⟩⟩,⟨⟨Z1180,(R (R Z5028 u76 76) u127 127),Z1180,Z1180⟩,⟨(R Z1969 u6 6),Z5726,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2807,Z6712,Z2807,Z2807⟩,⟨Z3756,(R Z7536 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,Z7576,(R u65 Z26 65)⟩,⟨Z1200,(R Z5048 u76 76),Z1200,Z1200⟩,⟨Z2051,(R Z5759 u126 126),Z2051,Z2051⟩,⟨Z2843,Z6785,Z2843,Z2843⟩⟩,⟨⟨Z320,Z4208,(R Z7674 u104 104),Z320⟩,⟨Z1395,Z5293,Z1395,Z1395⟩,⟨(R u43 Z2251 43),Z5843,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),Z6866,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4584 u126 126),(R Z7793 u94 94),(R Z773 u80 80)⟩,⟨Z1586,(R Z5400 u84 84),Z1586,Z1586⟩,⟨(R u113 Z2507 113),Z6320,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3270,(R Z7193 u94 94),Z3270,Z3270⟩⟩,⟨⟨Z1068,(R Z4969 u76 76),Z1068,Z1068⟩,⟨(R u43 Z1789 43),(R Z5583 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2665,(R Z6536 u94 94),Z2665,Z2665⟩,⟨Z3540,(R Z7462 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R Z7601 u94 94),(R u65 Z65 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R Z5202 u84 84),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2067 8),Z5776,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2859,Z6803,Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4288 u84 84),Z7708,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1431,(R Z5328 u84 84),Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z5868 u126 126) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3085,Z7070,Z3085,Z3085⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4656,(R Z7837 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1612,Z5522,Z1612,Z1612⟩,⟨(R u49 Z2523 49),(R Z6366 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3308,(R Z7264 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u22 Z1110 22),(R Z4999 u76 76),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z6588 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,Z7489,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7624,(R u65 Z127 65)⟩,⟨Z1293,Z5248,Z1293,Z1293⟩,⟨Z2203,Z5793,Z2203,Z2203⟩,⟨(R Z2890 u104 104),(R Z6823 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4420 u127 127),(R Z7755 u104 104),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1477,(R Z5360 u84 84),Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R Z6006 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3104,Z7102,Z3104,Z3104⟩⟩,⟨⟨Z962,(R Z4716 u126 126),Z962,Z962⟩,⟨(R u16 Z1639 16),(R Z5541 u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2555 113),Z6420,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,(R Z7417 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1165,(R Z5016 u76 76),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R Z5706 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,(R Z6658 u104 104),Z2772,Z2772⟩,⟨Z3688,Z7518,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4096 u76 76),(R Z7652 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5272,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z5816 u126 126) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),(R Z6848 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4538,(R (R Z7776 u94 94) u104 104),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1523,(R (R Z5380 u84 84) u126 126),Z1523,Z1523⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6140,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3177,(R Z7138 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z996,(R (R Z4936 u76 76) u127 127),Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5567,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),Z6464,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3493,(R Z7444 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1184,(R Z5032 u76 76),Z1184,Z1184⟩,⟨(R u70 Z1988 70),Z5743,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2812,(R Z6739 u94 94),Z2812,Z2812⟩,⟨Z3761,Z7542,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,Z7589,(R u65 Z30 65)⟩,⟨(R u22 Z1205 22),(R (R Z5052 u76 76) u126 126),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2055,Z5763,Z2055,Z2055⟩,⟨Z2847,Z6789,Z2847,Z2847⟩⟩,⟨⟨Z344,Z4224,Z7679,Z344⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨(R u107 Z2271 107),Z5853,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3063,(R Z6871 u104 104),Z3063,Z3063⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4614 u126 126),Z7798,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1590,(R (R Z5407 u84 84) u127 127),Z1590,Z1590⟩,⟨(R u113 Z2511 113),Z6334,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3274,(R Z7218 u94 94),Z3274,Z3274⟩⟩,⟨⟨(R Z1090 u86 86),(R Z4973 u76 76),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u107 Z1827 107),Z5653,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2675,Z6554,Z2675,Z2675⟩,⟨Z3557,(R Z7468 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z7606 u104 104),(R u65 Z69 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5206 u84 84) u126 126),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5780,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z6808,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z372 8),(R Z4302 u84 84),(R (R Z7735 u94 94) u104 104),(R u8 Z372 8)⟩,⟨(R Z1435 u26 26),(R Z5333 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2320 109),(R (R Z5872 u126 126) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,(R Z7076 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4668 u126 126),Z7843,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1622 u127 127),Z5529,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2527 49),Z6386,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3312 u126 126) u127 127),Z7401,(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z1149,(R Z5003 u76 76),Z1149,Z1149⟩,⟨Z1873,Z5689,Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R Z6596 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z7628,Z141⟩,⟨(R u90 Z1337 90),(R Z5257 u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2212 43),Z5798,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),Z6828,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4492,Z7762,(R u43 Z522 43)⟩,⟨Z1505,(R Z5364 u84 84),Z1505,Z1505⟩,⟨(R u109 Z2356 109),Z6016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3115 45),Z7106,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z982,(R Z4923 u76 76),Z982,Z982⟩,⟨(R u16 Z1645 16),(R Z5550 u127 127),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2574,Z6430,Z2574,Z2574⟩,⟨Z3392,Z7421,Z3392,Z3392⟩⟩,⟨⟨Z1169,(R (R Z5020 u76 76) u127 127),Z1169,Z1169⟩,⟨Z1939,Z5712,Z1939,Z1939⟩,⟨(R (R Z2784 u86 86) u126 126),Z6680,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,⟨Z3712,Z7527,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4104 u76 76),(R Z7656 u94 94),(R u65 Z231 65)⟩,⟨Z1365,(R Z5276 u127 127),Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z5823,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),(R Z6852 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4556,(R Z7781 u94 94),(R u109 Z657 109)⟩,⟨Z1573,(R Z5385 u84 84),Z1573,Z1573⟩,⟨(R Z2482 u104 104),Z6160,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3220,(R Z7142 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1000,(R (R Z4942 u76 76) u84 84),Z1000,Z1000⟩,⟨Z1742,(R Z5571 u127 127),Z1742,Z1742⟩,⟨Z2646,Z6474,Z2646,Z2646⟩,⟨Z3500,Z7449,Z3500,Z3500⟩⟩,⟨⟨Z1188,(R Z5036 u76 76),Z1188,Z1188⟩,⟨Z2006,Z5747,Z2006,Z2006⟩,⟨Z2819,Z6749,Z2819,Z2819⟩,⟨Z3767,Z7558,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32759 ok32759)
