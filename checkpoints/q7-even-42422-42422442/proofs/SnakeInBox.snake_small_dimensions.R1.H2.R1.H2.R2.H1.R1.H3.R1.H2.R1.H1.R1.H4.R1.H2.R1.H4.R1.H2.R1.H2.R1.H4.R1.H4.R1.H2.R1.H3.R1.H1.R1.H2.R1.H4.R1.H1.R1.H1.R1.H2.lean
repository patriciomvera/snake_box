import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 7674701321951836094524) (lf 57349)) (node (lf 1062952877763674276) (lf 8855446045267516456984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 936823494854443016) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1071971067906097164) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 16443187349) (lf 1008922871206674472) (lf 16443187349) (lf 16443187349)) (node (lf 53331750412361) (lf 1062965522348212272) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 1071947981517602854) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1499287) (lf 89620398538776) (lf 1499287) (lf 1499287)) (node (lf 34638710399027) (lf 9297996782744185028662) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 738678308946083848) (lf 1630359) (lf 1630359)) (node (lf 8255332403) (lf 1153012775078117412) (lf 8255332403) (lf 8255332403))) (node (node (lf 11611185285) (lf 1080980469741125716) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389105) (lf 8855446067257749012544) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 8560145008904202862600) (lf 141302345375905) (lf 141302345375905)) (node (lf 16980599019) (lf 1153029268155433002) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1153051259596275772) (lf 1335435)) (node (lf 61027123585067) (lf 138550008840232) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769480) (lf 129756532932620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 7674611224670521081870) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739465) (lf 3440993) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 12215222326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 1062965522885083192) (lf 114912858317001) (lf 114912858317001)) (node (lf 131957436268774) (lf 1044931881311469616) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 101715631349909) (lf 116561319460904) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486450858) (lf 8855392018564662329398) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16711885013) (lf 7674584199774221926408) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 1153035864822644772) (lf 16712114419) (lf 16712114419))) (node (node (lf 1035927981061849222) (lf 16644595832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595480224) (lf 131954818023496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876163) (lf 1153055654153191432) (lf 1876163) (lf 1876163)) (node (lf 141304224768189) (lf 8781505959779352690736) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 8781695128555888640080) (lf 13221568645)) (node (lf 11216124835161333678120) (lf 1116992771199516712) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100344827939109294114947140) (lf 950356289404665892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9002839848374808018958) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422773267) (lf 3260781) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 15033794656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 1062965523690389572) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 855787294031331388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14765490336) (lf 13087719478) (lf 14765490336) (lf 14765490336)) (node (lf 16980091067) (lf 9298059835337991585850) (lf 16980091067) (lf 16980091067)) (node (lf 1728715) (lf 7674611221371986198536) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 8707691956389057855526) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112224777) (lf 927825091356901400) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 116562057658446) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 114359947362316) (lf 7852630117) (lf 7852630117)) (node (lf 141304224555201) (lf 8781713125362212110384) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 1135012667535654952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465414) (lf 950360687853895722) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314358860) (lf 8707709960891962720276) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14295441557) (lf 3375481) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 1008919572671741998) (lf 66524279021593) (lf 66524279021593)) (node (lf 9002984002601856041108) (lf 792708304429219848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 1071971071261786192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100813465) (lf 927851487487967304) (lf 15100813465) (lf 15100813465)) (node (lf 1432179870104207406) (lf 8265042170506912530496) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 16980353237) (lf 7010591485112017682440) (lf 16980353237) (lf 16980353237)) (node (lf 141303956283609) (lf 6789194546121779052586) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1053936882281627786) (lf 105563317338136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503777927) (lf 138554572243056) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 1098975073886666764) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 7674692312553558081592) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8560172059089269456956) (lf 155659)) (node (lf 26941189349391) (lf 9150666008041444212760) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455598217) (lf 1062965519663857672) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 140753461166092) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 846777896962130068) (lf 1080987063388209192) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510223439) (lf 140749300293680) (lf 6510223439) (lf 6510223439)) (node (lf 62129856897071) (lf 801734202898137130) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 7822284278442500816950) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288981) (lf 828750301493657608) (lf 6510288981) (lf 6510288981)) (node (lf 16846348531) (lf 1153018272636338212) (lf 16846348531) (lf 16846348531))) (node (node (lf 30239724216359) (lf 14228414548) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744817) (lf 138551351017536) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430625952) (lf 8707745983091911983112) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 1135045111048913082) (lf 7010564485504485965872) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8560172060188781084734) (lf 1089541)) (node (lf 61026049777679) (lf 109955994992680) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 950356287928270862) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 7231916388498450808846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435940873) (lf 3539297) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957927) (lf 12886310976) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 950363987596787772) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407344877774) (lf 140749300826160) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119309428007049) (lf 136352529055784) (lf 119309428007049) (lf 119309428007049)) (node (lf 1423205656265465914) (lf 123157516910646) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 6494001586253917896712) (lf 15101272217) (lf 15101272217)) (node (lf 16980582645) (lf 1153055656032239652) (lf 16980582645) (lf 16980582645))) (node (node (lf 57727112241189) (lf 819738698689347608) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 8855365009061525962828) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 828740400519954444) (lf 1892547) (lf 1892547)) (node (lf 141304224653533) (lf 8707746005082144538672) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3277113) (lf 1153052360450097232) (lf 1105927)) (node (lf 131954281685164) (lf 1008908577555300392) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510062301381) (lf 140751649669156) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 1153024868229808142) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074117) (lf 3211631) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 837769590141796398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 140751447679056) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1062952876890751036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819112079) (lf 900827140743299136) (lf 12819112079) (lf 12819112079)) (node (lf 12953559213) (lf 9150503897146556252218) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 7010555456314998652936) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 7674692302657953431590) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999369) (lf 6863008534118911098904) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 138552290541646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 140748494503948) (lf 7852564517) (lf 7852564517)) (node (lf 141303419248833) (lf 6936804531906789441586) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2751668233) (lf 3227973) (lf 2751668233) (lf 2751668233)) (node (lf 16443187379) (lf 1080973869248479272) (lf 16443187379) (lf 16443187379)) (node (lf 131405666967755) (lf 950373881993625642) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 828752502127525924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 11511308769138242289688) (lf 1080987063388209198) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 974919) (lf 936823494652559368) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 1071984265401319528) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 1117002671837872200) (lf 352291) (lf 352291)) (node (lf 105565935583414) (lf 8265060184905422045248) (lf 105565935583414) (lf 105565935583414)) (node (lf 2072797) (lf 8707691939896383438856) (lf 2072797) (lf 2072797)) (node (lf 141303956185273) (lf 8560090984400371990570) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103915728511147) (lf 8265060162915189489688) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874309) (lf 116007603634184) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 846777889042399244) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 1153024871048380472) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 8707800054874742849596) (lf 1204357)) (node (lf 61026184060967) (lf 138548666662936) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 116009885581324) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820872) (lf 855771899660582926) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5167489029) (lf 3424599) (lf 5167489029) (lf 5167489029)) (node (lf 1098981675520786580) (lf 1135039055815114792) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 5436448841) (lf 950373882530496562) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995246) (lf 1071950180540858410) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573011789929414664) (lf 13087473688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105016045559987) (lf 8855337975369133785142) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288969) (lf 936836692550746120) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 8781478931584518651940) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557105825) (lf 112163608428616) (lf 106115557105825) (lf 106115557105825)) (node (lf 827427) (lf 8560226073697495678984) (lf 827427) (lf 827427)) (node (lf 68726792364093) (lf 8560118009296671146032) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 1153052359242137662) (lf 1409392645)) (node (lf 62125695688745) (lf 131948911902760) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893197963) (lf 140751649488910) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465800) (lf 8781442890692871716878) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5436219405) (lf 3178857) (lf 5436219405) (lf 5436219405)) (node (lf 135802102669479) (lf 1135019267827138636) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 1062965523153518652) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 936846589766008882) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969822186296669536392) (lf 1597612) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559227) (lf 136351656640566) (lf 12953559227) (lf 12953559227)) (node (lf 9150593986187708924056) (lf 7674593206973476683784) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549845) (lf 7010555472807673069606) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338833174537) (lf 1116976278524985368) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1071934784021839884) (lf 1925283) (lf 1925283)) (node (lf 9445872513899808129212) (lf 8707800048277673082928) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 1153052362060709992) (lf 10134560903)) (node (lf 11289668611578869858322) (lf 12482723880) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8707854109071898132676) (lf 950360687585460262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 8781587005880947834894) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678253408260) (lf 3482023) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35737953558553) (lf 954868679756480558) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 140753059340392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 1044939577892864062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12751995022) (lf 1080971125838446656) (lf 12751995022) (lf 12751995022)) (node (lf 16980091053) (lf 116560715481146) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 8707655911099364409352) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543862660726840) (lf 1153024869840420902) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10994736874783047434250) (lf 7600878297068635340824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1630279) (lf 9298276022413756923988) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 792726996127137804) (lf 15638241477) (lf 15638241477)) (node (lf 1157563658807279808) (lf 8707709977384637136946) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 83572078723204) (lf 3162439) (lf 83572078723204) (lf 83572078723204)) (node (lf 12013838485) (lf 1008918473160097832) (lf 12013838485) (lf 12013838485)) (node (lf 936862535504150670) (lf 1098994318964588586) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057627309) (lf 140748495519780) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691175955) (lf 3375485) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184567) (lf 1117024657037197358) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777875) (lf 6789041405042750504968) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014928) (lf 140753461575790) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 112163071557696) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 7231970428395444469768) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812229816) (lf 8707691958588081111082) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103915728511141) (lf 8265069170114444247064) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 950356287525617672) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 936852081955274764) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 1153029269094957112) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 8781695117560772362300) (lf 1204359)) (node (lf 34637770743847) (lf 112161729380392) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769540) (lf 116011093688332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 6493992582353198022670) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301985295) (lf 3473755) (lf 5301985295) (lf 5301985295)) (node (lf 34638441930791) (lf 16912449576) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 140751649783858) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503516619794991923246) (lf 846773497706807344) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84122774184073) (lf 107215269134376) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 8265060179407863906358) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 6125057697579801018376) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798484) (lf 8781496945983028166692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 100066766635142) (lf 1135039058432458864) (lf 100066766635142) (lf 100066766635142)) (node (lf 141300197695649) (lf 116561655005256) (lf 141300197695649) (lf 141300197695649)) (node (lf 106994141370981130044981282) (lf 1153035862943596552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050138345532) (lf 8560136023695180660784) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 1153051260133146692) (lf 4630683653)) (node (lf 4362477609) (lf 864791188308672552) (lf 4362477609) (lf 4362477609)) (node (lf 44535388872717) (lf 116011094507580) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 1153019370671587342) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023082331209736) (lf 3342697) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 100617327796375) (lf 1117009267364134996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898670284) (lf 1062965523287736382) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695761) (lf 882806692772347960) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832378005) (lf 878307492667850806) (lf 14832378005) (lf 14832378005)) (node (lf 1548475) (lf 7822284280641524072506) (lf 1548475) (lf 1548475)) (node (lf 104576584825608356753915930) (lf 1153012773199069192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 6936804525309719674918) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940786647049) (lf 1080958478770372632) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 9298239989218691383372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 96767761055756) (lf 7315726437) (lf 7315726437)) (node (lf 141304224751841) (lf 8707908134668730171440) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 12550856883) (lf 954868679756480552) (lf 12550856883) (lf 12550856883)) (node (lf 1062970472097464516) (lf 1062965521677123622) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788193594314408036) (lf 1153051256509267982) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295408787) (lf 3228021) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136281) (lf 12885426222) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470204565) (lf 140753461993582) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363505) (lf 140750240350270) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1843361) (lf 12886237248) (lf 1843361) (lf 1843361)) (node (lf 35738356244535) (lf 9298276008120105762874) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 7674647250169005228040) (lf 15101305037) (lf 15101305037)) (node (lf 141303956300009) (lf 1153025969352065062) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 129205167038635) (lf 9150422813661565763608) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181639) (lf 9298276029010826690656) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 936845484885409804) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 1153035865762168882) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109961364447364) (lf 3457353) (lf 109961364447364) (lf 109961364447364)) (node (lf 12685090965) (lf 13690830888) (lf 12685090965) (lf 12685090965)) (node (lf 44535523156041) (lf 950362887279837232) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 846768000148668454) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282175639) (lf 3506557) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 16912449582) (lf 16711622809) (lf 16711622809)) (node (lf 1728711) (lf 1152999579059339272) (lf 1728711) (lf 1728711)) (node (lf 9445818464106941382832) (lf 6936723459416915230756) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1315106069458231330) (lf 13691543628) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1441187619047669808) (lf 8265096213702441074752) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 8781496930589865377800) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056315) (lf 1153024870108856362) (lf 2056315) (lf 2056315))) (node (node (lf 846773498580123812) (lf 8855392002071987912728) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99135754527527676485861384) (lf 828737104602660872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 140750105313292) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 1153049060304551992) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8707718990081450033212) (lf 155653)) (node (lf 1062952877965025444) (lf 9150593950447406153752) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128106595147913) (lf 950373879711924232) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 140751447654412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3490127) (lf 5033271307) (lf 5033271307)) (node (lf 12684927125) (lf 1080980466318344232) (lf 12684927125) (lf 12684927125)) (node (lf 62127843434569) (lf 1098994319367241776) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 1098969579281874982) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159239) (lf 107212584583192) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 102266795671606) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 747685508200841224) (lf 2023575) (lf 2023575)) (node (lf 16577896691) (lf 1153014974101405732) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369347237) (lf 1080980471888609364) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389089) (lf 123158187999296) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214430691536) (lf 1153025967338799112) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 16980598971) (lf 8560226092389193351210) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1153052359107919932) (lf 1597579)) (node (lf 61026049810447) (lf 1409064) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 134154579509260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 6789194530728616263694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288457229) (lf 3473761) (lf 3288457229) (lf 3288457229)) (node (lf 93696104703966975552176150) (lf 864793394579767354) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573325) (lf 1071972722139840568) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 1062946279820984368) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119307817394325) (lf 123156241842216) (lf 119307817394325) (lf 119307817394325)) (node (lf 1548349) (lf 9298113876334496874550) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 8560027915313891016712) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 1153049058962374692) (lf 16980549875) (lf 16980549875))) (node (node (lf 26940786663461) (lf 16913031292) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602263833815416992) (lf 136352864600136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876131) (lf 87970459795468) (lf 1876131) (lf 1876131)) (node (lf 139105067245805) (lf 1153025970023153712) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 1153049061915164752) (lf 11074183301)) (node (lf 132504104607917) (lf 12214255656) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082885) (lf 950357388916310052) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 1153022669206519822) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 16107536496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 1098994320709419076) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 882808891795603516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14765490324) (lf 900827140340645946) (lf 14765490324) (lf 14765490324)) (node (lf 12953559213) (lf 109963645616186) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1153014972222357512) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 8781478932684030279718) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061833) (lf 1080947480969199640) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747289221) (lf 8855446074954330406990) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 129753110380556) (lf 7315693637) (lf 7315693637)) (node (lf 141303956250849) (lf 1153051258790969392) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 12685090995) (lf 12885426216) (lf 12685090995) (lf 12685090995)) (node (lf 100948774286038799349235726) (lf 950362886877184042) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 1153024868632461332) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 11511056563710617518104) (lf 13825065006) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002017000365523092) (lf 828737101985054728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 1098992669026058320) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15101075617) (lf 954873085252239432) (lf 15101075617) (lf 15101075617)) (node (lf 12953575611) (lf 8855337980866691924032) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 7231952413996934955016) (lf 1810645) (lf 1810645)) (node (lf 136905641238713) (lf 7010555475006696325162) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8633913990596238000266) (lf 8265042148516679974936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 140749299908620) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 8707709980683172020280) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8707746011679214305340) (lf 77978150488493595035746308)) (node (lf 61026184060971) (lf 9298239960631389061144) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906181) (lf 1098994316682887176) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 140753863868428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520901284) (lf 1135030259721961512) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7583965263) (lf 950360688390766642) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 846770199171924010) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48932092846101) (lf 1116999920173121560) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064422427) (lf 9150449851752004452406) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 846764700003172360) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 1153019372147982372) (lf 16577880243) (lf 16577880243))) (node (node (lf 56628540203047) (lf 14228676692) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744801) (lf 8265060189303468556360) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 8781532959386884407304) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 1153019372953288752) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3244331) (lf 8560226103384309628990) (lf 872488965)) (node (lf 1450033) (lf 112155286683688) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 950357387439915022) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465828) (lf 7674638246268285353998) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5436219407) (lf 3162467) (lf 5436219407) (lf 5436219407)) (node (lf 105015777091751) (lf 918844286689706056) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353743) (lf 950367286131720252) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 828760198708920370) (lf 1974385) (lf 1974385))) (node (node (lf 6789122479188201341064) (lf 138551552344104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1423205656265465914) (lf 9298239977124063477814) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885001) (lf 6567788562548890320904) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 1153014974235623462) (lf 16712114405) (lf 16712114405))) (node (node (lf 31339370061863) (lf 864774695634141208) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 113263388508236) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 846754799297871884) (lf 1892515) (lf 1892515)) (node (lf 141304224653501) (lf 8781532981377116962864) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 1153055658985029712) (lf 2617319431)) (node (lf 16107700401) (lf 1080966172666970152) (lf 16107700401) (lf 16107700401)) (node (lf 130306155323589) (lf 950352991003951142) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 7674701296663068655630) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243006692703223812) (lf 3285391) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 864791188308672558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 140751650029648) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 1071960076145508412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12819030159) (lf 918841539252813888) (lf 12819030159) (lf 12819030159)) (node (lf 139101174472877) (lf 9298077849736501100602) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321749) (lf 7231916385199915925512) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 8560136018197622521894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9150593983432754987092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 792724797103849484) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344281824) (lf 7010591508201761865778) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4899151881) (lf 3260741) (lf 4899151881) (lf 4899151881)) (node (lf 12685041829) (lf 1117002666804314152) (lf 12685041829) (lf 12685041829)) (node (lf 114912858300559) (lf 1044951123436044330) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 846766900637040676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910035) (lf 3539321) (lf 1677910035) (lf 1677910035)) (node (lf 12953526455) (lf 1117015860944044078) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 140746615259144) (lf 581655) (lf 581655)) (node (lf 141303419314353) (lf 140753058922600) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 417827) (lf 1135017070347386952) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 8781478916191355863048) (lf 794719) (lf 794719)) (node (lf 141303956054201) (lf 8707664936990316838954) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 130304007577771) (lf 8855355973274968883224) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120437257) (lf 950349690455752712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1062950674377408524) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 7231979461982978293816) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8781587031169715273788) (lf 1335429)) (node (lf 34637904994319) (lf 11543101480) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311039013001) (lf 116010288283660) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 936836692953399310) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1207006482449645572) (lf 3473751) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 16107044904) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 1044951123972915250) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 140748898172970) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560988180) (lf 10939121704) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399648939) (lf 9298059833138968330294) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967257) (lf 1044923083607834632) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867093) (lf 1153022670682914852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728433) (lf 113263120072776) (lf 141300197728433) (lf 141300197728433)) (node (lf 876647) (lf 8707800026287440527368) (lf 876647) (lf 876647)) (node (lf 14020088513050675347548) (lf 1153022671488221232) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 8781587035567761784900) (lf 2483134469)) (node (lf 4362477615) (lf 138546786975784) (lf 4362477615) (lf 4362477615)) (node (lf 8634004080183119200394) (lf 950352989795991572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621449416) (lf 9002803819577788989454) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5436219401) (lf 3211625) (lf 5436219401) (lf 5436219401)) (node (lf 105015642841255) (lf 13691617356) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 1071972722408276028) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 140749435043890) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822190145161576584) (lf 102259078152238) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115557187757) (lf 138550679928886) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 8560036922513145774088) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 8560081975002093977638) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57728185999399) (lf 1134990677302902808) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 9298167931624653324364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 140747017928716) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 8781587024572645507120) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3326269) (lf 1153055660595642472) (lf 11208302727)) (node (lf 11289920815357227327522) (lf 900825483422728232) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 990906280989769924) (lf 950362886608748582) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224444023324234301610) (lf 1153035863346249742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876947) (lf 3506545) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 1008911876090232878) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 1071986467847127148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 1062953976402378814) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12751913102) (lf 1116999922857476160) (lf 12751913102) (lf 12751913102)) (node (lf 2072765) (lf 9150593969139103825978) (lf 2072765) (lf 2072765)) (node (lf 8389369941) (lf 9002803816279254106120) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 8560145025396877279270) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10994736881380117200906) (lf 9150404799263056248856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 136353669906516) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 936842186350477324) (lf 15638241445) (lf 15638241445)) (node (lf 1157561459784024256) (lf 1153024870645727282) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 900803497552822404) (lf 3375433) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443138213) (lf 1080976068271767592) (lf 16443138213) (lf 16443138213)) (node (lf 1071971074416623758) (lf 140751649718314) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104127590573) (lf 765703206855852070) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 1135039055815114798) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777863) (lf 6936615357632695353352) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014896) (lf 140753864228980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 35738222010417) (lf 8265069192104676802624) (lf 35738222010417) (lf 35738222010417)) (node (lf 12986944728738600517712) (lf 7674692286165279014920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9187586568371679461560) (lf 1153022671085568042) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 130304007577765) (lf 9298086838244058185752) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877828) (lf 950357387037261832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1044938474622779404) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8707800052675719594040) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1153049060572987452) (lf 1335431)) (node (lf 25841409253391) (lf 116559775957032) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 116011630624780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205353373736) (lf 1153011674090078222) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 112161729380398) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 950362887816708152) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090831) (lf 855780696961564720) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954929289) (lf 109964249595944) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295844221098) (lf 9150503894947532996662) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120901657) (lf 6493992579054663139336) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250566740) (lf 1153024869706203172) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 126456052375714) (lf 1135039060579942512) (lf 126456052375714) (lf 126456052375714)) (node (lf 141300197630113) (lf 8855446071655795523656) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892581) (lf 1153049057083326472) (lf 1892581) (lf 1892581)) (node (lf 14020088509751603462204) (lf 8707709976285125509168) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 1153052359644790852) (lf 4630814725)) (node (lf 62126769446953) (lf 900819985864507432) (lf 62126769446953) (lf 62126769446953)) (node (lf 59928820162573) (lf 129756533358700) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 6936804512115580141582) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 1135023665873649748) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898670280) (lf 140751649882174) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 1071957877122252856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12617777300) (lf 900827140072210486) (lf 12617777300) (lf 12617777300)) (node (lf 16980091067) (lf 9298023806540972556346) (lf 16980091067) (lf 16980091067)) (node (lf 1810643) (lf 6494019600652427411464) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 7010591501604692099110) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727649128485) (lf 11543969816) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 131955086458956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 101165807632396) (lf 7852597349) (lf 7852597349)) (node (lf 141304224751809) (lf 8781695110963702595632) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 1008911876090232872) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472298815684) (lf 1098994318696153126) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13429734148749317144652) (lf 1153052356020912142) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268876933) (lf 3277173) (lf 10268876933) (lf 10268876933)) (node (lf 35737953443865) (lf 13422362670) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 140753864646772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 936856485370658884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12953329817) (lf 12885450816) (lf 12953329817) (lf 12953329817)) (node (lf 35738356244527) (lf 136351925076026) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980386013) (lf 8560090965708674318344) (lf 16980386013) (lf 16980386013)) (node (lf 141303956299961) (lf 1153035864956862502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 129204227498123) (lf 102264782405656) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503794375) (lf 136354475212896) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1044931877552914444) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 1153052358436831282) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3375437) (lf 1138699) (lf 1138699)) (node (lf 16443220153) (lf 1008919572671741992) (lf 16443220153) (lf 16443220153)) (node (lf 53331750412365) (lf 950367285326413872) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 855775199403425830) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (node (lf 136902151184537) (lf 7084387493895012302902) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023635) (lf 6789068426640514777096) (lf 2023635) (lf 2023635)) (node (lf 9445818463007429755056) (lf 7010510435711887654948) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10773348921001831055364) (lf 13691805772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187618913452080) (lf 9150539929242110165056) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 123709890896033) (lf 1153024867827154952) (lf 123709890896033) (lf 123709890896033)) (node (lf 8389615731) (lf 8707718980185845383210) (lf 8389615731) (lf 8389615731))) (node (node (lf 8707709976289488486564) (lf 9150539907251877609496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 950362884595482632) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 936853181466918924) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1153051259327840312) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 1153025970828460092) (lf 90119)) (node (lf 26941189349415) (lf 9298167903037351002136) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013061) (lf 936823495659749384) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642341) (lf 140753058463756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 3391829) (lf 2885804043) (lf 2885804043)) (node (lf 16443220133) (lf 1117009263874179112) (lf 16443220133) (lf 16443220133)) (node (lf 5436465225) (lf 140749300195376) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 140748629737510) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 7527136373262611120182) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004269683425430) (lf 765699906710355976) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16846332147) (lf 6789194542823244169252) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026915284114751620) (lf 1117009268907638868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 131954281152576) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013430876934635680) (lf 7674728314962298044424) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 16846315707) (lf 1153035865225297962) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1153055657642852412) (lf 1597587)) (node (lf 34637770711055) (lf 102258474074152) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 17181597708) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 6936768483318561112078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435940877) (lf 3490145) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407757334) (lf 12483657786) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595533) (lf 1098994319904112696) (lf 132505178595533) (lf 132505178595533)) (node (lf 131957436268750) (lf 1071953479075741744) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 101715094446217) (lf 123158389325864) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311931) (lf 116560447045686) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 8781388844198808289288) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 1153051257985663012) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338833174565) (lf 94568200863768) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 138551887888456) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 765690004797243404) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 7674728336952530599984) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 8781713142954398154832) (lf 13221666949)) (node (lf 12886352044) (lf 864793387331960872) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323595) (lf 1044951123033391140) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 7674692289463813898254) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3342701) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 16644407416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 140751649931332) (lf 1728707) (lf 1728707)) (node (lf 13577312605488242360368) (lf 936852087324147772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805764239) (lf 1008913531397734458) (lf 10805764239) (lf 10805764239)) (node (lf 1581245) (lf 7600977394952135344186) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 6789194527430081380360) (lf 2056395) (lf 2056395)) (node (lf 1117028513516142774) (lf 1153022670817132582) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57728186064937) (lf 1116976278525034520) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377182341) (lf 9298167932724164952142) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 130852622024716) (lf 7315693605) (lf 7315693605)) (node (lf 141303956250817) (lf 1153052358302613552) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2751537159) (lf 3178821) (lf 2751537159) (lf 2751537159)) (node (lf 12416606373) (lf 918844280247222312) (lf 12416606373) (lf 12416606373)) (node (lf 100949364644900102929465358) (lf 950363986388828202) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1153035863748902932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1745045) (lf 3424633) (lf 1745045) (lf 1745045)) (node (lf 11511308769138242404392) (lf 1135023662652096558) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974937) (lf 846751500762972168) (lf 974937) (lf 974937)) (node (lf 141303419347121) (lf 140751448309840) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 303139) (lf 1008916280780783688) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 7674674271766769500168) (lf 16980353229) (lf 16980353229)) (node (lf 136905641107641) (lf 7674638261661448142890) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1053944578863022218) (lf 8855337958876459368472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259987013) (lf 116009886015530) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 828760191729549324) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 8781496956978144444472) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1153029269363392572) (lf 1106053)) (node (lf 34637904994343) (lf 131951596797976) (lf 34637904994343) (lf 34637904994343)) (node (lf 119310502109321) (lf 140751649439752) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 747685508603494414) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 111062084075659) (lf 3359063) (lf 111062084075659) (lf 111062084075659)) (node (lf 1098981675520901268) (lf 15033172008) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53331750395977) (lf 950362887414054962) (lf 53331750395977) (lf 53331750395977)) (node (lf 61029808201775) (lf 855777398426681386) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 48932092846089) (lf 1135014318682636312) (lf 48932092846089) (lf 48932092846089)) (node (lf 67624059232299) (lf 9298023804341949300790) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901717) (lf 855771899257929736) (lf 8120901717) (lf 8120901717)) (node (lf 16846315699) (lf 6936804524210208047140) (lf 16846315699) (lf 16846315699))) (node (node (lf 88858040197222780681601030) (lf 1080987068958376032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557171377) (lf 8855355999663247949896) (lf 106115557171377) (lf 106115557171377)) (node (lf 876645) (lf 9002893888271801679880) (lf 876645) (lf 876645)) (node (lf 68727732019261) (lf 6936804530807277813808) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 3260715) (lf 1153035866567475262) (lf 2483101701)) (node (lf 35737416622121) (lf 116553870065704) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980235) (lf 950362884998135822) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 8560081961807954444302) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288440841) (lf 3228003) (lf 3288440841) (lf 3288440841)) (node (lf 135802505339063) (lf 13423181896) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 950373883201585212) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 846774597218435122) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969714099905612644488) (lf 1597480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 173731159187514) (lf 131953610063926) (lf 173731159187514) (lf 173731159187514)) (node (lf 14564270233) (lf 6789149491433807593480) (lf 14564270233) (lf 14564270233)) (node (lf 16712114389) (lf 6789194543922755797030) (lf 16712114389) (lf 16712114389))) (node (node (lf 26940786663433) (lf 954846689523728408) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 9150539935839179931724) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 855761998686830604) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131196) (lf 1153029268558086192) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617368583) (lf 3195197) (lf 8781713156148537688168) (lf 2617368583)) (node (lf 131954281685164) (lf 1116994970222805032) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306960662733) (lf 950356289538883622) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 1153025967741452302) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981044251920580612) (lf 3342703) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 12214255662) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 1062977069569114216) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107217) (lf 140750106132540) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10738647182) (lf 954870336271843392) (lf 10738647182) (lf 10738647182)) (node (lf 16980123837) (lf 112162668904506) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 7674638242969750470664) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164280) (lf 8707709970787567370278) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10994520702000933650442) (lf 7379517368183718068248) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 846767993437601804) (lf 15906709733) (lf 15906709733)) (node (lf 1157563659344281792) (lf 8707691962986127622194) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4899282953) (lf 3293509) (lf 4899282953) (lf 4899282953)) (node (lf 12685041813) (lf 13422362664) (lf 12685041813) (lf 12685041813)) (node (lf 131405666967695) (lf 1062965521945559082) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091597) (lf 855774099891798052) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677910023) (lf 3187075) (lf 1677910023) (lf 1677910023)) (node (lf 12416639129) (lf 1135030259721961518) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 720654014831771656) (lf 974871) (lf 974871)) (node (lf 132506789224625) (lf 1071986464424575084) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 35738356260921) (lf 9150503900445091135552) (lf 35738356260921) (lf 35738356260921)) (node (lf 778319) (lf 9002839845076273135624) (lf 778319) (lf 778319)) (node (lf 9445854497302812360920) (lf 1153019372550635562) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103915460059301) (lf 9298077831044803428376) (lf 103915460059301) (lf 103915460059301)) (node (lf 57730333745221) (lf 950350789967396872) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 140749836845068) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 9002866893062316474424) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1153035866433257532) (lf 1597573)) (node (lf 61027123601455) (lf 100067101294632) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035209) (lf 116010422517772) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 1071944681774759950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 34638441930803) (lf 1135043453861691432) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223437) (lf 1062965522482430002) (lf 6510223437) (lf 6510223437)) (node (lf 13503521126143666798638) (lf 801737501433020464) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10330573028832560988168) (lf 107214597963816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911276715) (lf 109963377180726) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 1071944681372106760) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250681444) (lf 7674692301558441803812) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88859811120685952352403462) (lf 1117024659922944112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115288670369) (lf 8265096218100487585864) (lf 106115288670369) (lf 106115288670369)) (node (lf 942183) (lf 8781587002582412951560) (lf 942183) (lf 942183)) (node (lf 14020088513050675347516) (lf 7010609521500759752752) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 1153035866970128452) (lf 4630618117)) (node (lf 62126769446959) (lf 376872) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 116009886548010) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1153018271159943182) (lf 1925227) (lf 1925227))) (node (node (lf 1225023082331226124) (lf 3228009) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015642841239) (lf 13825835086) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322191048) (lf 1098994320172548156) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913457) (lf 846777895753318456) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7969822190145161560200) (lf 107215269134382) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953559227) (lf 7379562422871689527354) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 8781397851398063046664) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 1153018272770555942) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241161) (lf 10200875032) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734143692805) (lf 123158993305676) (lf 46734143692805) (lf 46734143692805)) (node (lf 8929278100447367282850) (lf 90170691190796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872510601273245884) (lf 9002947953457562779696) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355786375) (lf 3162431) (lf 1153052362329145452) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 918839882200645672) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1062963875027697860) (lf 950367284655325222) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 8707908115977032499214) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 3178869) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 1080969471201902638) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 1099008065611399276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 1071961175657136190) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319065) (lf 1135014321366990912) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 123157785346106) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1153018270757289992) (lf 8389369933) (lf 8389369933)) (node (lf 141303956300021) (lf 8707718977986822127654) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 90068884532267569981440010) (lf 9297978751853001097240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6912811079) (lf 9150666047623862812768) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 828759092217905164) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 8707718984583891894322) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 109960357789828) (lf 3408201) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443138197) (lf 1117004865827602472) (lf 16443138197) (lf 16443138197)) (node (lf 1071970524325265550) (lf 950357389721616432) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 130307497500845) (lf 792724804620124198) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253527) (lf 3416479) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 16107044910) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 7010402333927667777544) (lf 2023641) (lf 2023641)) (node (lf 8892402629997261095088) (lf 6494001601647080685604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 8855365002464456196160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 8560136001704948105224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445854497302006923448) (lf 7674692304856976687146) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 130304812916909) (lf 113259898847256) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135164195684672269221896) (lf 828737103797354504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1062952873400696844) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 9002947957855609290808) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 8781713131959281877052) (lf 1597575)) (node (lf 61026049810471) (lf 131952938975272) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 116012436029452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 6494001589552452780046) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3375457) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508519) (lf 1409070) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 950367285863284792) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058063) (lf 882802294725836848) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094462601) (lf 112161125400616) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004373065261234) (lf 9298077847537477845046) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101272277) (lf 6789140484234552836104) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 1153025969217847332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 126455045701766) (lf 16107724912) (lf 126455045701766) (lf 126455045701766)) (node (lf 7121298999747529801888) (lf 123158724870216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925349) (lf 1153051256106614792) (lf 1925349) (lf 1925349)) (node (lf 141304224768245) (lf 8781496952580097933360) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 1153055658179723332) (lf 10000343173)) (node (lf 7583703081) (lf 918834384642424872) (lf 7583703081) (lf 7583703081)) (node (lf 59929625468997) (lf 17181597856) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266859) (lf 7231952417295469838350) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 14228488276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080987069898653896) (lf 950373883738456132) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722499121) (lf 1098979474886524984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14765260948) (lf 1008906383028650038) (lf 14765260948) (lf 14765260948)) (node (lf 12685107373) (lf 105565599039546) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 6789167505832317108232) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 7674674288259443916838) (lf 16712130791) (lf 16712130791))) (node (node (lf 31338833158153) (lf 900803493190025240) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 136353133035596) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 103364830920716) (lf 7047258181) (lf 7047258181)) (node (lf 141304224686305) (lf 9003056039848619868208) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 16308986035) (lf 1080969471201902632) (lf 16308986035) (lf 16308986035)) (node (lf 1695823) (lf 950356289807319082) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 936836693356052500) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1253525) (lf 3309941) (lf 1253525) (lf 1253525)) (node (lf 66524816023593) (lf 1008918473160097838) (lf 66524816023593) (lf 66524816023593)) (node (lf 8117540287063797563540) (lf 639585914816921608) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 1044949473497514064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15100813465) (lf 13087801408) (lf 15100813465) (lf 15100813465)) (node (lf 35738356211759) (lf 138550948364346) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 1153019370268934152) (lf 1843421) (lf 1843421)) (node (lf 136905775456441) (lf 1153049059096592422) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 837764100167843978) (lf 7379562404179991855128) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 138553498501216) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1062946276330831884) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 7010609525898806263864) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006739467) (lf 3391821) (lf 1006739467) (lf 1006739467)) (node (lf 12416491669) (lf 1135020364117164072) (lf 12416491669) (lf 12416491669)) (node (lf 62127843434573) (lf 950373882396278832) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 936839992696242214) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780440) (lf 7527109351664846848054) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728663) (lf 7674512142180183867400) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 8560036937906308562980) (lf 1990771) (lf 1990771))) (node (node (lf 10773348921001831055364) (lf 13826023502) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691421873) (lf 9298113881832055013440) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709622460577) (lf 7231979435594699227144) (lf 123709622460577) (lf 123709622460577)) (node (lf 8389615675) (lf 1153025969620500522) (lf 8389615675) (lf 8389615675))) (node (node (lf 1062946280693907620) (lf 9298113859841822457880) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147973) (lf 950363984107126792) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 140750239547404) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 1153052358839484472) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 7674728343549600366652) (lf 155655)) (node (lf 34637904994347) (lf 123155503644696) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035269) (lf 1044951121154342920) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 140753326931980) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 16443023509) (lf 14227767336) (lf 16443023509) (lf 16443023509)) (node (lf 62128917192783) (lf 140751649767472) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929839) (lf 792727003643379754) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 31337759301653) (lf 954870333587488792) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487963) (lf 7600923349557583544374) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777753) (lf 792721504474628104) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 8560081973902582349860) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 136352327729216) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430691488) (lf 8560172030501967134728) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 16846250171) (lf 1153049059365027882) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 7674728344649111994430) (lf 7158066364012550996100)) (node (lf 61027123585063) (lf 105557411610664) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 950352989393338382) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 7010555459613533536270) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288457225) (lf 3514795) (lf 3288457225) (lf 3288457225)) (node (lf 105015777091763) (lf 1116998272247857216) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 140751649833016) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957436235982) (lf 1098975076840013872) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 101715631349897) (lf 131954482479144) (lf 101715631349897) (lf 101715631349897)) (node (lf 173727132655674) (lf 9150593966940080570422) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711950553) (lf 1153011673687425032) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 1153052357497307172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 22542605918217) (lf 83565971046424) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 8265069198701746569292) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 792711602964119564) (lf 1990887) (lf 1990887)) (node (lf 141304224719037) (lf 8560172052492199690288) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 1153051260938453072) (lf 13221798021)) (node (lf 16107577516) (lf 954865381221548072) (lf 16107577516) (lf 16107577516)) (node (lf 130305886871749) (lf 140748494888996) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8707709957593427836942) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 16912842876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 1062965524495695952) (lf 1990867) (lf 1990867)) (node (lf 13577312604388730732592) (lf 1044938478381236284) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12819112087) (lf 13087752250) (lf 12819112087) (lf 12819112087)) (node (lf 16980123837) (lf 8855355991966666555450) (lf 16980123837) (lf 16980123837)) (node (lf 137453719142602) (lf 6936768480020026228744) (lf 137453719142602) (lf 137453719142602)) (node (lf 2039929) (lf 7010609516003201613862) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128457) (lf 10200924184) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 123159127523406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 17181179916) (lf 7852564549) (lf 7852564549)) (node (lf 141303956119745) (lf 1153055656837546032) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4899020805) (lf 3195205) (lf 4899020805) (lf 4899020805)) (node (lf 12416606357) (lf 1008916274136809512) (lf 12416606357) (lf 12416606357)) (node (lf 100949364644900102929432590) (lf 950367284923760682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 747687708834709540) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408773) (lf 3449251) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750265880) (lf 14227767342) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 729111) (lf 855758700151930888) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 1062977066146562152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 12819325111) (lf 7600977398250670227520) (lf 12819325111) (lf 12819325111)) (node (lf 1810637) (lf 8560117987306438590472) (lf 1810637) (lf 1810637)) (node (lf 141303956185305) (lf 1153018273038991402) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 116010825539640) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 140749434142732) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 9002857885863061717048) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 8560226102284798001212) (lf 1138821)) (node (lf 26941189316623) (lf 136349643374616) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 116009617113100) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 792721504877281294) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5167489035) (lf 3408215) (lf 5167489035) (lf 5167489035)) (node (lf 1098981675118133396) (lf 1117024657037197352) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 62127843418185) (lf 950367285460631602) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 936842191719497770) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330428896601853558792) (lf 10939990040) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 105565330604086) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 882793497022201864) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952419553314) (lf 1117015865977405536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197728441) (lf 9150503904843137646664) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 1153029265873731592) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 7674674293757002055728) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 1153049060707205182) (lf 4630585349)) (node (lf 3288719401) (lf 123151745138728) (lf 3288719401) (lf 3288719401)) (node (lf 15772278987) (lf 1062965520066510862) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 8707655914397899292686) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435924489) (lf 3342691) (lf 5435924489) (lf 5435924489)) (node (lf 101717107859607) (lf 954875282731991116) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 1044951124644003900) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 855781796473192498) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969822190145161576596) (lf 123158389948512) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 173731159212093) (lf 9298276005921082507318) (lf 173731159212093) (lf 173731159212093)) (node (lf 16711884953) (lf 6936723444023752441864) (lf 16711884953) (lf 16711884953)) (node (lf 16980549861) (lf 6936768496512700645414) (lf 16980549861) (lf 16980549861))) (node (node (lf 57727649128487) (lf 1008889885857480728) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 936826793187459084) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345000124) (lf 8560226095687728234544) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3244349) (lf 1153051262549065832) (lf 9597689991)) (node (lf 1466419) (lf 1135009369000722472) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 950357389050527782) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 1153029266276384782) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 12482723886) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 1099005866588143720) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 936853186835775550) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12751995030) (lf 1008913531800387648) (lf 12751995030) (lf 12751995030)) (node (lf 1548461) (lf 9298113878533520130106) (lf 1548461) (lf 1548461)) (node (lf 8389402717) (lf 8560081958509419560968) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466033208) (lf 8781496947082539794470) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10994736881380318601250) (lf 7527091320773662916632) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8412670172895966150788) (lf 131955623329876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 140748628738060) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344150720) (lf 1153022671622438962) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443220147) (lf 954875276826345512) (lf 16443220147) (lf 16443220147)) (node (lf 1071971074416656582) (lf 1071972721200316458) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104396091565) (lf 936838893184614436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 15033172014) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038938879508502) (lf 6493893499862860808200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419117745) (lf 140753327358060) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 35738356260913) (lf 9298077853035035983936) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 1153022668803866632) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 6936804527508742930474) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 130303739125925) (lf 112160387203096) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 950352988990685192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 855787287454646284) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 1153025970560024632) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 8707908141265799938108) (lf 1138823)) (node (lf 61026184060943) (lf 105564659515432) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 116010825220108) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 140748226936846) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3154239499) (lf 3440987) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796967) (lf 16643981352) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 1098994319501459506) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143398363182) (lf 828759099197292592) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10330573028832560971784) (lf 105564055535656) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 7600977392753112088630) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 140748226887688) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 8707709969688055742500) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 127005875298439) (lf 1117024662070427760) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695665) (lf 8855392028460266979400) (lf 141300197695665) (lf 141300197695665)) (node (lf 942187) (lf 9002947931467330224136) (lf 942187) (lf 942187)) (node (lf 14020088513050675216444) (lf 7674692308155511570480) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 1153049061109858372) (lf 2483200005)) (node (lf 7583703087) (lf 837769590141796392) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162629) (lf 116010826072120) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 6789203537927871021070) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023082331226120) (lf 3260777) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802505322675) (lf 1008922876307046484) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080978823360118984) (lf 140751649865788) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856716849) (lf 855785095008075832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12684894357) (lf 1597486) (lf 12684894357) (lf 12684894357)) (node (lf 12685107373) (lf 7527136375461634375738) (lf 12685107373) (lf 12685107373)) (node (lf 1007691) (lf 9002758780282980319240) (lf 1007691) (lf 1007691)) (node (lf 8121147495) (lf 8560090982201348735014) (lf 8121147495) (lf 8121147495))) (node (node (lf 31339370061861) (lf 864785696656195608) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 9150666036628746534988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 91270202834956) (lf 1876069) (lf 1876069)) (node (lf 141304224751857) (lf 1153035865627951152) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 1153055660864077932) (lf 10134610055)) (node (lf 11289920815357025861650) (lf 927847081589604392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1062970472298815690) (lf 950373881725190182) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930637) (lf 1153049057485979662) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220755) (lf 3195253) (lf 1220755) (lf 1220755)) (node (lf 66524279136297) (lf 1116998268757737518) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704738771141) (lf 140753327775852) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363537) (lf 1098982773421408318) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1581217) (lf 12885426211) (lf 1581217) (lf 1581217)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 6789203534629336137736) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 9002866883166711824422) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102815948431499) (lf 100065759117336) (lf 102815948431499) (lf 102815948431499)) (node (lf 98531217785703672605851654) (lf 131956428636256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 846773490995822604) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 1153025970157371442) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109961364447366) (lf 3424585) (lf 109961364447366) (lf 109961364447366)) (node (lf 12685090981) (lf 1135019264605519912) (lf 12685090981) (lf 12685090981)) (node (lf 1712209) (lf 950360688256548912) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 801732003874881574) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 3441021) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 16643981358) (lf 16711688377) (lf 16711688377)) (node (lf 1777815) (lf 7674485120582419595272) (lf 1777815) (lf 1777815)) (node (lf 9445818464107209818288) (lf 6789149506826970382372) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1315073083908046852) (lf 1135019269370642508) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1441187619047702576) (lf 113262583201856) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 8707709954294892953608) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854496202495295672) (lf 8707709972986590625834) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485877768) (lf 950360685572194312) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1071960072789655564) (lf 16577847527) (lf 16577847527)) (node (lf 3293453) (lf 1153035866164822072) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 9003074060844199149628) (lf 1204363)) (node (lf 34637770743823) (lf 136350985551912) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262138234951729288) (lf 127557509644300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 6494019603950962294798) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113259295359110) (lf 3408225) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638307680295) (lf 864791195556511798) (lf 34638307680295) (lf 34638307680295)) (node (lf 7584096337) (lf 1044951124375568440) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796814) (lf 936845490254381104) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520954912905) (lf 112163272884264) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065261226) (lf 112162400469046) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564368585) (lf 6936714436824497684488) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 1153029267752779812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1035927981061849222) (lf 1135043458626453624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595545760) (lf 9298239987019668127816) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 1153052355618258952) (lf 1990885) (lf 1990885)) (node (lf 141304224768237) (lf 1153024870511509552) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 7583834161) (lf 1008906378532012072) (lf 7583834161) (lf 7583834161)) (node (lf 59928551661581) (lf 950352990869733412) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 8707691943194918322190) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 1117015864433901664) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 1044951125180874820) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 140749837697080) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120958896832660) (lf 1008913531129298998) (lf 120958896832660) (lf 120958896832660)) (node (lf 139100906021037) (lf 7527172404258653405242) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056413) (lf 7231889363602151653384) (lf 2056413) (lf 2056413)) (node (lf 16712130743) (lf 8560118003799113007142) (lf 16712130743) (lf 16712130743))) (node (node (lf 57728185999397) (lf 918817891967942680) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 138552156323916) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 104464342564876) (lf 7047258149) (lf 7047258149)) (node (lf 141304224686273) (lf 1153049059767681072) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 1116998268757737512) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 950357389318963242) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 1153018271562596372) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295441557) (lf 3252619) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 13690830894) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406036) (lf 87970057125896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 1062963872007028816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329817) (lf 918844288233209928) (lf 12953329817) (lf 12953329817)) (node (lf 34638576148527) (lf 7527172407557188288576) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 6936804508817045258248) (lf 14832804045) (lf 14832804045)) (node (lf 141303956283625) (lf 1153052357631524902) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1053944578930204834) (lf 9150449835259330035736) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 136355548954736) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 1071953475719790604) (lf 15369543845) (lf 15369543845)) (node (lf 3252619) (lf 7231970454783723536440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812045835) (lf 3359055) (lf 1812045835) (lf 1812045835)) (node (lf 16443187365) (lf 13825065000) (lf 16443187365) (lf 16443187365)) (node (lf 5436465229) (lf 1044951123838697520) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368015970476) (lf 1062940782262845478) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237127) (lf 107215269134371) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 1153002877594271752) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 8781397866791225835556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1315106069256880132) (lf 1008922877850550356) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744829) (lf 116561118134336) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345441441) (lf 7674701293364533772296) (lf 141302345441441) (lf 141302345441441)) (node (lf 16980599027) (lf 7674728333653995716650) (lf 16980599027) (lf 16980599027))) (node (node (lf 1062952877965025450) (lf 116558433779736) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128107132035271) (lf 950367282642059272) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 140750642249740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 1153055657374416952) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p32121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42fc6b28273050a35646b980bd06020a541b6825110721f64448c84b064d0a7632381e085370a6c6cb829d0c651fbe05e8250853b42cc14e87ef1a820a6c6cb889121660a6c6cb85dd02da235e0078184907b1f8441e489182da0c8c0ee908504e60c723f7d0b3217e359414e8d7f06da34c40b38219060633a43f4c081064e07343f2d0d910951a660b68184853b0a6c6cb829d0bba42cc0b681851b26011c6748d8508aa10fc5594633850a35ca14ecd9921660a7221ec2731ab10a6e6988a1919fa42cc85f8d650e221f9414c8d7f0536364485e8d85099e2abc37090ba87cb43643f8429ba166432c6ac90bf1aca0a646bf826b1ae60a6c3c78d931b320a761c490c8853742cc85f8d650366179c3a485bb143233f446b861707c6437c38d88d50fb2207c85990bf1aca1d242dd8a1919fa06cc2f388d70c2e0f8c86f871b11b61f844358613053a0a6c38890e107da0f946c243ed8756011c2ef83ca87cb286467e83e321be42cc85f8d6503661d242dd8711180a300460183a7076200e41f683e5077613bc44688910fde1fa444e888117b22ae43198d93087a15c455d8d990f722ada319c8c70d56179c60285d90cfa18d432086471b2a350431990ab0d32109c2314ab9a1662ae25ecc4e309c215242b085570a4215cc5ec50e1943233f421a90e11b0a0e9c01c83baa1c342cc85f8d65053235fc50c8c030756011c2ef83cd0abe137c290851d0d5636641c487d2a1bf132c2678d8521b70eac02385df0799235e85990bf1aca1d242dd90cb1ab2286467e88b30fb6213445e88d70e361c5426584cf0b2e36141d580470bbe0f3c21a826b21b6197c6c950dd862a1a9a86dcd73065e0dac6cc90c98dca09223f2c7e51a612ac61358d729013148427047e5a16642fc6b290bd1b0a171c5588d910e9235940d985e7048e1aac30988b70fc22124172836b04891ea63f288088d07286467485d9064636142e390b30f16366437287a90d06350421a808121912ac650c8cfd216642f46c284cf0b8e432c6ac87110ba609ac6748ab11b322abc3d490db1a821e2c0408683086a4322557cce91b0a300c6c98455087e2abc2b184e2a1b742cc85e8d85143233f426785d3219635641358ce9156236642e381670f52350404090c9086a19f42d286350c8218ac6ca8747043a1c6c0e888d521b323b441347a98c8e19ec3d48142956335cc6748d850e221b843758d9308aa1e3c21f8ab1155e158c3da50cb82ce286467e90b3217e359405e86ff052e095441c87d910ca235485e8d85074e171c01c84cf0e2e0ee43a3874907c636446cc86eb0c612866859816d008628646c985d90309286667490cb1a82010c85990bd0caa42cc0b68d8508aa10fc0c290b3217e35940b6859b0b3a174c6c88a19036634c4869c19d002e0782865c08121960a0c6b9445b89ee0b2222ac45b0a7a1152859d0b31b0a177c0f98d9303e235cc67481e71a8206040408639219633f48668d5904e6365c2e08d970f1e33f401880810c72300c86990d78cbe435604988c30fef226c3fb50d3875610d41e583cf21a3147c867c56309bd433601883ab010205a418280bd03a6209c3ec87f11006024c067843509960f3a865c63902d209f413882871aca35646cb83050b821e3c37f81d3104e20ac3ec87df1096235441d83290e2a0b4c12950b399d2079c6a0808103e6364c31c816903e235cc2e1843f006a43246ac830503a642cc41350c9806a0e9c138827319fa365c26780930776431e3f990c591be21a2859c7d92165430e0a4813aa17f05b485e8d85217e003c014804319fa099413f82771ab2365c6b9816b017a1bfc26780cf10061f6441c825705fe0c140ee8d40a183020404950bfa17a36140b6818504fa099413f82770b3a16dc2ec8cfd1ab2365c6b98d93017a133c0b586ff0f1e1c6446a87d91072095c17f830503be350285ec16d008e177c0c250bb84920e1c68850b9917e42de46f8816a16b171401b817ea1671fc404948ad8fbe22b42cc50b18c9a0782857c65b104e23b445d50ad8aae14742c2467f8cfe167434150ab82d2013410d8190a1530ecc6c250a785ba0b4c16f89a893970b5c17089caa14b3fdc851d01506da40b2547c04b0bce0642541ca91151e1c4c54150a18116151a84fc7070b9e1cca84ecd6f0e92368284dc4f10112151a84cc0870c8e079284bc379212b2394473885c90f3234443c50939a6235341028d408c6718cc10e8d9507d2362a319cd4107d234fa318c6330b3618c2848c6ef0495270e11f82331385423e261851d0a0942360d781a31a45422e20583fd0a09422632686a2a10f0c5413085ad03c9421632781e0a1070c84211c7870f0a16d220ec42309e61072325c3ab09b2176c1e746498c9619242a35081885e151c3248474a0ff14b4099507d913e186e47a88848c33186c2c58618a0f723d444f4883886211d23f5c7eb110541e61ec8429094211c283bc7830f6541d62148450a0e734a46a281b31a9d1a9e32681e48d4b1a9c2d286a4826b078432786510a8d04ae09a84f7025541c631c8658a0df03ec0a9506d8cca19cc2da506b8a360b643a750698d661abc80b50678ad614242a58574a0cb153424a8576a0c736546c986b11a9941862b5849f0a2a15e282fc54d0ad6125482ec5150ae1416e0b482210606073a82cc16502f5) (ReplayFast.packedGroup 6 0x209c46c87f503a2024c2cb84350e32132c2678d85106f0eac1e748098fde0a6c6a681e31ae60dcc21e8d970052011c0218d8519fa0e9c267832f109e1f7c43488d907721c6c1f187470e9236446cc86dd0c61201616681e3087a3564402863300860a32402c16b0fde0a6c6a681e31ae60dcc0f78d41118a20123f7c837008e0eac14d8d4d03c635cc1b9843d1b2e364c3c788090306170450e8435079e0fb4265851f157209c46ac86ff0fde1c6255ccc03219d287614d8d4d03c635cc1b9843d1b2e364c3c7880903061704197884f10a21f7c3f088d91182197c330859714392abe46087e110a20cba510c43d1b2e078c6b98d930f1e170414d8d4d0cbe198431a86ab0d76418c6c885ef0d4120de14d8d4d03c635cc1b9843d1b2e364c3c78809030617046748d85074e00d421f883719fa09c46ac86ff14420edc1f18aaf0fc2230433086ab0d76418c6c885ef0c592abe6c283a719d200d46c9843f087a365c2e0829b1a9a078c6b983730f1e20240c1883719fa09c46ac86ff14420edc1f1845510a2236c194871506021d1c3a48d7f1a2236446cc862f071617d452a81ab1a61288621e8d9703c635cc6c9878f0b820a6c6a6886910d61f7c3f088bf11b6198450ec7150d561aec83187471b2217bc315484d9196236a41bc43f006a0e9c3c785c1099e0cbc1dd90c5109d202621e8d97217a18cc6c2804319fa133c5574805860a1a0c3f283288fdf23643ef884f065d18ce14d8d4d03c635cc1b9843d1b2e05b40c285d30bb236446c986bb038a1e3c50e8a1714421efc37d41ed9436202450f41e384ee35941358d59050633f421e8d9702da33a401881ed217a36141d385c7099e1f6c1dd84350c6610fc6c985d90c8e0614340800f0676078a319cce903da42f46c2843d1b2e0a0c67e8031099e09ac6ac80bd02da350446286330bb206140068ab901020a0c67e826b1ab202f421e8d970dfe05ac13b8d6502da209c41c81d104aa18ec14b8d951a6217e40ce47db817a1bfc0b5886510d61f643f08839100e236c3ed82548c6736146748d9308aa10fc54d41ed850633f4018826b1ab202f421e8d970dfe05ac13b8d65053607b40fb818103060d0c6a088c51b2618e404085c103a2209c41587d90fbe200c45d88d5107609543198435087e36141d583cf09961f6e38b82d9019918ce6c98d4d0cb608fc11e8a26887b18cc21e85dd05362f640f790bf19d2438441b829b1a9a0a1c13f827319fa35946ac803106e605ac05e83271096213442787d90fb61f7c41c8835100a1fbc12082d5019520de17f90e10536177421e8bd903de42fc6a6816d21d6021c35381e51b2a16948768d3102ce17a413f82731aca35641b981ab21ca20da876c059033943ae674829b1a9a028c67b50e791de20d2870c43d053635340b690e105fe43ac69890e7033a005c02c86a719ee085c6ca50eb853635340b68211041e43a66ca8cf7010e1a9a873c29b1a9a05b42d285f903ca3654043821719ed439614982971a62438e0cc819b002e16940f250e1887a2f64674829b0bba07bc85f8d4d02da0a1c13f827319fa35946ac803106e605ac05e83271096213442787d90fb61f7c41c88b3100a1fbc12b80cb05260a5c2c7859505aa0b64698861321bf066c869c5f51b212f6621e85dd053635340b68185050e09fc139800f19fa35946ac837302d6432c193884b0fb22f6441c8d31052e1fba865c16d05fe077221ec8c51a8205a414d8d4d050a35cc21e8683104e09fc3ec8d6510960dcc193443d9a820c1421e48c59a820a6c6a690930412231402c8cf6918b350414d8d4d02da424c105819d0bf236523f3c7e7118920de41b8240a19323b440f50af810210fc85781d2a17f364c6a686ab0d76418c6c88d990bde42ce3af862aa10b1b2c6cc4837906e063c411c7df104522be2cc87e7115d300635586a0957719e455bc6430c8a151a558c6410d4128666a08d4d2126081c1598d7e91af090440f88ed10651a0e674808103990cae41088ef10510a6e50c8cfd216642fc6b2816d053642f46c28c01180a35041958d7f0d060614006819d033217d414982b31b2235642de80bd11ae0c146b982851b2e133c3a486ff156e095246bd0b3053630146a0832b1afe05b43418185001a06742fc8d950c7606641598d5919d202041498c01143233f43f7883b0fbe20ac0e9432b8536300446b832a8d07286467e85dd1b2e42cc14d90bd0ba6107486f90bf1aca36443a485b70b3630146a08c011b0a00e41d3816d03360674024805919ee021455d8ab11afe0acc6ac80bd0dfe002c38b86830fad2aee1498a1919fa17746cb90b3053642f42e9841d21be42fc6b28d910e9216dc600832b1afe0acc55d4c0582da2f640c2859b0b3a434a600d0b302da05a40b58d411ab22f640c2859b0b3a066c12c81de97b30034007819d0b4a078246bd0b302da0bfc5588d4103be07742ce88d695630c0c1878ab11ab12aee6ac86ff0fde2ade38b88390d0723b446a432b943233f4859829b217a361455b8d97099e05b41958293155e17640c2800d03310cae50c8cfd21660a6c85e8d85156e365c26785c7217e359455d826b1ae60db455785d90d060cac42787df11b21c6c3a387491b2217d4370862a957733f46cb84cf0072356405e87ef10722ae63ec8803019d2ade50c8cfd2166)) (q (ReplayFast.packedGroup 6 0xcc0f48d7302fe204c476881f220e206446588db102e237c45f8173018a09d46cb878f221244346bf910f1a620694843829304b643c40f286a70b5e365401385e90092064a878c2091aca061469081a502ca07ac6c985c519d200cc0bf881711be22fc40988ed103e05cc01181db21e2178c2c985e70b6a197c6c8843f0ba23612843c0c502e6300c13090870dfa1c3404587150a8e1d1c6cc85690aba1f7c1c487d4a21f05cc1598261210e169c00b81a0a21b1e3c0c28d2102ca171401982091aca05fc40b88df109e0db4197510b82ca0694113818ea213061469085c5001e01146c2843f0cbe18d40f25107830a34840b285c5006608246b2817f102e237c42782ff062a35fc1b68326a20b021c0f05103903e209c0ca5101874e10fc1dd50ffa1b2204a436c89b10d943f603d80811a8207ac14e50fba192204a87cc16502fd43de31c80810b1e43640e850f5830a34840b2881f104e063c0ca82271a821a9c6ca419584320c0c0e781cd0b2600140ca50f38c72197a878c173030a34840b281e5003e021c1308cf7052601340c950e18702092a5ecc6ad21c11f7e0c28d210b921f7a104c20904ce33f41318d7304d2365c0c28d2102ca172401b817f102e237c45f8d9917b21f7e35586d90dca1f7a5ecc2091b320e5c12547df9b2a364c3c790e08ecf0e9c26783b8841335340c28d210412068c69882a902e606ec86f464b9056237c40b817e8413353432590f1055205cc0cc82ff030a348402c8cf704c635cc3b38813102e23b446f8827109e2f646a08209010a1f7a878c64b055205cc87885a7033543c60b982a904c200640cc50ef82e616942d690eb8342006413050e79b2a35fc82dc63b20b5439640a90e7048143760b98017003e06842d382608c9735340b98d310c96083c8498211041a33dc6ca8d7f010e4372325c64b11da204c3b3c1851a421d9c1348d96a19706146908811806633a23b3c1650b9205e2325cd311a9a05cc0c28d2102ca192c133826304d233f46b98d97219620446a090bf060635fc3b38d989023061469081651ae600dc0bb881711be22fc2e490eb0c9a191c40890e4a1d7353467480a319ee021c0f250e59b26365483190e18c6e1962865c1851a4205946a68cfd006e05dc40b88df109e34c417f90bf17b23502325c827103e05cc0c28d2102ca0a4c32582a7031a178c2c585930bd235fc0008005009a365467b817b03a220546a088ef0c9a021c41a81e5062635cc1b78c01048142fe413881f039e07342c9800503212f6617f83151afe0dbc1934a21902e237c42783268fbf05940e647638d5619e2325c1851a42059414982a91a62068c0c7458f81020614690803302ca204c2c781d10b1a05fa2c7c813030a34840198d7f02ca20ac3ef883b0c9634c40bf81770b1e17142e481a3034a364c6cb8d4d1aca07d46b9830304d2356414f82528c97204c0c28d21006635fc5108d910c961d8c6ac4ab98d9218b23b1c5f502de06146908165180605fc2db85c50b92172c6c98d971b0a1c1c1d585b50cc618ac316875721160ae402e819e8c9728846c885f502de204c0c28d2100660594187817f0b1e16dc2e285c90b96094c12b8d931b2e36141498295017a067c6b28cfd001a1d8c32586710c55288640981851a42286e01988dd82ca16fc0bf4777808a192a3b7c76f09ea1dda45ac8df11692356320867a918b33dc2fc8059034121a64158823215520e62d686a090231e3c6c947d78fae002a404ccf7014633a2401cd990bde1b4435047f582ce0a5c12947ef8bb219ea3f6c8df109d1f660a48d108b231ad4309443d8c9e151a0f6c3a70b8e133c1dd41e3889e111c2a34185887a365c0f68d650b2206140218cfd087a365c0238d85099e078c6b98029001e07b46b2818104ca35640b580bd019e200c3ec883904ae0c148658d408fc323b441c47b5822a1eb63f68810830b366421e8d9703da35940c285918dfe16420c2c1ed1aca06142c8c2651ab106160f18d730b2233f40f68d6502d602f40c287d91072095c12a82ff06020a4c6bf8767870a0da238bc54508ad1a0e38c80cf0f5223720c2c43d1b2e078c6b981851b261e3c2e0859119fa22ec46a87190996133c6c283ab0bbe0f3c21a8a20830b164467e81ed1aca078c6b9843d1b2e05b42ec818503de09946a088c51ab205a418286ff017a095c341883b11be20aa319c435101116460f6827d1ac90a6e3d6853f0f6907b60f18d73087a365c14d8d4d06e61fbc0f685910b8e361485e81ef1a8223146748d7305362ae46a641ed8fde10f46cb829b1a9a300c6cc8633008e010c6c28cfd099e07b46c886dd18060a6c6a6843d1b2e18cc0218cfd008e361426781ed1b22078c6b983a7005200543fa8d990f161fbc2ec837302da286c0d58d310ece17d4316862b07c61d1c1dc886910d61f6c3ef87e11ab2213c46d82b3064e1c5c6bf86fd060616d43238d409437010c0238181143619fc2af84e283db010c02381c50e9206040f647678bea067c315805d00be1d9c3ac85048c6733a43f7863303de35040b488c503c635cc14d8d4d06e62ae63f483031afe028c50ecd11029233da404c4cb099e20161e78d848feb1fbc2ec8ce9053635340f18d7306e610f46cb8805101218cc0f782711a82231467e8169010200c4197884b109e21443ec87df0fc2) (ReplayFast.packedGroup 6 0x446a68173042a084c8744085841235940088d4d05fe02146bf837102fe35041898d73144205f20efc2990bd2442a0bfc2091aca00446a680851afe0dc417f81851a4206dc0b2820702fe05f4409881511da23bc41390bf106a073c69882410c6a17e4600417f810a35fc0088d4d040e061469082ff02ca365431d81cf1056237c40b817d841235940c28d21002235340db84d6810b0bfc1048d65030a34840088d4d036e059418a83111a82135c40988ed104e02146ca820b0c76073a042c2091aca06146908d73002235346a08373036e135c40b88df109e0ca43c5881511de22cc40988ed104e021431c8d93210a07e40be4085802206146908d4102e605940e981cf010a424c50c88c482fb08246b281851a4200446a681b70c6a16342c986391b2619ec2cd85d50b9a365c6c887491802184a008c1851a4233a4019864b02fe00440b2817d05fe0c546a081770102204c476882703a618e431d8d930fb236520bec64b09ae204c476881f03be35040be8d9883bf192c0bf801102e60614690816503ba077c00f80870b5a1934130910f19ee36541498d31045201340c6417d82fe192c0be8d7309ae205c46f88bf102623b441381851a42059415d87df0db2365c6ca8275079e430c67b42bb82fe0e2415d417d84da05fc1be81851a42059467e8d9902fa364c85a881511de22cc15d864b0dd6364438c839282fb06146908ce90066192c008817321fa1b943d5817d0cfe205c21a88df0fe6024a3ecc6cf2175192e0bf82091aca061469081a5037e34c43258d908e171fb440b417f900a05fa0cfc52b0a0905fe6bf8011041235940b981851a42300c0bf870b04da35cc1b68a9f142e0b5414c82d7037e26dc6988aa71b2214bc2fa819f00be017428287591b311c2e008817f041235943858a17142a0b4c1688a1f134a03d429781308e1708246b28173030a34840d281bf21be34c20bfc25902fd0e4e0c28d210b7e1aac36c86130bca365215dc0110491087e32381de82ff35fc408817f1ae620143ec417f841235940c28d21034a34c40df8d910bea0aec008817f1b26087c37085cd0c5a14ac13787710726093215dc1730e160aec87548118022288a0bec1851a420594137826d1b2e33f42e4803702f92016688839b1b311f661048d6506da00440b98aa3060635040c28d21142e06940ef8d310b4a1f6210fc6e10b9a17d4315417f830a34842e28011041235940b98165034a34c42fa871b19ee1f646a08639010a087c0e8882b11be205c408817e8fb3077400b819c8e3308246b2874904de365a383c29306d1192e0b982b30bea066a2c7c64104010f3e31d8223010a0742008c0111a820f3c698858f00b21f6438380111a82192c0408ce88e0f0f3c698858f00b21c640088d410e0e1f666b9871909ae204c476882702e606740cc85f90566439a38dc5f521d91c661048d6502e6061469081bf21a60672383c0111a8233a40c28d21006607d46c985c5079e34c42c7817302ca05ec40988ed0e0e35fc1108d950bf243b2383c0111a8207d46c98639030a34840b28ce90102209c0e982ff079e34c4159837d06d1163e1e78d310022350467b858f043e088c38c8d7e8b1f00446a08085079e34c40c28d2102ca192c6b987070b1e135c40988ed104e074431d87199b2a076e2fc81da89af0614690816509ad163e0c28d2102ca163a383c2091aca0614690864b1ae60f3c69880111a8205940df8d910bea076c2c7cd7f0606073441388ed0b1e33a2325c0111a820614690816503ea364c67485c50c7200cc32581d0879f00446a082091aca061469081a5079e1f6467b8633809a086c0b286330322162c2c9817921fe0ad2319c165103e208447688ef102620a40bc858d05690f3e0c28d21034a05946bf821905320f3c6b9910311da204c26bd0cb02ed0f3e0c28d2102ca07d46c990f719d10ae602b8504856f232c42842b5810a086c0e841e98db20e241254195853206520edc1730566066a008c20902e60614690816503d207ac6b98d9319d21714019817f102e206446f88cb117e201c883908719fa0ad40ed8261003e004401280bb0522079435380cf0b3a18d46ca84cb056e197c32d878b0d5a1ccc6cc875f1b210ade21a843f10090ad60c28d2102ca1714019817f1032232c46d881711be1fcc0b9859f0b5a16cc37e870703ca365c007807b0f1e1c64319809283b70a4c67481e9030a34840b281eb1b26171401982091aca05fc40b88df0fe6204c476881f02e6300c15b800f004601ec0ed8093052210d421f8d850bb60f3c1e585b509ae178c3a183db084214142fa85ef056a34c46ca910b1afd0ade1498ce903d235cc1048d65030a34840b281eb1b261714019817f102623b440f881511de211c0b981e50d4e16742d285af0c6a365415b878b0f1e365c6cc871b1afe0db48788d3105720aec84781bf1b221bac859508f841235940b982e50e8e3444399839b0f9e423c02f819ca1e308246b28173030a34840d285e921e91c6e14981851a4208246b28165056634c40d285e9031e08a450e42b7830a34840b285c5006608246b28d7302fe206446588db102e237c42788bf18060cbc32f865917b20db46cc8435087e1aac6c88d7f1b0a0ad415b908b078e18a426587470ebe1c6c6cb5087841235940c28d2102ca07ac6c985c519d2))) (q (q (ReplayFast.packedGroup 6 0x130426a44d1898213422bbc56b0aed119e2b6846688c315b423044658ada11920bbc16502ed002e46f800a90cf23bc433481591de205244cc8ef11791ffe46887fe912f239c472487d91ea21f2438c8fd10e1215e42b88cc912b215c45c486f90ae21ba424c8cb1091201e46588068b3323b42cc43d791da0f5a3ebc8ed0fad224e47688c68b3322ac2cc4539913214e2447c8970a7121c644a853889df224c27747dd911e13ba1ebc87107ad002e3ee800aa28b179c0c9c167032515c62b58570a28714542b9c56b0ae5136e28f855f09b545060aa80f5029d41ae39c906aa25714bc895509382c2424a1b0c4c306c107b601c81ec879f05a41e7510582e24412876c16f21d942660b890988d4f05c435343c787560f1a1e6c3ab07991c3e263870e834305bc0d041dd82e207720cec16f0339066e0b7819a833305bc0cc44e38986138a26ec4c309b9138626184e088670ebc21943c987560f221e5c3ab079507960b881e483c305c40f04d21830a34826acc0111ab109860b98260914b1494452511186ce444242ac15710a91c6e0b7871a980b079c602513f8a56189c3b944df8a42158c26180e509bd44f61ed8504a277109c22044df8e5a137a89cc0ef20bb14542b581151b2e417289bc5150f6a419a89ac42908ad1ed63da88a8a207158c26180e5220544561ec8504914f0d9c08082c4914b15642568584901b174c31647078e0e0fca06dc56b01b6229445088a711ce23a4406851b05c201bc30791148aeb15ac2ba51338ab2128c2285131818e2a8a3c0c7810efe16d243bc8e710ed44be6cb810ea23b156c88e5115a22a045241dc8df107544b61be8750942b1cfc3948a14a2571cfc17987748ffb01b43fe512985ae449e39c8750942f148c50b487390fe21ca269c4c109a544962ad91238a5205742c3511589da1d423fed115016e21dc47387fc8ff721fc3fd50638a42418a44dc84305491f8e005889b0fc5285e3988a16a16305c4858512180d20452445c1c91a4d218e453888a9003218c400487f91fa21fa88fc78306761ca43d748858bde1a7a14ec7830676221208bc1710539043e08b84e7021d44763de90e6a237210442c51199a622172831c4c320c5445e27384e50549136e26184da8627130c18951158c1e145c03683d3090a0fda467c8d1119d418e3939062942f130c2b08a16a0e73ccc0e4907291e719b42b287b285870b0c47951139006216a886c51b221943de87b874e81b3039c06c51118202054a887c50109fe0b12874c4c30ac643a2886c11302fe1d3a161c8f511c50b0616085030585442e291812ea21314fc18e510789821c4c26a51038e62137a87ec32506e9424e29480f905da424a87bc61b11c5434626190d0a1eb13041d984d0908323f442050f191c61d3a1bfc55d01ea14a40a7858706fe050240bc563102d223647e888d09dd43be4238378a19f130c86750eb898643a606f852309bd439e25990e58a4a160a430c86310c1437e06e90d2a1bb08cc1bc50d38ad20d4c09f50cb80d60452861c7c10ab6161a85fc5170c121d422b8c511093215c285dc4c70a8d42ce2fa862ca1270374097508f89d60442843c06b02214216288849b0ae541ee1b1814ea0c7158426f484391ce210a74dc1131b2f2284698c8e7101933f632b905699ef1cf439d85b481b303640134c038ad21e0c1a087ae91b3237c46c4ab98986157c26f4aa78672050a551c4c309bd136e1de84da953f3a94743821d1ce9287e75b83731d35287626184da9433229c4524a1781be137a50ac2ef0ee1284e1a987ae80f303fc1ee850480ef01dc0068078936f0b441bc49a58bde173455c47218e421cac2da48db846a0de2462c2590635221e3be83250f2d221612c831c90eb14bc097485586ca203a38cc50f09821c62428d06706ea211e45288a710bd1f1e29387c690531cfc080882784b20bbc162481f81ba04fa40bc0df027d20461b3880f8202053a3e3c1630f8d036e28a857481a7036c0698026900b0f64210480391ea23ca3e3c55d0f8e161a3f6c3f90e0f221447a887485f714bc17d87068fbf239c44347d98982142426a87aba0fa419a38cc4d50226221447a880a8727149c1c9470782b6192e07a812e8c6741ec47944d78e3a1c942da43938ab61ee42c3437d914a229c474417b807605ea1b0c51f0ac61372189c55f077a137215dc2df0a360452109c5fd0bf61412104c64d0d4106562d885a500a606720bfc8e902fb229c40740858fc2204a008c185002208241898d3102fa204c4768827103e35946908d4d036e05940428d41212605fc6bf8371032a0aec6b9417f86c22872042c36119ee0c4c698808502fa204c476881f041235940c28d21002235340db817302ca05fc0438d7f0d4e365410885e90426063c1b5870686c30c4c698817d102623b440f82091aca061469080111a9a06dc0b2820f0c6601346a081910bd2179c6ca8d910c9a200a189c08502fa204c476882702e606146908165062635fc15990ef21ba0d840f28cf71a820f3c6ca85f903350c4e0088d4d02e60c4c1498ce9014633dc1b0c05903310c4e1048d65002235340bf8d41040e0dc40be881311da21541b042bb94260d0c513417f841235940088d4d06e205fc4048213810a08246b281851a4200446a681b702e6021c84c86a720c643940be417f810a) (ReplayFast.packedGroup 6 0x3c3c77e81b11a453cde79b81a5037a34ca79bcd67034e3cfa77ac8cf1145356e6ad81bb035e071c68c4d5b9ab607040d48d289ab73bd468d4d2b9ab607040d48d2a9ab73cdc0d38d5aa4ef0a440628260a4eb06a40bc5273931e18244b25271823e01c2937d0b721f149b61828f7ca1c71424871526b900222a2781c16d02e23c0a934c37d0ea1499e14f8f449deb06d477a512d8a26182c89685748aaf155c28e8586a4cb125424f89eaa4c7055c0a052618a9a15ca92fc54d092615ca92ec09d0136009a92dc515093601ac12a8d9722c54966450905ea2631bec23686f2a21b225c69891308627147c26d83130e22031c88652578a9e15ca92ac51b022505fe28d817ea263146c83591310225443639c910ca2fb45f40a852538a7e0c7a928c3831d51493e10981a0a0df41bc0a9850101fe11c42188026a49b147c189524b8c8a10ca924c20f1d01491e3be8796a48b3edc0568e02a4870cd41d05241a0b248fe30a923d912a207291dc567027d3a1e74a8e99060a3a1a91cc54508a148de2df905921f606428abc54b22ad48d61af89c4a467055c916519d8a9614248ce5231a37e0eda917c74f05861e6a916c569245903ee07d814ea45b0d3409f522b8aca19dc3d8522988da12e28cec4952339489e2138464a2a303fc8a84bc197821a2c57352258cae1e62911c6570efa1e62910c335027d487e39c91fea43b42dc3f9521b83f2426410152198cde080a4fbc51313ed485e022883693ef143428d89f687ff10441ff85048be717cc2f885049797152c26a49fb93f614545e552158942114a909c70b065d484674d905ea41f03bc089520d9b2e15d2269c3b309a5482e3a7837d86fa15ca904c73913ad481e39c8b28a40b146c44b8d310ea213b408941e1801e0782901c4ab0b1148060ec85b4a3ff143487bc7130aa643da886c0ef221947f6292858699db368c67680ad1c1d47ee24f8576a3c7478c20c51f98fce196a83ac66d20e947de2b2866d08a147d6389874ea3e714ac3138418a3e3003c03951ef810e009a8f6c60104561b1a8f5c237016d47a62cc88648fdf191c3f751e78dce160a890c2e12241479613a8142a23f15a488f51e3808220da8f0c3af0a8d477e2ee8732a3bb42d41be9066a3b708bc6aa51d99152200405b51d78a9615ca8eac71322dd05fe035860902fd474e328808b03c109a6134831ca3a319042da51cf82fa04528e6c5670285472e0ab8aa8a3930b5451151c78d3200340ce51c5a26e01a451151c380d223ba8e0d0f9237f21bc40e51bd9f5a133c72f51bb8bae0f2a8dcc5db078d46de2168458a36b28642ba51b387b211ba29bc6570a6e11028d8c8f9143215da438c42710e146be39d870ea35b176c1e6446187a611828d5c54b0a1212341d99154a2af455c26a51a9879a175c22b51a780b206828d2d1910f65456e3c1915aa0eb129483a425f84be1c3a8d1c5df106d39f676e8e7d035239ba8d0c289213e0a42099c0f5026504ae06e812aa33f0f6425c412b85f204aa3f6c3b30aa21fb426950f7a1ee13528cece9b0ae5466e04e814ca33315740a05197896615742928584a11f21dc1fa43f987f20fdc267908e8a6f14dc3c95195850209ec09f516d8a321c4427183b107f245b41fa519389d604528c8c54508b1463e39f8774a31b0104039518986821e0c8c4518b809e01ca8c4c7b10f5e151c2ea86450cf9461e276874ea30b13fc3ba51838082115212dc74104b61c3a8c0c51d2205239e28e88e6a2ff0964888917d863a0c6c3c39104a2f718dc2dc86150cb645e644c88b2a2ef0c642a3417fa2c605fc8935175807a01ca8b9c5a70e6545c604390b0a2df458c0bf906aa2db13ac3a48114a2d713ac1fa51318e2244c2893c2d9224d45a628f9102a2cf0d4c3d95165885a114a8b1c0ef05b204528b0c0410791040e215854681fb040c07e515f8a4e1f0c2c1515d8a4e1ee42c1515b86821eca83ed07d09a1456626991578c36227c2ba515589a6186c44f85728e0f15441d9870709a51fae3f588d2a2a70394399515181f6009a8a7c6570d85453628a8254a29713dc0a651498bb60f2a878c42908dd1c6628787130aa6135438c861b09da43c28a3c527227315742c243e78e72143c26087130aa641ac47088e3111a186c1f384d0a20316fc82c50e38ae641f426a50af89c60fb41484309861221c23a5c011030a0a2a042c08502d50fce1f9874aa10b225c84290af07621c4427150b58e2641aa846c1151a6242321f9c4e907e542be3048752a11b228412a508590ee225c30483f309d21d42230c42708c1419612c82c097b301141e54a8f888a151a4e5c5d1078d23f639f877291eb0f6420c48ef85aa44e2476c0550a09239e2ab858281fb03f4013487b8882118443f887a91cb170c85748df8ad641923fec4850ff91fa60b487e8826b05c409a47d98a961f621bfc15f06fd23462b5908482f7172c0bd48cd82e2438a465c5b917b1087e0b8821e856b059c15a48c78b86440245ec2dd139522e60d6908c915706d4547457982ca42d20c6c167031909562b5857882d705ac12a425382d6094a12bc16b04ad09460b582508323059c0c8418f82ce063a0e8c16903a107360b481cc83a705a40e941cf82d2073a0eac16903a90ede1d383b687730e9c1dc43bb874e0eea0bcc16502f1118e2b6846289ab)) (q (ReplayFast.packedGroup 6 0xc147b95371811607929b7c16d02e207e29b6c60920854dae27a84f7058d441e2869106a6d3175c3228678a6cf00ec2e583b910da206c82c53658c8e19e29b1c5a50cf14d8632381e4a6bf1e3c827535d89ea13dc162535b809e01c29abc73914854d4e2ce85ad0e654d2e0f9867ea45b42bc42152118ac609fc590519d9f263ff435a8ff8a15f167c2d68678972b143428b8b94973f11ec9304b978fbe223a595c563164343449a548438baa1cca150c2d90e72225c421906b05421c44127828c9623158c2714a9180d22942541c6630b69116e27a845a93cb27940af8b8493f30d4c85749e5970a2a0c5eb8b111522279407289f896232a444f2935695230d144f28a9102ae04fc2b189f993f2496c5cb4a9182ae2154590856314170d1409f49e590aa282c06391ab13ca46745884a0b8a26153442a8157245a2a44595907d0e26496c5054b2b90aa055c9168a91173e47744f24a918996144c2a693530e262caa541cbd715222a0c9ab80c70a2603944fc82d901de48429abc85501ca2c82541ca9126ae1c4442a90d113f22c8438890d102ae48b42a68747092a470c5414a9195224d640638a0d233b0b64077919ca6b321545964a91a6ae1c4c42a8157245a2cac505854d092a470c54853578a2615342ba88a1112e2154596906b1419467e20f919f08394d562eb9216a6a72c8483e8b10a6a3014c03a415f868a057a83ec48d076641f42b9534f80d645b29a6c3b109c529a60358a68a6970fb42715349892a4982913c16d0511057e06e815ea15f15a40728731215d0b0e16184e49ef73dec1e447eb8d16489c3f586c2a68f125c34592270fd623d2913c68b244d444e8898376a68b14942538804a68708e4511534186f2446c1504fb59f8e3a9c2c08fb4a67f3a647cf85811f2d4cf628d82df0ea13f3621f8fa49ee33f8c7b883051f993f561a78f7b81c604ea7b5cf6b1ef63f5418290029ed74cf47bb83011ed54cf618783031fa14cd61d684c50a09452693c852322924cd299dcff11ff610fc6f6533982e605bc16347a18ad21e8409f53378ba220da3a9c563266d1d367c28fd9060a4052272c74d09ca1d4a99bc0df0279207e19c881ea66b037c86753338ac60ce4072813ea64f1494253858495471c442ae851d01ca2a8a98bc0ff0186009a968c16f25a1448628d9120a2df146c8b747ed8a161fb2383c50b0e0d4a5e3239316a4e300f49385275837e4a5a871c54b21c5458e2df927493f727dc4fd51278a36449a1ebc51b22c50ea61d483d6a5070d1c99347958bb61e52218c43125054a162b4928483bb021c0ee51658ace4592998c367053905ee0b2817a918f00d446351558a12152c8aa415b81ea056a94dc161253545762ad915c8ae315c424c932f9146233c363415b82b641ea325c1550c9521ee213887aa65b01ac8f5532b8756158c07284dca50f109c9435223864a488a50fca1f06da0dbc74b53299fc637a421f8fde8f831f042ab53278f764c96394829a8f8b1f141d153238ad20502990c323027549e62b19278a2670eac1d79132a63f0d0c1d15273875649e2820c7890a8d40fe06e813a9e6740fc7d786b120813bf64ce868b126d356e939898c9173356c79988b91dfa06e469951f780d241728f9c569075e13144b7c7830a8d258623b91f323ee25bc23d848d12c125be4b7848112bd47de1d583af23ed49e62919278a63b19bc1a8829a9e67356c6a78f07034e3cca8f9c3ab075a47ca98dc5210ac6137298cc52f098a0eb439f80f90a094c5e0f5867ca62b07cc14d531392960ecc4a6531192f625b41d9898aa29f0b7c92a48f5892e453a3cdc4a911e91e5626c83cc8a6b1e5429a879aa537157494d530f96d212445b0530d94be29643898a60a38f17d42e991c6a61709c418e530982e605c419053078ca616d2455c16711551a0e37f8682a60b48f430952a984ee4aa2981c5f503354c0637f8256a5ff06ec51152fd8bea0aac0cd52fb8ba64be601f8698a5ef1b8412652f5882a01d2979d0ff21f14bc62fa92ef80a60682976c63903a14bae0298070a5d320743f38658a5cf0c140e987e506594b962fc819a955f2abc46552e380b20662970c6370cb54b7e01e8074a5a317d496852dd80a6067296dc05303314b6602992d78bea0672184d0fb25710c1e1838308a5ab288494e52d38fc2094a968c19d003a16d2967c197058d4b3602592b2a59716740f252c980a64b1e2fc819ca58b0a640c752c38096064a960c3f10c294afe31d81d0a57b1ad495dc5e50c294ae6026822925654ade0298026a56b090c3e552b38bd20642958c6ab14394abe33385b4a54b193495252ad8dae1a92955c0870d4d4aa613e8142a54f0a1c0a151d78a12475a952c5f90d514a8e44a8824a5431aac352529f8bf243b294ec03302ed4a6e2948586a53314bc3ba5297837607046a25295805a4162949c05f00b211c2948c64703d64412947c5c525164a3685c865aa47f17942df923f251700cc82c5289810208140e8415f82be04ea943c3d30902118a942c34102811196345848708c9287632086788233014408c91748d3b14842b0872714390f7e34e83df08dd4a0e04d808ca503103c2e88041079949fe0b09196a4fb14442408572a4af144492b527b8a220952776c0410ba2103c1e54ee99dda3a9435d8ee8a4f3037c26e4f379e6e) (ReplayFast.packedGroup 6 0x4ffe0809442942b149c3dc8a1491a7144424c86c711a628649ff549181de0b6408953f186aa09223d8c783067e1ec2847c51107a6423a9f7c72b0b9a1dba50fd3ef143e4fc475a486990d20ad2983c4c5098e15042a19306a91f17441e6548d886e0fac1db4e8ba9123b04180830f1d15522e07c852d2765522618083051d19521e04094858c72074aa36d0b921f14926207946c86130c2482c4e0d9c1a3a949248e149c1b3834a41c217045239d2706ce0f0422383297bc1f525ed52060528db8a8ff3aa470b80a31b8d51f600b800f00e151ee35892e0a8f31abc97054778dfe05aaa3ac5c9006e4162a39c1a520b12096412883128e3064400281d0a8df0b4487e520f85a2483aa36c5d10c5d432e28c90caa8d70d249314f7b886a132c1d98f7b1a1d480e3de9202a8d3038c0a15467817a032aa32c1a703723cd2a31d461233e12f2a30c52b0a4e12f2217c42f08e92b5611c823d15a9006600c801f013d517e35a86bb20a9517621f928ea4d3144c934526ba4d602d2a2dd45b1f7e1acc7db545b8d6e1ad482154598ace10a425293baa8af16e42f383f10d721852a2ac12700e1514e04381e4a8a3013c039800f013d139e27384eb07ed4c2e141930a9417055c2b180e51415513e0d592c48e9f146c16f874ea89b06ec945420f809a083c0c8544b8ad21e0c1a087b0a64b0d4499248718ada1534438532d893a4cb2a03c49b280d51261ae88daa88f05648cb54458aba058c2c3544382b2053aa0bc2ab0331477e01585b9087e2e061f783b696c70c543534b6196c62d8424e8b80a1fb0d6487e428da3be0a329b8c54f0aed4da6284941684bf1d0412f4b958a262e52223c44726d119463289370a21b0b6488643f98a320fe28c4c56923110f9e07783e686270b6418951d58a1a4752472c16911c9488e2aa92228e4f10ac32944db8e4e136a6a9c78f1aa546162799184a88317e410453d9a7b222a2a1fc67108b150f633884af08ad0cf619e91cc9d373a6c12a543b8c1a15c2715c3af075611626d7cdaf015a38aaa1cc2cf06f150de50c93b897a3153c2a58bd08f0f01a43c354358a422ae29e2c62708392f2e2848bca91df01bc477478785aa045234dc7870d364f12a19c51527714f1621484a5278a43c2a18cff107de3fe2a15c623285550be0508d82a7ef0b749fb542d845e02daa15c61f0b692d3e9dc9067169d421616f9084a85310b404654278cee08028f0c4c523c1477e8ef8288a84b03745534bcb8e222f2a5b1c49b093e2d8aa11c6090d81508622c8455085212eaa0fc66d095e1142913c173244d507633b87b2a837127c12a54198efa153c9dc87998c661e62a0bc54b09a1505626484c704c1504e25786f489bb159c55343c387861372902c8a11a62448453c508d893601ac84650858a2618249ff84991142481484254118d0a1b0aa07c0c722a94e8e2b193a2a25b0b84896540d8ace19d410185df08b14d3e072934ea81701b41fb5409885212848d9540780d602da85dc429094a115a1efc3df217550062a28457095e1514a008142a17716d421190baa6fb0d4c9be527d8c3e1072847c481211e49f2a02c6090ae144a63059128a807175c41b53fda7fa3afaa00c4590f2b01143ca527b90be286493d53ff893209529fecea906e63b329fdc32d056e23029fcc857104946d68da885ea7ef08b41bc53f59dea1b129f9c1ad25994fc61b683711d314fbe50f8ec0a7db05cc0b8831aa7d70f4c23c83f4a7d31f3c75f539d91d228649e542b980b60ae2269c48f09a547d628691f487e71c4c1f945378aaa14da5a0cb41273a2d2a8d4d1a908a52bce1198af2a7cf458c87d9144a7cb0c8c0a053e38aa64f863898886a7bf08cc05b53dd8ace4f4a902c0c724094f6e1a7813aa7b321841bb53d7847e0dda9eac559096216129e9c33902814f462e590f8a79f157419c813ea79b3b7c9168ee288c311e423053cb8a264ee2883c553220d4f2611c837aa78f0cf40a053c589f2151a9e1c553110d444e192877d22261e5a9e0c5290b094efe24d927aa11f423c45053bd8ace05029ddc67108ad4ee62a78574a417153c289920aa30f139c8c343f3891e0fca9dbc23915310fce2a883b30c120fca9d3c427274d207e2ae8161103d4ed66f18d55014238d29d9c74322794ec61198239145d4ebe3bb8c0299b71f5466d53ad8bae0f1a28bc56927590fce28b83f2a75b0d040a1539f87b2129c29291e30832176c9cf87b2a7570d4c3d848898a4a129c2c143f389a2222430d887911c60fca84bd0970e9d4ea618f84338ca210ca9d3c47f08c54d1619c9344a74b15749d1c3390e0d1fae24b82370fd51c1e072814289a7154430484d30e0e186c27488e3217d4e860638142a68b15740a151e3894e0f6429291e326894e7e2eb85cd08314e761d98b4e95e708fc579539b90ba0de29ccc58108414e5e337915aa72b1ce4169874e84774e54574823b145d4e56116823515114e4e29f8142a7231c4c3cb538f8a8211d29c6c5a10b5218aa9b1c59b26c541062d985af075e41029c5c5a10b5218a29c4c41f0dbe106a2d5c5a30b5618aa9c3c4750dae11c29c2c713179919fe0f5867ea347011c8d1538380d6345a9c0c23715dd4dfe20a8630a4ef49dc145537d81ca4dee2b18142a6f31d0c3a0906ca6ef06640cd805d04254dd6072813aa6e7)))) (q (q (q (ReplayFast.packedGroup 6 0x4e6c08a5093958a2a844dd817f15851c8e56387230eff215455447238e4604040ac93ff029a0d5c8498a9d046647b41f1855b137601ac39a8ac30f7a480ca288d168e472854562464b8e461dfa291c063233d037e2b180df21d2148c0aa91950c9547f607a9282a3db2ab455ad2430a4a48142ae91fd264e161455a8aa9047e1aac54e92ad049247b47525243a32e2b0a902c55d068a498a8f6c68b158545be0348d44a10f146484350758e7e14125c0c56520e91fee2a9916e805f00bc5c0446780d60f4c04c8485016e1fec23351819ad634f41118cf0a2df142c26a516da95234ba8a7c0450791449e07790caa22b055409e50fd8a2a1e1e0778786a1ef055c92150d3a5c60542868c495238542fe21d928ea12b031c9074ebb9b2e483a5d5c5cd0d9219ea551c5e50c2a22c4864821d115525e64498692911b225430a476780721d9a08ec051023a01c2443c0bd2601207e2f391ec8fb7133c01a87db118d1ff602091ba8f6313fc3b64753850e04ea341cef31dd61d2475f453387c601ca272c4cf007202f434144c1847250e21e8c66f0f610d8627289ef05be13045df8adf04660d845da81590a66204458f835d23020f441bc453386c22ed40ac8adf046613944f784c1177e15a416f8b4d06b614cc5c887351776480c5d580990ffa29e239ac06b05be1274304837910ba21dc69884e789ce432a299cadf0ad244749938bbb0d4a2eac3458ebb1d4a438476a436189ca27bc2608bbf06d60d849df9067172245a45d744e58982531c5df44c189ca13045d744e58a6613943a989ee8a67055427289ee898313944f7850d0e2613045da9067113e2284401889727864e545a69495163d130627289ef0f1614a406e881f0982192a272c78b0e8e0dac16f851b0e6a2ebc38985530a662d349e1888d11f223dc5da817d10c6225c1eb84d1230e13945c883ef05751cd61b5888702b204143c5874706d61cd41eb90ad0aae2e443e684ab0dde01ac551916f163e04040a68adf28a208cc683473586d6221a299cb710a6627bc39a8159110f2ed41b093ca8e6b14cc4f7851b05be4ccc4088baf163e1c4c39c906b21ee23a40638a19279e4f2c5da453386720554a4a881f102e2c7c5da8baf0e720b4c9ce91f486c322846988361018e14ca1b0c8a11a6221dc44b8b7105be1cd45d783610ac62e44035849b219645b48c34735914234c429980c716e222a4430889705be29e411c912106f613b419191f5028615a45df453396e20b7c85f810e86c30394450889716e20b7c86883610e22176c835874f163e1cd427485630a3e130c4548861113e200c44e887f12f625e40809095276644540a98bab012a12242318533084a151c2118781169a221c5df488d977a2dc4833854b05be144c44680c7074642fe0348a78911b228444b8bbd16e20b7c44684ed240942561ab94d906f122368fa8bbf0f2f15a41a9814289832d345df879709822ed23cbc2cd064a154c3be906710a2227c1ac8803163e1e5c177871317791306166888d13de425458f82ef177a1c4c26093c2a12b143c87e885d1a62483c063855d02b204fc1a78ab2911b0b3417c82ed177a2c7c286871321fa42549ca44c191f621841ba8ade87af1494a2387cd28dd0f4642e8d3105be03bc1e8852521962e421e8c0ef0e722174698889710b20b7c1a08baf0a1a13043c1855b224e4e54300871118061ef45dd90bf17224e7c5d5856d229e0f5c44680c700c60f449cc90d2a21b03bc88654d984662b7aa6bd149079144e60b09138a37f46fc0bd5175a2ea04f2a6ad1510a0941fe400886106f202dc166806320fd0dde1198376a4f749ec1bc54d3829a534600e8023013d313663b8c75052e3132a67cc790f1e320aa66c73f058d1dfe3bf825aa997159433b87b0a2af1c4c8ab5119a232043aa1ac72d286953262ac84a308a549ae11c80b68aef49ac2bb54c782aa437aa62c3b31f49530e0aa8874a983058486f50cf81ca433a9cdcd3127354f2616d93c8a97f14ac88a546b8ace51aa8d2c5650cee4692a5ec52b084152ee23686a4a78f159c9e354b9a4a605025c0c5bd170152de0048005052e05aca5ac595032551c62f4863b043a51c2855d0c921b242ac2c982b4a50705540a651ed83224a8c3094f7f9b3e41441f7903a9a833dfc1f78d40a337173433c512fa0463de410e8f508f7703dc8cd43a3a25e15d21a3c3470f764a0c3b783a30caa47b2010c01b0042027a990c09307ca0742917c5510a1a195c38991ff245e031c9904db99b72028468354b3a6262522863d0c701252b261878219053e2b22414c367105152c62f885f321160f342908630833f18b4315873f033d41a6a589069201e1ab480854b1a026406435c901ca95f3fa478d81a51ea14d7e9af9052a95b3ffc3c78ffaa9570d8c1b28260a95306f40d88ef8a94f47041db54a58aca19dc8ad48b7909222da961c125294543ee01692c321f64162a51c03d26b552862e2928aa93f0844349549d8aba498a98bc14f02a2038c98b8141010e494aa4dc36302ae0e7aa1bd43711f14c9633787b726490dd6192835b06e907f60ff828303f952660ac8810904f1cfc41347b98a4e1ee4a37549780be0672a37c55d02b2161a8dac54f0a2a46d4a374235846a0d6c1bb51398a5244e243ac0f501ba0be443a549586ce4502a49c3692281) (ReplayFast.packedGroup 6 0x497a46dc09502a11ef60e281bf1a351186288846110fe4cd219ec8db23e60cf43de89a2925f008c00e892e8f7b0d344a3854f0f7a25ec86f891112824344496493b8a56107a498c233120f0d744db433da1be244446d801d0046152446d89070a2a25f4244815704aa2284698893b067a24c249dc0c71282483c4ae492f86c6027c0a8490791b64f1c49848db869a251a3dfc06924d51ef6011801d0a93027c888434d8a920d344d047a18e2625fa39ac9070e262432243c98b0e26268a231c9830e26266a1ebc71312d50dfe4ce860912d90d361bf83d705fe25f42628023003a21540ab90df08c60d3404f814d09ee4cac8208567134625044c9891112f6262c39c82d908f61c4c905434d87ae0d343df802302ae21542d782ff03ca00942d982612665118e1eb82ff098a1574980904086ff0f5c011801d013e16bc2d4869f02ae25f40a8837f133a02643458e1487af0f5c9448159090e264a1ebc9410e6a26742a4895d08c61ef4243835905a6220442e8d31132614942ae815928de437c8f083d712221e8428d9094910308fc1bc44e385a60de2243c7350f7a118c4ae897d090e144c24482551152267411f84e2890f24443de895d05be1cd44ce895d0f7a144c4be848704aa22a4430893706b6236a39ac7bd08c625744be8881125e144c244825511521cd4271492f922225f44ae84630f7a220449785130912095444f880305fe13144d190410a9e4f842b1898a925f0b7c28983ab075e15a4a0f8361173e22a4430893706b64372440c88108c615844c9488188c649fc4c94735847224b22b0c3ab002a0eb400e852509664f0a271c0f5228205540a68357012a41fa240c0e50ac20eac39884e288c725b439a84630f7a15244be888109024e2c25d87d326da2672440c735132521ce25d91a88e6b118c4ae87350f7b15244d04735933a0564944923312da2504488823f06b21cd2231c95d125e24ec2ae82ff0b5e16cc23187bd0f1247822abc55d07560ebc2ab44638aba0eac1d784630aaf12c4229446388c64a6c48844638a3215742a4897d02b24a24a3785890aae13dc23b814d012a118c4ba88731309118e1e9888108c6109c4bd488185be22046989127128124ee497895d0a9225a40ac928912760b4c2ae815905fe131482087bd1d7e47b48ca931c925f25b44979327250e25f2481c91b12054a1e2888b9f113a21fc9438099126d4c9e4ae85491b220d844ba4d91a64e24c2588c0e5162124be6c88971264e24ba939c55f24e536462a4897d086a11e425a898f002a16a42d0801d0c5e249403a860f00da36429e1c07108354e7e389894ca733147499553278ace0eac1d7943ea6330264a16491b80d601a448d507d8a1241f22a4c97d0a924c649939398a73b3b04a448eaea737137c4bf539992ba24444c984df131612242a588551282470c49652638ad2498a99ac89d173d4cce7668e93060a3aca86fc0f521bd4c9e0af9326a1bf008c00e90dea64f15244ae53198a921f1e3e3895ca55b1f0c4ce45498a9224441b582ff2632524a944c10129a5423e26f898292c308fc4ce45498b660bfc2d789610f161e24192897d23c215242ae85630ace264c4c5897b236a250485c852b264e25b4988885123560424847496187560eb44d192890a1e1ee44c99067114222a46988861255a26743db89612666189c295841f2172018c4a080ef05a20452999c569075e13142a3896d0ad2041400a801d00d601cc4988d9906aa19bc25a940105354ab6956932786b624da956c23f06f20b6c49652898756262c34e89a2a217264c4a0810122154a0e0508d7a90e701ac439510b8e7e442a919c15d240b03d4a6948e3a3ea1c4c47188032785455e2899156a217149c99a50df813e4a0a85cc73f02024cd25e5c5430a092b9e31b85c50cb242e494a469795de0d6c5aa469596ee1a2c56c45938d2a164c34b4a838cd62a0a43ac73f0fa5202e0f392f88cdb18e4944417f82ae05fa1a3c0a31c9105fe1b28acd068e05fc2a7837f0cda2bd457b849f10ea271c8e18a3482ff05fc577437f82fe2bbc1a3854f0a260dfc1b28acd093e15cc88588a086ff19b457a4347941619b457a817f15de2b9c57c849f0a120d1c8eb88a11a622bdc1b28acd2466437c0639491138d0d1e0bf8aef093e475c17b87291146233c1a3417f82fe14948618af9141619b457a880b0efa2f2c1bf8365159a2b9c56f850d0aa61c4c32b879311ee442e44b9129146905fe0bf8ada979751ac54e417f82fe0dfe3e38af682ff05fc1bf89c682ff0d94566866d02fe2bd2514c0a319bd19b6902866c90e70f4c1d9842727d621cc23149bd937a269c0358a28937b01a403689bc8cdb055c336480b86c62b3a336c15f0cd90386070910a8cdb0d14956866d15de271c1b28acd15f22bdc50591dd15cd19b69568aef2466031c3df8365159a2bdc4e3851305b203bc089880b1a62186c450905f15be282c3368bcb15cd4ab69568aee97972f2c14d52ad90ea282c5738a3506ca2b344e380ef00d20b5489b48af82ce17a44574f0382da05cc785816d1e360c147815125a5c60532849c2d128911c8e5638723224a0564a6091ed0f7a1ee48495125958e4ab48928aa90ab64c061a69262a24b05648f68a9d06ba08cc892924381de490a892d12513754ab63918aa0a48701ac28c82d121d3)) (q (ReplayFast.packedGroup 6 0x212440388130fc2432400181a502ea0594171800706460c24638810b052630d40c9832305ca1d246358c7323960e2c0fc82010dc2092a085c2e302ca0694001816b1036204c86487e11032201c0c38c670076001c0ba83090992131c3fb810b18be098417f8c71056e0c9c196836b06e61e3c62e8c7318da1b94125430982ea0694001816b102643243f0881b0fee061c633803b05c6059440c8807000e042c62f83230a7647920c9c36b06e631740a48c27009a0c24122819318de08042f186cf1561042ea5b8093087210fc6348c6d064614ec0a0810b03f231741b991ca82170e1c373824a820f14ec9d0400798c630d403183a710da2f9426384bf099204dc619833b062209bc1308c71052607b4267843901a2033c083810b000e064c8a285ed0bd613bc43c83f70ecd0cee62f94b7017a1f8c0268149184d0b8e19b8002830f207444a8003034a05d4608833b030e0cdc26384c3250231ac2f3859518d20b8c1f186150c2e1ae43a3874918e631b463887a510850b8e2a084c30a760b8a2cacc630a86130c29d8409079246b42258c7118da08043d9878f158d061e608833b103a22540d284c3030e16545f792810812458463591ad079a112c2f38c710b36167463687490c261aac35686a118dd165613680028b1704dc61a433b8006010419bcbef04db0284613818d829230d20c3cc11034a31a40c68041030d06366348c11103a22542a084c30a76063463585e704da0f8c171d1a9079109b630a86170d561afc35c86b30e9231746398c6d18de31c43d385d503ea23520c6c4c32502061e0578bee82d706940b54003834a000c410881502d74a74608400398ca0a640d284c300061f84409816b228a064c635858b28e600ec0168c6725022fba0b5c1a509860004025947322022fbc2e58c6b2502319a001cc6505320694001818f041a31749098c34800748946318c6503be31bc14c84fb059a13f40c382c9034a2f942a18541097e14ec2c585950bce17b42f58c6b04da317c0b587f50006001c05f80bd28e6063440c820d06b6212462e82e505c61b5428d87dd0c360cdc1c88944866f130c584910727e22c32136c5e718d631940ef8c6f053213ec16684fd030e0b240d284c709920984136826f06620cec19b8c3318e22eaca3a8c6d103621b4918818d041a317436a8248a463130c0258bef2502319c608843f03d9484e9128c63072231940ef8c6f053213ec16684fd030e0b240d284c70992063c0c980072462317c130833724260922918cc65053213ec16684fd030e0b24128835b161d4896632829909f60b3427e8187059206942a184c709920c8c18f826118be0c041288253000e52d2910c39b18e5484e36c8c72a42313c42a352058bd24ae49fc8692a407179401681c107e249028dec3f1247d46560c1828aa2f343fc5b8515f8dde12f265ec43f197944ce2cd859d0d4143d621d8cc0971b126c24f8b8c8a17142c87a51278ace46a25c5c497093e2e2a885d10b1bfe40d421d9038a217442c82384391c0d442e21b843f1c0543fe1b08bbca1ef159c22b458f8d4208242c750df8bd243ea86ed0ff03a50cae31d821d0655434631d821d01020cae966832b03a10c5e18b85468f3309542a78798a12b01ac6c7508d867a12ac2ae915e9b0f01ac6c34d138c12344a4b0c09502a524d64b08951046e24d283fd21321f141f62dc85e5119645e430a50738db648a2820c031019d3cfe28c908c9ce708dc7394d33807634ca77ec51b292113962e384e49def15348684eeb86c643da19ac33529353ba62e1948c93f345a44fc4ee78a9a41f21ddc5cb07751fbe0f787ee8ac349fc2b04bab8c822eaa3ddc1550f751d9e2e387668ab7156c9014433811610ca748d13306790a8607782a09d0314fca0044d38a1a134a739c099268d1fae04c87ea9c2b131482048e58c722392706c0e524210eee01d83ba9b971cf42fa929884bf1e1412f4d8d8ace158c41b4d338b9648c40bd4d1b8b8a41625cfcf0f036a3bda500cef11dde1ab477543c38abe0f0a4dbd1bd1f8d26164c289b720e607140e18d32936f26146968f2d038e3cfa4c2c985136e06b40d78d66936f26146a281b51f2126160d581b30362353a4becd6f034e3c4a4a2c54709fa053a49cd2651402125c4f4492f810e054242dcedf087e3b6a3e3c5c525291e8677487a10d621ad477347a19d461ab4750456d9b96377c1148da68a931524740820b1ce5152610882051d21073e105863b060a073a1f3c7a113210e4e82190470d5a41221a6c52528890cf61a6894707260cf44c94393804600742a487c721be0e4c3a3885b09ee05641f3855d28de4cac3e69221018e268c4a089110e720b648ff898a87cf24bc4be839321be216c0ac84f70f8e15b49ea8747075616cc2d0801d0aba51bc2b0932b0f922524399894d120a255449c931322ea1c4c1f38d8c925f216c0ac84f70b520074497946f0aba161437786d729a206847068936925f0e4c3e3836b12fa05643a385af0b521a7c3e68efd1de1216e0ac94d287af0f5c4b147c7875e13142ad896e87270cf44c981590f8e0cf44d08393125e442c4d1920512220b44077855d23c21de49f2823f06f6216c42e88031a62432c4b688a512f61554912492f8a4e4ab4a3747c793421f1c19e894f02ae0cf41a6892f128925d628a9093108e) (ReplayFast.packedGroup 6 0x4bec141859b0bb231ac3b98c630f6631b43a4878f05ce2a52010c003187e02141438c7104de00fc0b685430a82131426184c90a7607c40f9808d18c61ecc63680270f1e014c0108c4b18da30446308003187e150427d84fd0a76319c22c843f04e20b1c62f8297163902160018c3f0a760214619826f18c2000c61f84c309f613c497c92fb217a166c2ee8c6b18ce31c43b984cf0e922a14173c1b325ba312a137c003187e09fc638827d186609bc97c90bd0bb209dc1328c6718da318c62f878f09c909be0018c3f020f09f4067c53b010b07c40a14021a346436c20484568007150c0018c610042041c63580cf186609e4092803d04ce317c190808525864bac6138c4b035201348b1881321924514149829f18ca0e041b44085819e30cc0018c6104f202140ba81f8830f1b8c33c40cf986a033c01b810718d616fc010800318c2049c0c3839500ee0f8c1378c4b0352179c0bb881d112a0c2430a426f8042000c63084fd25b60aac0a94187800631840c38c71010a05d4137420f8bce083a067c18718e202140018c6102ea033c61a826f000631840108127009e041c278839528fa01dc04f879b049509be13d81f883d30104a014187806e041c63585bf21f2204c86481e918ce09bc625810718d6179c0d480cf184e013495c820f032231bc62e8225030e3192067c0210082033a137c02100820c42131c5bf0352179c30a41e9806e041c63585bf21f2206c4368819100e00842678262820f00840018c6109864a04633803b0b9607a4619810704f631c426790f9103621b43d482638ece0f8c03b810501a107a601084c32502319c2e5803b00063184092807707c6105487c8c69103621b41db84391821033e0018c61019e4d6a0b5c3e300ed00865f7826318d200840548c2680432fbc0b581e918ba1c6c62581a704de00b40bb881d0fce206c436826318d2150c2a084c7098a130c27c824b0dc21b546368c6f08de194c2e28ee928f20084a158c67086a272a137c1e905ce3172131c1e918ba000c630826302d607a462e86ed049505ae0f48c5d02d62fbc0168085000631840ba8c6b0b7e07040bb881d112a09bc1f183f118d23044050833b184e31b4100838d05d20e1c2f185e721da312a1c3c61318e61d1c37787d285d31aac35684bb08da31ba137cc6b17de00b40e08177103a22542df81e918ba05ac0018c6105d231a41378c6f0bca185430b86ab0e8e31cc1cb87d285d32fbc0578c1084df07a462e800318c213f436d826f21c2054a137c1e918ba1b6c0b58085000631840ba84f909e211b491484bb083e112c100838d049505ae1378bef18ba0ba40b5433784224fca137cbef00063184137833704950ba61748c728677130c1f183ef18ce112c9d643378a7613c41ca83970b0d09be01686ab04de31b42e2833718d607040bb881d112a31cc36c86ef18de31a42f292c0866f14ec27886eb0dda160a0c6c5ef03190ba62c08c34810b0ba412280848623000c630805328aa30d2174c08505cf000c1318c6084df14ec27886e523cd098e1ca8c34849b14ec0a140cf824e30d2042c00318c23174126808504f631c2042cc5d010a09341a98ac6810b1724126800318c209bc067826304f206ec0d181b918be30cc6358c4b17de1bfc01b80bd25e243e41498084819f17240018c6102f2204c40c87e1100e09e46198037019e098c62f40cf98c209e46198c73071e2aa405e888728ee519c06791b50e262afc0ac8c3484df000c6308c730ed209ba126c24d04df4bfc635424d849a312c0d18a22849b318c0018c61144606e45f792f1055631941b782eb1551063626384c50b9a4742003c0b11821000e0018c5d036e001c0ba81f91445000e126800318de31cc36c824a800731cc342800309f2150423a826f031a001c631854318ca0c7c1b68b3d05ce0d7c56c400398e6000c5f781bd14fe28d4346868b15260ba43758c6a86131aac125400398e6001c0018c4b25ba17d463581bf02ea29fc51a868b15261b941008a2285d32fbc0169101103a22542df8007059a05d426184fd09e2184c30a874907c60fc41f78c7118d2319c37791b90f2a112c6198131040204244dc42e78006312c2a084f908ea11bc38d86ef18d616fc0df8179103221241728747186a16043e942c5a4e230d2137c39b186909369108c34800f0b3427d84fd09e23044019800717de06f41268c6b22022064424858b186604c408480a1184e30d40a48c65058a09bc63887730e920ba4173835d13890b1663282cd09f613f462f82c5052a275a126c00717de30440018c4b03eb1c6c0508c26800f000c6258053000e06fc96b8c6a800f001c0018c4b259230440b78541098614ec61a8391026e30cc0fa8c6b0bea4a0497b930718ce116463685cf087e0c2453741f58006312c00392c918de00cc26185bf2202179440c881d100e22540fa8c6d0d5a0c443098a5905be03420fac1f5049a1b9463943118066440440e88950fce17942df84c30d5a18dc30a86130cb60f8c3a48435076631c48dc8c66800f001c61a4309899e31c2171cc5d03d330440568bee800f001c62e419387de29aa003cc110146309c1a791cb06e2052463240038006130c00385cb0b7e319c6359281066e30420c3c1e918e5001e0038c1082d702cc634410b8daa092a003c16b030e319c01d881b1032))) (q (q (ReplayFast.packedGroup 6 0x15ca1c7d2451b310d9611580b3014e36ba1a1c59b22e50bae00f839c81f7288c00fc34305d603ec1cf8365003d0a5606393da803f03ec14a82431526290c00f85891dca156424b8a78852b03ec1218a9314862a3424f8ee5003f0bac07d8ebf146a0d0c1cf824306c6007c77882951d0a4b8c4668e1704463a4a14acef1187a08a410e8e171d26052c0f581e728a628042ce85a50b5a18b431592770eae0ffa00fc5a725ca52ec7428e17052e086c7598e932956007c5b140fb852a03ec1c4834329720e3a194c49f23b2418214ac0fb06520a5417f838f90aa0e32194c1e701f60e241a182eb04863ad47358dbd253a204c864832921a6054473c829903be2cb451d8ecb29763b12194c3431b7a079c735929d103a1f9c40c884903d63b242e282eb1d6a29cc1c4824306d60a4c54982e50e8e1f043c583291d96163c3269065125e0792194c6370d5a1abc32f8ec71d8a10fc31884071d850a560f382eb06d60a5473492d51b750a560f381eb01f629cc1a1824306520a5409d43298712370c6da85c502f220641c782930532434c6db429594a2079c0f580fb14e60e24175824306d61d4c83287e9253a206415b838f065229bc14a82990f1e39dc13a8e828fd3399c14c8a428ea70e2440890d2871f0dac42482b705ca0ca43c587c081f729cc1c4834304860dac76080fb05fe0e3c0f581e71da639b44e58dbe871f0bfc76081051d1a0c6c12c8dbf071e343496d8e7b0ea64d6c708821b0fd11d4e01e813a871f020405080af1c223b3c97194bb1cf60cac76a40fb871236fc1c48a7f1da60d0c760836b01f6080474680810ea63b5c3c7838f027503ee1b5824306860e24539810514fe3b4c1758eb71d82079c73685c5294200cc83f88190f16212454286a703ca3b542d687c105ca0a4c52580fb04c11f0608287c0950b51f40438e11014234321c7ced31d8208047468271071e0ca43f2948494ff0e24175834314e6090c0f981eb1cda36fc94e80331032206c42482b70fee04ec1c48e8d01023adc760810506d60c9c1978093071e1e2c21a80c5215e098414982e50f831d1c3e087ca9477125c24f849d147a28fc4528a3a94970a4c75782971cf64c0c4668ed1071e1ab45254a7382be26d2537ced3053239fa535c49f0d8d28e62a794049443084c96e49f793ca29ca3e0c7c1152627dc51a85252186229454c8a8714f2288438984971ce629fc25393cc8f832a4c3e090ad146a2a644fb88a5094e29e47398a7e93ef01dc31889f69073026c44145a78b4e20e2510ca791526195c54c4a038aca50722c7c5f90b1d0e3e9ce8e8b071e0c0c744438d946a29441af8a4285d70e5c1c082eb071a290c76c90d31d0a0a7c75989fb84ce04ea4fbca6d00d6344a4e5ca21294126e612e870e936319dc2b29420928b25140de81c31e0d25167c881b91e1d23562a79223092646c2151c88711560a8a43cc23306ba4d02150cd310542031c77e485ba3a6151a42bc653214e0b6c16789d29087121453d47f58ad2456a198c36306620e7a1fac51910ee34c48c983f48fbb013c236871c8fb71ab497047a98b8600d41db47a78d5a45ea38ec087013d1a3674f8d11015a3702329c6531356429c4d846538ca628e416c8a5e8ca70b448538a408c6707cc85e45ed8b7e070482c45eb8fe642dc46e45cf8c7608740e845958102069c19545918e3a1c3a2c5c5210799160e2af913489cb174c315439b90b637021c8c9fb13ee14242878a02871f3a2c756438ba00a3f4c1878f78870f05b42ef90db276616d219dcac91d090c46319879284d709ac65e8cc686131714a36865a85d30d7457a42e785fe4262171c40922c10b166668cd50e923282142c6b10c6e10fc32d4283850606ec0dc8c0685072fac0e38c4484ef1e3c667426f8a82130c29d91a321b6101c22b420f835e083a136c20d289d09ae21c90f483ef17942dd81c50e9216420fac5c921f107c60588cac832718ec06786b50bca20c442b8690826306c419541078f1e2fea067c20b257d001e08f8c388007130c0018c3f020e033c00392fb250207dc1428277050609ac6338c1118da31c46308c3318be171c3ed4021807e5152003c1070042317461a81371866001c6338c6b000630fc26184fb09e20a1413b8c7118c21dcc26781c50e922a12003c4c3000630fc86d80cf081231a4010800718b9041e0018c3f019e00fc608802118ba093461a811f26b6028c61340cf80420b8a042c1ab052e28e2010c021000630fc08380848043000c61f808503e631b40f88c63182200845f785430a7604c463887b30f1e064c067827118be0c84527830104da3192067c003187e033c042419398c200845f78c110362072462581f518d504c60018c3f010a07c429d92a6810b000c61f853b010a0a1c1428142810b00846388085000630fc0218c7117de13e427d84f1217a09f434c8c6718c2174c6358773083e1d240e48192810b000c61f853b010a318413b8142810b008461984fd09e20b34098802117de04240018c3f098642f463384cf135a06c40e48c4b238e31aa010c003187e150426184fb0a7613c41378c6118220084619808525f24bec85e85d90bba31ac3b98c6708b231b46388749099e10fc5d64085800630fc06780218042013c162402184de31840018c3f0a8613ec29d84f1010a0a1c638802125f2) (ReplayFast.packedGroup 6 0xfc03b807500aa013c23a853d0282047c0a14ead9bf251740df8fe900ee3a5e093812502753a3657481b909362e425d5c68f1bf206e42b784bd202a2ba45c6468f9bf235ec5d5868f20421b9c4f1468f8d5635ec0dc856f015e405437686db20461a3c22e84b48d1f18dc80d85e51af63a3480683ed1e361fa43e3868f10253a3631b85e523be2194347c8930d1d3a0e040807d1d063de2735c0af1af52eae6bd8df9037215bc25e89e295d310ec21c90210ffa4032534c43b087e40544e1c4092019165681185951ea123966bd8f1b0fd2069c2e690b31ea1091681187dd1c9108ee14c9144837308ec94d855d1d1a439c03b8d7b11ca09147cf81b914450916735824491cb08ec94d855d15d23a3487380771af6239474b8f9e8c5f3a5c6bd41b9996e06e40d681c3038e3c6c7a88fe920364c0c2fa85d3055e0ac431785271755239694d855d21ce01dc6bd86ab11ca1b9c36786e103e64054811901b1bf23c6c3f491bc91cb4a6c2ae90e700ee1aac17f9021138629a47bc88e51af63c6c3f481a7037a3d447f4930325fa2312534cd7b03ce1fa46fc86ed13c702bc80a49c3a0424a6c2ae90e700ee35ec35582ff13863de410088e587da37e4472900c938740842ae90e703ce3c6c6fc81430b8a1f1c40d881d10da1f9c4e1901b23be40349d2914e9387408437686d513c640548859479204508b611689c300ee29a46bd4e8d9d1a3e7c94d8ead00ee35ec75781c7035a070c80d8f511fd218c417793029d5f4a6c6da8ead00ee35ec4de8ecd046e058c52e422d86d608b2756c52528dd3a5e0568df894d308fc5344e8d8aba092c0b181409cff37e4058901493f7204c2cb92d293c717445ec814284772ba411d885506ce52544f183e31cfe2b4c52d8aa9045e27ec7cf4e7fa92a278c1f1836710aa4ec47cf824513f70a4c17f8259118a3f4c18e81eb03ce408478d8df92726171401990f91026206c3f0886d04a61ea437f900d0eee409219ac3e3096908ee11d8ae91cfe0d8c0ab83351dd6090c4fd917c9cff2e0c73f94c3196e278c29593771d1939fe73f8155207d3a366038f509d074a447244e7988da4222574ce8d15d1278e4f180771af601a473c4ae995d23a0c34b8bc69d073a0c42a8b82978f40140a48ecc95d33a5c57791fd1c922ba403b8d7b014237e2574ce4901322f1c72484a915d2405203cc52b00f1278e03b89af13c635ea74bc23b1d1b05647664e8b8c9e514a741ce831d1508ee7418b830476092c7cf4e8b86d23a048024e89978e1a2c5774e8382ae3b32740cb5516520d7c5774e7f90ae39ee17e8fe89cf301ac53349e380da278a73bce4915d302946fc4a89a7022a245744e73a5923d42736c6510a8d0b0e38982c29cd7058c766443d8ca210f21f2c3e5019d389632787888a3301ac28c88771a623892734c1ad1e012a2611b822f1511399e035806914a538968b590868f8b090c3e247518e720b4c3a84e119a8e02847124dbf8ce2504a6dcd1bb04052ae68698f46939f2ae41f6488185a622024e6c9cd0766273a269c2df09a528c61198a309b6b08fc1198af49a271ce41699096845b08b456a4d0d80d601b44da4ced8d5a41f2667c6711d0132f62f4949e9897069c87d435186a2312a639c34f28d11f6e2dc87da90af0dac42b4c71836a515a2f6c02d0bd91ea621f87a893731e144dc4c6f80b2505a636c5bf289931ae2cd94b098d34fb498b4aa387c63dea514c1b515451e9e2f287a684f733b46dc80a714510386875827b01c1319e57c835b16b9117e22f822924090f0e0518cf881cf039c1e14c659f46028c72648a784b2229a537c3ad075e29ba631cfe51ede088c71d4c6180d2342262fc26704f20c6a08ac06905b60452081c73d19ee108c0814b198e7e0bbc3b948efa236445a246c48d11dd2b7656e8b19031229c2446c471067915662ac888c98bb07640eb85b5004e1d0c9674c4b8e5e4652622c73d0e762a0a61fcbab059130d65b18b0306b62b32619c239046628d25b1c35d16c5309e38891129823062479d437786ba0dda58bc49509122c5a603cb29151a06245774bef89ee140c3b6479b8c4e14ac3cd4beb83122f9663b93771e592f265d582c68b231e0c39d825d0b212eb625190f097571414109949696c70d645674ac986a248aa443c675255d21e680283711fd12166955814c907f049c76645bb842643b2232c09908c9062e119851b05be0d74077873924860de443c909710b2217442088971a620a9499e920f0f0e062c2dd883f110d223625893ba907f223441f4abf87b61aa2558cde31b6602ac701446f950a11ba54acbc1179d2a162a2831c8f5f14f42a287ae9103144c4404a0186b60dda4c5ca0123f526264c58989004d29fe0568e9689830d740c482cf0982216442f88411432445c2ba4a738ba617743b94a6f88ea0cf2525d12109da44b2440d41b108e220251dc0af1b0516262ae81590b11280611f93d893972864a194849835234b20aecbc90d162be2096c52902ba03d409643bba37e0eea3f4cd7b1e36070480d47c19ede086c71d43a38a2a0e8a3d8c73924d11d5e27984f50bfd1d4e3c18320841b08347ac82071e550836102820d1ef91bee1d683af08de0cf22d3c64d0d51163e27987b083c3078434c450b8aa2142a1ffc6f70bde1bea15fc2bf05661c3c968439f8a26)) (q (ReplayFast.packedGroup 6 0x1b34383901b0b7a09147bc808101262a6c3f983e310464b247a8820f1c9211b48c591230975091631783e5204637e41228f9e87cb04640c885d90c5e00fc02a8df90896403401a8f9f086a08b47578f78845b02041f280928323046402a8df9089640340c887f3216e14420c8c1912046046402a8df90896403401a862f1f3e10d405180931c9202043ee8f788323046402a8f1b1bf2112c80680350c5e3e7c21a8191203606ec35a8c6d1a66206c40a83e30fee20d405180931c9202047668f790292191c8028215048221e488281270ce208b20c8c11900aa3c6c6fc844b201a00d47cf84350a22204c40d90c90fee028c0498e49000a3b340a49005042a1c6c7a881a3256504667cf8e7f2042046480d85b91f3e1aec3178055086a37e40c8902325923d440d785e70cda3de4122c7dd068d064681080550c5e091408c8df90d1e3e7c80d86bb086a18dc2f287db1176432486c88930d223d440d78211041e51c465e81911c923de422e80490e391a4601f93508d1f18bc7cf868f138518b645d83d591261a4208cc24502da18bc02a85d325f607fc08c85ef0e0e193422a83ab250249242da871f286a148467b827d0ee10466122862f0ba600fc02a8cb707aa1bdc22a9281081e18b43188c6b023250d21eacf9f1bf218bc122803f082a0f52383c4150e0d09167cf82451cfd19b631c820523f22092122d0211f3e3c6c02a84351bf2080c01982451ea225e480d86bb037631b4947881b0c6e18e43fb90231ef2024c03d90b0848b00cc7cf85c50c5e015421a81a31a36204c40e90d90fce19b41224979a5b218ba122c0a328f609147bc46a3a0f21a8a0eec31703b920fe1f58d328b2701dc03a80531ea206cc2c947078da63ab233ec0590e39164e41f8fe8800316fc2f38263116222cc86488150322000482c42b185564012105c2b10a0906e624a8b8c83271ab495d40559bf201540c9900d0416175c2c98409202a06e45558ae883733c6c0c9900d0b263bb480d8df900aa102480a820b03d2158c02081b915d216fc6fc80331d0619f43f990b720b206fc0d48fe91ea2014ca2a81408cfb125404945939af637e433e8193201a164c023820b0bae07cc34c45939bf235ec105867d1e3637e42c98d7a87ef0284724420b8326403402a83e31bf24084105840d081201047768a69202a406c35c85b907ee468c57485df10163de40728595810218e4731865b006243521fbd01b2042405435c8df91e360af47a88cb7014a392487692e326b603e410942bd8352098c91e94a0841740840c9900d1bf2015410585df008e363438391a2826b079c0438134841735ec33e8f1b1af60f8c0dc856f1cd64054203901b0fd20284724907320461ab491f419380aa0fdc15e89791bf23e7c34790211d1a105480d81b90ade3adc7bc8081014639242ca90230416064a75bc5d9007e3abe0f786989d1b39fc7cf468f87c629a42e187a910da02c454d80a3118640540408e490d1e3de24bcc2bd07ee25e48108bab8bb22aae0f992f892f30af41fb805507c637e45348979202a105480d87a910da230c2e181b90ade2a6c3ed807d204641cc72449798f5221b446185c3153651e4040807d20463de472481e722e10af61fb8df900aa0f8c0dc856f1e36172c4bc9021057a3e7c0589015082a406c63681bb103a225405192bd1c92408c2cac6cd24510af66fc805507ee25e48108e831e36172c1f181b90ade32dc54d8439202a1b9c20a8413203616547bc8aab20462eac65b804f057a06fc0d48fe91ea243b40cc82af04250af631d8cb702f6204c86490d928e207447a8822121da4b8c80282bd04252eae81185cb1bf200d472492f3079d2aae83992c91c923d440d490ab0cff204c0bd459583d6165433f4a9b806a3a324bccf1b0b9600d41f191c10f511a3e20a87dd20361f6c81143f79bf235ec1fb867d815a3e7a1fbcdf9196e0fdc34781f30bb225e4373934b0cfa15a455b468f87ee35ec6fc803500aa0f8c810843f0f5221bc3fc868e92f3278c6bd468f837215bc05080931c9202bc04090151d9a3de48398149180a079c81190051ea2089c54d43f79af637e402a83e31e360fdc8108593815e164c80a4595a312087a2c9ce83037215bc2c9901b0bda204c86c80a11c9241cc9488ecd20463de40a4863b200a08840e845938dce06e42b785cd252e3de405084b91c9211b438d859487ef3c6c6bd843f1a661fa40d382859ea2028438d8e4880ab37e402a8f9f0d1e0a14806916100824524051918b1c910a1634780551f3e37e41fb828487ab028c1ea8e48850b3abc35582851bf201547cf81b90ade144440988930162405436684b5204611740518e491d9a052480282150b25144678d85cb006a43e2142cdf90d1e01541428f9f07ef0d1c01f83d5809e01d2142ceaf175637e402a868f00c606e478d8203204210fc7cf8aab0a221aac80a85c30ade12d405193bf08ba3924450846d226221dc81186010c6e0a141fb928f11760f5411789789d5f2eac80a81b90ade12f2756c5ef10192eae6fc805515d302c47cf468f80aa18be3178f9e80ab1a3c02a87fd201a1a3c6fc8bab00aa1b9c80a8ae90dc2406c741803507d216f4746d0c7076d01565d586ab0d1e37e40dc856f20423a3480a86ed0db612d480d90230c6e015478d8ead201a0104a6b807680ab) (q (ReplayFast.packedGroup 6 0x235e80080af1bdd22fe3e3923d18e122d61f184bc84371ac410d489380a223b243cc0a51c7521be6858dbd015e3b1238bc53f0e2d21a629f91908d3f19242fb869e900b14aca5e8805157d067e02e819e90b70a1c3b748358eea14ac03b4825a21205023f4cc5319360a5c64647c19e923dd410e90128ebb12745c5471f8e3e45b479c471f8e3e069ca548f0c8e3f347c0d28d5e8e0f43543ed46a38d4640241f88d708d470fa41f58d748d330bbc3b746918f823ce2347c491092a299a1cac27d072a04ea2f6c5bf03824c142f6467b893612145d34343a6a60d0c354466d80fa2a6a317c43f153502f67088dd6801702f400545eb8bde08222cac595045e2b522caca3114b90d362ef834c8b27137c8d14583a2a205322bcd15102a514462fb86a8896f43143b3426186321c34130445f880e0f321fbc03f25d50f9607e82c687971e2c32c434d808e137c1e642fb85f633940518cf285f7029c0568daa856b11ac18b9452856302b46fa4285a5360d3403b42478c6e117a122c4f30ed9087e73389aa84370cdc10888d684270f8c25b41e1a006059e0a48ec8824b17942f48f4a8233049c76441178b8a4a343e3405587c60f2a017c17b2015001608c8005024a00bc08c800500aa10d478d811702ce35ec9648f510352406c4d283e3082a103c80a900d03c200ec2e583b71ef221bc3fc824482cf3c6c32086cf00c6069c3f488e51ea217bc38d86a2822f3c6c002802f00aa10d408b8d7b02ce40540f08f791bf200cc0c887f3216e41640bd85bf201a406c20789a483c3001408c92911ced059e002802f0232015421a8cb7089611348068df902ce3de40c8921d02f5059e32086cf03d6087c42d8783226619ea08bc117202a02bc6fc411780c63c6c0028055086a112c8068df90b96045c7bc8191243a4a5208bc0051bf2046494892831c910016017811900aa10d48108117203616e46fc8005048e07846bd92c91ea206cc7f48167202a115435c85df101609f42ca8f7882cf00bc08c81e11af64b247a88005007e091c02a9021022e406c6fc84350db6059c1098e491ef201f410d92ed105e1fdc86080351386164a123c00500aa04640179021022e406c2dc843503c235ec964803f1ea2179c123901508aa1ae42ef880b1ef218e4434865b1c9222fc02788b500ea0f8c30a4247a5923d4436d81671c92084c7bc863910d1084e0f3824683c337e44f18df907ee04640b3802e800b045c80d802f1e3600143f481a91ce5001602a8119005e408408b901b1bf200cc21a94a11026206c86487f70126001403e8e4902ce40540578d7b1d9a4b24027918302923d44a2a9005228a0a647f441678db652ea08bd021005e046402a86d50bde045c7a88df902ce0a144068213023200bc2e981e11ef2020431c85ef0daa20341f184e500aa10d465b802b036243047f487f30fe21d7486290d90f520ad4976900d1c920864845814b20090a1608c802f0daa0a141008246850b046401781ed8bde1b54104416780aa04640178df90bde1b5481081671e36174c40681e11ef207b4109cd7b0e0e103c22a41ed80aa10d401581ed0fe643020f0c1e70c9a07820f6c3e3218a1ea4057900d080e40520b3c055023200bc6fc85ef0daa408421a80332942206c3fb819101263de403e90891c9211b42c1901508aa02bc9408d7a81f7092c1ca80fa822f00bc2f781190daa32dc972819d00be0174899819e805f04640178117024b2eac6bd81f31bf202bc80a86e7048d045e78d8055086a059c80d85bf022e3de40928f51035237e40eec191243a4a2a092c02f204618ec092811900aa10d451181bf1fd237e474181910fe243641e781d11c92088415892e2822f3c6c0b38125005e3c6c80d8055086a045c6fc807b006617ac04941679e36049401781190dc2091a092c02f2046046402a843503d619c46fc8f791d0618ec0c887f30fe242dc86c81d1079e44bc1108e49200a1c6c80d85bf251606fc8708fe8805f408c810811900aa10d4092901b0fb622ec45f90d9218a059c0178d7b03ba3d440f68f790b9e02046fc41ed9016079c2ee85df1446409480681b303da3fa413e8e6283bb00fc65b8c0500a63de41e78e4921da4d6c03a92db01f214b4109402f82ce408c02a84350fb6230c3fb88bf218a22d445d90c9023232dc017900d050a3d440da8c7111564ae480a912f044e3924221844903ce077480242858232015421a8c051ef237e4040802b0125059e0b39022848b37e40c8c0332181059e02a84350fb622fc85b8f1b143637e2092d0212046046402a8435024a174c6fc81671af6202c7bc808125b23d442e7882f0fee024c01880351cc640341439281081e157c875807682cf04646fc902300aa10d401581910ba618dc60281e71ea21a6451190bd02ce17a402181b1201a398c7f483a70b8609fc13290251fa607b437f91e8824b40848118055086a3c6c6fc8033024a06467bc808101261fc486c83cf25da392438d912e824b3c6c02a8119204206446bd8df9006610d496c82451c9201f40528093202a1fcc20a90b700ee5284a5781250af2398a122c04f0e3a502496f807500ee460c376937f05f6092a0c8cf1b0b8a408c6fc8285034e4a5440990c9259a4ae41138bc71c9104667468119032218bc01f80551bf2112c8068035089a3e7c21a83e52046) (ReplayFast.packedGroup 6 0x16ac3d8823d00d236946a48b2706be2baa3d8c9d318d20ccc4e245ab96a636944ec42958692527414a8a99052a51ac1b58bb902ae51ac14a8fd50c160bd45058855059a08f43e587b100d216ac24f849717651ec64ea8a0513fa24e42a587b0852b055c42a8349059a279414a855d027e031c505935723fe2a1a14ac157141651ac4f282f5003e2154166836b13ee0a544f589a506ae0e140bf8237121127ae51f8a7115021ce491749a582ae053c074839106920b34a0d88a11a62495406389a4935328dc52491dd148d0a564d48295135927961a4949d13d651ac505836b19fe4d644f28baf00d2475267fc9eb28d60bd40ab8fd50c1601a411e87cb0b56127c47649eba8d60bd41b589eb10aa51ac17a8a0b1272154c166860b241249a450345ab82ae33fc1c08151029e4d6c27b84fd0a02140c6cc8d9b09724e342d5809b29a933fe7db8fbf26fe35525dcc9e517710a5614a921e854b2ca47408c07054909a61c28268949749b47eb4915812a3692484d2511f450e668308d9714950e0e28a920d21f90cce1178189066509a61348f3486673cc446692e525c63d8c7d082231c4d09a646692e525c63d9c7e282231c69047608e826907064a12134c399023a1e0c19982688733047460183992509058e48a890928ca39a208ec11d02c60ccc8cc493f9f46360c0568dfc924b36846c784cf19fd24564848d27034634e2484cd5528ca3c220adc44b0405047617b885506c60d3c0ab907b02b6245450583391faa16842d98925127e24244c7893707ce1ccc0c4811d00d234da26ac50f09a924865998ef7177d2456166946b02ae41ec074891512420ce44bb8e7f125524860ad890d0671245617b8e8310aa055c83d80e928d60b3450583391d1a245449091dd12513a360348e7f226e2eba705ce070f1e382a741c15b12220ce60ab833306c60ce44d24e7f8a9a12548fb437d8a9e0df489489eb93ca27aa237c3d908dd273e36b92a525264b1a270c271139e138228cc519114139de9fa857497d708bc5f54e21847a3882739c72b052139ae1b393ec9ccf16a42d78e638d421bea728c7d32091392611b8099016d388611b8a2696eb12245ba4c1182e605b41454a9f86be30422a4c549153d38461188ea89ba70d1414393149b971ab47d94dbb8e7a44f26dccd171d5202b46e34da580d208f41944d1f80c60ca268dc49b0a3133761af89da998b0fb46dc4cbd86ce0d148bf4bbd952e2cc477b8bbc98e3031c9a642a39076208c1514c69a46a274a10dc1ad043500060d480008e9722348374479868a1d2a1e9c47907a522f616d88bc832716e40c948c5868a2312147c345051d0a461a2829085170d141454289868a0a2262ec345244d0e1e0b88c5c820713ec08142bf87560e1a150c2bf26050a361a282a081c303841464339867231a2636c0e123412b56095933e87eb069c86f4353846e29aa1a7d2e3033203fc0a9434586a60382191c3f51141038656a812b18e20ce4070834f154903861a280f5064605540704323997a0c8c1a78ac5157a144c3898c6c997b530c1a2c34f068a2aa44dd8515277222a4430832314022a725b3c48916cd31c61a78ac098db2d7c5634bc782e247bc0a94b5f8a9e2d7a24cc06f093218341fc4b5fa86e491a13cc49b092a2d7a070c56301c1087e10f8e6704f121ee6f1887b1f850f4e1d9855107a52e2e6628cd7087e30921e1c3c319d505f66c78ceb087e3672095c12b02fa149ca37487b887e3eb2294c1a91a710f4e1e9887a82fb0d14095929b0a5205f45c54abf814602c47294a3ba05a28ec6fe4467846e1a2c2334ab580d635322a9c553157d1f0e99c92b707c904ae3e1834506a61f34a61812b069e05642ae8ab513c51f0e3e18bc698c3151c27d877293c7278c00e9174978f05642ae834502560d4c19c87cd1c2a465c4f180dd2229278e8ba89e3001a006c02785829617146c16f93e311c623e427691ce94bb2c1416a8a54917b041445e82d516150b0e1618a5c975731f45f880af18252b0e05680b31bf529fe6848a7f1b7504ae1a2812b0a511c8e39c91f484930b6c8b7412d85b63182095c7230f160dac09687cd025a2b0c0ac834f049204ac1a789ba849347b41b5823f00d60922561c12d069e2b0a124c2491a0d139e16f860900d612742734b8d8d961bea096c34f025a1f24554412d825a1f0c5c5c34f15892ba66838e9d07de3a8256ac34f158d04b60ac812d02fb0564391834f067204f44dd82df157a2a9447193e309da23e40be90cb23d904f62ae80e502792afe2aa8bae955702ac0588cdc8e470d3c39149dd815e369a294c34f155109e603689dc826722f4329412d8a5204b413c813294d315740ac944309ee161252ec5532721286e2ae815922961612442cd0d14d920d641a8db1015e394241ac0a901423802351c6a31ba602a46d246a3814202bc71045fb83de42f22c6c64108da2212246c54d09190bc63518a1a855f4b742fd805325ae4b6c178858d1069082e157820a946311fc24a8b729437403c6b983ef200d22361d683af1119278e00b91f0938711ac219496f8ad225ba4d5c569028526960ab813a848b09142ff4979892a2952476c497176919862e9819fa60617d496b805f033d197601f805307ee522c03a458da256372c0d042fb8cba163433040bd85f602f2472d2a32289)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x530c00a801d0a5601cc290806f075604244b1806b093a4e0c6838d0f1a221dac25e812d086a1fac1dd81f31a010426a618015003a14ac03988170e221d843b293831a2e3afc4b281090fb1205ea618015003a14ac039806f068a205c9c18ecd264625944b5849f064a3b944a193c70979205ea61806f068a08fc00a801d0a5601cc27b876b025a205c6838855093a2a8c23c84bd0fd6337c0f981eb1a02341494e921d032121564b28329012a053240bc015003a01cc09689028fd7159c71547cb8dce1b3c37d47c5868a07fa3d8c345207d1e1e09591988eff0d5403741ff83fe01ba3aec33d07560ebca644753926a1cae00f806e8b0f264424a897684032ce459a83b3166d044e100806f868a044c2c3872b158e26ec0aa8817157a1d4c03787d88ea71c4ca618ac48e57044c4dd81552645136e3958a730521044e0898cbd02261dfc26d858714464d0c16d806906f2217442f8d311432043c83388df277e031c55e8ab3249a2ab226dc4db15491ae606383a289b70d6c54e41579d76419a089c1131542161c0ab8ab31dee288a0abc157158a2aa416885870a2a136c56393b9114234c43c38a2289b7161c0778f3f155a136c8e28abc82af2aa42c3851502ae2af483391dd11422b1c698920f0627031c4d541578ac6161c92d8aad0a3e0c4c886925906c1044e55080ef02ae282c55e91c90b0e419c4508d310a2a01bc0894519893614649df462f868a4dd2188c5090a960c422f9c3452475161e56084e18aba04ac0ac814082770d1409d432380d64efc24d8322827b056409e434b84560d2c1b143c382e248021d0cd9b034e3d721c4d45b1f8a414435f904886fb0df47d78fb90d5e3eea1bec37d0d721acc7e0437d9b963ec21b1cf330d6e1af4826434b8d6a1afc82243498b02457a19cc42b08ad0bde13984e085d7075c3a942af8a7a0502134d09d1acd090e2e1862e8373150c2f9878082ff0acc145401f82ae007c1a5932282bf06e40af401f90aa007a0afc75d173612445d8411d85c2461c890406f818e04ea00fc01f0692527200fc06f165201bc599834902ae01bc08e82430f8a2cb4a35815f02fe127c2a791431146233c4548801113e200c5668b1f160608dc32b877d0d8e1e4c300871109be3f543b7837d003e0e2446d8da482ff0d8c0a8891505d5057ea6189d680df05fc5ee81571faa0d2408e82430f8a51ac0af817f13262f5c5778bb50672195c5aa8269151a2f5c5da849715de041416a82f700d206241c482af00de2e72157c52b055e3cf47a08d2d097210049f78679143a4d6c217439d9e8a4b6c6b7426982ae0d2408e82eb21a60e820afc15f02ff51ac134817f12422a62134c17f0486530c508417f84d214540ab8fd50692047412187c528d6137c9dc88a11152228c6988801119e43f4175801f02fe29e4549837d892a08dc32b88f51d3e0d4c751860126c6500ca31806325de520c3d842f785aa08c40c48f8f28c22f92134c349023a090c0ab87c5298651ac26f854f13fe244449c89ef138e2834284833924c2195c66e82370fd6276c44f88a313ea1df440188cf0f260d4c47a87110c021a143b78269003e0e24869818905ed09a638894c31faa26d430089c7046e244448781892876279c29583d90ee62fac41c85030392160c892826885d70474175406f85aa01bc0c480771a5a233497292e323010cc60e28d9a85b34ed416bc3c3014e02b46d942a59e8a34e40de8f008487282c121415f82be281a121c24317b6090c0af8b290692055c16b8a0717ba03bc16c9207179a47d4470884105490b5e08e8363134a0cc2121c2431662057c1c8824317a2283c2ba88a11a6243f454b424385ae2ccc16b824314860b842c342d7848651ac14a815702be0e441a4811d0aea242445083570519090e0af89d702be2844a35815702be0e441a4811d06fa090c1ce817f136a0b5c0c4822f17d63cb427b912486fb04741b587cb12720df498f4909823a24244d2d2b50739242608e931f1d7e0b5c00f437d86fa007a188c6570622497a21ec43d03c91ec624f91ea8b5716ac28081528b57220c2bc42af855e2fdc9bb43a185aa2a7a1cbc52b1b750e160d28d268703127c9b843339e463fe40de8d9a85ef3cec7a98ab91eae06fc3c78efb03e63d5208ec11d0692498a17acf8b060a3d9a14ac54d0a962eba142d34914f1047617b811c84d34d6c694411d823a2a6408e834928d6215417a8381293a2f7208ec85506920bd4505811d14862a5c134949d151909a64da91dd150d047608e8349052a090ca3582f5072e0e14199826910aa01a45948acd0f920a148ed4269823a0d2414a824328d60bd41cb838502ae16ac42a826902fe0e822d5c35706be0e861d087c915dd0cce42a8332870b215450582cd06660e145988587a796228444b8d31224213b48fa8b24870b0e145de433393ae161c4e3826983120ccc11782688b0f0d7c4e3439790aa0bd45058157072e15743e48587050a04fc27b827d029a4b8c0b18a50872f276c2d5839716a916ae4d48a4c872f0e5c57f8ef716910e5e5818385a3ba3bdc5d743819242284214ac2f70692527414a8a9705ea0a54a35838126b228245ea8ef7176d0e0617a8295070a055c1cb83811c2205fa1cbc15702a202545078da517b50e160ab8fd505ea0a5442a811d070a0e5c0a8809526b6) (ReplayFast.packedGroup 6 0xad419483a5075a01ac1b58d9b06aa267a1d6c01f067a008c2ae888901da025c1eb896886d70ad41d280eb06521274035836a874b007c011929b01da025c39a890a86d70ad419e8023003e4a6c00a801d0aba222403980eb025603b42d785a11b3235ec251878f0cf2367215ac023003e168404b85b301da1ccc0ac8ef281d70cf401184ab0b12007e011833d003e03ac2558b8c81d7007c01185a101da16bc3ae8678803f007c1b580ed012e1f34011806f067a12ac37d86d90da20cf401184ab126e007c11985a11d22478c09580ed012e0ebc26285a9003a157489c815914d2278c09f8e1529320c5c0d081fb04fa215c4c289031a89007e076801f0e56255200fc72b003e025c9cf8952803f008c00f80eb0aae0ad21bfc67100dd03ae00f80eb056b1cac4a540eb80460cf42d783ad0b521a845d6401f8b4210d400f8023012e0cf439580eb271a478a075c09712a625344a483f312a1007e011801f0f92257200fc0eb067a008c25584350b66025c2d080ed0e660eac2d7903d209610dc82b8681003e52ca075c561004703ac011897a804b05543d84023804608b439580ed012e1f3c24380eb012e03b42d985a10e660cf41d5903d004a412c2549310804b12541d240238b5e16a435080ed1346025c076872b074a134c11687d50b4203ac2d786790b661ccc00a80250046007449a898907561c4c81e905712f629bc04a86fb08ee10fc2bb422d812e2682075cd910fd6195421a8097002a0ebc2b380eb235208b415a83e7132d0ad62d980970b4203b439985a90c521cac3ea837f20a508b623b85a10b52025c314872b01da1f541d284d3067a0eac2d784c506520d141f3851306aa0f5c80d90371c0a00d42b985711146233ca118685045a29bc7c382b5205e0dbc9cf895489a703b42a5854f130d0f9e1d2809701da1cac4a98bd112d208fca1d8928874b025c076872b09a6263c1f385b30b421ccc3ea83a501d618c46ad905289a736441d24463a8b201ba1d2c09701da1cac4bf898f07ce253c2d985a10e6625c41d289370466134c23187cf067a0eac81e84370766412c254896489a7025c076872b0b66168439984d30f963f1a269c0970f9d118e04b80ed0e5616cc2d087330f9e415a1d2c971012e263c07683e713221cac2d985a10e6616bc4c686790faa33f21aac0ed0c120f5a194c0ed012e118c4cb40ed80de03b40378355003e15a419e8507074a05642ad813f018e0ca4a63899d012e26844b68097002a0094011801d21fe24442698988865316842d480970c52252c4a894c70651141ea6391f300de007c49b895d012e26844a380970722264c1ad82950aea24b4454886127ed12667b38fc504423e8a1ddc34526450e9619e911d094e399a194c015003a01cc04b83ab12a625344a489050c120ecc6c341099aa20fbc7d440978212264c846809682130e9439580970652042419e83af075a25b44ae806b0936495c454880107764e1c04a93df126d0eee04b832912da126c084806b2986005400e8073067a0eac6c78d99094a137c98843a5812e0e94a618015003a0ca403981090756268c34e87b7262242544b643a5867a0eac5c089a286530cf41d5879a86274c940374097812e0426a61891081db19dc3f5409789c2025a05ac3e91b01025e39580b5131a03b449a809681db125424d897301d6259a04bc0b5211e02d44c691d71152218405a872b12a2025c49b890721722cb205ac0ed0a1e264c24f941b1146233c08486550ea602d436180eb0d0a29bc04a891b0651042639587eb126a02d64c980ed0a1e506c45488010a96127ca6183ab002a007418986851cee180405a80b7012a22340389462816b264c24f80ed0a1e152c18986851cee1804084941b1152200404b806f0756018c035919f28c6257c4468657012a25ac05a856906aa10fca078142862704244c980ed0a1e506c4548801093e01bc53780951b4a02d448f8657087e24ac8aa8355062504264c980ed0a1e506c45188cf093e0eac53586c30c021a1437d8a6f28c6025468f40eda7361cac07680eb09be253411f83ba81db042407684df175d04261d58015004a008c00e869d131103b607684df130d03b628a941b1146233c4548801093e025c39583ab0cae137c4a6823f14d61b0c300868514de025405b8523077503ae19e83ab075e159c90a40978a561484283872b0e8e0e9408488ff12a2253c4a68b611292152c468806b114222a443b8d3110021e642b383450286031c8718d1b0746044424c83b501d603bc07682e5108a24dc3eb809726591e66295872b1292530c00a801d00e614841d5946126263612084d4c3002a007429580730a420eac084898d1306259c24d806b0f32518485489728f3314ac08489670a42260c4c6854b00d6159c1a28143018e0e8c16d89268ecb0c9450041098a56148428384f700de0eac11f810907761d944b2849f20ce22a44518861119e1f642b387eb1362478432a896b0ef21b0c3cc8685064a29bc4a18149126e209c48389408fb316bc2d494611cc51d96290852b047e0eeca618015003a01cc035849d0eca51846cc87610ed611e23b2c7eb0caa264c24e806b047e0cf41d783ad20ce0ca44518095119e504423a43bb867a0ebc1d6896312fe01ac24e90610652228c04a88cf08ea223434284bd0d8619543f54109847e)) (q (ReplayFast.packedGroup 6 0x7cc3d9827103ce0c84001827d116e0f8c48188e1110d240e27c84f10832107c126872b00a649c48488c3c91c313ec278877311c223fc1218c23182a305c60f88bd060a1d245ac48ff89f613f416384f10ee6330c64e8c8f18aa32fc3c782970e922cba470c4fb09e21dcc6558cb5193632bc60c8c53087e1d240d98a74910f093413e8ca104e2325462c829709f613f4163828709e21dcc1628ccd110e290246dc23d14c109361a2824c91a322f421f88cd99861e3c65548bd98321e3c61142438102090a0a1c345028522de17284ad095e05b42a084c709f213ec27e853b09e21cac22c855f068a121c8e680dd04fa0a1c13888bd083e1dcc1fb88b6917b13ec27e85f50c4222de16387d50266329a172c5410a76114a0fbc74903ee22dc172488d9e263ca43a48f228f7b07243de488b829e24bc2114889912601c2443cca10366316242bcfe303663d3242ad0171aee07247f14847a6a200fc089422d845a07e2422c6ed0dbe080a413c47b2275205e0e08c488d37145475d943287bf44d434d83de8fd70b4487744e3a796211c27147d9a2320de2122c73d0489155e60885568eff122c724475388ee1d4a39dc0a90e7508ee0d9823a8ab71dfc2ad433f80764f42037c33f00dd0a6e1a2829a82c305843d8451d8a3a07e23ebc43322ed1f2629f83208ca708e40348d548ab302743cc41338266215c2ac86528f870c0c7b0457f86060c147c44559917a277a28ec6e5022512c61bf845482571f0c292851d096204ac3e4857f08c615641bf91cd08561154022948f079a1bc43e5c59b0d511f2609582af0ab11f0e0ac93d48f6f06a49f347038e06454a3aecc5918b61e3c62942778a8615043ae8277195d1eae6bd8da10f1e36723cdc04f00451bee37d879b1b4602c4707479b815652021b2c37d030a0d9439d8cee8e6b02743c0437d86fa1cd23ccc0e301ae009a334c25905f90f7e214866907bd1e0606b80e30045094686c87e104a2094c004859703a50d963a9836503091d7666685468ea70d94555470d8a261d24997925e89331c343c4420d841a12623a7c5ff08fd06de0db8d4e8e7702ac0528ce086fb02a41be47359b5e02cc4ee433b86763a4a390c9450e420704782444d889a2a3a390c1c712891bee74f8dc10146384a290c6a10a422d82350c495092e2f5a290c5210d42502424f8b6a8d431a845ba452197ae2da4a0486a081cf130c29080e709a51a8624f848b16e51a762818329029d1a062dc85e7036a18521bec3651b5e02846ec43638b8643ca12ac6c71dea09521a5c37d06961aec1b146778bfe0daa33ac7ab26d105061a281408ce70d142b4872920ed19c639d873d07ae0e143d942eb868a0012037c2eb00dd0f0e1e1806e8cdf50f4037466ba43601ba333cdd300dd056e0ad806e8ccb331403746639b7e01ba318d39700dd0f461e8806e870f0e1c0374629959201ba251c4a300dd121e243806e86a30d4403745598ab201ba304d22b00dd16d6639806e88ff11fc03745b3999e01ba2d7d1a500dd16aea65806e83fb07f403745a9a81a01ba1f3c3e700dd16867ea806e8b1348640374385870a01ba2c3c66700dd160e332806e83e707cc0374181830201ba19fc33f00dd07be0f7806e83cf079c03741eb83d601ba0ecc1d900dd15e6331806e8407080c03745778cea01ba2b9c67300dd15c6335806e8307060c03741f983f201ba0ebc1d700dd1586501806e8abf19dc037455ba84e01ba271c35d09c5155e240877289cb17d427245239fc61d2480b41b989e6140427f8bc8802b00540dc43c3802a0f0a283c0150b5513b600a925c89cf00545e344d7802a1f0a1f2c01507c9134e00a94d4898b00542c144ab802a15e21c3c015070d128e00a8c44890f00544434103802a040a240c01519ed11fe00a8a82884700548a843f3802a50aa1efc01507bd0f9e00a937881fb005407e43d7802a1e021d7c0150e41034e00a80d2875b005426b40d9802a03621d5c01508450e9600a9082870b0054836436b802a16d2013c015004d0cce199836b037e07046b7436b91163c4a1aac0150a0a53540a2808c86773b6419d8eb2868300548a8814e854b0a944be81b107090cf61a0833d08fe12245d843418916125c24f8ba6867b2f0c24a8ba886531cfc1b442b58cde01ba09fc341027d08b63738112826f04dc0fdd36f00dd06f60fd806e827f1e0c98440eda94a01ba075c55d0256056409f40db812a1efa039c53f2471008e00a817123dd007669a8f43037a3bfa00ac01d045a00541d5872b004601cc4bb895524f24cac2b19399121a147c4c8858705be417c4b58f3f114213b444b88771a624d3c3a74073802a4e644c98015075649e40398910812f0c945af407380e608b400a93cb11522004430932b0a3e13dc11682df126e08cc1bc835702a60254a03896c80e7153c00a932b0a3e0eac93c872b045a252448280db1231008e395822d002a4e646c887530fd6195404b802312aa253c51c89508047364400a932b273249cc28f802300e5025e6c8872b002a4cac9cc92730a3e2524011896a80e7364400a932b0a3e4e642af9273045a24344b58991210a266a011c22d00464f2c4c94023845a228443b8d3112da2444273899c803f1cac3e7401d8902005619e8023003e4a6c00a801d0aba222403985a10b5203ac04b862901da) (ReplayFast.packedGroup 6 0x13ec27e82c7000a326c6468c53052e28f458282db01ba2732046c08121821fc43fc90d90fce52141b183050f1e325a042c28700c6031c27d84fd058e130c00290db183632ac6478cc318aa327447f878f052e1cac30080c1162610ec3f640078a764aa2002c005068a041c0034005810a1e2c00380470986468c0b684c709f613f4278872b068a0234002844b0bf60dfc2438003030e103c085828704e21dcc0e681f1058e07f20e6c4c900a617e4013942926b614ec08f93c10faa32dc6658c87194e0dcc2904187800e00142fd80030986468c0b684c7090e112c046834509f213c4210818d0bea473427d84fd04e20b1c1954005800e0d1439580850f16130c8d185df0a8213ec29d84f104de115c33784ad02160a1c3b987d5039a061c002410b800e0d14085408d800e1cac26191a30a8214ec04641cd898e130c3998cda830f1e3c66b40bf8a760502042c345010a001c2618287017d042e26180be810b001c04281078986468c13e91cc810b001c04284c304e202fe8e691a2810b130c00391a3017e0dfc2a185610e56021457988db0b2902fe26180072346150c2b0872b010a150427d853b09e209bc22b866f0ee6102425687d5181a02b46124085800e021426191a30a861cac2b080bf18ee31e463a8c8103de041a05fc4c32346150c2b084fb09e218cc0f38cb1192a09bc00183210ee60b141828b58810b1cac29d8655000e130c8d18541010a0236337824a810b1cac2a1853b0f66130c00391a30a8213ec2788c8704de115c3378773095a1f52003c8b7068a093413e82870e56042c0428007017e023463d94cf018210fc609410780060c841828b3b149e0cb41678251109503065b78a7705b603744f6408d916e0d14126827d050e042c0428007017e195429d808d018207140e181ab04ee1d742fa92dd019f041c60540c1811a0214003872b049a0a1c1a288b70182234452a40c1811a0f8c45b8345049a09f4143810b010a001c05f837306e232ac61c8ca90b86234445e8a9b00fa0524616408d916e0d14126827d050e042c0428007017e1cac06083731956306421f808c818319545b78a61038a070c0608c1b197e2ffc20a826a818310dc21f8c1d183e10545f440bf8e56326c63b8c9d194a1e3c60b843f16de023611c8a76810b042c1268271050e09f41a283e302da150c26384bf0a761e2c3d9838503de178c0018169010a326c63b8c9d194a2f9c6458c17074e171c37f8305010200d4196884f109620ec86288d9115a4364128825707721c5431f863d039a02fc06084cd0e72223c1038205113502162a1824d04e20d14143853b0f6605b4263838504fa021427d84fd058e1cac046862103f9023639584fb09e21dcc0fe40858a8609341a282870a761ecc0b684c7070a13e427885f51061001e085872b049a09c4143827d068a130c27d84fd010a0b1c003800303de32c466a8c8119420dcc046913f261a07140e18ccd25b23022046c10b000e000c0f78c81049a09f4650834519620dcc1438cd509f613f41388085058e1cac261944119a6023498681c509ca3332046c10b000e000c0f78c81049a09f4650834519620dcc138808509f613f4163872b050e13c43b986210e364b746178c09042e070c513400789f613f4126827d04e2021416382930216060c1438345116e0f8c0b6808d000e326c6528ca119161bfc18288e104a6063441e8ca3105a073a046cc8318f631e463a8c810dfe171c182825104a6304c432883d010200d41db882d0872074c6438c7d0c6a061a003c24d04e20d1427d84fd04fa02141638287008613e427880cf011a107c00383f6811b072c27d84fd058e150426485f521da023426b8886819f13ec149872b0086130c2788373019e325c4488773192607149864891839613ec27e82c70a8213242fa90ed011a135c45740cf86e60c141288890810b02140678002810b042c395824d04e209f41a281ef196232046508c9506e6240c0428c58920713e4278930325b6107a470c4f909e2107c0299271186d033e0b688b7049a09f414382710216033c27c84f1260620c2457cbf3014e30aa443cbfb014e30b2418c41f01ba0fda067c3450e5613ec27880cf0ee607c40fec0dd026507c627d84f10ee6150c0e583210986326c63b8ca5193e322c6288305035e291c52787131499033e0e581fd0e560634195841503e2305c63b8c9d194a322c6288ca301020e9c2e386ff0c7622bc41880ce83e30d140f8888711c2240c60748878a860d140e5832118ea313418288869207150c1a281cb06420dcc4708c4f18aa315c1828439166d23861b982050356289a0f8cc7903e23062195c3451206238463c8c1918a62fec1958cb29207305c63b8c5117ee328c195c081035a0caa470c72b1206238460a49038a860d140e58321060a240c1b98c4d110d240e5228afb189a0a5c0e18bec91c331d40568bf2910f28dc57d82db01ba2722085c1830e560934138828704fa0d1445b83e302da150c27d84fd0a76079c0f9800306421ecc443810b058e090c6588ca1192a308462c8305052e2bf451b826b03621054604410b8bea042c983424391c232ac1218c1891c313ec27e82c711c2240c3c78907048630544828c0e920f323c62a8905860a0a5c58049039986090c61148e1982e090c64e4887849a0a1c2a1853b068a))) (q (q (ReplayFast.packedGroup 6 0xd140118d77005e0ac47cd4023868a00bc0ff8345005e3e6c0168df500463d3405d80fb068a013c0664023868a00b46fa803f005e3e6c658805307ee4d4429680a31c8e008c0798a2081770d146fa802f1f3602ec07dc0a31c8d02ee1a2802f005a02ec86488331f3608447f1803f00161a1402780fb20060dc412092f5097d03ee1a2816681770d147cd85e91fc6002c13692b92006059c723400b868a002c72380bb1bea02940179010819b008476440bb868a002c7238f9b00cb028c6fa400b868a03346bb800b035a3e6a005c345005a03346bb800b0e363d340d88fe301760d141ca400b868a03346bb802d1bea00ac80b8855036a3d346028c6f04ca3ddc8018fd106363dac0b4863b010209f411081d512663984032800b105503361a2802d196203ec1a28df5005a03340bb81e71eee0204808803f26b6013c03a8f4d0b9e20bc3fb811310ae405c207900b006a10e40494177868a04a68088df501623e6a066c3451bea00b401f935b009e01d42968cb1082a100480b80cd1f3607140d78fe31e9a082c97140cd868a00b465881e71eee020406680fba1da197497140cd868a00b40f38f77009e00fc03a84092016105480b83e31e9a215c2e7827f258620ac80f84b71cc100b61a2802d040500de1a285e90bca17d2017c72b0c6900b61a28633068a17ec78b8685202200b46bb804f005e03ec08c92c3019a398480b9069006e16fc2f29101103a225430a83e307d201d4020900a82330d141014113868a046207dc3451e2e03ec7cd81bb034617d207dc3451e2e32c4066901703523d3487692e3032a17f415582a9041604a408980770cfa11bca2940cd868a1cac05dc1c7049500be1a285fb1e2e3f8c01781bf034a17d2017c3451fc63c5c0178e61006e02ec07d83450bf61c6c7a681df1e2d02ee1a280d51e2e00bc73080370bf600b46bb804f20221a1480b90690b7e17948808819103a0a4440388950c2a0f8c1f4900b0082176c1e6918d0046132c08280bb019903561a28112805f0d142fd802d1aee013c78b803d02ee405c06a881300ea103c01740d5868a05dc80b802d1aee00f42fd804f03c2008c01e85fb01aa4d6a0f0c34521b243242fd8f770e3651c47a64177868a404478b86010b7e179435981e1103a225430986150a4605dc80f41e1868a05e478b4177868a0f8c1f48795201503ee1a281771e2d00b61a285fb1e2e018c016863d0e3603ec7a68fe30e3e05dc1a28f170bf6077e40990c903be078231ec34520221a1480b90690b7e480a07dc3450c7a3e6c2fd8f170e363d340d38345038e03ea31ec345016640422fdc63d0bf518fe395824a8c7b0d1410186338e5618ca31ac3450c674244810460987c61e522fdc3451c8e37d405290108bf303948d141c78dd640820d6c345035a071c2facf4d0e36405a1dac4fb076907f634781fd093629c2103c345040d171e3c78f28820f041c2e343638e420d8a2e3cf370b8e212468e45c783822e7a2d8cd691ac610fc67145a387de3e1a2b0cb2b234514861f18bd889cb078ca0144d789ae414482786b11f7d135ea2f8fc30d5a1aec7e242538b4616c433c8252899b1b9c37288e6898f26e41b540b5816a35fc81383ef205502d605a8d7d07e240a205ac3eb016912fe7cd90170d6a4072243c0330e0d120e61a89e0886f145474d43b589f2131c33b436d94622da2083cf37037e041a1b1cd6724ea34721a4c69717050cae0d38d6a859700d42e1843f21ad0b162b3845884f30d146fc427781fa0b2a137c6090abe21a202fc6430f11017602f805d20ea4dda135c0dd18b9094e0b68171037909469d485468487192c1c24217910a343403489e6840f15a43d942018f3a1e220feca67092a29920f8ce17014a371a0e9d3930639073e7f088791bd1073629594bd09fe4614140876c83933c543778f1a83671bb4377876e830f09e498741319e463c040da8d26821725e452d41078366072468c40cf868a37a2046c34501ca4732042c3451ef1001e1a28f9e80071cac261800521b6000c0f9824b0986150429d8459175e001c3778b8a800f09ac60d8c21086e3072001c1f3000609c41264003868a021400381e70005001e6588c95000e328461084c3000a436c66085410a7611642a184f903960c14190872b04020db466b8cb918760d240a4826b08e2331c59f8b4507d2120c66686eb168d02162a0853b0986001486d84590a8602146028003068a0c8412682870f66033c0408107108e0232083c6391956323c46692e6811b0a1c3958c050006001c01a843f011a326c5fd80c1196a001c0028713196e041c2fa86eb1019041e27d84f10ee632bc1f78b8e819f130c00290db020d02161a28085049a150429d84c3000a436c22c854303ce000c19082870f66033c083cc1b1832305445e83051681033e2a181e70642000c27d84fd000e0b1c2a0853b0986001486d84590f66033c0838cab120e3272083c4fb09fa0b1c01a843f011a1fa458e40cf8a86079c19084c3000a436c00380030a761ecc121808111a21d74067802b119a023408381311935041e015853b03ce000c00283ef07d6023413b8cad19661bb47564085849a150429d84c3000a436c22c8543068a0a1c3d98007068a021414384c3000a436c2a1872b03ce000c1908243076a0ecc083808d182a22f41828b4a820f) (ReplayFast.packedGroup 6 0x24863958b06923f1cac5b9491b8e562dfa48cc72b161124563958b7892231cac5bd47d58e561f52487c72b16f924363958b6e92171cac52c49098e56297a483c72b14c124163958a6292071cac4f048ff8e5629123e6c72b0f991f4639587d08fa71cac3e948f78e562562479c72b144d23863958ad091b71cac56948d98e562b2a402c72b170d1e563958ad88c531cac5c2440b8e562e0a1a1c72b16790bf63958b70839b0d0c205837f00ea035487b80bb0ca205540e6872b06fe1c5c15d813305fa008ca568628839b189c0e6462986fe1c5c15d80d505360a2c18a825d069e0fcc0838a98881701d402280e507990d0e1a1879500e90d0e1bf8629077a0f042b3807508c6115c2a0842d08161bc440283428817102c31383fd0e06134a314c7170c51235e12e820291a338d40528fb6919b09e405781c681fb1cfc12c82ef01fa2f222c5c52b0b1522fe261800521b51f3e39587d10f9e1b4445f84f7163122fe39586cb0db21f143e789cf299922f620e8096914b14f42a293aa90931cac3528e508703229404b42bb86ce096418e4235a366025a10bc3951afe0c046ac40df8e562b5a04bc38101be279c15d821717460b7c28a809716862b6c119835b06f2217c50c906726922e640468b90842f0aec06f89e70a2a025c5a18235174a0c9410b93b8846b08d41898ba0842f22a44308a0115b5037e06f8b990a9614242ba889f1006085ca618ba2842f0aec06f8b99012e2d0c9f194c71749025e11a82bb1742138404b821717451fae3f5914c846b08d41c0c4e1173908d611a89e701ba08d44f38155027508d615d8235162a4184454886121262b6a11ac381173a08d45a194952222279c04a8da514d90e0611a9499168508d611a8ba509c22e7415d823f15b60d6ca6389e720c222a4430837905b629b211ac2bb064a2b6c11a885f143213841c08b9c86d31cac1b447bb815a11ba2f9c2df212d0aee3958b64842f20a426f8b9d2986279c5cc8b1505a203bc10b9136812f025c35594c713ce0bfc9988b1503162b6a06cd1fd0f76445404d80d2812f2e745d2809701b22c542718ada81b3212488894950136027415d8b990ac603640a144e38466138a23dc545040d025e45e8b9d172622f404b82bb17320d862b180e502850aee38989e705be50cc45088971a62461c10b82ba812f037c5ca8361292a2e745cc8713012e2d0a1b0cb9d01be2c545cc873905a60554389921f2416031c23d85f306c122f609e88bd05be03ac06388bf243e2e6245fcb9901d6031c8838b150fbe526447b93e3168522f60b089e6916f183424e940a915f1a3c21f84389137354c13248918e560bf2443c3af0edd22163958a2514660c94513436d8e560db424a8b6690f31cac5c444658a7e0502213c42708c921be434930a90cb381c72c80a11b390d166f08ddd0f1e09b2178c34505e108b61a2822c84a70d1412941cf868a073a42bc34527f909461a2825083930d140e4426f868a09ba0e9c34503a521161a2884490ab0d1474b47ab868a1eaa3e4c3450f9120961a288248a3b0d1428e4589868a1622338c3450ce116be1a285ae90970d147434849868a39aa0fdc34503f50abe1a282ae908f0d14479466b868a19aa0adc34502b51f061a287c08ccb0d1433247af868a1eba41ec34511ad1a461a28690817b0d1405e483b868a318a419c34510dd04961a2812490630d14542438b868a0e2a415c3451e0516ce1a285b290470d14a5c480d868a4ca23f6c345272516a61a285a88fd30d1450f47dd868a4fb23d9c34526111e761a2937a8f130d147b8474d868a1d323b6c34524a51d761a290a28e4f0d1485243a5868a0e92390c3451b991c7e1a28df28e370d1465746ff868a37ba34bc3451fbd1a3e1a28d708cf30d146554677868a3912337c345202519761a28f9c8c970d146bc4643868a37da31ec345204518d61a28fe4837b0d140de4633868a3e52316c3451f91184e1a28bfa8bfb0d1465b431f868a0c7a18ec345063917ee1a2900e8beb0d146ba45e9868a3e622ddc3451fcd148e1a28f2e897f0d147cb44b7868a3d22237c3451be110e61a28ce487ef0d146de43d3868a3c521cac3451ae50dc61a28f38868f0d146974321868a3a6218dc3451a150ac61a28fe085530d1475a426d868a375a132c3451a8d092e1a28daa84830d141904203868a0c6a0ffc3451ee907e61a28cf283c30d1471d41df868a3e320eac3451abd07461a28fdc838f0d1480a41bb868a406a0dac3451ea106be1a28fe8835b0d146bd41a389f60b24a0a4177868a3e7c1a38df882d335047c141679d122f5a094c42d0a8d044e16d82cf13a103ee1a28ec481e70d140fc40cd8e4e0daa05dc345277901d61a291cc80cb294c52a8a5907a6295a01fc025026500be1a28ef91e9e3d240178dcc806f0d1478c9013203222fc6bc402f8c6e42fa016c6370bd218b432d4023868a04cc73d402180664402005c34500423e6c00580651c8d002e1a2802300423e6c005901d005a1f74017402d868a00840ff4023868a04a4010c72b068a002c80e824b0db24082005c34500464044005802d196237d405d80b1015e3e6c6bb8ec903ce00dc01f804f004205247bb935b00ea3f8c801863b010214b408d822103a216ec4158f4d10464b1205dc3451bea008c80880a51c8d00be1588d768047)) (q (ReplayFast.packedGroup 6 0x10d401640b38c9616e41328211115e00b2042c3470a4602b4390402f805e00de01b8085097e02bc136408581661eea01bc265072a02c421c402f8db21b9401b812b288e00ba01bc00b006e0f8c0da800b010a02bc39080af0c8602bc38f87a7035612541138a2e810b1aac25b866f0bf616e40c98a29116607fc40a81e70f8e072201bc0850456025c01781b900ea0ac41ca84b70cde20cc090806b137a087c4d7822724f500be07582f1079200bc473815e805f1b6417883ed021a002c07583c90d5600bc01b8125027a06b2075c2f10d56003c02280470296002c06a810b030e1b640178037024a03ac0d6c6ab03fa0e542fd81c90bda2b9c3a3878b003d061e37886a7268a057a085c10b0db2061a085c3e305e2011c0a580d50016011400681430a7a46cc38e810a821b1b94086815f83fa071a0a5c6e5030d042e355814b02be0e5425b866f0bf6064c2dc88b1145243240ff92b90e3a19da042c10b09c202140c386e500161b6417886ab035a0f8c0dc866f0bf604942dc84b7072a0b34419846f014219dc0a4883d0532312c52183d308b60b0417b90da83730f8c0fe849b090a159c85d8a7a835b06b40dac5f50c960e543d3843b087106b60d684b7015e1c820d6c1ad0bf602bc38f41ad80961a0445888b321922054455823b0f8e06ac3e081e707a506ae05480af0dfe20cc0a4824a830f23340d64085821611dc37786e70db606ec0da863d001616e42f381ad0d5602140e485ed18960b4c482408583ce0214868827882bf02a4057824a82970d1c3258395048e07e2086c12b099a4eb2085c6eb035a1bac37688cc817f04642ea896480af04ec02b803d01ba4d6c05f40fd8902007a05fc13b01ba015c01e81fb28fa131202bc057028214ec13d846503f604ec06e827d01c604640799099010e1e0444582bb00b622446dc894f0ed6134a03cc6e30fa1015e53f82cd00f2015c08c4079821a0b34198827b0276038c06b81fb01fa1e040ec80dd08ca0aec099833b062a06e405d84ed017e1e1c1438183235e12041e1807902be12d430e8833130a0dcc085821f1a21043616681b904f60cec0a580fd0356043442c9099015a0fdc6e18dc51b6e0dcc10d410d81fa09ec09d82cd037206ac0e1866b030602ec06e83bb0f0e1f1432a8187151228742a48885134e2894519810d283106e605d827b02760eec02c90ed0f02081207ecd07059a04ec07180bf067609ec1dd878703f606e418d8e7503620cc404383151d2a0a5c521936b01fa007c7544331827603cc1388064863704ec02c81990f020acc03241b982760b3413d83bb037201648768781017608163e2818726c506e609d827b0cd609c474a82871d4e0b3468380e307761e1c0fd82af1cea06e414b81b1148608142a4884b0f9e215c47f42058642021c0f783e51d461a743c7834110f106ae13d8d070636340c0d58211040a34549558d0483730c8473a81b11109057e25e813b01c60394157912702be1a320c3c13b00ae09c40f78065050e038c06e80e5067611943c381fb06fe500c0dc8329235e216c0c3913f08fe025c30e82f114fe0dcc57441b98276015c1388287017e0374072833b04f61e1c0fd83310a6229fc099825b037211fc3a1814b0a090cc609d80e501c60dfca01857900ae09c414383bb0f0e031c0fd83970e1e11fc1f9927d0dc60d0453f87031d52070c19847039212241c4a0915712150e5e27a84ff271101963e493d280af04ec07180bf01ba035c072833b04f60eec0fd80f3010e1e0402c805b00ae426418a93dd05161754032870307ca04cc53f406581e609ec84c8315051617544b286470caa07ec1d784810c3a0e5c2ff84ed130a1a14365885700c91fa68d5892e8683007c42b433b86821f1407980bb0fd20eec3f7813b04e22094407878704f64d8c8d387d106751fa653f87e90f0e04ec07280dd06821f14079837f2346061c4078972830f03cc143885b278a061c10f8478868304ec071827b03f6021c1a0485b8f8a03cc37186df10b525ce3d8813292e3179c0d4923692db1e7c3e842f1883a0bc404b496b8fce41c44b4c6ab0c7d18c62b48c030c621f4a4b3d169012d259608c936501e5258e063814292bf07cc22a495d8aba4f4a4adc1e501a9132626484d292b33834147495785de4ce24aad0ef22990f661ec809692a752fc04b45258a4a025a4a8d0e5012d19662e0878f27f61962331c16722aa2a521a6c16f001a005c02c84aa81cf159c08c87c5010e039c313834d00ea02ec16281490a8221bc21e40e782321f1423180bb029201d40738663069a0b14434930b0ca1039e08c828702921f14043809f00b600340fd86a70c9a1aa4288859b01ce09f4437913f079921ce1bf855f0f9900162b384c30a82001489380bb0b0221ca4a7c2ad0eb622420d5c373035623ca395c271040501963958064830f1cac0c340238e56008a01fc72b007d0d26395834889071cac241494d8e563882060c72b0181042e395810a82671cac09946698e5619a210fc72b043d1a76395869c86531cac194494b8e564fa24a4c72b14b91a5639586948b2b1cac2ca49478e5645e243ac72b10e9250e395930c92831cac52d49398e56256a49bc72b12ad245e3958916926b1cac58749338e562c32497c72b14a924b63958b6c92571cac58249298e562da2493c72b16ed) (q (ReplayFast.packedGroup 6 0x5345818159025904560ab84df06860bb4237849f01da0c4c2328115115111961768515169d0456176834308de12540ab84650a2a08e416d814d10c21eb41bc8115021e0d5c07480c7028609342b38afd0e7e0bbc61f446f8a2a08e416d914d12aa228445483571a62200408a87bf01d2258206dc23905b6126c9df8f3f12aa22a407480da88cb08e416d84f70636126c9df89551152036e1ab880101b6054a096c2db020a1cfc177812d186e224c2d0807088c714f40a1414d868613840a6445b86fe1c5a0abc15706850fde1fb8077012d055e0ab84e116a9055e22d82ed16b62d7416f85690286031c54882ed0a2a043c1d18d310a9a152c4508b4d16a2506c9df855f02ae03b222dc4e116aa2d6c1769433114234c444b836116a21c4c08e8a5088a30a5c4a8432b8656433a21cc525052e161221bc42908090f9e1f3850488430c7c282412b825603b220fc6eb0c7d0bb601289da84d70bb4135441d8dde18fa20dc46301d910668d18e73106d103e07683d3081d105e300872906362c6220ac37f01d90dde1908504829b00940a689da8547060c1df85e0829b05345aa943305ee22a40348861126228920a6c14d16b9055e1de804b08a905365aa8157029a276a0abc377065a213c4ed83130d562d5416880ef0a2a3cfc4b38b5120ce44dc0ab889d11422d6c42088970e72062c15141578a12055a1bbc361082a0ddc1678a4686ef2d5483388a910c20ddc567441596a22d54428835d159d104e42e8d3112c6043a1f9c2db06ba24c40c488ef07e510460aa80ba881f0fb41ec83f6880f0c7c1fb42e98e5223f2124c3d908e50536076849f047e2d8c3f540ed8c5213845eb814d298e283428a8249165a03b45ab835907e62a4a076c14d080e103c076862904922cb417494c7141a13845eb8af5177608cc35087ea881f1ca40a64407829a13845eb87d30c6216ac388840711be2eea203c249165a0534a638407141909260a693310491103618d83d9012d09260a685690492050a204c35702a509265ab80c7029a18fc2ca856909c2092400b84090fa6321c21e80f304e20bd2204c017029a15a431f8595298e283431482ef152601a416d81df18ee1f6421e87c2849305342b485b50c7e1654a638a0d0c5201c420482ef04922a4a204c14d298e283427086290fa6194c549414d97c210240a68155141a103459684e117ae18a4a1988a910c22bd43b28b570fda0aea206c4e117ae18a4a1988a910c224c457a440981ca05340638155141a13845eb8be1286622a4430840916ae2f3c31484e117ae1a6c596882922ae2f7a204c6290eca2bd20a6c0bb0c5e13843e8862917ae0a542048025141a14542ba88a11a6204ec06380e301ae483c5968101029a13b44c083fd1332455c4ca440989c22f5c25c8ee5092a12245d444078c522284454889710c241ac4988af087e70b440778069047243a21a8c097266e0fca151c75105464e52156c2ad0e821d0c608835103d110161ec847081cf0dfc07341f7838a07da201c4930e190f7e25283de85eb0bd400342799c1609e209ac003026906b628481ac8253159c09442018e0a0802200c54d104d092e29d824a87fb1cfc4ab43e387c612ea1fdc3e30a610f1e1f183c6879b0f8c1e643c987c60f2204bc421012d0fde20c809687e7106c04b43f18942025a1f6c4a9012d0fae203809687cb102404b43bd877a025a1e0c3c1012d0f76200809687b70ff404b43d587f6025a1e9c627012d0f2e30f8096877f0efc04b43a18c46025a1cbc621012d0e562018096870b105c04b43738c4a025a1b1c411012d0d1e20780968683105404b433b880a025a19bc413012d0cc620680968657147c04b432187ba025a18fc3db012d0c6e295809685ef50cc28a80ef05a21ed2169c06904721f6210fc21f1b3104c609882bf8742070429442ab8a8a10cc18f41b18c061a2436041a589f24e3a00ec01d034a34940d88f10834b0694195405d80ba067214cc4b3012d0a5e256809684f737f4a178e4c815302a467380a519e902a605480af1b5909b67258dfb014235fa132c50309ee1dcc3d2877484b7120c21b8e8083d30f5c1c2916680ef531c03b8569008202cc0f49169106e1cbc8ad859d28fa256a0f4c1e922d21ff2125c541117e1142123cd4107d20fc469f410d883a025c123824b021a3532125c3e907e2352a123c41d012e3ebc6a783eb1f4d08ee2259402843f410c1f790348437413c6ce83ef207108462538096840b35747c580ad1bcd07fe296809683fb05b42e9861d03f30ebc24084c6836f0d8c3de8945036e348a0cdc315051d05fe0cd82ab02fd02d605a88bc838704045f7889083731ca45f741b59276025a0d6c54b22b106ae7dd83ef1f55061e2af87d0821304247dc415f99f2393c1f78e56829701f4383413d8f32050a092d4311add04367d283ef1f5d042e45f825b26d60afa075c41f012d02ce1f6916923450216309867907de1c6a025c4af012d00be11f894c805b1e0c3e8400b805e1b8c00586d70dde11dc3558119017a021401680eb0bd219741908ad50096089c0a48632809718dc2dc804b016622aa075c04b015a0fdc38f86430b0216e431b8211066e02ce40f88210e8e22641e5801e805b1aac13285f50c9608442dc85e70c6e02cc023802d0cca0f8c95e83d5116100b62dc82110d56) (ReplayFast.packedGroup 6 0xafc0ca816f022a058c11f84770d0a07c40f38087018e0c7443483b1077e0914252867d26b604c454682c9835a14644d64245818e1564331423f88ee05bc08a868503e2031c11f8125063a21a41d883cd07e2012c331412582de04540ec8195018a0c64273879b0576097413a826700b20f0c12283b50c7e00fc2a3804b0886049211fc1e7108a18fa0f8c11903e209c42e9831d0e2e117c434416382a6510c0ca80e501820afc04381eb06fe03b4164823f1f460cfc0b182271e6a0d343cc433f8d0a516c7db849d093e0ffc744839521e1058e0f581ef1e1208ec7d6833f01ae1e04409879b00b243240b18d55259a3cd211fc23f0ab21a52164c0c106fe03b40a99443057e07ac0ca82eb0592378c6fe8e0906de08dca5d88db093e380a164c37f03d6021c2ac80190d4a1e6c7e280ad1b3d0afe0608153029e04e40b78115057e080a0b7c2ff02de17f416482bf071505be17f816f070e3df418282bf1fad0e1e65d82c9810e10f20b7c2ff0592021c0d1816f0879068e04380c509ce099c02c81a308790b2618083031eda0afe13880f301aa0dfc31f419582e605c43ee811507160654102c30306023db20cac17302e21f7408a8a4b071505be64c83011975030610281530182026c04e814f027245049ad813d029e510c8a0816f02da04dc3ee80d5045618fc08a86e71056065437082be832b1f7408a8923122e244c48081950eba0d6c4aa420582a61cd406041a79ff63fe43568ffc818303940a781392886054c8a0848b0182099c13a8271034e1e04210805909e213ec65382c90ee200fa0d3c0f301aa08b4a0186e126b610e2060c0e52282122ca218153040a069c101811507160e3c3a6836d064a4d6c06080d528061b8421c40c184fa468c0f98667070e442c060438f840604541c583350dda08b413e91a3050e4d6c3b78387007e443c9ae80ea870f3fbc1818f72834f08140a9848b0922039435594430f021e6c0f39291009201640d383350db61bb4098838707ea0e3c6e78e051c12089c00043f582623c8c7858f251e02349c340829f11c90e3e94e881321920e3c8289055057a3d7a1c7d23f1eba089c95943879bfa3c74818923f205d069e51d81a7208e3f646cc8f5b1e42171414f83f5189641242f185a6834f1aac1c381a7266e169c37841a7a216069c6ce8ceb1a4e00cc18486370b4e367a1c3c59b0b4a485ca29910b05fe069c69c8d9d19d6349c6c78d5d053e00cc18489fb067d069e0578dff1b92373c0d3883e840b054c0a7848b092203948a08139288604dc254831d04061e143c0879b00b2016c49f82050232500c23f8387071e0db41ff836f006d0ffe6f180af1aa90e1e19a86df0d9a1d5c0754205840a060c13e828703de0f0c1c383ff066a0f2c4c2876f148600fc93344a9822a12a41c5935b127e0c0410244a9822a021c3cd843d127e081418085fc892300640a9448b82a60064a2184b9067a122c35290488917510c25c833d205a071c076848b1f0a0c0c34a811518be1c9a245c153288612e419e879b0c7e0e3a21cc21f1179108604387d70879087e19a821f092219ea1d6c5d31089048e3ad828a804f132401340f78b0210a41f1842b0a8219441d6883081a7048c07b80d2875b16040a387d308721d5421083ac88cb012c31f444f8dae11b41f1443986360dde02587d28237140408d809684db1ecc0fc424989da10da10ec071012d03de07b8376833f005c299411780da045a055c47701da1274245821d0156029413686af0d66067c31f8ddc833f092431f8ddb182617340cf856d15c509b605280ab0c7e377a10ec21d1b6202c431f8e30843b03b435b86af0d66087472c8e55083e38ba10ec0ed0d661adc24e843904da125c31f8e2d185217340cf8e1d1b4e0d1c7148035089e38640f78e1f0c76020410e9320889f172ca53443988ee18fc1be426d84da18fc39d426d8ea618fc67740a9815209b21cdc31f012d02ce36685d9089602cc50e41f189ae1bcc07641959246125448e40fb8922126c49440658076371c09d81f1015e345c01e804f0f6201c201dcee500763a7c1cd863e80770e6c21c8065228e00ec3e8406588720e6c3e6803b80ca39bc0ca8edb0b9600ec07d878b20fd10e61cd8db4832b01940ca843901e6107c772443980ca065406a85d7087218bc90b813a887301940ca80d51dba0e6c07684650ab6113c21c87d11dc9129e1908893012d11960328e6f0b7e18340ca80651cde3a3c06a8dc10bae4a2c40c880708ca10d40ee446580ca39bc0198055078e011402084cb1cba344403580d087370654032851d1dc901960ca80fb027609c42328065022906560ca81eb00ad06560ca839b12d204621cdc1e700ad06560ca86fb03ce065437d81eb1dca3b7c0768dc11cde00cc07d86d91dc218dc2508ee3061210d41cd8777027512862e2878f25d207d20cac0ed1b8203ec2508e9f25223b7c0f38e6f094e3b8431b8ee50dd63b740ca94a1251e04ec40e843507361f9c3bb88cb0f1e3b8a0cacedd1cde021c73e81c125c634444088194894f1b6477244a18456015a244c783003d120e2ae85250b09119674783051d61101e0b583468697224c2994195832a07921a1c3050c721962176c34b0dea03b20abc203022905361e980ec825b0e5c203411585da2a44528811516aa055c293834305da))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc00c4123843e03aa086c171067a12e40e3902d1c063f647298301014204546cc803d020f075c26940b582e205dc16c8037011200f418080b509a500b600280ff228202a4083802d000a002c270850109ee043419a86e30dd203ac2fc8118821b054409c8171000a03fc1be836502321b7407280e3027a500c086875303ae085c08a4107805a001400584e101fe450419e84b906fa02a44048d4c815300f4038402d8c7e001407f800b02e213840a884fd086604e42a381e70186040413080e92282031c37586ef0db200b414582cd01c604f403881d70152016e12d8c3506d900b600285030a02040407f81990bfe193c0b884e104020ebc244400b800a03fc08080c309fa002c0b980bb028a1e6409482612851002e00582eb000a002c05d81450ace016ca14802d006e022418080b583ae0452044cc651bf900de71c8f8b0146379a016c005001613dca3780bb028a159c01b805b285213f409481d703d60454016886907c60f9413d83011c72379c0508d5c80b7065427e8423008a00f416c82eb00b6007600e815680b710f40f58869063900de00281950176051407f9141006e1e642b3800f236e4594373804b0a660b6201bc00509ee065405d814501fe140c28084fd228201141bf84d3005a04a4a14804b0b6614cc16c81e70dda00660e1828a80170014281850109fa13dc0058151003204dc01b804509a610b4094805b08b616a402580e50799016e005815102b2061c00284f70a06002c0a88159003200dc27e8501026e011426981292852193c08c802d0bbe0f8c1f5828704fa155c3e94037801605440ac8567000a13f401b8129236e45943cf8078806f002c0a88019026e05640028423008604641bf81868033006431f402d8ace0014281850109fa13dc22a8717008a04a418e84d3087a05b406a40198ace0014281850109fa13dc37786e508b61154094831d008a10f4269816d0a39002e0028145017500160a980052282528a002c01901ca053c09c944302a6450406380e301ae001400586ef0db21b94375802d02e204d43c084ed00b2016c01b81a304ea096413387f5020e290c05a8097018a13ec2108455076208ac04440c58dd61dcc00f40b584b2290c12e822b09e21d5c21083c308aa0a8c1d88089811226d49218904811324141ae82c915dd00de0a99443029e04e40728019000a002c0168781026a00dc18e84890a86021415c87610ed60a2a042c755024500de002800b02a6510c0a7813901ca006401680e30f02016c02c8135010e05c437586e50dde045421e94530ca213c427d859d21ee025c13b9217010a02d4180838d1a56310a016c6eb0dca1bbc071851d018a05b41388287022a00b48d185df08b6211c22b842d079a04f402d80970636007a016c8bd016a0bc41818301048e3da2005c153029e001400c80e50272510c09b800b005a14743e280c504e209f414386e30dba0ad401b8163069a007c3cc8089213631820b1c115056a0b044c28a43110a0dfc1af91a3016900b600580e302a6035c0a7813709da001400c81392886021c3c08059005a1b2c36e857106fe191c9b083b504a100b608c827104fa0a1c9859167022a10f432884f109f622fc22c801f0ee61ba401b8bab005a2b0c5fe402d86de0c041b68c908017038c0a980d7029e04dc276800500320394a2180c7005a193c745878109121e1402c805b01ce058c08c827d050e060c0fe91a30aae0eac2408985063617fc005844f021a02d41b7891b0fd225020b1c6cb0dba128c3a7402d8f8a031437186dd022a00dc22d9403021a22f405a836f06060db40b440058032053c09c944302a6001431f802d12da1f12016c543010e00b2002c63f0009049639487d2800b03b406b80e30032053c09c944302a604dc2768005024a058c079808726c200bc5d5818704a1058e01b80ed04e24c2c0f78115005e15fc69d8f65015e3742092c119050e459c3e8400581ae054c071814f026e13b400c8139288612e409287c50232021c9858005087904960c384b8819f1da43b5810d116a03aa062c72b0a3903061e983ed081900b6016843c8093033c05782b0803b0814525401981c6054c0a7813901820afc0b181ad0092007489a80190f361a947048d9f015e412200ec049035a058c0a99443029e04e407280c1057e035c0b78115003a065427684e70f360f8c02c94bb07d60efc81881f120aa367c7af9051024a079c2dc85e71fb63c9c14f8c4a803b021c21a886908b20c7421480c504e2027c1f1879b00b252ec1338f27003a34cc81d4049835a058c0a9814f032a04e407280c102de045415f808707be006404f879b0092016411f804b048a21bc08c88450db63dfa122c04b08860f340c185a90ba21b6c8288cd920623c9c7af87b722ee0a7c7ed423f83b2065422a84570e2e20c498582bb04ce07342cd85d1110e00fc6f68d6f015e3fda0d6c16302a6510c0a7813901ca03040b78115057e07640ca80c70d0a07c40f3823f08aa44d41d880190f36059c37885d10399059e54a81ad02cd08fe0a780e50182054ca21813902de04540b1868503e20afc11f8245075a18fa122d14102a6510c0a7813901ca030415f819502de04540b1823f0b3e166c0ec8245018a0c6427382bb04ea099c15188870e8a0fec15c803f194d09168a081532886053c09c80e50182) (ReplayFast.packedGroup 6 0x41c6b480e90152338c0a78009087635940a1855d1ade1bbc3e8400980fe0bfc0868d3d0152079c68e814f19f604e440e87e710361fdc40c880719c600cc0838d6901d2024c004807d208233c426592ab1ad61f6c1448d6f0246359a03fc10d1a7a02a40f38d1d03aa04e440d87f710320adc6718033020e35a419680b3012601f403f40b39ade02a421d86571aca020e37780ec80ff07540838d690272206415b810d1a7a02a40f38d1d029e33ec19687910f1a20743f3881b0fee201c67180330b8a1c441158bf517f2024c004808300fe4104065888f0a72143c3ef87ff016e134423b9479076202cc09a8d6a829f04e440d87f710261f840868d3d0152079c68e8ce3006605c40748bf7029e176c02284d90c121ddc13a84351aae024c03d800902a20bfc0ec82570dfa1ccc1e1831b09020c7c2694151821a34f40548ce303ce3474019813910361fdc0a78777086a024c03e8cf100f603a426c881d0fce041c0a88d68829f031c09c881d0fce206c43687f710320adc40987e1021a34f405481e71a3a338c01981071ad203a438881d517ea2fe46b185b10f52231c04984cb00f60024041807f00fa33c413a8d57029e0bfc0a8d2ab03ca35ac9a987db1ade1d7c6b3414f84ae0cb43808791172e1fea09cc10d1a7a02a40f38d1d19c600cc0838d690b8a43e2086c1070396043406a41238ebe427a086c107021a358c2d88122821b04340838d6903aa338c2ee8639008e1ddc67d90cd02ad043613984350246358c02381071ad2075467185dd0c720432091c1071ad207546718081006a43043f890d904e6048ca4241078152030c3728d6e816b075468e8ce30102072c409881b21b21fdc0c884351ade14749b18a1d1ad602d482d85cf1ac234b402c82b3034103a6083878b015207546b480e903ce17746718d3d010218e41658d63008e09cc086c2871aae433467d40ff92de0452074cd6901bf35bc68e80a919c600cc06186ab0dde1b646b28d6b0876031631b8308818718fc054cd45015203146b580df1aca03a46b486b1018603b2074cd450152037c6b286df005e03b206fc0df1a8902a66a280a901d1037e0588ce2816735946b38d6307d222f2054cd671a8a053c054813901da07bc35a8d3d1ad635bc6718a7f0166028c04085811ac633c42de846d089e12e421a8a9a8153053c6b380a901fe351411c8d690d7603b40ea8d6f0dae35ac06f804b155e17946b485b90d7607543c5878f1ada04343a38611116622640a8947a82af09cc6ab4151850e060439684190b61043600f8d6e81bf35a46a286bb01da35bc36b8d6b0c6e179411c822f0b72183c086833508ba1a4c46480df1ad22264a3d85930b6104366b486371ade03b40ea84350cb6230415b832f0f16007c073cd4501ce043467140ff81fe35ba054cd671ad205446a286bb01da35bc36b8d6b19c6028c67888f3042a02a46b041519a8a07541b78d091ac2338c051814919e1053e08c8d45005e03b409cc6e31add04de0729354826b07b40624123860a355a07fc5811a1103166a28ce301fe35a43e28123018a3592091c5ef0da639e4086c0a319e103fe08680ff19e104366a280a319c5041e3d28d6e81ff1b242c68d4501d3338c0588d64818b1af407686d11add030e3748d6e816b33c469e83cf1ad502a60a4805680b71c2471240058016045400e8171000a140c28084fd09ee038c0834037803a001407f87808017007400280ff0f020bfc02d80b50016046413880368017450400284fd0a0203fc005801d05fe054409c80b50c7e05c405482d901d21b6c06240b58016001428084fd02a204e4840805b003a138428184f7016a03a437780c281d3194423840c5910610f2061c00509ee13f4280850300160074270805b02a204e4840863f016b05c408c804309a61d2c28390a10dae08043e985eb04fa1dca02dc01d02e2002c00280ff0a024504323945303d6016c05482d90d961b8c23940a9807a14cc1f6874a80b7001400e864728a6054409c84e100b500de0bb80370602022202dc64728a6040406185030a0213f427b8e6d03d6098402d87d10169016e3cf80b4803b038c00e800b000a10c4211816d03f6147431f401d8016001407f819508621e62005c00501fe040428185010032016c05480c50a3a03540ca86cf0dc206642ff847f0016235c08a400b8032138405480c501aa147402d82b50dc203a40a88139000a13f455b800b01fe140427b914105fe007424c80e501c613940388122818b03a40a880a909c2016c00c800b000a140c28084fd09ee05b4021835505560454138801d0dca140c27b828704fa11ec062401d803a0e2a074c05b0152138400c800b000a03fc281850109ee45040a2809f02820eec4118563022a0434377822d04e203a41c5410d801e01c44198351079203a428e80d50dc2048a074c271050e09f4062801c815318fc02dc0190016001407f914109c203cc021805b097202a40a28056815302a4079405b803203cc3e28043000a03fc8a08057028a09c402d86e3015301c41b2405b803a05da00cc00501fe1c74270800b0866001407f81010186140c28084fd01d213dc8a081510272151c130802d016a0434054827b03ce07ac0cc8019108a04d4885805b054a29e202dc171018e0b3409e81d700b504d602280e5266d006628084f70246)) (q (ReplayFast.packedGroup 6 0x148a082910cd21d1c30c88b3102a05e479281c90b8e040a04fc6ab051e00dc0a48e711b8e3bbc15e8e848003166c35581190db61bbc0658865000206740bf834c8003027c6e78e091b6608a4000409f857a48fc7af402980aa0fb402586ab00c202341f583e5003a20dc08c800d001e00a436d86ef013e024c0659101103a2254131810b0b7e18542f29054821716e430a81930bc606747af410780c2007431f811882073c8c7928ced1e4d032e70d8d2701423722059c87502022f2c10387d0812f2b941ae8b2280c30154225809707da018406593550165032e1f6844b0bae0cec2618563019503a622581370275037e320842e80c3018402a809707da18fa065d1031575018602a809707da112c2eb83e5003a0b64335806112c9025e02a83e5089612e437386e3019608ec00e82d90cd6015c0a4809681970034007809f05b1023602a83eb07ca007404680ca8167050c2b487d0811b01541f583d507ca0cec00e80b3003a015419d83e507aa0fac046801d00aa0f941f581b707aa0cec076823d01be01ea046c08d0dde06dc03d828301bf31fc62081c117e1032e45c841d026102ce31f86ef011b0ccc03d8cd1102e303203dc20b26ed019e2619217049901862b493af154d0156059806100ce01ec2b18055003a046455385d70a4101ee00e83c70ae2046202ac06700c202cc00e8119045a175c2bc86e300aa0104a2982d880cf018405986e700f6019c00e808d01a9019e03d80b30dde138403381950db61b9c0308335003a130c2b180d501960154007843c819716741e294530a0d01ee05980670dde1bb4373806109c2007404b83c70bb601ea04bc563000a2a9a03dd44b07620f241e382e3001a01142cd819d02760a4409882cd00f605544da407b80d60c8c3d58a8a80cf02cc3738061003a019c2b183c9078e035400780450b3a176c0cd81e480cf01840a1804501ca0f22030c0b3003a112c224844302b6211436d86ef016a05040a1814900c2050c304801d01aa10d404b8093062e10f403d80c300d6019c06f806d0195037e72d8e590e0e36ca065c29b0822028413c89b2818733ac6938d9d090e367a05ac005028502ce270801d116a18fc0ad4097984a30340508c308127381472b80a11b3502361e483c7001e4b2a03fc01d0231018608f816a80b70e24076404981da1f4435284d6808f14142a3831700b5008e1f680ec803b00741b091a2803b138402385df003a162c0498115117e02ec26f83cd00ea09f4143800b028e0ca43b983db0a0900760128093022a008c04681f303ce011c2ef8d8d0286177c0238d8d117e05b413e828704e203941e680b30e2e43dc0948141085604f4190801d028e052403082a1012e13d4387836b032e04cc01880490f121a8c03f83051bc902ce2ef804701ca0f34232408d8046011c2ef8057011a01d41e6800502920b641bb8364804701d4012816b07ca011c038804f086e014445f83311126005c1a383bd25d6024c08a85df02da09f414382711b1a02d438b845722ce10ac07e810b004604cc05993731f9d02d60f9837f0b0e157c07687d50a220e22059c6a710160bb2049c093008e177c6c69424812702d40598093008e177c45f8d8d09ba02ec9858547088605241b240b5812602d2059c093016602d60f3824104e21372059c16b07ca011c038804f086e22fc1988347094e02cc04988bf03c61a9417640b386fe1bd42fb85a70f89024e059845b0166177c0b683ab01260c7c3c1853f008e22fc05a83810a4a11443e68103072e129c282811b043902d60598093008e02d405985df02da0eac29f8047117e31ac26e93d30e2e09c40f78147040502d63c187d101da05b426e80d70e2e07cc12486a5071102ce04987830a7e012c14b83e50fa213749e98005029202a631f82d88127011c2ef808d0799020644d8d5080ff072c018807f0102024c1018115060a0c0c7e54093814202d40598eab029238da040c07f0062020407480ca810318b40e5820303a20c3c08a407f8caa072c06a8081006200ac03f8115290e028441787f7012610d405481e1055220340a491a30eda09c459040a9810200c4015807f290e20bc3fb8093105a0adc05781cb0caa1f1419686570f1e03b47ff86ef1fe901fe018807f01520c0c3c780c2815301fc32a81cb0f8a020401881af01521fc486c92ed01be0744074883b03b61a42074c1490551037e05081e1043208841b8929f0c6902a601580930092195c041407f8caa072c06a8081006200ac31c82cb00fe16ec34b85c101be02a404940df8caa072c3e2896b0ff1032e05081e080ff0c0c018807f01873fb405ac0a11c82052475e407f81020c0c31c82cb0caa072c06a80310b8202d432f843500fe00c47f58eb90292028471e40b5860618e404082cb014202d471e8feb02923ae205ac0810056230c3fb8093086a19540e5807f01a902ce3c78305065a1f94a4340a9886a01fe8d18271165500c6054863f001302a403f8ce303e635a40f38d3d0c7200246b681d50f1e02041658d630b821aac1a190711aae230c13887f719f600c404984350ac101fe00480a91a3a030c145807f1a7a037c6b482b50ae21b846718d67006602d446e407f81861aac0ea80091ada34742e480a903d635a4671878f0066128487c85970c6e20646b5884d0daa1b6413487148013) (ReplayFast.packedGroup 6 0x1e601b84e10052000c03c8969005e3eda03cc04b00f2381435f89691bc501e605880a512d2027c71a404b809602ac03f404b8156012c001810300ea072403c80ed21ee03542e88125055e05c40e68121080d02ae20a804b023617344b4804b018602ac1a3885502d502ae05582d8818707ec00181030ace012c8b2845300ea0b941578121013e0b640b58385072a00f408584d280f3012c13e807480e73f1c003878f1f8500c616d80690061012e0398969009501ce03c80730155027e04f80ba8157000c032809f817a01d203cc07300062ac44688003157d01ce270804b006e00a2025c04b019a000c03c807301aa056c87b404b8156106c02540738006048a025c0ab0006012c04f8c5d182205b4304841500e5027e02580ab013e030c066c00301d9030e09280c3019700740018103082205ac0e640c380f2000c22a409f800617342e884548097159c05580c3015607f40a6809f006e012c09c813d18ba454c608404b815607f40a6809f025600dc001816d003e032c03c80cd0b5a012c0f38455077a4a040e6404b815607f404f804b027503360d680cc8197000c08640c3813e000c06580c30b4e1aa40de824b0c9102ae05585ef0006040c60040ab825202ac0ba80bd02fd04a64b4817f0ace05a401b8003017a286c0148fb71c06028c72940bd8292001203fc00312d201fa01bc55f00061594094845708f61ca4215842d024603543c58435042a02f40a18281006e054401f81cf065a214c3f382fb1bd638fc0528ff2842b13842b280030abe115c23d8729006a2292094c0030abe01fa076c12901d9043608680ec82171aac08540b38d5602ca109c6ab2451002600480ec84131aac45a42058d56084a08ac26d0229033e35580ce8183030407642038d5612e20b3c6ab02cd02ae35580aa8403229c08a41fd874203b20fcc45b01d907c60fc811483db090408a40bf8d5602fa0f2c6310229078e17f936083c31aac4b241dd92ba04520e6c1cd01d9076e355884883b30aec08a41d785fe10f20eac2ff0691074e3558252836706cc07641d183a604520e5c31d0229072625880ec838704541e880ec8383162407641bb8ce604520dbc2b501d904fe09f811480df01bc08a41ad878604520d5c6ab2881068e3558660833b0bfc633419b8b2204520ccc6ab1575065e12f8114832b0c5c08a41938d5621d20c8c6ab2335061e414811483070c4c076417fa7ba04520bcd11f022905de8ad811482eb137408a416f8d564d8a0b6c7b3022905a6553811482c7145c08a415f8d56111a0adc2ff0ca1055e355922c82a34cc408a414f853a04520a5d111022905063558208827b0eac08a413b874a045209cc785022904de3c18114826b1bb407641258dd603b208bc6e701d9042637180ec81ef1b6c07640f38db203b2073c6d701d9032e36a80ec81871b2407640bd85fe0792054c6f101d901e637080ec80bf1b7c076404b84ba0452024c3150229011e12c8114806b1aac3e9402b85fe0da200cc3670229000e27080bb00aa01d402480470056012c00281490fa200646128c31000600d200cc02b009602f400c8049082201d400281470292159c03c833707ba0d0402a80470fa203b41f8850501861f142bb8587089a09f424087090d3e467402f8367026501e602580a900aa011c02587d0809300640654047850e16ba00cc075017a00ac1f8804b0ace015405d8005028e052402382c50ca20c5400c81e7009216bc07b826e80931f44024834105b1006600c802b0096015421a80790fa23c7c6e48e1b1e4a170c33640478abe11140f5804680f300ac025805500f10066015804b00aa006403cc5af024a09ba00cc0e700ea00ac1f8804b0ace02ec00c8147029218fc0ba8119088a011e03c82d9066e0f74049804681cf05d4065c0f3018700ac2324037806e052405d40bd8056012c31f81fa805710440b5802a8127309461880358146321a015c0bb0ace015401583e3085211642af807900ea00140a4856700aa00ac1f1842908b21954076843505ae0b640f981eb0196024c30088d3017a33ac6a18d8f006a06442e5926f0fe502f6035806d135d024e21a80930212181c30681dd1bfe0fbc675402b80aa10d4355837f00ea02ec01586db0dde1bb4208816b000a3dfc10d81490c6e024c0af87db117643641e7810903ce032c08b80c300fa33aa015c07501ba01541bf807510d202ec16287c50ca204d436b86e9023200140a4836702d609f41438847003e343407381370056275c1678902805702f402a843505b60b5449988d9045e00aa09bca43136a0b44482413582aa00140a4816b05b104267c085a31a8500ae08480810f1e0d1401581ab1c66052c7de4131918a0452094c37f00fd048e00e895e82371da4439407f80fe1152086c37f0ded042e24085f10c55041e18d812c8207159c2c3833881d34e8c08a409f879603b202dc6f900b5019e2eb806680ab00040ac80e900aa000414c80ed04220fac04f86a50f41027e02a8001053218fa046c811022900061b0800080c3237c54640298d561f42000c061011a01541f583e5003a041c1f680290b3616742ed80010d561aa404f8f2303764d7c8278d9b15ce414204fc6ef0231000602a81070052176c2db859d0b361aac030808d07d60f9423b801d0002046411686db0dde514c876809f062a))) (q (q (ReplayFast.packedGroup 6 0x2c4401f404f815604140b540418082004600180ab004601ac270800901f6004c025801108f2061414782cd0d71010600180310026008c00b8293015601ac270800901f614540258575114234c443b80830002039c0848b11007e0ecc1fc8d4b1b1607dc191403f8026002448788e1121608bc04040318006004c0118017015601ac270800901f604140b58d990002363c1d98b110062243c02f87aa806302ac035810502d6366c6d0801300122c4434c89430c1e2442011c0ab0a2a0024009804b0aea2284698889710f20cac48d8023126a00c44028713006f047448240318636053458c40238006002405582fd1dee241200bc00300120bf2009c0ab26fa006c0098797018e005c052401b801201e200bc183001202ac48282e11009004e00480691209003638881e4801300342b4800906ae02d2004c00d002e15a400480bd028500260558105001a060c0048891020205441668153054e006c0098069047200c200dc00301ca1cc44ac40139866008a004c00d0156060c009800d0ad202ac08285b5001201c4028801b009e102200dc00900c6006c1158031801a02ac2b489630fb10026001801b045600344fc8569015613842da818300620024035802303ca070c3978083024a20dc45e402389c200340c180ab020a0e44062837910be286400184e1050a2a3200dc00d0ad202ac08280170b6a006c01180bd000a09c41438147006e0ab416392eb0062010416f8009007e02b40538da88083060c54b403f801237540508e22806f00342b481b70036008c1438177015600141ab80c7030600fc169800d0306290c54b80030156138453c8359051a228403040238f2e003200dc1c10019005e1dd800d86c20032009c2df006d003600680850156004c24a846f001a2a62009c0a9001b003400980ab002e50cc4548861126228d200bc00d012e004e05584e100d20fcc17b8aee801b000c01180ab09c202bc5218069001a2c9c0668b1a801b02bc00680ab14860414270801b002624f40388016801b290c00684e11652005e00180ab01b611bc0608b16801b000c52180ab020a05ac0068071008200b400b8b1708dd005e2708b28801b003400b804f047202ac16d84e109560d5c1bc885f13962ca2057c0c3064a008c27080af030e2f6a057c0c3064a061c0118a97000602ac05789468187008c05580c3019250cc454886101962a5a064c4e117b5030e05580c3286622a443080c901974f2405540c981560bbca1988a910c21cfc1008765146903161ad8a348187000c177873f0aa602ac08284e1012e0b6c11c8031035e077c0b58125063608043b981d5184d025e2708a8c804713840118bdd0186008e00180ab004603145d7849508de50cc454886105be025c1ba8a2c818b02aca19889f10064f8c04b40238006154c06280ab05be146c27080d301961c4c0648097064a1df458593e311c60b0c035806911e223e447d84e90e6e180443f886310c213441ba837b076216f405388bd0c2a008c4598867076e4e9c57040d381560b7c38c80cb89c22f32062c0c5012e02ac0318b0b0195033605582f7092a11bc52140cb80062ebc05584e1150e02bc5e640c589c22f74061c0030e8e030c24a8946818702ac2378a98815f125423740a5800602ac14a83a2812f02944748a190156138404b9433011a2bbc0c58b28812f0294475886101560b7c04b93b706f1025e05288e914320234270809720ce2f72052c08d0e8e02ac082889101490236065808c814b031405582df0e8e0414270894b1bda02bc03180cb073a030c06680a51c8602f49ad81811e2631b40d48ff8819b000c11c8f93015e018c1ce80ab09c23fdc2378055022e4cec56e40cb808e052c00c80bd03a102be6f680ab006235bc03580af015a3fdc7c98055026a045c07b933b1ff23fec3d38ffc818b1d1c270801e818702ac521818b145a42d451940bb8ad216d2058c68f02121e3c6c440ab8156009448140ab804a000c05880ab017627bc50889c711be060c1ad88a9141e21849fb89b4817702c405d84e11422271c4eb81b70ad2060c0bb937d04660d7450787110722344a05dc019029e2842058c9b5000627bc055854f11be22a443080b1138e1d9405589c7141e13049fb89d706ae076400287ec816302ac46f88a910c202c4055854f064a061c4e384c113ad02c611c837b059e275c4e38765030d02ae2708025140d02a62708bdc813f000c4a340858006251c0c18bbe80ff000c56f407989c2102a03ac00305f9012e001854f0a9a2432024c00313dd00de16d8a96805b0c6c2074003800601e420a80ed08aa048c06a8171005a03cc326803708361f2c06540378822000c03c841508aa0f041df80ed02460354016864d01e605c420d90f7039a1504288807e805b01e420a800301da048c06a817108aa04ac02580370152040c03a90f7017601142a0842d02b600b41df80fd01a601fc00f831b073607c2016c079005a10440b58d0d082a000c21a8d2119d236546c98033018900b603c84150096000c05480ed0246035422a81f9025600dc081841b013e01d487b802d0822031c022854102b60d5c0a58049003e021403f80b10156126c42140b1800601e4076822b025602c4242806d0936247c08987d913e102c603c8003082a11540fc804b01570efc18d839b022901fe0b583311111) (ReplayFast.packedGroup 6 0x1754056400f83d6180402d80551f5a07bc78485bf1f8a17946f18033000e321c00780531e6a06a401088131032206c40e90c9056e21b444a92b91c6a04ac17380ff017e3f1c196804d09c2064a026c3b90e26185a007c1eb000e07bc784860100b6321c02c800f010e022c71a947f05b2013423a84f309fe0f640c98161069501660f5860100b6078c02c812b029501660f58fc503c60a4c2f281ef1e12378c0198c8701fe02fc7e381f51026432402c8f350352063c11380191f4501660f581e3190e03fc07d805925ba0b6202cc2e70119014e30081eb00b6321c029812b00b20b9c0d080ff01f501360c8804d0315014e0f592db05b1013603e81eb00a63cd40268de31f8a00cc114897080a715f42bd809500aa07bc0f580090c02024c16c8de307ba00cc04480bf0f461e2c85080991f26049c02940998b7e06fc053870b20b1014e029820b249e06e444840899f5a16fc7da81f5103621b41dc89b7023e00f4975407d80aa028c055807d03d604cc79a407d80fa00cc342809500aa16fc0b281eb0caa00242f381a9009a41644b88813103620741128099219222548a2829328fe024c7d68c89190a017c04483a7119e1f8c07880c90af6064c30b83a926ce1ce428684ee819303140158469032902ae02a80a303d6378a051c0b5014637fc0bd88132192083c0998dce814f078c196409f8bae03dc0728234812f04947c9404f824a353200bc18b00aa0f640da401587b2062a006c00d0526002e2b4802b0015003600a800d09c22bba006c0c906ba30cc39c94c7002e146c270800d0be5005e2708a06802b00541ab8359000a058a00acc3300121fac0bb94c7141d002e00581428027027c00a80131866002403f835d0fd6530c0244015814a027c3dc80168027004c00a804902c2029200ac0b1002601240278a17012e142407c826b1866002404f852f0e7e0bcc06e87291632136c00a85690ade284c10380350caa14bc47e860102ad013e009804f2986027a009c013013e069c0d580a7001211bc05541ab832602c418d82ef0e52304447e839706e60f5c1218206834f027c0588a15002d00061c9800080cf069c00040038006019a059c0b30001068e0018213000106660d880008327000c1048000832300040018204819f000c0678000831700040018202830f109c000418580060f220b3c1670001060e00183c68303000c1fb4077800601da05fc001000602fa0bfc001000607820bbc881000105d645b800082df076c000415f8002000c0e9402f805e00020aec4030001056e001924a82af09540004153862200020a7c3990001053673b800082831dfc000413d94d6000209dc353000104e62338000826b1a54000413383560002095c003138504a60d18000824b25a400041239d120002090cbc1000104764c58000823705740004117a7ae0002089c8d50001043e4ba8000821b000400181988217064c0004109800606440004105a8920002081c003280503f6a02800081f70004001816e81ef057c00040f38006055c00040efa33a0002076c8f50001039e911800081cb000400192b081b747ec00040d38a6e0002066c1410001032e0018776818b4a8400040c38d0e0002060c605000102e63058000816b08f400040b180062c7a057c657000102b60018763000102ae0018a768153000c4f440a780062eca052c0031769025e0018bae810b11f40004083891e0002040c493000101c624b800080c3127c000405f8d860002028c49d0001013e00189ec80971a2c00040418d8a000201fc231000100de11b8000805300a40004035806a0002018c6c7000100b60018a2a8047000c4df40138006004c4a3401b800a1e5a00bc003177d004e0018bbf0012000c8ae8bb508de29e2004c0010006127c476815900110046600800080130004001849f093a11dc24188ec8003002448280130156006c28a80090022060c0258575114234c400090fd002e008c39689188047000c055801b0a2a00240088183009615d44508d3121fa005c495849500021c4403488a9100219d477383b1005a248498c88d8802f005c01180110012137c48d40238036125400880ab00d214540048183009615d44548801113e200c00087110cea061c3be8793087e02e4117879480270024008818310f10046009801100122012008c01b015600043889067114234c444b80108027000c055801b0a2a00043888009002624b45d78731009615d445088971a620474497401380122014055801b11be2284698889700021c44008c009006d000627080010012102a000c013001202ac025802300d600042b18011074631c419140118002004416680e50521000600880130046000405580090a2a012c2ba88a100620b3414880c7007d00c600180ab00d6138400480fb00610046001801300460004055806b09c2002407d804b003a2c440088031a0ba0c8c07780311255004600180ab0a2a0024009804b0aea22840118001003a2c4401f80c70022138407d806b030a34c443b889f0c3604141668133129206cc020848d120e242c1d989250162142a020c003001202ac4a4806b09c203ec52189190766142c1fc81c51a9500fe00180ab00d634c428a80091a36044408780ef129200c61d989188023013c01140018062008c00b80ab00d6138402780110082020c00081091dce)) (q (ReplayFast.packedGroup 6 0x7ec61981090b9a191c0bf801f190e04a402b814911be0834576401f803e1d640158043004d00860008013024a008400283eb18660f64714843f006638ba010c013000a0fac1a0821107b202540508021083e05f4019c0df0211008601482d8802f00141088028800b004c038801d09c200841ec8033080a150423182af000a051c01a8017005100ce270802b017a0eec014402b89c2050c2b48028804300940008007002601c4619812502d6013c036806b13664df405d89ad030a531200bc31b12a61d640c0401180fa3762003c4e100b21384009800100221a14003802103260c6c0c580151866005c057878b005611d40928ea91f86321c0a280fb008a017439f8c071e6900ae0098001000e00840c5819306360054619854108d604940008013000e02bc3c58fc31c6a011c029807b04523cd2008c013000230cc057878b024a3f0c7e280fb0c820042010c001002601c4619804c802f00040098555015e1e2c2b78081005230cc06d88a30226233c09e805f002e3edc82381eb03e63e147018f210c76023c04890dd11b9005e0098001015e30cc040855501b6228c467805f0d0a04f430088a910022184089856f0f1600a400380150326062c00b831b1072018c05b8095034a11d4217854508c605b4002803d06ae134c1bc873d059a221a000c1250001006646f8012800301e4009801900021e540178071020201cc39f856f004200a400e8c870089008600985690ade153448288f7020201cc39f8057028605240aa80c711be240c45088a90a2a01a443b8d31100205041d18111124e0b3427581750e520c6c1ec895316321dc4059818d0349006600d801300020404270802f00e20014039873f049a0114001c0291f6d000600c800100560d3c00140198f2a24140c48934800700043ca8905005624d401f835f1e610006000840b02b200040ee840a8003004c01b86550ade020403980190002000c98d891b23ae22a44518801119e01d403f80210066180401c8030806700a4039831b0066018c1ee818b01be025401c80b68043004c2b7802900e602042a6802102121dbc17c82ef120a240c8e1893480ff00640b14075800601cc000831b006e04b403a81370ae6160c08a4075802615bc040801900e6000c98d891b000200dc0148e65206a133c82580210c82191482482350269000e0098001003200dc32a808107620154001891b23ae058c44f809f10fa100449340038bae000c039856320c60432000c013003202042b7807500aa1e740004075802615bc00c808100e64c6c48d8163076600a40c990348033004c2a68005003224d406e89030706241201bc01300fe01d443c8795015e00dc0928fc280ff15bc03a802880fb004c7e68fb080eb06ec039c80509c2004c00388790026102c2a6856900e623dc06c8903029e2412039c4e1124e004c20588df113a21fc0c38794802b064c00a40678ae61c9410340458326254c0c5401d824a00bc7db4001803a060c022859b0ba2175c2ed87ed01aa081c0668029000101960098071016a05ac027405b802601c40c580c51f65012618d82e8806703ac2c78033230900b600980830047064c01d401380ea004c01680a5004602c402480750a9e036c4548861126201fa024c05b02aa0122011c023011900b60ac805a8047016c0ac80a500ca002403a8023064a153c237811d06b600b2011c075064a016c0ac80a90a9e04741ad802280cb055402dc4e100ea1e2c6198029024a3aa202cc78b0051011e06f93ef0159001e3c5800700b6011c00f8c33012d011e02c804717b5016602d82dd05be001c02389af0f16007c0aa80650326016202dc0470815016606e80f503fe04ba023c04700b2016c033855501020e7c44f8803015e1e4c3bc85131142225c3ca939503b22b32033c55500b2011c003878b003e02bc38980730e2202041cf88a910c230cc0ae8f9306f23fec0f98357000a0a4202dc555010201641cf889f1006011c057877d01ce1e4c389807280b32bdc023c047100a044c012808d141e043c5984047815e02042aa839f1146233c02c8199113e001c3c5801f006e03b409d80fd0d0a030c30080c100ce016c271807d0d0605541b08047164a275c38982df1ffd011e0238197029602f4070407d800e1e2c00f80af01d203cc012808d1ff60b7c4eb405b900615540578939126e016c38887930ef622b442783270a69016e49b8939100621f42aa80af00b6034c3c98fc720ae1dec0f985990cfe223202dc32b00b5019e300855501020e7c44f8803015e1df43c987110e261d2403380ef1fee07cc02a888d26ce3fc202cc03f017200c2003c78b00b21e2c0178125000d01ce1b088e080b72014389891a80b300bc00f83610aaa0b3402c805300b601cc06d88a910c204140468b250e262cc2039d38517b5016e01981251f8d0166205836111be228444b891b059a01640a9877903b224d4391880480b31c4c4024039806e1e52003c15f0066007c03883610aaa001c0398fb7064a01540c9818b07b200e413e80d701c6099c78484ed05ea38d406f81e3021220e403e8fbe80733eb47e38e5f136e1d9c01c8915122221ac40380d1029e242a029caef0aaa0b3461980db115221841bc805306ae45044e34053810211bc51a4045808a0612026c1251f6d00ce13f8125017d005e0c980168043) (q (ReplayFast.packedGroup 5 0xbc0038357004200e400b8143018e003c02f86550022005400280c5106a38046ca804700ee40ca008c003006a0a6c9be871100222f4a00ac00d0006064c009802f0a2a00fc030800f029a180400c88a910c2001c1ab8021059a0122007c00d000615a40a180130202001c00b8019115221841ab805900c201cc017808d113e186c43e889d007e15ac342800f000a069400a8193110611d40eb801f0006151421280c70f5e4eac38882750caa004417a803726ce07cc62383071e15003e00185690286031c009806103164df409081670762003c01a801c801f000c00985690286031c026818b020201841fe800e803f00d40858952802f000c0a483ba8027000c0a88a8d000600340178569007a01a420981d500410046006804309a900362708025140e003401289d7004a271c01f802500ba26d2006c003001a1ee40128a07000600343dc873f020200440028045077615a40a180bd034a1a140c9802f001200fc06d88a3119e105c0204011800600343dc802f0022000c2b48143018e040400687b903160ff4004812326fa04840b3804d0762003e09281070486003a008c12500b50036270802f006a02340068005002a064c00381251d520524008817302e20bd2008c003005e321c02a810105b2004c19b83e6801b00d4046802f001200940c58cc91f6e071c003816f024600fc06d889d00760524729800d1f0a0c341858223009e2702006c0030ad207ac0a1829b0196015a003c01b0007007c0018007001a05640c980050022009c014804b00a500460068159000e000c0c98005027201ac0328030801b13840168002800f000c028816102aa008a001c00d018a001c001802f02b204947524003824a000a007c02f03160042001c00d001e00bc0c58002801f0184019802a801b005c0074001801a0002039c46f000101c64aa800080db1f64000401390f6004a02ec4c10001001e003811a80b3045c0004057a216004a029c4610025013e4388012809b46ac0094047887e004a021c551002500fe2a68012807b0b6c000403985be000201bc441002500ce04280128063001c53e402b800e2f12014c00713e5009e0038a0480430de4000401f800e2be2007c0010026001402a801f18660844092887b1f7e03ec0138021019a003a013c15500ad00860038af9002600040038c3314222f7446f810f11522ccc430802106f20d5c0ce81308043000400382cd05be2f8c18d918e803f049400080050422007c61980291bc5007e000800506c60fac3008c3304220f6423b81250042068c04e809b003e19540138ef50061007e000801303f630cc43d801f0231009e0008013000e) (ReplayFast.packedGroup 3 0x9c2000c003800b00060034000813700ce04fc2b4802f0e524df40dd8179033602ec0f48103000a07b403781cb02d207ac0f78357018e1e6414583e1059a033c031806c800b000c09f800102f2066c2b4813700ce1ca40f48009049e0014133816880130094006802f0012000420f839702d6064c55a40058006003401280010376160c09f8569026e019c394867101760024132855709e20c6c908804500d600146ac819f02b50006001800d005e00240038001001e006c1ab807100722cc2007cb29000f003400180130032228c46788a910c2227c30d80610ad2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32121 : (runProg 6 (evenMask 217) (s32121,get4 s32121 0) p32121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s32121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z7770,(R u1 Z3 1)⟩,⟨(R Z1146 u70 70),Z5047,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,Z6005,Z1870,Z1870⟩,⟨Z2628,(R Z7024 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1349 90),(R Z5403 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2054,Z6478,Z2054,Z2054⟩,⟨Z2785,(R Z7317 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4058 u84 84),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1467,Z5661,Z1467,Z1467⟩,⟨(R u107 Z2239 107),(R Z6764 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2911 49),(R Z7410 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u90 Z926 90),Z4678,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1656,Z5779,Z1656,Z1656⟩,⟨Z2481,Z6858,Z2481,Z2481⟩,⟨(R u109 Z3139 109),(R Z7617 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7793 u64 64),(R u65 Z29 65)⟩,⟨Z1163,(R (R Z5325 u22 22) u84 84),Z1163,Z1163⟩,⟨Z1888,(R Z6086 u70 70),Z1888,Z1888⟩,⟨Z2662,Z7101,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z354 8),Z3760,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1383,Z1383⟩,⟨Z2076,Z6554,Z2076,Z2076⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7338 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z603,(R Z4292 u84 84),Z603,Z603⟩,⟨(R Z1517 u77 77),Z5694,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u107 Z2271 107),Z6787,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),(R Z7478 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4728 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1675,(R (R Z5813 u63 63) u127 127),Z1675,Z1675⟩,⟨(R u113 Z2509 113),(R Z6883 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3188,Z7664,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7834,(R u65 Z65 65)⟩,⟨(R Z1223 u22 22),(R Z5360 u84 84),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1964,Z6302,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z7135,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3814,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1407,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6638,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7362 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R (R Z721 u70 70) u77 77) 78),(R (R Z4512 u63 63) u127 127),(R u78 (R (R Z721 u70 70) u77 77) 78),(R u78 (R (R Z721 u70 70) u77 77) 78)⟩,⟨(R u78 Z1555 78),Z5723,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2322 109),Z6812,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),Z7527,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1005,(R Z4972 u87 87),Z1005,Z1005⟩,⟨Z1770,(R (R Z5842 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3306,Z7682,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨Z1306,(R Z5380 u84 84),Z1306,Z1306⟩,⟨Z2017,Z6410,Z2017,Z2017⟩,⟨(R Z2760 u22 22),Z7261,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 Z501 90),Z3858,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1433,(R Z5567 u87 87),Z1433,Z1433⟩,⟨Z2205,(R Z6719 u70 70),Z2205,Z2205⟩,⟨Z2879,(R Z7385 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z816 78),Z4596,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1597 u15 15) u63 63),Z5756,(R (R Z1597 u15 15) u63 63),(R (R Z1597 u15 15) u63 63)⟩,⟨(R u109 Z2361 109),Z6840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3090,Z7568,Z3090,Z3090⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5020 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1830 107),(R (R Z5871 u63 63) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2574,(R Z6980 u70 70),Z2574,Z2574⟩,⟨Z3324,Z7735,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7777,(R u1 Z12 1)⟩,⟨Z1151,Z5051,Z1151,Z1151⟩,⟨Z1876,Z6014,Z1876,Z1876⟩,⟨Z2645,(R (R Z7035 u64 64) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1354 90),(R Z5408 u84 84),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u8 Z2058 8),(R Z6491 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2794,(R Z7321 u16 16),Z2794,Z2794⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨Z1473,Z5666,Z1473,Z1473⟩,⟨(R u43 Z2243 43),(R Z6769 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2930 113),(R Z7433 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z941,(R (R Z4690 u63 63) u127 127),Z941,Z941⟩,⟨Z1660,(R (R Z5788 u63 63) u127 127),Z1660,Z1660⟩,⟨(R Z2485 u111 111),Z6865,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R Z3153 u127 127),Z7635,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7798,Z35⟩,⟨Z1167,(R (R Z5331 u84 84) u87 87),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z6122,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,Z7111,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z360 8),Z3764,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1388,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1388,Z1388⟩,⟨Z2081,Z6570,Z2081,Z2081⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7342 u16 16) u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z611,(R Z4304 u84 84),Z611,Z611⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5701 u63 63) u127 127),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2275 107),Z6794,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2985 90),(R Z7488 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z993,(R Z4940 u84 84),Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5819,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6891 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3198,Z7669,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R Z7841 u64 64),Z88⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5368 u84 84),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1980,(R Z6346 u64 64),Z1980,Z1980⟩,⟨(R u113 Z2718 113),(R Z7144 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z474,Z3820,Z474,Z474⟩,⟨Z1411,(R Z5521 u87 87),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6669 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R Z7366 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u79 Z758 79),Z4556,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u78 Z1559 78),Z5729,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2329,Z6821,Z2329,Z2329⟩,⟨Z3067,Z7533,Z3067,Z3067⟩⟩,⟨⟨Z1009,Z4991,Z1009,Z1009⟩,⟨Z1779,(R (R Z5852 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3310,Z7688,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3635,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1337 90),(R Z5386 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2025,Z6426,Z2025,Z2025⟩,⟨Z2772,(R Z7297 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨(R Z1439 u26 26),(R Z5577 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2222 43),(R Z6725 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z7389 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4612,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5763,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6844,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3096,Z7583,Z3096,Z3096⟩⟩,⟨⟨Z1123,Z5031,Z1123,Z1123⟩,⟨Z1849,(R Z5954 u70 70),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z6992 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3333,(R Z7740 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z7783,(R u65 Z21 65)⟩,⟨Z1155,(R (R Z5056 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1880,(R Z6050 u70 70),Z1880,Z1880⟩,⟨Z2649,(R Z7060 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z260 8),Z3719,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1359 90),(R Z5413 u84 84),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u8 Z2062 8),Z6510,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2809 u63 63),(R Z7329 u16 16),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4120 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1493,Z5676,Z1493,Z1493⟩,⟨(R u43 Z2247 43),(R Z6773 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,Z7450,Z2946,Z2946⟩⟩,⟨⟨Z959,Z4704,Z959,Z959⟩,⟨Z1665,(R (R Z5795 u63 63) u127 127),Z1665,Z1665⟩,⟨(R u49 Z2494 49),Z6869,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3178,Z7647,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R Z7816 u64 64),(R u1 Z40 1)⟩,⟨Z1208,(R (R Z5336 u84 84) u87 87),Z1208,Z1208⟩,⟨(R u109 Z1931 109),(R Z6166 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u84 84),Z7115,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z369 8),Z3793,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1395,(R Z5486 u22 22),Z1395,Z1395⟩,⟨Z2089,Z6586,Z2089,Z2089⟩,⟨Z2844,(R Z7347 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z615,(R (R (R Z4368 u22 22) u63 63) u127 127),Z615,Z615⟩,⟨(R u90 Z1546 90),(R (R Z5706 u63 63) u127 127),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨Z2294,Z6800,Z2294,Z2294⟩,⟨(R u90 Z2991 90),Z7504,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z997,(R Z4949 u84 84),Z997,Z997⟩,⟨Z1731,Z5828,Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z6898 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3208,Z7674,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R Z7847 u64 64),(R u65 Z116 65)⟩,⟨(R Z1275 u26 26),(R (R (R Z5372 u63 63) u84 84) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1990,Z6362,Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7160,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3830,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1419,(R Z5545 u87 87),Z1419,Z1419⟩,⟨Z2176,(R Z6686 u64 64),Z2176,Z2176⟩,⟨Z2871,(R Z7372 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z4576,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u90 Z1563 90),(R (R Z5742 u63 63) u127 127),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2334 45),Z6825,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3077 u64 64),(R Z7538 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z1065 u22 22),Z4995,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1784,Z5860,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z6959 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3314 u127 127),Z7701,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3642,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1341 90),(R Z5392 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2044 u111 111),Z6442,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2776,(R (R Z7306 u16 16) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z528 43),Z3873,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1446,(R Z5581 u87 87),Z1446,Z1446⟩,⟨(R u107 Z2226 107),Z6738,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2887,(R (R Z7396 u16 16) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4632,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R (R Z5767 u63 63) u127 127),Z1630,Z1630⟩,⟨(R Z2456 u64 64),Z6849,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3101,Z7593,Z3101,Z3101⟩⟩,⟨⟨Z1132,Z5037,Z1132,Z1132⟩,⟨Z1856,Z5982,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z7003 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3372,(R Z7753 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7788,(R u65 Z25 65)⟩,⟨Z1159,(R (R Z5319 u22 22) u84 84),Z1159,Z1159⟩,⟨Z1884,(R Z6066 u70 70),Z1884,Z1884⟩,⟨Z2653,Z7070,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z310 8),Z3738,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1365,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1365,Z1365⟩,⟨Z2066,(R Z6530 u64 64),Z2066,Z2066⟩,⟨(R Z2813 u63 63),(R Z7334 u16 16),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z593,(R Z4276 u84 84),Z593,Z593⟩,⟨Z1510,Z5682,Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z6779,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2971 u26 26),Z7458,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4714,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1670,(R (R Z5806 u63 63) u127 127),Z1670,Z1670⟩,⟨(R u49 Z2505 49),(R Z6873 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3182 u64 64),Z7655,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7829 u64 64),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),(R Z5353 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1956,(R Z6258 u16 16),Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R Z7127 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3800,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1400,(R Z5496 u22 22),Z1400,Z1400⟩,⟨(R Z2099 u72 72),Z6614,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2852,(R Z7355 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z710 78),Z4476,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5711,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2312 45),(R Z6805 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),Z7522,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1001,(R Z4962 u22 22),Z1001,Z1001⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R Z6920 u16 16) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3302,Z7678,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1281 90),(R Z5376 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z1994 u70 70),Z6386,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2756 u22 22),(R Z7169 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u78 Z492 78),Z3845,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1423,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1423,Z1423⟩,⟨Z2201,(R Z6706 u64 64),Z2201,Z2201⟩,⟨Z2875,(R (R Z7376 u16 16) u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R (R Z4586 u63 63) u127 127),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1573,Z5750,Z1573,Z1573⟩,⟨(R u109 Z2357 109),Z6833,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3083,(R Z7545 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1077,Z5009,Z1077,Z1077⟩,⟨(R u107 Z1815 107),Z5866,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z6976 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,(R Z7722 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3656,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1345 90),(R (R (R Z5396 u63 63) u84 84) u127 127),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2050,Z6458,Z2050,Z2050⟩,⟨Z2781,(R Z7311 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z548 107),Z3878,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1455 90),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2232 107),(R Z6747 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2891,Z7402,Z2891,Z2891⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4646 u63 63) u127 127),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5774,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6853,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3105,(R Z7604 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z1142 u70 70),Z5043,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1863,Z5991,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3380,(R Z7762 u64 64),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7772,(R u1 Z5 1)⟩,⟨(R Z1147 u70 70),Z5048,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1873,Z6006,Z1873,Z1873⟩,⟨Z2633,(R (R Z7026 u64 64) u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z201 1),Z3686,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1350 90),(R Z5404 u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2055,Z6486,Z2055,Z2055⟩,⟨Z2786,(R Z7318 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z558 107),(R Z4060 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,(R (R Z5662 u63 63) u127 127),Z1468,Z1468⟩,⟨(R u107 Z2240 107),(R Z6765 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2921 113),(R Z7422 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z927 90),Z4680,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1657,(R (R Z5782 u63 63) u127 127),Z1657,Z1657⟩,⟨(R Z2482 u111 111),(R Z6862 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u109 Z3141 109),Z7618,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R Z7795 u64 64),(R u65 Z30 65)⟩,⟨Z1164,(R (R (R (R Z5326 u22 22) u63 63) u84 84) u127 127),Z1164,Z1164⟩,⟨Z1889,(R Z6094 u70 70),Z1889,Z1889⟩,⟨Z2666,Z7108,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z356 8),Z3761,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1384,(R Z5454 u22 22),Z1384,Z1384⟩,⟨Z2077,Z6558,Z2077,Z2077⟩,⟨(R Z2836 u87 87),(R Z7339 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z604,(R Z4294 u84 84),Z604,Z604⟩,⟨Z1519,Z5696,Z1519,Z1519⟩,⟨(R u107 Z2272 107),Z6788,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2979 90),(R Z7482 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z990,(R (R Z4732 u63 63) u127 127),Z990,Z990⟩,⟨Z1677,(R (R Z5815 u63 63) u127 127),Z1677,Z1677⟩,⟨(R u113 Z2510 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3189,(R Z7666 u64 64),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7836 u64 64),(R u65 Z69 65)⟩,⟨Z1242,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1242,Z1242⟩,⟨Z1970,Z6306,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z7136 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6646,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7363 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4520,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u90 Z1556 90),(R (R Z5724 u63 63) u127 127),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2323 109),(R Z6817 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),Z7528,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1006,(R Z4975 u87 87),Z1006,Z1006⟩,⟨Z1775,Z5843,Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3307,(R Z7684 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨(R u90 Z1334 90),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2018,Z6414,Z2018,Z2018⟩,⟨Z2764,(R Z7264 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3859,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1434 u26 26),(R (R (R Z5571 u63 63) u87 87) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2206,(R Z6721 u70 70),Z2206,Z2206⟩,⟨Z2880,(R Z7386 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z819 78),Z4600,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u79 Z1601 79),Z5757,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6841,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3093,Z7570,Z3093,Z3093⟩⟩,⟨⟨Z1093,Z5024,Z1093,Z1093⟩,⟨Z1837,(R (R Z5872 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2575,(R (R Z6981 u64 64) u70 70),Z2575,Z2575⟩,⟨Z3325,Z7737,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7778,(R u1 Z18 1)⟩,⟨Z1152,Z5052,Z1152,Z1152⟩,⟨Z1877,Z6022,Z1877,Z1877⟩,⟨Z2646,(R (R Z7036 u64 64) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1355 90),(R Z5410 u84 84),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u8 Z2059 8),Z6494,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2797,(R Z7323 u16 16),Z2797,Z2797⟩⟩,⟨⟨Z581,Z4112,Z581,Z581⟩,⟨Z1474,Z5669,Z1474,Z1474⟩,⟨(R u43 Z2244 43),(R Z6770 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),(R Z7443 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z954,(R (R Z4692 u63 63) u127 127),Z954,Z954⟩,⟨Z1661,Z5791,Z1661,Z1661⟩,⟨(R u49 Z2490 49),Z6866,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,(R Z7642 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,Z7803,(R u1 Z36 1)⟩,⟨Z1201,(R (R Z5332 u84 84) u87 87),Z1201,Z1201⟩,⟨(R u109 Z1924 109),Z6126,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u84 84),Z7112,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3765,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1391,(R Z5473 u22 22),Z1391,Z1391⟩,⟨Z2083,Z6574,Z2083,Z2083⟩,⟨Z2840,(R Z7343 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z612,(R Z4308 u84 84),Z612,Z612⟩,⟨(R (R Z1542 u14 14) u26 26),Z5703,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z6795,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2987 90),(R Z7500 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z994,(R Z4942 u84 84),Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5822 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6892 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3199,Z7670,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,(R Z7842 u64 64),(R u1 Z91 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5369 u84 84),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1981,Z6350,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7146,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3823,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1412,(R Z5522 u87 87),Z1412,Z1412⟩,⟨Z2155,(R Z6670 u64 64),Z2155,Z2155⟩,⟨Z2868,(R Z7367 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u79 Z767 79),Z4560,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1560,Z5730,Z1560,Z1560⟩,⟨(R u45 Z2330 45),Z6822,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),Z7534,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1042,Z4992,Z1042,Z1042⟩,⟨Z1780,Z5854,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z6947 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3311 u127 127),Z7689,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3637,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1338 90),(R Z5387 u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2026,Z6430,Z2026,Z2026⟩,⟨Z2773,(R Z7298 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z516 43),Z3864,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1440 90),(R Z5578 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2223 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2884,(R (R Z7391 u16 16) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4616,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5764,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6845,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3097,Z7584,Z3097,Z3097⟩⟩,⟨⟨Z1125,Z5032,Z1125,Z1125⟩,⟨Z1850,Z5970,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z6997 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3337,Z7741,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7784,(R u65 Z22 65)⟩,⟨Z1156,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1156,Z1156⟩,⟨Z1881,(R Z6054 u70 70),Z1881,Z1881⟩,⟨Z2650,(R Z7062 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3721,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1360,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨Z2063,Z6514,Z2063,Z2063⟩,⟨Z2810,(R (R Z7331 u16 16) u64 64),Z2810,Z2810⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4258 u84 84) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1497,Z5678,Z1497,Z1497⟩,⟨(R u43 Z2248 43),(R Z6774 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2958,(R Z7452 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z960,(R (R Z4708 u63 63) u127 127),Z960,Z960⟩,⟨Z1666,(R (R Z5801 u63 63) u127 127),Z1666,Z1666⟩,⟨(R u49 Z2495 49),Z6870,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3179 u64 64),(R Z7651 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z7820,(R u1 Z41 1)⟩,⟨(R u8 Z1209 8),(R (R Z5338 u84 84) u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1939,Z6182,Z1939,Z1939⟩,⟨(R Z2680 u84 84),Z7116,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z372 8),Z3794,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1397,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1397,Z1397⟩,⟨Z2092,Z6590,Z2092,Z2092⟩,⟨Z2846,(R (R Z7352 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨Z616,(R Z4379 u87 87),Z616,Z616⟩,⟨Z1547,(R (R Z5707 u63 63) u127 127),Z1547,Z1547⟩,⟨(R u45 Z2299 45),Z6801,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,Z7507,Z2993,Z2993⟩⟩,⟨⟨Z998,(R Z4950 u84 84),Z998,Z998⟩,⟨Z1742,Z5830,Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3209,Z7675,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3604,(R Z7848 u64 64),(R u65 Z117 65)⟩,⟨(R Z1276 u26 26),(R Z5373 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z1991 u70 70),Z6366,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,(R Z7162 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z486 78),Z3831,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1420,(R Z5546 u87 87),Z1420,Z1420⟩,⟨Z2177,Z6690,Z2177,Z2177⟩,⟨Z2872,(R Z7373 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4580,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5744,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2335 45),Z6827,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),Z7541,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z1067 u22 22),Z4999,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u43 Z1789 43),(R (R Z5861 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6965 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3315 u127 127),(R Z7704 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3652,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1342 90),(R Z5393 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2047 u111 111),(R Z6446 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2778,(R Z7307 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z542 107),Z3874,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1449,(R Z5582 u87 87),Z1449,Z1449⟩,⟨(R u107 Z2228 107),Z6739,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2888,(R (R Z7397 u16 16) u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1636,Z5769,Z1636,Z1636⟩,⟨(R Z2457 u16 16),Z6850,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3102,(R Z7596 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z1134,Z5040,Z1134,Z1134⟩,⟨Z1858,Z5986,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z7004 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,Z7755,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7790 u64 64),(R u65 Z26 65)⟩,⟨Z1160,(R (R Z5321 u22 22) u84 84),Z1160,Z1160⟩,⟨Z1885,(R Z6074 u70 70),Z1885,Z1885⟩,⟨Z2654,(R Z7081 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1368,(R (R Z5423 u22 22) u87 87),Z1368,Z1368⟩,⟨(R u8 Z2067 8),Z6534,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2816,(R Z7335 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z596,(R Z4280 u84 84),Z596,Z596⟩,⟨(R Z1513 u77 77),Z5684,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u43 Z2252 43),Z6781,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2972 u26 26),(R Z7460 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4716,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1671,Z5807,Z1671,Z1671⟩,⟨(R u113 Z2506 113),(R Z6877 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3184 u64 64),Z7656,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R Z7831 u64 64),(R u1 Z45 1)⟩,⟨Z1219,(R Z5354 u84 84),Z1219,Z1219⟩,⟨Z1959,(R Z6278 u16 16),Z1959,Z1959⟩,⟨(R u49 Z2694 49),Z7128,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1401,(R Z5497 u22 22),Z1401,Z1401⟩,⟨(R Z2100 u72 72),(R Z6626 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,(R Z7359 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),Z4480,(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨(R u90 Z1552 90),Z5715,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2314 109),Z6806,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3028 107),Z7523,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1002,(R (R (R Z4965 u22 22) u63 63) u127 127),Z1002,Z1002⟩,⟨Z1756,(R (R Z5834 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3303,Z7679,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1284 90),(R Z5377 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z1995 u70 70),Z6394,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2757 u22 22),(R Z7171 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z496 78),Z3847,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1430,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1430,Z1430⟩,⟨Z2202,(R Z6710 u64 64),Z2202,Z2202⟩,⟨Z2876,(R Z7377 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z809 79),(R (R Z4587 u63 63) u127 127),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1574,(R (R Z5751 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2358 109),Z6834,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3085,(R Z7556 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z1078,(R (R Z5011 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u107 Z1818 107),(R (R Z5867 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z6977 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3320,(R Z7731 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3671,Z194,Z194⟩,⟨(R u90 Z1346 90),(R Z5398 u84 84),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2051,Z6466,Z2051,Z2051⟩,⟨Z2782,(R Z7312 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3879,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1458,Z5653,Z1458,Z1458⟩,⟨(R u107 Z2233 107),Z6754,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2892,Z7403,Z2892,Z2892⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4648 u63 63) u127 127),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5776,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2476,(R Z6855 u64 64),Z2476,Z2476⟩,⟨(R u45 Z3111 45),Z7608,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1143,Z5044,Z1143,Z1143⟩,⟨Z1864,Z5994,Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z7010 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,(R Z7765 u64 64),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R Z7775 u64 64),(R u1 Z8 1)⟩,⟨Z1149,Z5049,Z1149,Z1149⟩,⟨Z1874,Z6007,Z1874,Z1874⟩,⟨Z2639,(R (R Z7030 u64 64) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1351 90),(R Z5405 u84 84),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u8 Z2056 8),(R Z6489 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,(R (R Z7319 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨Z1471,Z5664,Z1471,Z1471⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6766 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u113 Z2924 113),Z7424,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z932 u84 84),Z4684,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1658,(R (R Z5785 u63 63) u127 127),Z1658,Z1658⟩,⟨(R Z2483 u111 111),Z6863,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R u109 Z3150 109),(R Z7622 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7796 u64 64),(R u65 Z32 65)⟩,⟨Z1165,(R (R Z5329 u84 84) u87 87),Z1165,Z1165⟩,⟨Z1890,(R (R Z6098 u64 64) u70 70),Z1890,Z1890⟩,⟨Z2668,Z7109,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z357 8),Z3762,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1385,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1385,Z1385⟩,⟨Z2078,Z6562,Z2078,Z2078⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7340 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z605,(R Z4296 u84 84),Z605,Z605⟩,⟨Z1523,(R (R Z5697 u63 63) u127 127),Z1523,Z1523⟩,⟨(R u107 Z2273 107),Z6790,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R Z7485 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z991,(R (R Z4937 u22 22) u84 84),Z991,Z991⟩,⟨Z1678,(R (R Z5816 u63 63) u127 127),Z1678,Z1678⟩,⟨(R u113 Z2511 113),(R Z6888 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3195,Z7667,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z7837,(R u65 Z70 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5363 u84 84),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1972,Z6330,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7139,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7364 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),Z4536,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5725,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2325 109),Z6819,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u127 127),(R Z7530 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1007,(R Z4976 u87 87),Z1007,Z1007⟩,⟨Z1777,Z5845,Z1777,Z1777⟩,⟨(R u49 Z2529 49),(R (R Z6929 u16 16) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3308,(R Z7686 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3632,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u90 Z1335 90),(R Z5382 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2020,Z6418,Z2020,Z2020⟩,⟨Z2769,(R Z7282 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3860,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1435 u26 26),(R Z5575 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2213 43),(R Z6722 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2881,(R (R Z7387 u16 16) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u79 Z1604 79),(R (R Z5760 u63 63) u127 127),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u109 Z2363 109),Z6842,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3094,Z7572,Z3094,Z3094⟩⟩,⟨⟨(R Z1094 u87 87),Z5025,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1840,Z5903,Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z6982 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3326,Z7738,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7781 u64 64),(R u65 Z19 65)⟩,⟨Z1153,(R (R Z5053 u63 63) u127 127),Z1153,Z1153⟩,⟨Z1878,(R Z6026 u64 64),Z1878,Z1878⟩,⟨Z2647,(R Z7054 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3716,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u90 Z1356 90),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2060,Z6498,Z2060,Z2060⟩,⟨Z2806,(R Z7324 u16 16),Z2806,Z2806⟩⟩,⟨⟨Z585,Z4116,Z585,Z585⟩,⟨Z1475,Z5670,Z1475,Z1475⟩,⟨(R u43 Z2245 43),(R Z6771 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2937 113),Z7444,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z957,Z4696,Z957,Z957⟩,⟨Z1662,Z5792,Z1662,Z1662⟩,⟨(R u49 Z2491 49),Z6867,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3167,Z7643,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3522,(R Z7807 u64 64),(R u1 Z38 1)⟩,⟨Z1206,(R (R Z5334 u84 84) u87 87),Z1206,Z1206⟩,⟨(R u109 Z1925 109),Z6134,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u84 84),Z7113,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z365 8),Z3769,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1393,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1393,Z1393⟩,⟨Z2086,Z6578,Z2086,Z2086⟩,⟨Z2841,(R Z7344 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z613,(R (R (R Z4312 u63 63) u84 84) u127 127),Z613,Z613⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5704 u63 63) u127 127),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),Z6796,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2988 90),Z7502,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z995,(R Z4946 u84 84),Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5825,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6893 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3206,(R Z7672 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3599,Z7843,(R u1 Z100 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5370 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1983,Z6354,Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z7151 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3825,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1413,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1413,Z1413⟩,⟨Z2172,Z6674,Z2172,Z2172⟩,⟨Z2869,(R (R Z7369 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z4568,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u78 Z1561 78),(R (R Z5731 u63 63) u127 127),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2331 45),Z6823,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3074 u64 64),Z7535,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z1063 u22 22),Z4993,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1781,(R (R Z5856 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R Z6950 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3312 u127 127),Z7693,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3639,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1339 90),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2032,Z6434,Z2032,Z2032⟩,⟨Z2774,(R Z7299 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u43 Z521 43),Z3866,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1442 90),(R Z5579 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2224 43),(R Z6732 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2885,(R Z7392 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4620 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,Z5765,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6846,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3099,(R Z7587 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z1126,Z5034,Z1126,Z1126⟩,⟨Z1851,Z5974,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3339,Z7746,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7786 u64 64),(R u65 Z23 65)⟩,⟨Z1157,(R (R Z5315 u22 22) u84 84),Z1157,Z1157⟩,⟨Z1882,(R Z6058 u70 70),Z1882,Z1882⟩,⟨Z2651,(R Z7065 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1361,(R Z5415 u84 84),Z1361,Z1361⟩,⟨(R u8 Z2064 8),Z6518,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2811 u63 63),(R Z7332 u16 16),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4268 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1503,(R (R Z5679 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z6776 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u26 26),Z7455,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z962,Z4710,Z962,Z962⟩,⟨Z1668,Z5802,Z1668,Z1668⟩,⟨(R u49 Z2496 49),Z6871,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3180 u64 64),Z7652,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R Z7822 u64 64),(R u1 Z42 1)⟩,⟨Z1210,(R (R (R (R Z5339 u63 63) u84 84) u87 87) u127 127),Z1210,Z1210⟩,⟨Z1943,(R Z6242 u16 16),Z1943,Z1943⟩,⟨Z2681,(R Z7117 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3795,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1398,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1398,Z1398⟩,⟨(R Z2097 u72 72),Z6594,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2847,(R Z7353 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z617,(R Z4384 u87 87),Z617,Z617⟩,⟨(R u78 Z1548 78),Z5708,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2300 45),Z6803,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z7511 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z999,(R (R (R Z4951 u63 63) u84 84) u127 127),Z999,Z999⟩,⟨Z1746,(R (R Z5831 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u113 Z2521 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3210,Z7676,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3606,(R Z7850 u64 64),(R u65 Z118 65)⟩,⟨(R Z1278 u26 26),(R Z5374 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z1992 u70 70),Z6374,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,Z7163,Z2734,Z2734⟩⟩,⟨⟨(R u90 Z488 90),Z3842,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1421,(R Z5547 u87 87),Z1421,Z1421⟩,⟨Z2178,Z6694,Z2178,Z2178⟩,⟨Z2873,(R Z7374 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z4584,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u78 Z1565 78),(R (R Z5746 u63 63) u127 127),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2337 45),(R Z6828 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3079,Z7542,Z3079,Z3079⟩⟩,⟨⟨Z1068,Z5000,Z1068,Z1068⟩,⟨(R u43 Z1792 43),Z5863,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),(R Z6972 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3316,Z7708,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3653,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1343 90),(R Z5394 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2048 u111 111),Z6450,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2779,(R Z7308 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3875,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 Z1451 90),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2229 107),Z6740,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2889,Z7399,Z2889,Z2889⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨(R (R Z1648 u16 16) u64 64),Z5770,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6851,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3103,Z7599,Z3103,Z3103⟩⟩,⟨⟨Z1136,(R (R Z5041 u63 63) u127 127),Z1136,Z1136⟩,⟨Z1859,Z5989,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z7005 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3376,Z7757,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z7791,(R u65 Z27 65)⟩,⟨Z1161,(R (R Z5323 u22 22) u84 84),Z1161,Z1161⟩,⟨Z1886,(R Z6078 u70 70),Z1886,Z1886⟩,⟨Z2659,Z7083,Z2659,Z2659⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),Z1369,Z1369⟩,⟨(R u8 Z2068 8),Z6542,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2819,(R Z7336 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z599,(R Z4282 u84 84),Z599,Z599⟩,⟨(R Z1515 u77 77),Z5685,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u107 Z2269 107),Z6783,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R Z7467 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4720 u63 63) u127 127),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1672,(R (R Z5810 u63 63) u127 127),Z1672,Z1672⟩,⟨(R u113 Z2507 113),(R Z6880 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3185,Z7657,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R Z7832 u64 64),(R u65 Z63 65)⟩,⟨(R u8 Z1220 8),(R Z5355 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1960,(R (R Z6290 u16 16) u64 64),Z1960,Z1960⟩,⟨(R u49 Z2699 49),Z7130,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1403,Z1403⟩,⟨(R Z2101 u72 72),Z6630,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2856,(R Z7360 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u77 77) 78),Z4494,(R u78 (R (R Z719 u70 70) u77 77) 78),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨(R u78 Z1553 78),(R (R Z5716 u63 63) u127 127),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2315 109),Z6808,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3033 107),Z7525,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1003,(R Z4970 u87 87),Z1003,Z1003⟩,⟨Z1768,(R (R Z5836 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R (R Z6923 u16 16) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3304,Z7680,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1287 90),(R Z5378 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1996,Z6402,Z1996,Z1996⟩,⟨(R Z2758 u22 22),(R Z7182 u16 16),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3848,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1431,(R Z5561 u87 87),Z1431,Z1431⟩,⟨Z2203,(R Z6713 u70 70),Z2203,Z2203⟩,⟨Z2877,(R Z7383 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z810 79),(R (R Z4588 u63 63) u127 127),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1577,(R (R Z5752 u63 63) u127 127),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6838 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3087,(R Z7560 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z1089 u87 87),Z5012,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5868 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z6978 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3321,Z7733,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1347 90),(R Z5401 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2052,Z6470,Z2052,Z2052⟩,⟨Z2783,(R Z7314 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z554 107),Z3881,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1464 u84 84),Z5655,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2234 107),Z6758,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,Z7406,Z2893,Z2893⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4672 u63 63) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1653,Z5777,Z1653,Z1653⟩,⟨Z2479,Z6856,Z2479,Z2479⟩,⟨(R u45 Z3115 45),(R Z7611 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z1144 u70 70),Z5045,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1866,Z5998,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3394,(R Z7767 u64 64),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7776,(R u1 Z9 1)⟩,⟨Z1150,(R (R Z5050 u63 63) u127 127),Z1150,Z1150⟩,⟨Z1875,Z6010,Z1875,Z1875⟩,⟨Z2640,(R (R Z7033 u64 64) u70 70),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1353 90),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2057,(R Z6490 u64 64),Z2057,Z2057⟩,⟨Z2791,(R Z7320 u16 16),Z2791,Z2791⟩⟩,⟨⟨Z568,Z4100,Z568,Z568⟩,⟨Z1472,Z5665,Z1472,Z1472⟩,⟨Z2242,(R Z6767 u16 16),Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z7429,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨Z1659,(R (R Z5787 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2484 u111 111),Z6864,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u109 Z3151 109),(R Z7626 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7797,(R u65 Z34 65)⟩,⟨Z1166,(R (R Z5330 u84 84) u87 87),Z1166,Z1166⟩,⟨(R u45 Z1892 45),Z6118,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z7110,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z359 8),Z3763,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1387,(R Z5470 u22 22),Z1387,Z1387⟩,⟨Z2080,(R Z6566 u64 64),Z2080,Z2080⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7341 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z608,(R Z4300 u84 84),Z608,Z608⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5699,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2274 107),(R Z6792 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,(R Z7487 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z992,(R (R Z4938 u84 84) u87 87),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5818,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6889 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3197,Z7668,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R Z7839 u64 64),(R u65 Z71 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5367 u84 84),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1975,(R Z6345 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7141,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨Z1410,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6658,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7365 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4552 u63 63) u127 127),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u90 Z1558 90),Z5728,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6820,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3052,Z7531,Z3052,Z3052⟩⟩,⟨⟨Z1008,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1008,Z1008⟩,⟨Z1778,(R (R Z5846 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3309,(R Z7687 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3633,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u90 Z1336 90),(R Z5385 u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨Z2770,(R Z7293 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u90 Z505 90),Z3861,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1437 u26 26),(R (R (R Z5576 u63 63) u87 87) u127 127),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2214 43),(R Z6723 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,(R Z7388 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u79 Z1610 79),Z5761,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6843,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3095,(R Z7577 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z1122,(R (R Z5028 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1841,Z5915,Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R (R Z6991 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7782,(R u65 Z20 65)⟩,⟨Z1154,(R (R Z5055 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1879,(R Z6046 u70 70),Z1879,Z1879⟩,⟨Z2648,(R Z7056 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z251 8),Z3718,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1358 90),(R Z5412 u84 84),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2061,Z6506,Z2061,Z2061⟩,⟨(R Z2808 u63 63),(R Z7326 u16 16),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4118 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,(R (R Z5671 u63 63) u127 127),Z1477,Z1477⟩,⟨(R u43 Z2246 43),(R Z6772 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,Z7448,Z2942,Z2942⟩⟩,⟨⟨Z958,Z4700,Z958,Z958⟩,⟨Z1664,Z5793,Z1664,Z1664⟩,⟨(R u49 Z2492 49),(R Z6868 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3176,Z7646,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R Z7811 u64 64),(R u1 Z39 1)⟩,⟨(R u8 Z1207 8),(R (R Z5335 u84 84) u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z1930 109),Z6154,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u84 84),Z7114,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z366 8),Z3774,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1394,(R Z5482 u22 22),Z1394,Z1394⟩,⟨Z2087,Z6582,Z2087,Z2087⟩,⟨Z2843,(R Z7345 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z614,(R Z4352 u22 22),Z614,Z614⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5705,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2278 107),Z6797,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2990 90),Z7503,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z996,(R Z4947 u84 84),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5827 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6895 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3207,Z7673,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3601,(R Z7845 u64 64),(R u65 Z115 65)⟩,⟨Z1254,(R Z5371 u84 84),Z1254,Z1254⟩,⟨Z1986,Z6358,Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7157 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3829,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1418,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1418,Z1418⟩,⟨Z2175,Z6682,Z2175,Z2175⟩,⟨Z2870,(R Z7371 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z4572,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5741,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2332 45),Z6824,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3075 u64 64),Z7536,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z1064 u22 22),Z4994,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1782,(R (R Z5859 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3313 u127 127),(R Z7696 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨(R u90 Z1340 90),(R Z5391 u84 84),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2043 u111 111),Z6438,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2775,(R Z7301 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u43 Z522 43),Z3868,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1443 90),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2225 43),Z6736,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2886,(R (R Z7394 u16 16) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4624,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,Z5766,Z1627,Z1627⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩,⟨Z3100,Z7588,Z3100,Z3100⟩⟩,⟨⟨Z1128,(R (R Z5035 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z7001 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3341,(R Z7747 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7787,(R u65 Z24 65)⟩,⟨Z1158,(R (R Z5317 u22 22) u84 84),Z1158,Z1158⟩,⟨Z1883,(R Z6062 u70 70),Z1883,Z1883⟩,⟨Z2652,(R (R Z7067 u16 16) u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z303 8),Z3737,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1362,(R (R (R Z5416 u63 63) u84 84) u127 127),Z1362,Z1362⟩,⟨(R u8 Z2065 8),Z6526,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2812 u63 63),(R Z7333 u16 16),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4274 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,Z5680,Z1507,Z1507⟩,⟨(R u43 Z2250 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),Z7457,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z982,Z4712,Z982,Z982⟩,⟨Z1669,Z5803,Z1669,Z1669⟩,⟨(R u49 Z2499 49),Z6872,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3181 u64 64),Z7654,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7826 u64 64),(R u1 Z43 1)⟩,⟨(R u8 Z1211 8),(R Z5352 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1955,(R Z6254 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z7118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3797,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1399,(R Z5494 u22 22),Z1399,Z1399⟩,⟨(R Z2098 u72 72),(R Z6598 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2850,(R Z7354 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z709 78),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u90 Z1550 90),Z5709,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2309 45),Z6804,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3007 43),Z7517,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1000,(R Z4956 u22 22),Z1000,Z1000⟩,⟨Z1754,Z5832,Z1754,Z1754⟩,⟨Z2522,(R (R Z6918 u16 16) u70 70),Z2522,Z2522⟩,⟨Z3301,(R Z7677 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R Z7851 u64 64),(R u65 Z125 65)⟩,⟨(R Z1279 u26 26),(R Z5375 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z1993 u70 70),Z6378,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2748,(R Z7166 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3843,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1422,(R Z5548 u87 87),Z1422,Z1422⟩,⟨Z2195,(R Z6698 u64 64),Z2195,Z2195⟩,⟨Z2874,(R Z7375 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R (R Z4585 u63 63) u127 127),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1572,(R (R Z5749 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2356 109),Z6829,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,Z7544,Z3080,Z3080⟩⟩,⟨⟨Z1076,(R (R Z5001 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1807,(R (R Z5865 u63 63) u127 127),Z1807,Z1807⟩,⟨(R u113 Z2554 113),(R Z6973 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3317,(R Z7711 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3654,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1344 90),(R Z5395 u84 84),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2049,Z6454,Z2049,Z2049⟩,⟨Z2780,(R Z7309 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z547 107),Z3876,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1452 90),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2230 107),Z6742,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2890,Z7401,Z2890,Z2890⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4644,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5773 u63 63) u127 127),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6852,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3104,Z7601,Z3104,Z3104⟩⟩,⟨⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z1862,Z5990,Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z7006 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3378,(R Z7758 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,Z7792,(R u65 Z28 65)⟩,⟨Z1162,(R (R Z5324 u22 22) u84 84),Z1162,Z1162⟩,⟨Z1887,(R Z6082 u70 70),Z1887,Z1887⟩,⟨Z2660,Z7095,Z2660,Z2660⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3759,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,(R Z5444 u22 22),Z1371,Z1371⟩,⟨(R u8 Z2069 8),Z6550,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2834 u127 127),(R Z7337 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z602,(R Z4284 u84 84),Z602,Z602⟩,⟨(R Z1516 u77 77),(R (R Z5686 u63 63) u127 127),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u107 Z2270 107),Z6784,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R Z7473 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R Z986 u84 84),Z4724,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1674,Z5812,Z1674,Z1674⟩,⟨(R u113 Z2508 113),(R Z6882 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3186,(R Z7659 u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,Z7833,(R u65 Z64 65)⟩,⟨(R u8 Z1221 8),(R Z5358 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1962,Z6298,Z1962,Z1962⟩,⟨(R u49 Z2700 49),Z7133,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3813,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R Z5500 u22 22),Z1404,Z1404⟩,⟨Z2102,Z6634,Z2102,Z2102⟩,⟨Z2859,(R (R Z7361 u16 16) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z4496,(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1554,Z5717,Z1554,Z1554⟩,⟨(R u109 Z2316 109),Z6811,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3035 107),Z7526,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1004,(R Z4971 u87 87),Z1004,Z1004⟩,⟨Z1769,(R (R Z5837 u63 63) u127 127),Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R (R Z6924 u16 16) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3305,(R Z7681 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1293,(R Z5379 u84 84),Z1293,Z1293⟩,⟨Z2006,Z6406,Z2006,Z2006⟩,⟨(R Z2759 u22 22),(R Z7237 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u78 Z498 78),Z3854,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1432,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1432,Z1432⟩,⟨Z2204,(R (R Z6715 u16 16) u70 70),Z2204,Z2204⟩,⟨Z2878,(R Z7384 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z815 78),Z4592,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1583,Z5753,Z1583,Z1583⟩,⟨(R u109 Z2360 109),Z6839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3089,(R Z7565 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z1090 u87 87),Z5018,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),(R (R Z5870 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R Z6979 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3322,Z7734,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3680,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1348 90),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2053 8),Z6474,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2784,(R Z7316 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3934,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1466,Z5660,Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R Z6763 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),Z7408,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4676,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1655,(R (R Z5778 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2480,Z6857,Z2480,Z2480⟩,⟨(R u109 Z3137 109),Z7612,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z1145 u70 70),(R (R Z5046 u63 63) u127 127),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1869,Z6002,Z1869,Z1869⟩,⟨Z2626,(R (R Z7021 u64 64) u70 70),Z2626,Z2626⟩,⟨Z3395,(R Z7768 u64 64),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32121 ok32121)
