import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s23902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 12550758539) (lf 102266795671606) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 9002803818478277361676) (lf 13893214411) (lf 13893214411)) (lf 136905372803301)) (node (node (lf 7379382255801213173892) (lf 878288798956634136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550856883) (lf 8855365009061525962828) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 104465416306736) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363537)) (node (node (lf 46730922074117) (lf 1008918479804039244) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711688377) (lf 14966980688) (lf 16711688377) (lf 16711688377)) (node (lf 6510288921) (lf 1062939679261163556) (lf 6510288921) (lf 6510288921)) (lf 8523833451)) (node (node (lf 14765211796) (lf 1144046256412147824) (lf 14765211796) (lf 14765211796)) (node (lf 141300197744817) (lf 9127297032) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 8707908134668730171440) (lf 141302345441489) (lf 141302345441489)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 4094042125) (lf 139650191573046) (lf 4094042125) (lf 4094042125)) (node (lf 130305886871693) (lf 96766553096206) (lf 130305886871693) (lf 130305886871693)) (lf 15906726059)) (node (node (lf 112709673787525) (lf 878307491057238046) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443023509) (lf 131955623329876) (lf 16443023509) (lf 16443023509)) (node (lf 1728707) (lf 129754720993336) (lf 1728707) (lf 1728707)) (lf 16443662515)) (node (node (lf 1745045) (lf 15033983072) (lf 1745045) (lf 1745045)) (node (lf 138001260109995) (lf 116009617293350) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 1153051258119880742) (lf 761931) (lf 761931)) (lf 141304358887615)) (node (node (lf 8191210140077751713934) (lf 9371783742546483036184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 7674611221371986198536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1062953972912341052) (lf 1892547) (lf 1892547)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 16040468623) (lf 109964048269376) (lf 16040468623) (lf 16040468623)) (node (lf 61028197523471) (lf 1062930883168141332) (lf 61028197523471) (lf 61028197523471)) (lf 1957999)) (node (node (lf 13892722831) (lf 12214362166) (lf 13892722831) (lf 13892722831)) (node (lf 105015642841239) (lf 950350790235832332) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 127556503011396) (lf 729159) (lf 729159)) (lf 8121147447)) (node (node (lf 1253401) (lf 900806796556959774) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 1062965522348212272) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 1044928579018129450) (lf 1826971) (lf 1826971)) (lf 141303419248833)) (node (node (lf 1324114368157466630) (lf 116558433779736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217785703672605851654) (lf 1153051256106614792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1153035866567475262) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 9740205143286557491204) (lf 89620399390744) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583834161) (lf 7600977402648716738632) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 129753513033766) (lf 62127843434573) (lf 62127843434573)) (lf 1974385)) (node (node (lf 792713258540826760) (lf 1080971125838446656) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953526455) (lf 14161313828) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 6494019616045590200356) (lf 2023635) (lf 2023635)) (lf 13872496543862660726840)) (node (node (lf 2080595987) (lf 918844284810657864) (lf 2080595987) (lf 2080595987)) (node (lf 140200551866527) (lf 1062972120357503038) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 882802288551755824) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 12416589989) (lf 9371783745845017919518) (lf 12416589989) (lf 12416589989)) (node (lf 99135164195684672269221896) (lf 6494019602851450667020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449927719) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 4094042155) (lf 7822284278442500816950) (lf 4094042155) (lf 4094042155)) (node (lf 1679437) (lf 882782497342455820) (lf 1679437) (lf 1679437)) (lf 15638241481)) (node (node (lf 10403029131) (lf 918841536568459288) (lf 10403029131) (lf 10403029131)) (node (lf 16308986035) (lf 123158993305676) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556881) (lf 129754184122416) (lf 123709085556881) (lf 123709085556881)) (lf 141303419347153)) (node (node (lf 1243039678253408260) (lf 13691805772) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638710399027) (lf 15839518828) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 1153029267752779812) (lf 15101272277) (lf 15101272277)) (lf 17114816699)) (node (node (lf 1302559) (lf 6862900447727854010392) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 129751499767816) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 9003074054247129382960) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 7315365925) (lf 9371810782835944980538) (lf 7315365925) (lf 7315365925)) (node (lf 130306960662733) (lf 17181032462) (lf 130306960662733) (lf 130306960662733)) (lf 16846250155)) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 1098979476094877844) (lf 136354475212896) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327135043605) (lf 13153894460) (lf 64327135043605) (lf 64327135043605)) (lf 66528306159701)) (node (node (lf 3691192343) (lf 16107724912) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 1004407181917274154) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007699) (lf 7231916403891613597738) (lf 1007699) (lf 1007699)) (lf 9445881521099197104318)) (node (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 7674638242969750470664) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1071964470836232252) (lf 1925283) (lf 1925283)) (lf 3195187))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 12819193999) (lf 9371873836529263165504) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 11006345252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735787)) (node (node (lf 113810124955783) (lf 918841538850160698) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925142) (lf 950357387305697292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679959) (lf 129756331606096) (lf 679959) (lf 679959)) (lf 16712130803)) (node (node (lf 10330573011789929414664) (lf 864791193677463606) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575611) (lf 140752455073840) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 140748897353770) (lf 2056395) (lf 2056395)) (lf 1157564758318907584)) (node (node (lf 1892519) (lf 131951596797976) (lf 1892519) (lf 1892519)) (node (lf 13893165191) (lf 90169349013516) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1153051260133146692) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 9731907719) (lf 107214598701110) (lf 9731907719) (lf 9731907719)) (node (lf 1974449) (lf 8265069196502723313736) (lf 1974449) (lf 1974449)) (node (lf 53331750395977) (lf 101166478721066) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913489)) (node (node (lf 936845489248256136) (lf 918844288233209928) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953526455) (lf 14966669354) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 8707628904894762926116) (lf 1826967) (lf 1826967)) (lf 141303956300009)) (node (node (lf 1269907) (lf 13422952520) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 1062977069569114216) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 1071953475719888944) (lf 1040479) (lf 1040479)) (lf 3293449)) (node (node (lf 15637880997) (lf 105563719991326) (lf 15637880997) (lf 15637880997)) (node (lf 114912455598217) (lf 8560054939110678544396) (lf 114912455598217) (lf 114912455598217)) (lf 16040911047) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 2885984269) (lf 109963377180726) (lf 2885984269) (lf 2885984269)) (node (lf 100344237589254090412032012) (lf 1071933684510588940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16712016073)) (node (node (lf 11476787339) (lf 1116999920173121560) (lf 11476787339) (lf 11476787339)) (node (lf 12416606373) (lf 8855446074954330406990) (lf 12416606373) (lf 12416606373)) (node (lf 132505178546321) (lf 11945869362) (lf 132505178546321) (lf 132505178546321)) (lf 141303419117745)) (node (node (lf 14295408787) (lf 1080980471888609364) (lf 14295408787) (lf 14295408787)) (node (lf 67624059232307) (lf 2097375) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101272265) (lf 1153049058962374692) (lf 15101272265) (lf 15101272265)) (lf 2089087)) (node (node (lf 10551960982613777367054) (lf 86871619387416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1597507) (lf 7231862342004387381256) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1062947375842558002) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 12819243179) (lf 113262180548666) (lf 12819243179) (lf 12819243179)) (node (lf 130306960629901) (lf 93468420816916) (lf 130306960629901) (lf 130306960629901)) (lf 132507057873101)) (node (node (lf 87420906365067) (lf 1144021518340046878) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772796967) (lf 139654083887216) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 15972810812) (lf 119311307415701) (lf 119311307415701)) (lf 16712114419)) (node (node (lf 10268893319) (lf 17047249022) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 950357389721616432) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 8781442906086034505770) (lf 1007643) (lf 1007643)) (lf 141304358969569)) (node (node (lf 1466531) (lf 8265042148516679974936) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 882780298319200264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1071971067906097212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 16040583335) (lf 9371900858127027437632) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297862) (lf 127554355527716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735759)) (node (node (lf 79724190736521) (lf 12483584058) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 1044951121422778380) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 129757942218856) (lf 974871) (lf 974871)) (lf 17114783987)) (node (node (lf 10330573028832560971784) (lf 864793392700719162) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117047) (lf 1062965522885083192) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 8560226092389193351210) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 15503515783) (lf 6863008537417445982238) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 114358605185036) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8781713142954398154832) (lf 15906676901) (lf 15906676901)) (lf 3293509))) (node (node (node (lf 13490004103) (lf 123158389719136) (lf 13490004103) (lf 13490004103)) (node (lf 12953460881) (lf 8855446071655795523656) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573325) (lf 127554758180906) (lf 123709085573325) (lf 123709085573325)) (lf 62129722695729)) (node (node (lf 10403094675) (lf 1117002669690388552) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 14161477688) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002143725928598) (lf 7674638258362913259556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303956185305)) (node (node (lf 10671579275) (lf 13691387980) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260913) (lf 140753327775852) (lf 35738356260913) (lf 35738356260913)) (node (lf 2089183) (lf 7674728336952530599984) (lf 2089183) (lf 2089183)) (lf 3195157)) (node (node (lf 15637880969) (lf 112160789856286) (lf 15637880969) (lf 15637880969)) (node (lf 8560226109437932765320) (lf 1153014972490792972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13282196226605860044900) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 7315218445) (lf 123157516910646) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114897932) (lf 8707908114877520871436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449960491)) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 16443138197) (lf 9372062995410194464846) (lf 16443138197) (lf 16443138197)) (node (lf 8855446076609906933904) (lf 12348522552) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 9445818464106941382832)) (node (node (lf 10268876933) (lf 1117015865977405536) (lf 10268876933) (lf 10268876933)) (node (lf 138001528610995) (lf 116009483075620) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 8707655927592038826022) (lf 14564270233) (lf 14564270233)) (lf 14093884494345342271550)) (node (node (lf 999886538786652302) (lf 7527109335172172431384) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 747672308961034248) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1153025970560024632) (lf 1876163) (lf 1876163)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 11879637135) (lf 131953878499386) (lf 11879637135) (lf 11879637135)) (node (lf 8707854109071898132620) (lf 17181081620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080994218402152652)) (node (node (lf 9731956871) (lf 918834390481076278) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 116007604027400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 114361960628286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547861)) (node (node (lf 10671546503) (lf 1080947483117223960) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 950363986791481392) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 828755793951522858) (lf 1810635) (lf 1810635)) (lf 141304358772929)) (node (node (lf 1876133) (lf 9371864807339775852568) (lf 1876133) (lf 1876133)) (node (lf 1630279) (lf 1071931485487333384) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 140753058463804) (lf 7047258181) (lf 7047258181)) (lf 3277113))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071953479747289230) (lf 131954281152576) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092016033906830) (lf 96768163708966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040943823)) (node (node (lf 97316510998665) (lf 900827140743299136) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524816023577) (lf 1004396184921784334) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 134156257230956) (lf 1777863) (lf 1777863)) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 918839886764146752) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325111) (lf 129756532932668) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 828759092486406192) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 15637733541) (lf 7084387480700872769566) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 6493992581253686394892) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1153052362060709992) (lf 1892455) (lf 1892455)) (lf 3408201))) (node (node (node (lf 10268844169) (lf 1335440) (lf 10268844169) (lf 10268844169)) (node (lf 1466419) (lf 9372026963314640552008) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 17181261866) (lf 114912858284177) (lf 114912858284177)) (lf 13577312604388730732592)) (node (node (lf 12013756563) (lf 1144024269602144328) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 14966833214) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 1153018272636338212) (lf 8120901717) (lf 8120901717)) (lf 9187586568371679461560)) (node (node (lf 10403094669) (lf 14228258900) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047702584) (lf 630578718649188360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 8560226095687728234544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385)) (node (node (lf 1044936280432230536) (lf 9150666011339979096094) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663051) (lf 7231916387398939181068) (lf 1663051) (lf 1663051)) (lf 132506789404873) (lf 3424599))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 9371783759039157452854) (lf 15772115115) (lf 15772115115)) (node (lf 13758980235) (lf 1153018271025725452) (lf 13758980235) (lf 13758980235)) (lf 132506789388489)) (node (node (lf 1138699) (lf 878304192119652376) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 113263388508236) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 107763951239216) (lf 132505178579145) (lf 132505178579145)) (lf 141303419347177)) (node (node (lf 1243006692703223812) (lf 1080976073842098252) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136902151184537) (lf 15570985064) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901705) (lf 140748494700580) (lf 8120901705) (lf 8120901705)) (lf 8523833403)) (node (node (lf 14765211788) (lf 16644178040) (lf 14765211788) (lf 14765211788)) (node (lf 141300197695665) (lf 107761266884616) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 8781695110963702595632) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 7315365937) (lf 7600923351756606799930) (lf 7315365937) (lf 7315365937)) (node (lf 121510062301381) (lf 9529950222) (lf 121510062301381) (lf 121510062301381)) (lf 16846282987)) (node (node (lf 13758505101) (lf 900827138461597726) (lf 13758505101) (lf 13758505101)) (node (lf 101167016476820) (lf 136353669906516) (lf 101167016476820) (lf 101167016476820)) (node (lf 1990867) (lf 130854232637496) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 14295408773) (lf 1144037463741677664) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 1062965521677123622) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007709) (lf 6567833617236861780010) (lf 1007709) (lf 1007709)) (lf 140204578824383)) (node (node (lf 303139) (lf 7527136356769936703512) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 8560054936911655288840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 936856480001851452) (lf 1892515) (lf 1892515)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 12819194023) (lf 112163071557696) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 1153049057888632852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826572574799)) (node (node (lf 113810124955787) (lf 13087719478) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322675) (lf 1004396184787566604) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 129755526299716) (lf 974937) (lf 974937)) (lf 7986896951)) (node (node (lf 13745439023113) (lf 10604380190) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705567) (lf 1071972721602969648) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 1062942977796046890) (lf 1728715) (lf 1728715)) (lf 1157564758855909600)) (node (node (lf 10847144912192639614982) (lf 9150593950447406153752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 6493920523659648335884) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 8707800059272789360708) (lf 6778560549) (lf 6778560549)) (lf 3440961))) (node (node (node (lf 1188989885655097350) (lf 107212585435160) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 167133284139057) (lf 8265060189303468556360) (lf 167133284139057) (lf 167133284139057)) (node (lf 53331750412361) (lf 17181229094) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946281)) (node (node (lf 936828446616682632) (lf 12886237248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515703) (lf 14966620196) (lf 1515703) (lf 1515703)) (node (lf 1728663) (lf 765702100633337892) (lf 1728663) (lf 1728663)) (lf 13872496542763149099064)) (node (node (lf 2080595979) (lf 1008916277358231624) (lf 2080595979) (lf 2080595979)) (node (lf 12819292319) (lf 140752455188542) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 936845484885508144) (lf 1810637) (lf 1810637)) (lf 3178761)) (node (node (lf 11879620745) (lf 7600923336363444011038) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877768) (lf 6567806579146423091212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 6912794663) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 3288686605) (lf 8855301946572114755638) (lf 3288686605) (lf 3288686605)) (node (lf 44535388921925) (lf 936825693676208140) (lf 44535388921925) (lf 44535388921925)) (lf 136905372803273)) (node (node (lf 11476770955) (lf 1008913529116033048) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 131955086458956) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579089) (lf 130853695766576) (lf 132505178579089) (lf 132505178579089)) (lf 141303419347121)) (node (node (lf 10268876947) (lf 1144026468625399884) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399019) (lf 15973736558) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 8560226089090658467876) (lf 14564368585) (lf 14564368585)) (lf 16846315707)) (node (node (lf 10551960965571011592206) (lf 7084261376612771282968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922736) (lf 17180983304) (lf 140750441922736) (lf 140750441922736)) (node (lf 1153045214564909264) (lf 1153051258790969392) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 7315169293) (lf 9150485882748046737466) (lf 7315169293) (lf 7315169293)) (node (lf 130306155323533) (lf 1153011674090078222) (lf 130306155323533) (lf 130306155323533)) (lf 15772246187)) (node (node (lf 43432789794827) (lf 1116999920575774750) (lf 43432789794827) (lf 43432789794827)) (node (lf 134152365310100) (lf 139653010145376) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632900) (lf 13959299132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1675405039932162148)) (node (node (lf 3691241495) (lf 1144046259834699888) (lf 3691241495) (lf 3691241495)) (node (lf 1126002723126591642) (lf 1004417077522071594) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 679963) (lf 7674638261661448142890) (lf 679963) (lf 679963)) (lf 9445881518900173848766)) (node (node (lf 1351843) (lf 9371810764144247308312) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 8560081958509419560968) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 140750642249788) (lf 1990851) (lf 1990851)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 16040583339) (lf 8265096213702441074752) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967755) (lf 104464611000356) (lf 131405666967755) (lf 131405666967755)) (lf 16175194347)) (node (node (lf 13892706439) (lf 1080971125435793466) (lf 13892706439) (lf 13892706439)) (node (lf 9076626847213796245654) (lf 950360685840629772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778263) (lf 130855843250256) (lf 778263) (lf 778263)) (lf 17114800375)) (node (node (lf 10330573028832560988180) (lf 900819990696493110) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117051) (lf 116010422599730) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 8707718980185845383210) (lf 1663131) (lf 1663131)) (lf 9482770504547611443392)) (node (node (lf 12282290311) (lf 136349643374616) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 93467883945996) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 8707908152260916215888) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 107215269789760) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953460881) (lf 8855365006862502707272) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 11408998442) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913457)) (node (node (lf 936845489248239752) (lf 927851487487967304) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115288719513) (lf 14161412144) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 8781415881189735350308) (lf 2023623) (lf 2023623)) (lf 141303956299961)) (node (node (lf 1269899) (lf 1144024266179592264) (lf 1269899) (lf 1269899)) (node (lf 9371810785588751548574) (lf 140753059438696) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778271) (lf 1098975073886765104) (lf 778271) (lf 778271)) (lf 3326217)) (node (node (lf 15637717129) (lf 9371810767442782191646) (lf 15637717129) (lf 15637717129)) (node (lf 128106595131529) (lf 8707628891700623392780) (lf 128106595131529) (lf 128106595131529)) (lf 9076870068535266164902) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 7315218469) (lf 112162400469046) (lf 7315218469) (lf 7315218469)) (node (lf 100344827885064449117683724) (lf 1098955282677465100) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9150666052579048063176)) (node (node (lf 11476885643) (lf 10939990040) (lf 11476885643) (lf 11476885643)) (node (lf 12416606357) (lf 123159127523406) (lf 12416606357) (lf 12416606357)) (node (lf 132506252353681) (lf 114361155321906) (lf 132506252353681) (lf 132506252353681)) (lf 9445818464107210014896)) (node (node (lf 10268876933) (lf 1117009268907638868) (lf 10268876933) (lf 10268876933)) (node (lf 34638576115755) (lf 1004396186398179364) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 1153051257985663012) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529118)) (node (node (lf 86441664369572064459407374) (lf 9371657641756916432920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8560027915313891016712) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8707718984583891894322) (lf 1892581) (lf 1892581)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 11879669903) (lf 116560715481146) (lf 11879669903) (lf 11879669903)) (node (lf 8707854109071898132676) (lf 96766955749396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823949)) (node (node (lf 9731956875) (lf 878304194132918326) (lf 9731956875) (lf 9731956875)) (node (lf 34638441930791) (lf 139654620758136) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 16375513148) (lf 121510330671253) (lf 121510330671253)) (lf 16443662549)) (node (node (lf 12282175639) (lf 819738704729260056) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 950360688256548912) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 9002803834970951778346) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358969537)) (node (node (lf 1351717) (lf 9150485864056349065240) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 936823494652952584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 140751447654460) (lf 1876069) (lf 1876069)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 16040386703) (lf 123158187999296) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 129753378816036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114734831)) (node (node (lf 97316511015053) (lf 12482797626) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737953558553) (lf 1062965519932293132) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 130857453863016) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783975)) (node (node (lf 828746454143238280) (lf 900822189719748666) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 140752455139384) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 8707800044979138199594) (lf 6510321749) (lf 6510321749)) (lf 3227907)) (node (node (lf 11879637157) (lf 7084369466302363254814) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 129751768203276) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1153051260938453072) (lf 16443547845) (lf 16443547845)) (lf 3293511))) (node (node (node (lf 84122371432581) (lf 131954482741360) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174817457) (lf 123158724870216) (lf 16174817457) (lf 16174817457)) (node (lf 114912858316945) (lf 129753781469226) (lf 114912858316945) (lf 114912858316945)) (lf 62129722499121)) (node (node (lf 12013707411) (lf 1117002671837872200) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 14966784056) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 8560081973902582349860) (lf 1777753) (lf 1777753)) (lf 141303956054201)) (node (node (lf 12550660251) (lf 1144026465202847820) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 140753462091886) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 8560172052492199690288) (lf 1826975) (lf 1826975)) (lf 3227925)) (node (node (lf 828759099600830600) (lf 113260301500446) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262138234951729288) (lf 6567833600744187363340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282160193960349040712) (lf 3473749)))) (node (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042149) (lf 131953610063926) (lf 4094042149) (lf 4094042149)) (node (lf 130306155323595) (lf 9003074034455920082956) (lf 130306155323595) (lf 130306155323595)) (lf 16040960235)) (node (node (lf 9731940491) (lf 878301993499017246) (lf 9731940491) (lf 9731940491)) (node (lf 12416491669) (lf 9150593983432754987092) (lf 12416491669) (lf 12416491669)) (node (lf 8855446076609772716176) (lf 104465953177656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445818463007429755056)) (node (node (lf 14295441557) (lf 15033172003) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 122606552842276) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 882796790993616934) (lf 16711884953) (lf 16711884953)) (lf 115457101795695841518534718)) (node (node (lf 999903581552459926) (lf 7822257240352062128152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 8707610875103090622472) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 7674728341350577111096) (lf 1876131) (lf 1876131)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 16040468647) (lf 136351925076026) (lf 16040468647) (lf 16040468647)) (node (lf 8707854107422429315212) (lf 792714902304587796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131957302051020)) (node (node (lf 113809185431687) (lf 1008913531129298998) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855638) (lf 14966423564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 130854635290686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1117027414004498644)) (node (node (lf 12282224791) (lf 10201727000) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 1004407182319927344) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 855777391849996330) (lf 2056413) (lf 2056413)) (lf 141303956250849)) (node (node (lf 1368103) (lf 113259898847256) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 140746615652360) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 1099008059235991612) (lf 7047258149) (lf 7047258149)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 1071961176731369614) (lf 9372026958916594040896) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 11140562982) (lf 1712209) (lf 1712209)) (lf 17114718439)) (node (node (lf 114908697043081) (lf 918841539252813888) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405189058732695606) (lf 14966489108) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2023641) (lf 17181802604) (lf 2023641) (lf 2023641)) (lf 66528306077753)) (node (node (lf 972878684850667656) (lf 1116998270368809024) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200551866551) (lf 130856044576828) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 7231952435987167510576) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 12416589991) (lf 7527109338470707314718) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 738667308729532428) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1153055660595642472) (lf 7449944167) (lf 7449944167)) (lf 3424585))) (node (node (node (lf 110511187435657) (lf 1597584) (lf 110511187435657) (lf 110511187435657)) (node (lf 11289920815357227327522) (lf 136352864600136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353743) (lf 97868346441776) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515673) (lf 14161576004) (lf 1515673) (lf 1515673)) (node (lf 5973385241) (lf 882795691481989156) (lf 5973385241) (lf 5973385241)) (lf 9445854497302006923448)) (node (node (lf 14832279693) (lf 1080987065535823968) (lf 14832279693) (lf 14832279693)) (node (lf 1441187619047702576) (lf 8707493781512778776584) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 8707800048277673082928) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408153)) (node (node (lf 1044936280432214152) (lf 131951999451166) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302231115) (lf 8560081960708442816524) (lf 5302231115) (lf 5302231115)) (lf 16175145191) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 7379562420672666271798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 801717703512834060) (lf 13893197963) (lf 13893197963)) (lf 16175145189)) (node (node (lf 2885804043) (lf 878307490654584856) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 116561923440716) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 114361021104176) (lf 114912724066449) (lf 114912724066449)) (lf 132507057856721)) (node (node (lf 10182981044251920580612) (lf 1117004870861127756) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622809) (lf 15571083368) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 7674728330355460833316) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 120956615032972) (lf 1144050654458658936) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115624272048) (lf 114358336749576) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714764496) (lf 1153049059767681072) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 7315267597) (lf 8855301948771138011194) (lf 7315267597) (lf 7315267597)) (node (lf 130306155323589) (lf 114358739402766) (lf 130306155323589) (lf 130306155323589)) (lf 16040943819)) (node (node (lf 13758472325) (lf 918841536971112478) (lf 13758472325) (lf 13758472325)) (node (lf 134152768077988) (lf 139652204838996) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728659) (lf 17181376568) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 1117024662070427760) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 1004399485335765034) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 792726996932493354) (lf 761883) (lf 761883)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 7822284261949826400280) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 792708305234821128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1044942872669356092) (lf 1990891) (lf 1990891)) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 11476983951) (lf 9150512907644345892928) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 93469494558756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503584177088541573222)) (node (node (lf 13892706443) (lf 1144021519950659638) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 950356287794053132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 17181474884) (lf 729111) (lf 729111)) (lf 8523800631)) (node (node (lf 31337759285257) (lf 1144001176435408926) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672799) (lf 1098994319367241776) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 1071950177185005610) (lf 2056403) (lf 2056403)) (lf 1157564758855909568)) (node (node (lf 1499303) (lf 123155503644696) (lf 1499303) (lf 1499303)) (node (lf 15503794375) (lf 666609714691473420) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1153035866970128452) (lf 15906709733) (lf 15906709733)) (lf 3473729))) (node (node (node (lf 1188989885655097348) (lf 107212988088350) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1581233) (lf 8855355999663247949896) (lf 1581233) (lf 1581233)) (node (lf 62127843434569) (lf 96768432144426) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 13087801408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416639129) (lf 14966636582) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 7674611236765148987428) (lf 1827015) (lf 1827015)) (lf 141303956300021)) (node (node (lf 3959676955) (lf 1080973871396290632) (lf 3959676955) (lf 3959676955)) (node (lf 17114325175) (lf 1062965524495695952) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 1044931877553012784) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 15637815461) (lf 7822284265248361283614) (lf 15637815461) (lf 15637815461)) (node (lf 99135754527527676485861384) (lf 6789167508031340363788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040927463) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 7315267627) (lf 105565330604086) (lf 7315267627) (lf 7315267627)) (node (lf 44535388872717) (lf 1044912086343712780) (lf 44535388872717) (lf 44535388872717)) (lf 16712081641)) (node (node (lf 13624254603) (lf 1080953530968047640) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 136353133035596) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353737) (lf 134152230699056) (lf 132506252353737) (lf 132506252353737)) (lf 132507057660081)) (node (node (lf 10268876947) (lf 13826023502) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 16376389748) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 8707800041680603316260) (lf 16711885013) (lf 16711885013)) (lf 16846250171)) (node (node (lf 10551960982613777399830) (lf 7379409281792660979736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231119024) (lf 6493992579054663139336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843877) (lf 1153052358302613552) (lf 843877) (lf 843877)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 7315365901) (lf 109963645616186) (lf 7315365901) (lf 7315365901)) (node (lf 121509793800333) (lf 882783596854083598) (lf 121509793800333) (lf 121509793800333)) (lf 1941613)) (node (node (lf 43432789794823) (lf 10940039198) (lf 43432789794823) (lf 43432789794823)) (node (lf 134152767963284) (lf 136355548954736) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762089264516544363790356) (lf 15570108476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1675403390463279188)) (node (node (lf 10268893331) (lf 16644595832) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 1071979318270083114) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007691) (lf 8560081977201117233194) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054)) (node (node (lf 1368227) (lf 7527172385566955733016) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 8707655911099364409352) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1044949469739221052) (lf 1990819) (lf 1990819)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 16040419471) (lf 9150539929242110165056) (lf 16040419471) (lf 16040419471)) (node (lf 114912858300559) (lf 107763145932836) (lf 114912858300559) (lf 114912858300559)) (lf 140203907735783)) (node (node (lf 13892837519) (lf 1116994973108994106) (lf 13892837519) (lf 13892837519)) (node (lf 9076653869361651826838) (lf 116007872462860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 134154378182736) (lf 974919) (lf 974919)) (lf 16712130791)) (node (node (lf 84628054252196339615170568) (lf 12214992950) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575607) (lf 1062965522482430002) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 7674728333653995716650) (lf 2056347) (lf 2056347)) (lf 1157561459784024256)) (node (node (lf 15503515783) (lf 9372062965723380514840) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 96766418878476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 8781695128555888640080) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 10268778631) (lf 109964250185800) (lf 10268778631) (lf 10268778631)) (node (lf 16174817457) (lf 113263120072776) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 107763548586026) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849)) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 14966718512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 1153014974101405732) (lf 1630359) (lf 1630359)) (lf 141303956283625)) (node (node (lf 1532059) (lf 1008918476381487180) (lf 1532059) (lf 1532059)) (node (lf 1581121) (lf 1071986467847127148) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 140749300006960) (lf 1843423) (lf 1843423)) (lf 3244303)) (node (node (lf 12416589961) (lf 8855337962174994251806) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443769540) (lf 8781415867995595816972) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908841) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 4093992973) (lf 113261912113206) (lf 4093992973) (lf 4093992973)) (node (lf 100344827939109294114947084) (lf 140746884087820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1925227)) (node (node (lf 13624500363) (lf 13087473688) (lf 13624500363) (lf 13624500363)) (node (lf 12013838485) (lf 131955220676686) (lf 12013838485) (lf 12013838485)) (node (lf 8855446076609906966728) (lf 129754318340146) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8892402629997261095088)) (node (node (lf 1253525) (lf 14228676692) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550665754) (lf 950356289404665892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 1153052357497307172) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902398014)) (node (node (lf 105014032031887) (lf 100065759117336) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 8707601867903835865096) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 882806686598266936) (lf 1925349) (lf 1925349)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 16040468651) (lf 123157785346106) (lf 16040468651) (lf 16040468651)) (node (lf 8117504253868195217548) (lf 9932603412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080994218402152652)) (node (node (lf 113809185431691) (lf 878307492667850806) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680295) (lf 14966390792) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 2097212) (lf 134704470204565) (lf 134704470204565)) (lf 16712114405)) (node (node (lf 10671546515) (lf 837753103238774808) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 116010288382000) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1153018273038991402) (lf 1827037) (lf 1827037)) (lf 141304358904033)) (node (node (lf 1315106069256880132) (lf 109961363914776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 1044909887320457224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1062977062656868412) (lf 7315726437) (lf 7315726437)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 855780697633505422) (lf 9371954901322555981888) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125297806) (lf 17181212708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194319)) (node (node (lf 114908697059469) (lf 13087752250) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023607) (lf 1098994316951322636) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 17181769832) (lf 1777875) (lf 1777875)) (lf 17114783927)) (node (node (lf 972861642219094152) (lf 12483428410) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 122608297689148) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1153051258388316202) (lf 6510321741) (lf 6510321741)) (lf 3252619)) (node (node (lf 12416508069) (lf 100066161770526) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 17181016076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 8781713156148537688168) (lf 16443547813) (lf 16443547813)) (lf 3342663))) (node (node (node (lf 9731907717) (lf 136349106503747) (lf 9731907717) (lf 9731907717)) (node (lf 16174686353) (lf 9150666034429723279432) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 130853293113386) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 13423108168) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 1728572) (lf 1581241) (lf 1581241)) (node (lf 6510288981) (lf 8707655926492527198244) (lf 6510288981) (lf 6510288981)) (lf 9445854497302812360888)) (node (node (lf 12550627475) (lf 13825605710) (lf 12550627475) (lf 12550627475)) (node (lf 35738222010417) (lf 140753864745076) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 8707746005082144538672) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 1044936280432230564) (lf 116558836432926) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8560262142083443769480) (lf 6789194529629104635916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13282196222757368004680) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 3288637453) (lf 136351656640566) (lf 3288637453) (lf 3288637453)) (node (lf 114912724082829) (lf 1153051256375050252) (lf 114912724082829) (lf 114912724082829)) (lf 16846266603)) (node (node (lf 13758472331) (lf 837759151492251678) (lf 13758472331) (lf 13758472331)) (node (lf 16443187365) (lf 123159530176596) (lf 16443187365) (lf 16443187365)) (node (lf 696403) (lf 107764488110136) (lf 696403) (lf 696403)) (lf 7852679219)) (node (node (lf 1220741) (lf 15033720928) (lf 1220741) (lf 1220741)) (node (lf 138001528610987) (lf 140752454975524) (lf 138001528610987) (lf 138001528610987)) (node (lf 9150593986187708924056) (lf 1044926379994873894) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 141304358985967)) (node (node (lf 999903581552459918) (lf 9150422813661565763608) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 765686707470549000) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1153029269094957112) (lf 1925351) (lf 1925351)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 12819243151) (lf 9372062984415078187066) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898083468) (lf 8707655917696434176020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130307833233612)) (node (node (lf 10671497359) (lf 12214255651) (lf 10671497359) (lf 10671497359)) (node (lf 93696104703966975552176150) (lf 950349690724188172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 17181425726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 12282159239) (lf 1143997877900525592) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 950373882396278832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 882798990016872490) (lf 1810587) (lf 1810587)) (lf 141303956250817)) (node (node (lf 1324087979878400006) (lf 8265096191712208519192) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6912860231) (lf 1153035862943596552) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 140753326932028) (lf 7852630117) (lf 7852630117)) (lf 3506491))) (node (node (node (lf 1188963496369373188) (lf 3539327) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176731336846) (lf 136352327729216) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523156041) (lf 107763280150566) (lf 44535523156041) (lf 44535523156041)) (lf 17114718415)) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 1405189058262908952) (lf 950356288330924052) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1777815) (lf 17181818990) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312)) (node (node (lf 972878684850651272) (lf 12886081600) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819325087) (lf 17181597756) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 8707691961886615994416) (lf 1843421) (lf 1843421)) (lf 3318163)) (node (node (lf 11879637129) (lf 7822257243650597011486) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 8707601870102859120652) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 1153052362329145452) (lf 7047274567) (lf 7047274567)) (lf 3457353))) (node (node (node (lf 13490069641) (lf 139648916652158) (lf 13490069641) (lf 13490069641)) (node (lf 11289920813158002606098) (lf 139651399532616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573265) (lf 101166881374256) (lf 123709085573265) (lf 123709085573265)) (lf 141303419363565)) (node (node (lf 1220629) (lf 954875282128011340) (lf 1220629) (lf 1220629)) (node (lf 2039993) (lf 14966882372) (lf 2039993) (lf 2039993)) (node (lf 6510288969) (lf 936838887815741476) (lf 6510288969) (lf 6510288969)) (lf 9445854496202495295672)) (node (node (lf 10335977612) (lf 15033565280) (lf 10335977612) (lf 10335977612)) (node (lf 1441187619047669808) (lf 93467615510536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 8781587024572645507120) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 8707655913298387664908) (lf 7181279307) (lf 7181279307)) (lf 16712016103) (lf 3490135))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 3288686629) (lf 7600923349557583544374) (lf 3288686629) (lf 3288686629)) (node (lf 8634004080183119200394) (lf 828739301277106188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712016101)) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 8855446073854818779212) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 127555160834096) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856689)) (node (node (lf 1243039678052057092) (lf 13691543628) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1531963) (lf 15839420524) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 8560172045895129923620) (lf 8120901657) (lf 8120901657)) (lf 17114816747)) (node (node (lf 14765162636) (lf 17046831230) (lf 14765162636) (lf 14765162636)) (node (lf 1153027620231119024) (lf 127552476479496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942040) (lf 8781713125362212110384) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 4093943821) (lf 105565599039546) (lf 4093943821) (lf 4093943821)) (node (lf 114912724033677) (lf 129751902421006) (lf 114912724033677) (lf 114912724033677)) (lf 16040943787)) (node (node (lf 918813498284261508) (lf 1008913529518686238) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134152768077972) (lf 131956428636256) (lf 134152768077972) (lf 134152768077972)) (node (lf 1744981) (lf 12751192124) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 2080579607) (lf 16107462768) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 122606955495466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 680011) (lf 7010555475006696325162) (lf 680011) (lf 680011)) (lf 9445881521099733975230)) (node (node (lf 352291) (lf 9150449835259330035736) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 7231916385199915925512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1062957271447273532) (lf 1925315) (lf 1925315)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 16040419495) (lf 113262583201856) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 96768029491236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503521126143666995278)) (node (node (lf 10671480967) (lf 900827140340645946) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 1004399483322499084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974931) (lf 127557308317776) (lf 974931) (lf 974931)) (lf 7986798647)) (node (node (lf 10330428896601853558792) (lf 837769595913191478) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691405495) (lf 140751649767472) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1098971775351881770) (lf 1728667) (lf 1728667)) (lf 1157564758855778496)) (node (node (lf 1368199) (lf 9150666008041444212760) (lf 1368199) (lf 1368199)) (node (lf 13490512007) (lf 8707529812508821061644) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1153049061109858372) (lf 16443580645) (lf 16443580645)) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 100066498052150) (lf 84122371432583) (lf 84122371432583)) (node (lf 1450129) (lf 112163608428616) (lf 1450129) (lf 1450129)) (node (lf 62128917192783) (lf 97867943788586) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946225)) (node (node (lf 936845489248256140) (lf 1144021520621748288) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16711622839) (lf 14161362986) (lf 16711622839) (lf 16711622839)) (node (lf 2023647) (lf 8560054952304818077732) (lf 2023647) (lf 2023647)) (lf 136905775554793)) (node (node (lf 1302683) (lf 1117002668415320136) (lf 1302683) (lf 1302683)) (node (lf 140200551833759) (lf 1071972723750453328) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 1062946276330930224) (lf 778319) (lf 778319)) (lf 3260681)) (node (node (lf 12416491657) (lf 8855301933377975222302) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035269) (lf 765688906493804556) (lf 128107132035269) (lf 128107132035269)) (lf 15638257831) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 4093992997) (lf 9371810780636921724982) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114947140) (lf 1062926485121630220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175145161)) (node (node (lf 10403045515) (lf 1080971123154092056) (lf 10403045515) (lf 10403045515)) (node (lf 8929061901273685835922) (lf 139651667968076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 17181311024) (lf 123709085524113) (lf 123709085524113)) (lf 141303419314385)) (node (node (lf 1220755) (lf 1008922877850550356) (lf 1220755) (lf 1220755)) (node (lf 33539064487963) (lf 2097235) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 8707908128071660404772) (lf 14564368537) (lf 14564368537)) (lf 1144052310303654074)) (node (node (lf 10551960982613777399822) (lf 8855148807692109463576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441873584) (lf 738665109706276872) (lf 140750441873584) (lf 140750441873584)) (node (lf 942183) (lf 1153055656837546032) (lf 942183) (lf 942183)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 11879669927) (lf 112162668904506) (lf 11879669927) (lf 11879669927)) (node (lf 130305886822541) (lf 140747018305550) (lf 130305886822541) (lf 130305886822541)) (lf 7584194637)) (node (node (lf 1216014781350232070) (lf 13087522846) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1499191) (lf 9372063014101892137072) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 15838576700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1675405039932047444)) (node (node (lf 10671562903) (lf 1144050657881211000) (lf 10671562903) (lf 10671562903)) (node (lf 4362575931) (lf 140752455024682) (lf 4362575931) (lf 4362575931)) (node (lf 614427) (lf 8707655929791062081578) (lf 614427) (lf 614427)) (lf 141304358969585)) (node (node (lf 1400995) (lf 7822320290746845429784) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1153018270757289992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 1062963868517138492) (lf 1597603) (lf 1597603)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 12819161231) (lf 116561118134336) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 114360215797796) (lf 131405666967695) (lf 131405666967695)) (lf 16175194343)) (node (node (lf 7600770206283894702214) (lf 12482723875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653868811560468630) (lf 122604942229516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 17181573200) (lf 581655) (lf 581655)) (lf 16712130743)) (node (node (lf 10330573028832560988168) (lf 1144014370574942262) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691372703) (lf 116010825252920) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 8560172049193664806954) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371)) (node (node (lf 12282290311) (lf 139648178307096) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 9395732492) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1153049061915164752) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 110511187370119) (lf 112163273441356) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686353) (lf 116561655005256) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 114360618450986) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761)) (node (node (lf 10134659219) (lf 1080973874818842696) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 14966734898) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 792723698397610020) (lf 2023575) (lf 2023575)) (lf 141303956283577)) (node (node (lf 10671579283) (lf 1080976070419546188) (lf 10671579283) (lf 10671579283)) (node (lf 35738356260921) (lf 1099008065611399276) (lf 35738356260921) (lf 35738356260921)) (node (lf 1827023) (lf 8707718983484380266544) (lf 1827023) (lf 1827023)) (lf 3178773)) (node (node (lf 15637881009) (lf 109961766567966) (lf 15637881009) (lf 15637881009)) (node (lf 7969930299079227113608) (lf 9002776796880513089548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 66528037642313) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 7315365931) (lf 116560447045686) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939107644646129676) (lf 8707745985290935238668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449976939)) (node (node (lf 7453250302387237781643) (lf 1144021517937393688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443138213) (lf 136353267253326) (lf 16443138213) (lf 16443138213)) (node (lf 8855378520966094717072) (lf 17181327410) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445818464107209818288)) (node (node (lf 14295441557) (lf 1144030866671910996) (lf 14295441557) (lf 14295441557)) (node (lf 105015911276715) (lf 1004399484933111844) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 765703200144965670) (lf 16711885001) (lf 16711885001)) (lf 14093884496544365527102)) (node (node (lf 105014031999119) (lf 7379535382582227583000) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 1153011673687425032) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1071957873766400056) (lf 1990885) (lf 1990885)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3195253) (lf 13221601413) (lf 13221601413)) (node (lf 12819243175) (lf 9150666026733141884986) (lf 12819243175) (lf 12819243175)) (node (lf 8707800064226900869260) (lf 129752305074196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131957302051044)) (node (node (lf 87420906365063) (lf 900827140072210486) (lf 87420906365063) (lf 87420906365063)) (node (lf 93694038668630720082395158) (lf 950356287525617672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 107764890763326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712114389)) (node (node (lf 12282159251) (lf 900803498022076440) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 122607358148656) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 8707664936990316838954) (lf 1810643) (lf 1810643)) (lf 141304358904001)) (node (node (lf 1351813) (lf 112160387203096) (lf 1351813) (lf 1351813)) (node (lf 8412670172895966150788) (lf 1062924286098374664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1071984262045827132) (lf 7852597349) (lf 7852597349)) (lf 3178809))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731369638) (lf 9150666030031676768320) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092566125265038) (lf 93469628776486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718443)) (node (node (lf 114910844559503) (lf 1144021520219095098) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279136281) (lf 14966439950) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827033) (lf 130857722298476) (lf 1827033) (lf 1827033)) (lf 9372063017957968363702)) (node (node (lf 972878684850667668) (lf 1144016569598197818) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140200686117023) (lf 116012436029500) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 8707664940288851722288) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 11208532105) (lf 9371765731446508404766) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 6272631652368769122316) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1153051262549065832) (lf 15369543845) (lf 15369543845)) (lf 3375433))) (node (node (node (lf 10268778629) (lf 136352529252472) (lf 10268778629) (lf 10268778629)) (node (lf 132504104607889) (lf 131954818023496) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595529) (lf 134151828045866) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510795824)) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 1826876) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 8781442902787499622436) (lf 5973385289) (lf 5973385289)) (lf 9445854497302812229816)) (node (node (lf 12550627467) (lf 1144027564714475598) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568176) (lf 6493884492663606050824) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 1153029268558086192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293461)) (node (node (lf 1044931881714614408) (lf 123155906297886) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8560262142083443753096) (lf 792710504258076684) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136905372803303) (lf 3408215)))) (node (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 7315267621) (lf 9372062982216054931510) (lf 7315267621) (lf 7315267621)) (node (lf 112713566560397) (lf 93468018163726) (lf 112713566560397) (lf 112713566560397)) (lf 15906726091)) (node (node (lf 9731940485) (lf 864780749256523806) (lf 9731940485) (lf 9731940485)) (node (lf 16443187349) (lf 9150666041026793046100) (lf 16443187349) (lf 16443187349)) (node (lf 1745107) (lf 114361557975096) (lf 1745107) (lf 1745107)) (lf 16846332147)) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 950356289538883622) (lf 102816351084699) (lf 102816351084699)) (node (lf 761939) (lf 1071947978161750054) (lf 761939) (lf 761939)) (lf 141304358985919)) (node (node (lf 999903581552427150) (lf 102264782405656) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734412161093) (lf 7231889363602151653384) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 882809985133166652) (lf 1990887) (lf 1990887)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 16040583345) (lf 139650460008506) (lf 16040583345) (lf 16040583345)) (node (lf 61028331806735) (lf 1153018271562596372) (lf 61028331806735) (lf 61028331806735)) (lf 131957302001868)) (node (node (lf 113810124972175) (lf 12215148598) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 1004392886252634124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 114362363281476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079)) (node (node (lf 6715326495144419672198) (lf 864777999537930270) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148511) (lf 1044951123838697520) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 936842186350624810) (lf 2056415) (lf 2056415)) (lf 141303956119745)) (node (node (lf 1324114369164140578) (lf 9150539907251877609496) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5302181895) (lf 8781713103371979554824) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 140753461166140) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 1188989884648439812) (lf 139651063988259) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 114360350015526) (lf 53331750412365) (lf 53331750412365)) (lf 9372026984762366017742)) (node (node (lf 114910844559497) (lf 1008913531800387648) (lf 114910844559497) (lf 114910844559497)) (node (lf 1405189058732695576) (lf 116008409333780) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1728711) (lf 17181868148) (lf 1728711) (lf 1728711)) (lf 13872496543863466033208)) (node (node (lf 1269787) (lf 1144019868133081152) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 17181696060) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 855780690384879664) (lf 14832804045) (lf 14832804045)) (lf 3326211)) (node (node (lf 12416508041) (lf 102265185058846) (lf 12416508041) (lf 12416508041)) (node (lf 99135754527527676485877828) (lf 1153011673955860492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047274535) (lf 3490121))) (node (node (node (lf 13490135177) (lf 139651064135806) (lf 13490135177) (lf 13490135177)) (node (lf 11289920815357025861650) (lf 8265069198701746569292) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178595473) (lf 11811651632) (lf 132505178595473) (lf 132505178595473)) (lf 141303419363561)) (node (node (lf 46730922074131) (lf 954875284275494988) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622809) (lf 14161674320) (lf 16711622809) (lf 16711622809)) (node (lf 8120967257) (lf 1044925280483246116) (lf 8120967257) (lf 8120967257)) (lf 2056315)) (node (node (lf 120956615032972) (lf 16107307120) (lf 120956615032972) (lf 120956615032972)) (node (lf 141300197744825) (lf 96766150443016) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457315920) (lf 1153035865627951152) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490073)) (node (node (lf 10994736881380117200906) (lf 7084387493895012302902) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302214667) (lf 8781442889593360089100) (lf 5302214667) (lf 5302214667)) (lf 15638257865) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p23902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bfa794c6e1107a2146429856910a21c52752c5711d493c9e381856906821b1438a4e739ce6130e26284c302b93b862b68ee09e4b13fc38183431ce53c8e36086e0895b12742564efd8ad63bf2790c6791082210c4164f1f83560a9278ec6cb0ded3c6e1cf83de9e3309bc073475b8006201c3ad4e5d86b63972742c56b1d093c5e093814a9bc715ac1a28de29c9f15c472747e7893a03f4257415190a61f9a0a3c151098a051a78ac77d0f85395624f8e54905f20c44174e5d85023972731c56b1cc539761728e5c9cc30cd409383791cc239ea787c7091e1d3c4e1a1815d8ad20572741c5691d053c4612382c49d87047400d412382463b0a787c16d1d413c361fc854e9e17194c3a642c7814a0612162c2c509de0b1a1c4c737071105760ae818c9e13045c099850f02ad3c1e29d853d064d3c1605c80e89c9f0d6c7274f038a2a3b3a780c16d03013b3e09982e51d9d3bfe35f83371d053bf60c68e6106f93bee2b687411dc13be66fe883e9def01cc033801a9c43127c71047bb909e1eea77ac49d073e12aa779c02b014d1ebe42987ae9de30d5465e4eef9d2620f23fac8530fea134a776c6d10da616c270fc49f1c3d3bae2988e869dd3127c08b850f09753b9e2b6848d0a22160a3e5c66b0dc11f263e587c89d1f1de4747814a9dcb21643f6c8310fd93b8e17b81529dc3124c2c44ded8ae60d846f64edf8a063b762f786e09db715b47694ed9868e0e121a7c167069d15de27e846f0aed3b5e251854e9dab377c00d4ed382760d8c6f24ed188fe115a767c11502ad3aa62ad84870b05204626781488f071f043e3885310261e0c4088ea903193a167428127102a06343c6c7cb0f193b3614086cf06b20b22765c55b091216123d8c8430f613b26406877d90861df2763c6cd0d9216c2762c55d1d6d3b0e088801a9cc7398c0c64ec18f821f1c42988130f0620440c685250af5397e72f88509d7f15cc1ae8dec9cb315cc1ae8e589d7b15c41ab819b0a9a1c9a74ece9d0f051c1638387050b613a5e25187050d491e2e3c58e9706f53aee2b8870906c21cb275cc49f0abe12ea75bc49f09753ad6051856308e6100421a4eb38b8a18da758cc9b06ea3202757c05b029d3ab609d8de4896f127c25b4eab902620426facdf5029539ae0938e7a8c0318047354ea9898a15ea32dc6570cb616c2753c6b10d6a16c2752c6530e493a8e14083229d430a04193464d8c9219342d84e9f8a36055a739c5691ce53a764298808869f15cc1a7813b033539ce2bd880910a61e0c4288e7282e3146c73440b7827202da058c1710162066274dc55d03011ed63e587b49d33379c1bc88111d2f204c3e34e798ada144c73c4e9590123a4e42988509d2315a4362833b0e293a3e07e81809d1b20246f34e8b822a0602744c38b0dde0e12743c5690d8a0d1438a4e858a0215ea741c71510a2214c3e083789d03044c085801a9cff15b42ae85869cfb0f0c1fa4e7b8ad60cd40b2818c9cf3157439f85868fe31fc442787d89cef37fc6f34e758fe2213c3bd4e73831a134438a4e7186be1c9a737c7090d9615c4399834b0e4d39b609781569cd71b2c2b885f70b621c1c32487249cd304cc0ab4e6790261e2a732c8111026211a731c3791cc31e0c72fc8530f81397609986d50591396e19c82d5193539660978dec8c7f15b431f4e578a16158425c4e558abe0e9c25c4e5385b2141c0a74e5180be1e4e3c9884b0ec5393e38486d50e4d1dfe409877e836b06bc72741a3834606d2727c08b04093936049854e9c97014c2784e498d9e391e28b86110df11f4640387d08f1f1e5c3c74e45884210c42a74e43878a0fd2720c5df0be91dde04587768dfb0e4c25483a28deb1bd426d86fc903f20ec40f4e3f8c3618da0bbc17702ea006a3a7c74f000538f60ba83269c770694158827a8ea31d440014e398ba218da71bc42f0c7920e6314854e8f4f20dc426881c8f471e8c13147818c3a18f21dbc397085e0eda3b0c84b0f4d1d760a787610f01041e35681070eba20e271ac397076d1e5e42587928eab1d543cb4e338c6a38c630e861f0a9d1e8e3c9884b0f451eae09e82cc8f3f21343cf47598eb21eaa717c16d064d1ede3d3884b0f6d38b61cb803d0bae0eca1d2c393004e0e92715c5a50c6d38a61cb803d0bae0ed23bbc621040906fe0d281be8ebb1d743bb4e278c4218da712c7950f5321343d4443d8d9e0b2c26e86f8886f10f429c84369c4738040c24e218a16387e2b084ba9c3b18ac04a82048c7f156428485848c7718ec2ca863e9c37069c02381c09c33214c3c14e178bca184a70ac0430bbe0702709c6a10b8e1aea708c2f5071d211642287dd90621f72707c56d0a22123c2c240b7816e382a706c56d0a261cec2c34e0b82ce0662704c6230cbd381e19583f78e1a1c2c2d843f187ee13641f84e05872e109c2eb8121076d188e31286230a9d380e28c81589c0305a40b5801a9bff202c6fec84f0fe1025e0b880969bf70fec2084df9880a1162265c4d109961c526fbc7090e5137d63c188530ef137ce179851b02b50c962b581650e06063c0aec7150f16204c42d415382ba13740a94323864a15341914df18b8e184a6f7c0a30c7137b60b9819a9bd7141c16b86de9bd30ce46f14de78aca13d42a9857a9bcb059c0cd4de3825606326f0c5010aed377e044808d0a9d) (q (ReplayFast.packedGroup 6 0x5947db4c3f9aee12a461f4ff98c1a1bd27fbc5cf07650f361e684f09f4f04ac7d34ff58c76330a3eac7d5108d3fce2e983ae9e3b1cc478e4ff1908e3fbe755857a9fdb0bec0a94feb8e121cb27f4c3c308a13f9e0368fe5826205527f1c7fd0fb63b027ebc48b1fad3f8626d84ef02a93f7e01b83b09fbb13bc0ab4fdb8a9610e27bdc0370ba60ed2429c3bb10a53ad62a984f508d20e7c7bd44018ac6028c75a84011fb30ed42e784389faf028c21c4fd58db632827e9c5631c0206027e8c72f0d961bea403c655100d3f3e0e380589f9b0c147e5c07902a5181e30385b09f93175c71a4fc78fda203a7e2c45f10a53efe08a8fbe9f870cfc0b28f509e9704c47a54fc18c821cb27dfc2ff02a53ef602781f49f77127c2a784b902fe00dc20f8f949f731fb442c87189f6f0d0c7974fb5806e0eca7a3c7e31bfa106425680991e8d3b9632a84508e27110c77287129f67021c0534fb18aba060a7d7c4ef03352046246855d0a2216121f2c7db07c10f8e1f283e3095220427d6c29f03013eae36786fa9f5302a40d04fa782ca3d8a7d2c3691f471c243934fa18856029a3f3c6a70fcd3e7e26886de9f3b0b8c7684f9b86c63b427ccc52d0e253e5e29887149f2b377c0534f939c323a4c775ceeb1bc53e4635f87129ddf3a1c7778dea9f1f05cc0d04f8d805a02023f8c59f0d750a0e3f884aa826f04dc1414403813a100a7c5c6bf0e293c8e16b8f229f13027400d4403880610d27c3c12905ae053a3ffc5f10ffe20727c2c5cd0c6d209e09e88268b07144c39d858288ab030422a4f83818203a26ffcdff09553cfe03e8f3e9f033a542bd4f3f8a2e184479f4f7f85fa07ea7bec39f095a103c3f287f29edf02dc06a809b013e3dba7bdc4ad1bfa3de640585789e6b155c1cf8f3509593dde299885a9eeb048435d4f73813e061a7b8c55d1c453dbe7058135826a006a7b6c5010afd3dae26e8e0a85070a0c07d4f698ba60eca77ccef909553d9e2898f658aba16127b1c703067e05727b0c4bf1ebf38b4156431186221efa425c39f10953d763708f5b87aa1fd27acc5c907653d5e0e2825c9da3071416647ab83961eaa760ced10db938163fe8e051d820e7435384be9e8307140fc4f258c4e0812732ce650afd3b4626683de9d8317bc3714e759c3220242bf4e058fb61ff42f783df099a1b82429c3fb0885213e0e2884d85020b12425ce750959210e0e282c49083190c221483b8b920eba41bc1b9036e38d2418c01f01fe017c3a88764905300b401884b880a301442784827826e006a412c5671e81180628d86009033159476047838aca1e0a40bc1651e49204e01a8e04864b0d0c19248078ade3b420c7c56b031d06f60d281bc8aff15942bf427d835209f213dc1a904f509fe0d4827e838306940e041ff834e07fa1d0c39307410e8e1c983a2888b159c22244af893a12ba255c49d095515f62b2857c8e2b15a438a41938ad6064a0c5c56b031506462b581908e2f15a438b47138ad21c4a38dc5690e3511262b384488887159c22144478ace111a299c8130a651f5640987d48fbf204c3ef475390761d4a3b9c83b0ee51ffe42687fe8ea321343a84805909a20da3e7c84d0f9d1dc642687708fcb20c43f247f790861fda3fec84310811fee42787fa8fc7213c3f147bf90a61ff23afc7bf0ebd200e3df882890031efc41243c1900e0f023b4c8070ed11ee641387b88eeb209c3ba474f90961d3a2c8c8190b211ffe40b85908a67201429947fd900214ca3fdc8030a65134e3fd84d28ff31ffc26947f78ff2134a3eac7fd09a51f4e3fb84d287831f4c1e0475f8faa0f02001c75f00051d5e3ab80028ea71d4c0014f558d7e3c4e38181651e253d4e2ef81c3834a070a2bbc5650aed3d46095818d8ad606327a7c5010af315942bc4f4d82ce04bc0cd47198ad21c626f5c6c11bd537a62b58de89d9715b4765417185e605c272bc49f1cad39261788e48816f15cc05b4e0b8ae6382a6fbc5711bed37e62b78df8875f0e5c1d743b5872e0ed2352c4a30d4903ee25280fa8b1315b42c445878ada161a2c2c56d0b09160e2b68582897f127c25f44b9893e12e225ec49f0979101e1cd840687630e5c1d843b3872e0eca229c56f08a5162e2b6858a879b0e641e64205835e081222ac56f08a911462b7845088af15bc22b44598ade1162396c5710e591c962b887248e5315c4394428f83620a3a6f9c1331be5067e2b9819e833315cc0cc419b8ae6066a393c5710e4d1cae2b8872a9e73144479c4e978da23a5a3bbc1af0eed38760d78e1c9e97006c740812d02a93b862ae8ee09e9300c421a4f4781fa05fa7a2c0a3030506862b981a09da715cc7694de58ae6379225dc50d0ac2127c09084ba9e87158c051817e9e83062c29784449e7f0f0c23c83f489771adc25d4de18a0215940a78ec91bc11d762808de70eba2052058c0b100353ab605e817306ba06762b9819c86cf15c41b38eac9e7b158404f811f02fd04462b081810306047c0888f3b8136006a058c57301613ce62b6855b09021612754c56d1d513cde365872f1ce13b3617f81331d99180636582ff0dee1bec35886009ce315c43848e709e6b1fc41ef457b8aca15ea799c2030c793cc61728f089e5f15ac093818c9cbf397c1be4f2d8f820dea795c7c30fb7210c3ed41479d92051a77fc5690e06) (ReplayFast.packedGroup 6 0x85457b4ab5821e006a0f7c1ef21dd1e3e5768af704362b8a0f7cb1105fa43a20d2c1a51c29076e27284e91f9d00860f781ed03b607845728ae3156a2c140d280210b7638543c781a296930a4c8754b1d96922c7410d8b5ea1e720641be50f1835e08142d3801a9637081c58d50ef86da435c13490cd162143b68668b5f165e083c58e50eb8a8214d40c04b63a1a22d847684b29844608245944b6185c6434211bcb63046e2d22594cb610eee2ca2874c36d0ae215b43a350e58d3a09fa55fd0e5158e2b3c10d8abea1cb439458b82211635439e12d80170409439610e8227166d438e0b28f2e9ef3140c7bc423789ce15c42748573046d43662d081d10035013e027804b04b143462b8857321b2438c4ec89eba1a227aa871d0d90ae215cc4e98a0f13ff0d0c4ff438187022c42870c291064d3a862a0853f1d41437e020805e9f4f1b147d350dd879e1252188c64316150c3e1878310a1b71a7435550d98ae643644e8c33d06760cdc4e850d98ae215cc86c8a03066a275a86cc5710ae60ccc19c89e0a1af2bdc576837515e543562a98e7293b30d141a089d8a1a7010c86150d1867e28a211bc36b046e0b2a867c043038543362b8856d0e91432e3cb81bea19319ac2ed85f2a18f011c86150c588be40d2861c5e103814306171875ea17f011c2ef81c08ca313d432850bd8be642ee400879ca17314542c342b98a361bea15bc2b909a20ada85bc5d10c7942d61a990609503145476548ff8776118c22248fd91fe23f400d4a6b84d60e12532ca6b14ca118c5404a6188da2982531c46108ca298a530c46708de2982535c45f08d229aa1f5c3eb0b9200c41da50b389fa118c2bc40f181e2023c00d50b189fa15fa7dcc64310821b147dc4f3d822e158428784b91d6e174c79e817f1e86026c1d9807b1e960552857cbf719de08ac6b350ad8c4242ae2e88638a153335c645867119a5429e08b84b8a14b169c2cc8638a14720bc40750a184ee0e2a7bcc4691ef12f7e5ef8d6d19f2089c6014bdf97be340c10e8c1497bf086c1108bde99cf339c6a08cff040e3592673d0a10412086c67350a199e6083c696509da13a33b45f882271a91427684e8215041e2f7a84ed09d1a0503ce15680f3051d426e5ea822718a90846108909b17ce084c5ed509b8432426a108cc0f1a0208446a1509fa13e08541138ce8a13f2fac1078bdc9d3b13d474e509d982a08446a4509b8456338a84cc31318f1425e2ac85090b0d425627f857aa12714842bc50398c1e40e2848c4dd06a63792064c5550af1030e06480c3003540fe12b81c907ed409609586c109fe0d1481f8edda04a15ea732c4ff08de399476e508f834a06a415e508d8ac23c02845c5fb0c9e1a62844c5070295421e0b68182a10b080c20350838a5a110a840c53b0a7a0ca283fc4910c1e0fd283ec6530e561ca426d86d30a7612e475b85d30e0939562858e54a0f7142c1fa50798b3a184a83bc73706ae0e2a7b9c033006e12e208fc561023e3dca41cc5c503ed16461028e1d107104467008110816702cc05c801a8a4f05ac0b4818780ea01a400d417d82fa14f40c343fd8a4e0fec1fe87f50b2201141e050758a0215ea839c46720693de61cf85531bf61f8c7bc50718e0640d2837c1730339405680a8f50a0db09c41c5505980fa416279dc09f1e7541ae0dd82bea0d3059c0c050678bba0114832c5f300be418e3b48822826b04e409a484188d60fec1dd8840a0c302f40ce4faf8ab641824d7c4f90a0626ba75ec7391f5e161c26d84dd1d791f563ea86e09f5f14f429d83571f5e0d5c393503d8ab640f2830c4890b11162e288848d0b15417e1cf8cc49ec71b147b1505d86aa0e2a6fac12b1bea3d4282dc205049a1c1c39650598c1e12441f850578d821afc5105051a0a2416482b8d25044e2f8282cc207043a086c5f35057841e08445fb5051a0a233bc5ec821519c141468288bd70442338a82ac207043e086c6a15053841e084c6b35051841608245ed4d339ad6300410a8d32937b13fc4de504f824e37d4797504d8a4615ea825c7191d2a15e238dc4410e3526f627c8507137912be2ab84ae9537197c12c49b189ea13ec27b89b0937f26fc2808a9aa093083c10d8d34a04340840a650478d8a40d681a8578a08b04a40a55043873e12b2820c5070ffa1df437084d1029540fe292852302b940f62438588a07714442c35039878611dc1fa5037867204ac40c83789fff05b47ff43ab8756047c72b503590a2202274ece9d0ca140ce3be880d1bcd182e28b860b07d940c60038080a05f13dc7be502d8122006a71cc6211c7140ae36a901ca0530d2c3298728a04f1a9c3fe8deaa04b3e4c40450238736153a810c05b07e1407e2ea86baa03b194c395501b8e6e0d2c80cc6531bed405e1368349070d19462a9857888a3194422850159d3a379a809c6fb0e4e1cac35a85e50e091eae1a88f0e851b07143d582c5051a006a808c201201f073c00d500d8e0a1c92805c165101238647a84eef9bd63bbc41e85311c32378a804c7b30f62399c803c8571dd539ce0b283430e0639ca802c6bf0dbd1d7e0e281f48c1317fc30485b080071d7c00150038b9a400630d85b09c47001c7114fff8e120c9a711c563013a388a7fec20306513fee406877d10121ebc094814b029e03f402d82a703f209e40dd82bc9f6f))) (q (ReplayFast.packedGroup 6 0xcf4885cf8b0a623cba72fc3371cbe1ef2426c359109944263178a3896c715742848b62a20f141c16c86e0a0870fec1dd9042a20b17ec3028704a207194c1b2825ca14f11ec32a858509b2115a6c9ccf51c6e34ba6c8c6c10d7e283a69bc115214d2a6e08e817c8627168c0d785a915350c261848d4b1b260c346d043098626350c1848d3686270c4c1858d90a2030e6425084f08cef18bc33b50ffa1fe36143428d8aa1ff1a3c3448d80a1fb288c2878f6921093d2e26e8f4a98030a1c87e4bc3980212a45e150fd825a03ea87dc4d509c6055a7eec4db1fb93f3e1e38fcea1f314ec2a6817ea1ef09bc23f8f829ad706c40d682ca987735846b584a91875275e19a89d6a1eb0fd41f785c91c6943be08a8a230ac2143c84285d307663dcc0be4ef382d6045417d8ef302a543b61af8e711e163faa875c16903620a3c2d58e00850712742ab87fa80cb0a0c1ef406380c600040324ef98caa3fa2371c55709f217bc1cf8ef90dc50bbe1b286d502660bbc7684fcb85f63f2a874c2ad05461a8414750d9814e05fa868c0c51bf1226e3e483769133226444d801aa19b0cd419c894682ab22b4457801a80df04c40378154a16f05b474550a780fe3fb2842c1171c3d418608a82fb02ad416e2b0816d20a704840c050438d7e1c0c321871286ef0cbc1308376a027181c4ca4fd78a2211d42c24f4782da060c194809b21093b7e2ab8edf073e3d1c41f4fc18402029a7c3c3bb07f612742ab839f07be1f5c0a887bf08861bfc7e04f238aba3c8a7a2c47d1e6a13642c24f358182197422b48459d6e1564353839d0dc621141ef4f238a12048475b4f1d8ad23a4c3fa85291f153c3e23e858509b21374229854b03313ac62ab9042827304e4077801a93af0ccc19b89d69d43024482d4e9d89ee3cd2300c72f0c013a160d690d893b30cec4ec4a6594c22992531c46714c538ee31090b69c6f081c82949bf937a26fa70ac5071e4537be2b18fd69b97141c7c343c1872a0f025b0c57116c1192e2ae864a896b174c25a49af8a0e26ba201c563080529161ad8f0e901f157470745598a1215623dec703066e3e2a3ddc2891d2d0c5618a87bd0f76399c42a8a448aef15dc237880f105e19e2394c6d30da21c14326872896eb0ab415186a10d752dce0b9819896d70e5c2b08b63824212e247fc3fb11fd2d8625083990a361b2c2784b5f9d620dbc1b88c7c96ab059c8304b5382ce42d25a4c21518f12cee07380e100fa1252579c3970732142c5794b2f9aa635ec1048dae965b140427d890e962f09ac58b4b2b822a3f2a594c2770e7a0e3a58dc5631e892c5e1a4838496272424317892895b3169c2cc8ad90c6e2c461cb839b0ac6028c2458434961b02640be4ad98ac62b62585c2f707092c2608a8170944715845114b0586620e1257ec39b073211f4060845295f30e5c1cc8511091e2bce03e83ee95df0c0c365873305712b961cb8a2295c7122421a4adb8e1e153a56cc3970736028c21d4ad7822a05f255dcdcb1af2199c6e64a5b890a10d252bc5a70b3237ba52ac54d0301293644885ef110d292e2488a0a94930e5c1cc851907e529160b28a2986861c54512c4d1031923ee139838e836706cc1088229213d0c6e18d854e91d723ec22f846911d523ee47d846311d1288e28790a694170e5c1cc807b0a320fba305c3970732182a503c50d13cf158425c49e58a3612841cc86cf026613c24f1c3031d3d252674e818c922f242c47c839f122d101616c9088816b02d420284528c9711f42c445598ab212e2303c1c506b20b3225ac4b5076914d62fe8606876f144c39886cb20263c721c0c55d21710c4629185311d090b3e11d838485930b241678b2704362c4a167c20916350b2659b8b17041e2c9211dc3490eed07f601b85cf076d008601081fd0f1d08e6327864b0b6108de2128e2c83fb06e40108aed15ee07f4104822315d22c2431087771c6e0c1c11b8af321d60a541508aef04722c34121824b04921a745728b0b15ae38ec71290c6846f2bf40f7853509ae0b8c17e829b053a2b6c25c8b0d095208da11cc5410a7e0c9c27384e90592434459d8b2916a908de2b8856d0ae6294452589e51412409452641fd95da2bdc1108aba804308ec118826504d243b4010826904ca08ec11f85710ada07941c0874b16e615b42b8826504d200840f283810e960c4411d8231047207f412f81ef0ade150429f82cf16d61b6c5ba8297065608da1c0c4e709ae433437d43118042099413490cd16a50b3e52b8643148908ee0fe8af8847307f457c838103fa08e41188af8847308e45718ae8847307bc51285710ade29242b68a5504de037452d8467160107f60f7826503fa15c42b78a490ada29542a08535144a09bc52d8467160203740c141fd84ca07f419881ef0ade150429f8573059e08ec11c822f06522b645968a2313ce0d0c59789e30d2210fc59542cf84ca0cc40f785410a7e15cc18882cf21a2274c1938b4914510b3e19884e709d20b345a482ce8623099419881ef09ce13a41888ea116c20b32188c3450662150429f90d1065208d41888a0b04de2522188c3450ade0c445034a2995e60acc57241fd8a8214fc19881fd06522c12512c57112bd279e2b785730686278c32189e6944715bc2b88a2914462544137831114492c1619884e709d209945b14ae39576) (q (ReplayFast.packedGroup 6 0xc02489c488ab09dc1c243c18d7e39f21cac47f0caa1152024c00303762864170911b0091050e51a81271eaa2aaa024c049024e3d54170912d15550126204912b14690116065801a8007050c0dd8003008a264427f8049019211a44f74049872a01240be809905ae102440684770ffa423436e8deb13de278475a84a91ef211a44f9847f05ea366a1cac737072a012627f8049019211a44a04049901a1ff46f586a71c2a17b416b86c109fe1ca2022c4ff008a01240be80990782178c06484691369178e4048e9310c10f0636084ff0aaa42344e789b513820d14234839f0af240d4405852d0fc61042024c73700920e5613b905c8093011427f8555203601242bc88091c323f0c4cf404988d224da022c6c109fe445416b880d0ffa38546f585ed0d4e1ca2001c1430376000c4c883cf0d8213fc2b282d70252250c022852f08ee032422f839510ae1ff43d88e151bd616dc3538e2113ea277c4fe849d06821fdc15f80490bc60f0441185f288ef2024749839593be3c9c4fe404582fa026424884ff1e021b7429c8395008a04a416b84ff0aaa202c40687e30ffa1df470a85ed08ee27cc326845f1bf519361ce84a920410e5627f8deb108e3aac022c0c908be44a2001c395000613fc02288090192117c4dd807d21ed011600182771df2193427f8555008921864cf8f27139d1936248800309fe3c0429c9029139e193440480c908be11dc4dd464d868a04ac3608e191d263c7474387190a6219040c98fe9088226ea297c2771df10e56001893a808b386476e8fc31341000e09583cf0d8213fc2aa8565222a0b5c76e8809101620343d787e30ffa1df48478e151b963c5c2f6805b003e218413b849101d619341f880990a5614bc0b08163073a10443fa845f072a1774022800290c3202470c8fc312aa406c4c3472984e60bd47fd46dda11a27d2175cf5d03f50af6394901c8287050c15e814312850af615e89d4828706ec0a1856105d609dc0c0815f0dba44544048e19160a3cba36ec2bd1329193609391151012203470c877d1e5e062c19880a9070a03a41688eae85d706ec0a184ff08120bac433912b0dba193435f8555126e41c449a464d869a10242b082e11ec21acc35c893d10c6218439b86d50c9a1caa36ec4090ac20b847b086a7225613fc88a8809101a3a4c3fe887d0d7e44d436e83310bda378243ec34d081215841708f610d661ae48959115101238641368127070e1cdc43f887d12ae05940c580a9038a08e412e48678aaa219c739908d128d3d767de808090cf253c39b835510ce21a483e42eb82863884175902b130e102489584ff0aaa15ec4048e93226a0cc435f84ff0d4e15542bd880d0ffa1b742f682e11bc309b40e290c1052e0b12499c169026d0bae0a18e210d661ae42858b6b075615842aa82eb1ce6251c0b6818512661afc2aa84ff0af620247498409222e0cc4433827304723f0481f832885d7155427f857b101a1ff4353894f05d60b4436f86bd0e6e0f8e1aa901c85d70d541c4414387c627d47d183e31bc226442aa84ff0af620343fe88090d7e12742b289ef1d6a0bac0a181451eb937864ea82e1225a27f21f1c3e3224a09dc6f082770e2213fc2aa857b10123a4c26782e1070a0cc489a4de1a2661afc3888de0a2670b8476c4de18aaa13fc2bd88091d2637844ca5125a2660f8c2aa912487c70bd41f1913704ee0e3c1c28737066213fc2aa857b139e20240938a3f1c3205940c65137929a40ac4c343e387c60b847808a21205314ec39b902887c744cc13b83e31db22882899c409225625327d1d1331f4544d635f8f8b222e1c0c4cf513385c244c61a6826d070944be1a68384a25b0d441c4512b85c20d1c88e512988ee27ca893c99f102e273a892ce7312a944760b682811e0e0c8c151818520af022c88e502b86a21cdc8154fa3929a3e8c13b8ef90aaa117c50a84cf1e0214e423b4fa3929a09dc77c89d5132a415c27f85550af220247498de09df31cdc82e4ee385ea0e126f0ca21222e09cc582c2f516091f6e1a58fa2899f28044ea8817144111de23b8ef887c71cdc1a5838685d713fc2aa84690af220343be87db05d60e7c1f183e10db6133c6f041bb83763b8c52c511d806a029a784c1210ac241a209cc16702723792771cb5312fd04e60ce8087027106ee0dd8a589bff045477141dd870a077416642eb88d20e7c6ff8578857b0b8488d41bb954e27ec0dd89c9057a0bac7848aa1154e102408a8ecf02fa054c28c8a7713c211a41cf911d197d0af62aa8a1b09fe15ec8128809156238647e18a39069605b43848329022a0bdc7ee8385046a3faa0ddcaa7222a20244068e190f5e1ff43be81bb14360b8488d897e8377049c36082d7204a3f0c5588a3906963ffc13c82bd0376099417a9118a24738b425f512183560a8a88fc46912c9447606d849aa10b143c842511b869a29aa88cc507029e1b8402d85ed03f1445e1888714a22b155483a507188d20d0c83851139d9241d276fc1cb03f1181e26d84dd0c0d3a7623585ef1dbe133474e4f1384c20df273ec1271e2527867ef8a9b0761275e19c8335140527464e889d713c111d628884751cf93c8679086e0a21b3864749910ca2230cf473185311d0537d6094814b1bea1de42988e931d0d443e1978e6090a31afc19e837d1dfa1f042988850a21b) (ReplayFast.packedGroup 6 0x1a5270fc47d0c7d36661038d02953b425c31f891f89261d1248ec7351dc114be29789c492371b0416a86de8ff3171430947b587f60a0a3d8c2d90ffa1df43d88e151bd6101472982bb057e1a74076906a8da70b64887452f9c3e0b640938507000615ac36c8d99207e248448f891b123a2864360905d060e05b4297870906be43b47ff832909b61b443698279040616c415d87b30f5e1ed43bf8e67107a10147298de90322385407e852b02c6010435c87f920722a72297ca190d820b640938507155614bc7bb8f61201237d441e87790d3a03b415f8e151ca641ae13f8e25034940fe19c8a189b33387c16c80030db240fc82e8a4506b21d1c1718d98a0bb387c16c9028a07f387c19a833d146a29145554b75855a17345ba503987aa20c2814d10f146902ee05d801aa043152c0c24e1f8006294a35cc6b91c3d3c2e3938f0b0e59406e1e585eaa0230d6412e4f779c323a4c8854a558e063ddc3de40bb904e072c03480bb07920162205c2690ca6102a1e0c53b14a9000e20480030782403e08a8e9b1de605f2803c5a10b561b5c8804313835a0c4a56dc5ab0b4e0e6c56d4fbd8b3216843094ef3822a3f2c7794ed987e61a141f747db8b36168c0d681ab0c2607d21e0c003077304547e5897c86a314b4208400386a2000c1dc83c10aba270427c8ed90e7216242c3903b08b6136c4da87db0bde267c0b28fbd1376192c49d4fbd8ad60d547c34ed986a2000c1dc8ed9101e24ea76cc40906a2000c1dc83c11382278417a893b136a0e7c2358271070a0cc476c847d197d3b664da846b139e3a1c4dd8ed91f7226527d1c50712d225342f7862f0d820b5c79043b984ca0ee47084b0588d625a21dcc7390772157417a8b051fae0e144bc849d0aae0cc44c383491df715ac4aa8fa312e92c1617a81270a0e102477d838506623ef453e8f55145a3b647808a1101fa2c127dec12712f20e7c64e82d71f7a3d541a4834d14013ef61a68a20877309ac1e08e11101e0bd439c838506623ef45378a7d07720d2451643b98d7e127409385070ad605943818f8b10aa215c42d82830fee399c1fc83fb0772064c53680a908fa114a7dec80f08120bd477d87391f7a0e7c7e0c661081218ec3178cc29f7b0e145528fbd069228ca7dec5ef0a0e3e5c16b911b142d3bee1d883af1c5a00c42e481fa878309941e08efb1275266e1cf899a9df7157477d89c89f47059438183fb1eee3e2a1e0c2f50a0e15747d1871107823b647808385071e03f41988741160a286a1e0c3c10e820e3a7d1cfa30e7238427d1cab10e8238427cbc6bf0e060d0c79444198c761062001c2f500053de631786789ed318bc7904f61a0120d1415d4f5d8dbe20f470c8e931f2e3cba001c36d0312000c7ae897c81e703cc1524f5d84d6198436c8385071e0d543a14f598b2a165c3874eb58b3616a431c435186a204842b0850908123c742b68eb49e3b1024407811f1df30484777c5091d8a3da42ac4eb5893e05f40c08f730a9a3e52414c3e910520eca757c1790a9d3a1e4e7899f136a410c4dd43c1956227241e08a3886a304841a8414d8a0e049c0a64de18c4208126b5c069039607ca297c9c515563bbc50c435185ea0d4220cc62f19b5104e209852108310d461b68189000610244e289a112fa198436c817d0c5e24dc06c83510a5e28622f3c1fb03e6179c6f84b0585ae37d21a8c38f070a0d443a14a0387ce3d624d0c6610c751e4617a87908fa305b43848328889b11342a7479184ca0e120d1c0290b860e8c3e887910345255e26e84db059635ac80749478d3e1c3a4a0c3c700e20fca49bc937194124f62ca85a50d7524de61b81451711224e015864c8ba7174c01b8e3485830b0c16084f090c3086c689484f8ac20a7443e47078c76336a26bc4d70a9d1b762b88e1d0116153c38382048a6717342e784be8a5f0b5c650440b8daa1cb438390f9038a06d412b4143878e0fd2024c50b2071000e00180fd037601240a183890816406c81289ce881706ec0018049028603f41c4893b01fa0e2427f86c10a5e273c36e849d068a15542b5899f10c20594381885510b640d42998dfd08151b7609089c08193117c06443898256445416b8ec92111050e4e281bb0006012407e850705ae0e2480d814315550e26024800301fa0b5c09590890ef238647e18a3482870d146fa4049800606ec0248143132a06ec001804902860e241708347021e04741408323058a225444990108c9b022c053438982860e22205c40b09590e268158555224d050e27f80fd222a20244068e930efa3c5c16881430c9a0e2435f9117066211544a6438987120d2c510438987122882326c4ff01fa4454406877d1e2e0b44267c347109d050e27f80fd222a20343be8f1710123a4c70c85550286133c198831121c63e2c1aa8a02899f0b441c484ce8287445427f80fd101a1df478b82d1226101264e281bb00060124087811d14320b84140834706460b14490891d202101260a1902b1431000e00189f70092000c0dd864d138a406c0958aab068a1ca417a86dc926b158443ece212245219e1a490a090c7173435d464d938a193451a47298f0e401a36ec2d70d821ff43d88deb05761a9c13c82a68c9b0cfc16b812b0d8209cc17a8fc30f0e1ff43be87b120d644622f1cd491a6a086c676447787921162024c00313ee)))) (q (q (ReplayFast.packedGroup 6 0x26ee0e286d506ca0b324afc4ff067a1afc093910d0622254640487f302b9247e2ad90b90b0a121c3a243ad9e7a143c08b8a2302d605a41d6801b1dee3f9248dc35f1ffd226e16c8e6090930d9465e483f891e18fa1f2c3e510191ece360812b0f6520a60c98379142e2064842812713291ece15d87b31d56399c414482f82da2c6a297c3790f8614bc40c482d923620f44238e191d5620a66f487f38a4a15ea3efc65321411dee39a903c8e2b197485046e38daa0db436c90ec8a5f13143bd43df8d820ce43d843ab85aa0b644ca42838cfa3faa0c9c4ff05aa40da001c52f0dc614542ae8585081204540018a231d8a43bc1d583e91c1e054c7d6816b014e05f2001c52f022a3f2c4bc852f0dc614542ae85850702000c36c819307be3c0c85b87451b22124c23d87df09f225442b581650e061c5442a82830fdf0fec52347df8926257a27cc34513fd0f7e0c9852f0dc614542ae85850702000c36c891f07be064c371852f0006157485b85150b0a0e0436c874508f60cf42ab849d1df50f7e0c986e30a5e000c1ef855d0a2a16141c086d9123d0f7e4c381938dc6064c27c84a7000641720c9c52f0fbe04540c982d105aa0dde0a980791299064e29786e30aba14542c283810e6a1f7c85b811509f2127422d81930fe620a423e826106ee1b0419c812b07be17bc7b443df8fde28b21bbc4f914222854500839f0bde0eec19a83771e560f7a414c52f0dc615741c087350fbe04540c987f3216e13e44b490cd129a25542f786c10dc2226c42447f39f9625fa0c9c52f0dc615741c087350fbe42dc27c849d1c1e3f5c3f9897f219a25544ba86c10256064a3f9ce0f12991fbe0c98a6c8fcb157485b47df8dc63c0c29747c584f23ffa1a8c7ef0fe63a4c3f283510e2911061ac81c504d209721adc6d506b63faa1d7c5cf075d064e0b284610ad60ddc13087c10f8a38643fa882f0326110433b406f8a32045c1d5806f14460e5c7008f3c8fbb0dac65e46e3877214be00184ad0a5d1ae613086768cf311ac78d44ad881e12b449d464b865e0dea2f3c32f1dfd14b636a8365203912b620b840f08121b6440789b50bce1a9c25689c91e4627041cf852d05aa26543258a450c761d144f0862f1b91192e2078417101e26d425689c90bce1a9c79189c10a5a0b544ca846b0bde140c2b5899f02ca192c36a867913760d947c34679901e26d44e0839f139211ac204847d207d192e40789b5139211ac36c87450c963a1a296c39f08d617bc281862f04c23c8433c84cd10661f7c1ef44ad881e105c36c891d139e2a7419e89c1095a1b8c4cf44ad901e26d436c891d153a27041cf85570aba273c281816d0302060c07e8099095a1fbc3f98e930fca3e2c296841108ba1ae2371c557093a24744e7855d0ad6059452a83fb0d7341f44dd45e7881e203c4da8503141227242f7846b0bce27042ab839f09561fcc6fe87dd107e3b022f3c9c90dc60b4440789b508d617bc281855d08121b64284863f1e462d8c09086b9073a38b44148fe30bce20b412f8f788dc7203c4da846b0bde140c2ae86e31382142470f812120d626ea504c40f101e26d428184170aba1b6448e8493139e2a742c286bf1382136c26e8557073e12ac3f78dfd1d2620fc3de86df133e0b4416a9012940b18ac203477b8ffa3e7a20bc9a9081f105c502880f081e1dec1838a09148a1f844a64a098aba4024407897e940b105c3bd840f14120b642048a45140a2c141308fa295e317bc70a4a09881e105c3bd82d90812212c4bf8a0586be3ffc384816d0aba15b47a281811e8e0a4c578854e90971cd41af9018880b0df478a84048fc3098487b447583fa061220bc84b0ef6103c40782d902da049c2ae8a050d7e21447ae8f1d221a1a9c41e87790fc2441c72984050bda016c07e8475030a388404c822312f225d42ab84a907f6105a502c80f130d255e3d8872890971dec20782d902da049c283855d0812255c50285070aba2a9453e8557030203f44258404940b4434747477b8ef6203c4ae477b8ef6103c7be8709148a10240b689570aba15b44f0818101fa18bc74e82d714123c345024e9d948218bc283855d1d3a293a7bec77b0cc2102436c862f1f813c362ab850708d60e7c7be8afb1e193f063a287068ef71dec2074eef85c60714426477b8ef625724abc1211ddd1dee0b6855d0306060404d809f021e1dec16882d711ca296450684930502255c2c2477b82da15740c080fd20b6049c2838a4121121dec6fe8eb1149d3bbe2ae81850a123dcc7774f1d8d7e4442207c5071e3a0b647e086d3081e255287bc2d9024e43da422c39f1465103e204880f123a28b451c85ef08d621145198557073e40fc23e840f146121164078a2d0aba1424090863f108a11f41dd8a309f833c7416c81270a0e1b4c51f86bf067a3ddc7ae883d0ef21a9c3708e5321123c8c51984a912aa10244078a2d13c23f041ee8cbf092628e264fc2e3193d43de360833921831ec4853c7c306f9428636a83650e593d7616c85070d7e0cf47ae507d8182429a838c1c505c607ca80ec735203941ae1dd88449e3b049c2838a271eaa297c78e905d92ba293c2ab8409101e24745208a59073e11ac2f7903f08fa291c207c3fb07760f7c3ec87e30c5e103a81fccbf1076331a78ecf1d12b940e63fd8784a0131cd47734f618c1e) (q (ReplayFast.packedGroup 6 0x3f0c8718165102e2834198818b14be1b540548f0b0dfe13443a68b0f0e561efc32e87ee89a309bc77f44ad8b3a18da208c5630a963d24700440b8a9637ba1fec54b03050f7e05980e086ef015c7254325824205f218acecb09b6122431f80a3101e157418a8f4321f224742a584350872173c31b83b50c3600c439680eb047a038a18ac80f0aba2a7405184891f5e3d0c3a2854b1bde10d4319868b076a00c407542799f123dc2042c279062a1f940428315060e0ddc192894d12760f7c394432584f227fc07e905b06da12b404283ab06ee0cf4417880f064a284c4d78df4862b09e42ba808506ee1c441b686d903120dac1fe82fb062a396c26843fd810a09e41bb86ad1f4e1b4c4ca4279810a0ddc388836d0db21d1c13c8c8f04ce104213cc6d906ee1c441b6874704f20bec2978ca484f302141bb83ab04f22144093812b132909e61bb808508220ddc04283ab07fa0624388836d067a1b643a38cbd06d620bc10d82090446315463c8cdb03723cca042c2791e06021218ac515123d02161bb833d0db21c441b68747197a0714631840b191e08c411f823d18f2337461480850c32431c3ca879f062a07fa205c6d906ee1c441b68747081614be1ba8cb484f3102c16c82790f890c961b684ad105e26da13cc27906ee0cf418ac52f0f7909e620582d90f8a102c1ba832505b20b8c1bb833d02ca3d543818125062a09e40e282cb09b624ec16c836d1d9612b44db432588160b641bb89c5064a3bbc19e9135133e14be42e87c90c950c9620582d9138a0ddc19e8eef04be13fc35f9135133e216c19288171d5602a42aa857f136e116c49d80a301cd102e17183770e220db436c8ca50e8a102c297826918f9102e36c836d06ee1c44171840a8bcf2114517458b92f225a41cf89708a5f3bbc12f837705c6071429785e7133d14be35f8127221a20f43bc911889a3000c50944c5a09a3e2a208c97d204a2532205cca51e061d1a1fec33d0d7e0de47418f1d0a62148c093878313890dde1b6818907fa0c1c205837714420dac72d82fb0a5d0dde1fe837708221454262832f066a0dec3e08e191cf6049483044c586ee104428a840b098a0b4416a81190b16098450d44c58822102c1fe833502ca0ddc17d8ca519361cd43908ca3065e0de473187c3098a134409587fd0f96286a208c40b07fa0cd41d584108fbb3f6421a440b86ee102c16c87dd1e06273a3eec40b05a20ff419a87dd0daa0cd40b28365038a0b34197812503191f761ba8365194d102e1fe837708163c0c297c6d3139d102e1fe833508150ff61bb83fd05aa14bc1d587e51401162e39a8a6d0b16425c5098a11142e0ec482f411980ee04640a9452f87fa0b6429782ef0f8b3bbc4cf475d867204ac77e46e3891218fa36fc465193d0ff61bb857507fa1b7c51f8003151e20bc4c346df8dbe1f942ba8003145e2a044aa46df8d5a1b7c1af8c9b13fe0a4c7ff46df8aea0ce4001816d14262c6c4a646ad86da28044cf840f145e0f7c3c38de902be2c6c4aa43fd86ee0ff4297ceef147d0ff61fe840b86ca0b8c64d43fd948a0cc436a901d14720984171895504ce31f21bbc37707fa286416a83390256102c0b2832f1cc5102e51a8003151220bc4be43fd86ee2aac1fe82d905de27121fec37715561b8c51a8335205227141728ec086ef0db436c840b06ee1d1c51087dd05aa0c1c65283fd1bce416c55243fd901a0f7c17d89ce86ef0ff4356852f05a20b5408a83768a5f0cbc19a816509fe0de429787830d4e154c41446ad87fa0db436c86ad05a20b5450081151d1d1ab636c83fd0dbe13fc1b6875d21da0d7c35687c50f651ab61af88bf11861ab23aec4ff14021ecc416811504f21a9c17d82a68dbf0db41988339117e230c50090ed0d5b045485b816d1d3a3f840be9081180200ac1008ef70c990ff61d583fd066a10462088e190f823bea354c6ad0f4e17ca208c33502ca37a4871899487fb0ff41d5836d0db21044384835f197a1d341348c81194e05b464d83270522086c625441189fe28044cf86c102561ec43c3880d0fe63cba1fec3ab09fe0db436c856b06620ce446088bf117a230c4ca8a0121da416c0b681270e12136c27586bd142e0ca43ae849d0aa6379c101805b1012202c4068eed0fea1f8c3fe877d0b66441c36f8f170bda17741ea86a9095203f45088f0102fa0fd42b1809908b6284c1fe84108817102c17781151f96261a205c36d0db2102c3718747139e0b641718ca48817102c4e786d3147d102e743840b1d8a0b644cf89c102ca0cd42a98de70f06202470c818f065e02a41bd825f04c2272477fc1c522053b1607e84ff1d8a059419a904f1dfd3b164cf8a3320663c5a205ce871d8a0b644cf89c102ca0cd42a98783065e0dec130840b13913bfe4e085530f063bee19783789d8b0db436c8ec49d0f04847434ec585c63b146524e8786da1b642b081810a9a3a1a762c74d08170d942054ec186ca326a74ec563216d3a3e7ee90ec9c4b09fc71281c09d0f1b541b28f0a9cd3158482947dd86da06244eb87470fb90f7e09383de9ca714ec0c04e1f8d661a92707c48b01cd364638487de96c709841bd4b0581fa4102504ca090ab129b62ad84870b0929561728e68942b028c13a8f430a4e03aa504c42702f927fe2ae8f008f171f0c789418d8f160632429c45d10a5) (ReplayFast.packedGroup 6 0x109c1f490ef076112b62c984ac9c6f24f47c24d018aba04c42268f7099df10ac31d444d825a20a2225c6230896101a0cac19508990666069819899c7338c82a8e371a49338e6778d01041a338a0eec13305ee3b3c6ff84db03b91ede08a8dff03c60a8a16ec4ef1e3109f616e87b704f9208633583750be20b7c3dc88208747007c2db83db09520e8c4cc85f49e8304543544f3d88da15f23cfc741207904e608e813886f71e7c1bd458385e226ea23dc47b0b053cce36587311ce139962ae8e649e570d941db4f29860a391a791c73107013c861b48f4c9e3b14547b24f1b825e3c6608a8f1585fe3a7a223c44710113c3e1a98f4c9d071afc16c8e829e1b36f468182131a91130e2618a2910112d7e31985b087cb13f41dd83e489a313445af836f19313c2e1a482048a6714cc25f8eb7085e142c7da41078d3a03b40834f05995e083c6394efd843231aa76bc22919112f5e10282588423084484f822d042e2f5a082c0ed020909f634e827c8b1f0ac42c74ed585a641123eec4890fba028c58d817d0a9600ec21a4ec9868a3ee23eec6e30fb905be0b781989d1f11f47474c97997a426464b410381da040a762cbbb07b636aa6eec66b0ce237722c7c7970ec2433c2c7827c871b0d4c1c64e0f8146383a761c5b50bbe0f7433785f29d8316e40d283a10f9e1e52415cc49040e31aa290c82b0a413ac6314820497bb15cc0b387b297b72f6474a87bc97b313fc2bf444782a23a4c223483382ce0672415c82b1066086c10e8c0e906720ac5fe8227215d20ae114822b043e2fda290c52110562f6411690ae9057088c5ed452199ea2f741108d0089831b1415f4443905620cc0a88eab0afa15fc29084c1088511261b6818a888f112422384cd1f313a3e05f8f0f0a7214f422984ed03313a1e4048e930f7a203435f812906761ec273ac7090e4923ee18088fa85730c0c15c4e658a261cc42c346a98d520a9a731c33d031d130e0b28703098615fa0c7ce931c32063a72dce7521c5392e0388fce93a305b487546ad8d5a2742255c4f50955389627b8eb0851b0d641464e058ac23eea088c11f02210f8e365873307c528a60b28e931c321c0c5144b0f82562c3a6faca45129937be25d8aa09bd719746f44c9f9f26327a0c7c18f032214c426544378d1e1a0c21b478990121e240a888249bd30d7c7f54ca38c1a1bea512ce191d261c5c38c853114492f6e1128bda993f20242be4c9b8a6a07ea631c1c903f105267648148989718347a04c018a020b4c81b47798ef21df470c880d180130a67558e67180341d42928f2e96c7140409383450d8a3b74188852502b92c3e362815c960b143475c4a9d824e0642262c4ff09892546188812709fe1afc7bb8950942b0bec50a46038c0617e42d8482d948a255240cc2d901891ece25090228f0f085469a46a9a03e0a8a2eec1cf1099147e0d8912087a70f4c16a84ff02560ce440c8f1287a713fc41682d506721ecc34e812b0d8215ac54e857b1bce15fc292851f1bd21e1c3fe87f70dc20f4c2db85dd0d512a7616a83390d8204ac404880d1c321ebc3fe8fc31bd2064415f86e102c2011c2ef8e248957154c2554a9b865e255250ac07f1c05275e28583ec935f183c1f647ef84023b0a062c4ff0bde1fbc237880d160a3812022c0c5008926b62758058933717cc1d089998f9e2072499cde715410b3641382cc923f043c49948c18daa071412e88bf9d42095a3c4c7891c321fb44049093088922f62d883f71dad114623f84509093408421a43e588c60f94859484584ce3c121efc26707bd20f62f7857682330bec08c482989c604c476a481785ca04540a946df81321b7a389c46b1082190c1fd83bb0fd61c4c29487f6900f173c71a414d81fa05323eec80f0fb9200e1098c6a8a5f14bc65247f9838a40423eec0a309122c6c2a587dc896b00ec25a47f3865e2d8a3f7c46f0afd14be2978c8e898b20f426288468f97413c78b852522251e76401879c8f8b18b42bb475d84c21d723dfc3bb216220240a88fc48f3f3fbc3e3472b8d7e1c9c37085231fe11c9e35f8f288e43266c4cc46ff82560ce40c844c59d263aac26246df81c203ac054845b08891ab619e89d68c97000c4d6436f86de0dcc63f4619813e2a6a268cb5f194d0c8e0d881af0645106606088068317062c04289a9082f04547e544018a2a124c7b243e1877611741f043d58aea000a18ac7471949062e04283d5082e02140c58a5307aa106476584dd062a0b4416b89bb14190c56042818b14a60f547d784190e6a141c36c816514b23ce45208ecb0a12122418a80fd023a413c200833f148e1b7c5064419810a297c04283d5024e3d5420bc82f144d0f5604281410316294c20b8a4287131fe42e284ac83170e24417818b010a29641c480a307aa283416b86c11cca290403e848504ce03aa1eac085024e289c7aa8a5f0db215d40c5874d0712212436a83310e4e153458d418b871220bc1c4848b010a028c513818b1c3220246f38a4f0916238c47281211429062e0b28127031602a478c4389810a15d436c8a43071229643a684188713021452184d1144e4454406877d0ffa202428381270ad6198430c8a0d1bd638541c48dcb0d8216dc00f905b149e12743fa83d520cd18660428a4309a23bbc51344d1a22a202470c85550aea049c04286d90ad6))) (q (ReplayFast.packedGroup 6 0x32ac1ee8ec31036208c3cb876903860ac46488295186a051400f80608be300d406e84271f92029c4098561011206020f0c105041a085c3a7862d0fb6078463f45bd8bbe17cc85d8e1a896b1a443a643a38f9a1d8440141a5820a083410b874f0c5a1f6c63f81e303ca074c5c08cad18b6177c1ed80230b7e3b040d2862f2179009e01386fc820b1d3c622810516fa078c4104105896a31a43a78c45020a0f3c1d18c7705420a5c6188c6b18ce007c0a2822301da31940e98c570086201225ac74f188a078441043a38e9e31141d18c5703a620821d1c5bd0e9e311408283cf00860e8c618801f028a01843b5880118d6088c63281e518e21b6c72043a38b7a1d3c6228105079e0a546358c6704460ac463281e518e21b6c2ef85f11ea504163a78c450c5a207c5be882103ca074c0f08c7118ae31a42da85df074631b42eb803d076a129c0828c770db612d414a8c6705621abc8678797106912d601e85d7020a31dc36d83b51c5a157c7748c31160a05144d983dd18de109c17d4105807a175c1da84a7096a0a5c6188c67003e051407681050b1e1dba1d1c8210e9e31140f28c7103a6315c2ef881f16fa010c0f08c6900460f6c1d18c7705420a5c6188c67028a03b4402c0610b1e1d8a1d1c3db0b6a1b6c1d185f51862207414a880521b6319a40fc81f104331941118c6a903f1d3c0f18c448897011c225480381da439217dc2fb179e2f2c10b8bd28fb73114629821718911e862548cc48f0300dc1d98e211c691dce782874f8452200a343c5df089517c685d85f48ba71a1c31d45c1824224d21c9ccd1061b0f6c661430b99b23f5466842fb85f631cc10a8cae85f708b477e408399be335436d8ca48027004c04181a7044207fe1058c6a834f2f3c1048bca8107004c0418c64811b169431e4083979a085463f40138026020c17d82091055020e0098c65188a086c63540138f6200d42e880a702d6004c0418c6d1cd238d2041c0130f6200d42e880a718d618ec3308087183e31940b5808305420a74618818118d218f42b0861b127a31d436c860d18e216e42ed85f11042206c0a2879716fa431c0eb8c568107004c63b8035014e1ec40418c67052a30c449a8850810731dc2e08ae715d202340b585d1006a18f430e854f02f61f6a009c035014e1ec42e8801302f6069c1048aed15d6020a0d3c5d115ea2bdc041c7811bbd004e0d38035014e021c0b580830f62174431d863d0cc2185430d8013052e06042b085d3127a1b64306830b072607fc61a8c2319623244656802701da16e42ed85f110361e5c3a790c70082316c0eb8b8083ff08246458c7b190e0c342dc85db03fe17c440f87a080271ec42e88035014e18f430d86150b4a24d47e480130617320c1048ca88027021c0418013117e20a46108c331916323463d802709520a4463f8c7d0ee61e840ff8307065e0c2c1478c81069a293a3b9c7550ee6431c0848c59028a075c5bf48bf905230cc64681078b82041a414c209186a214465947b18f6220a46398209195d214625489789053088c1068c6a8fb730c449a8c77020e3f2463647b198ca322410b8c7e820f12a401381068f0b1b043d844c98d9e3b42263c33d1449057626484c702b9132e42a87850e06132c73d471d85b2397a36fcf8d010200ac0bf462587760fec36f8dfa888f111c328451596662cc41588b1e88e3049c3fb44078d6e2c121efc0bd1c150c1609382d910a1056e3128406822701e47e683050226042c0ad83de875b1df485343a98702001c3a2415b8a36026c04f815b00ce3bdc740812d1d3d056e7a5815a80df0eb403790fc8143152c29e84850752028421a4329836206b4162417382e61c241b083288897070485d85f087d31afc38c432d9a9a0f6c5d042fb98ca31fc1078c4685530da4066872d0a92153422c84ed03410436096810d1e2909f60e28eff0ca622fa0a3c1470af509e670e86211c9a0812036c2fd1ff1001e791800700da260a08cc1b1035e0cb2036c27d00da3c8404289f1022a145483081191fce04b445688af04f109f62ba8003000e3c844a140079e3a09f4003406d800e3c74036827d81ba2b5a03bc12f1c1501b61c0873911c60e0439c87350a2a418409684ed022a3f9c08c8d371e4201b478e857500ee125c32e90d10036228400188da80ef239413c406d87021ce47918a5c800f01b41c087390e6a14542ae8f230ae20454003817f21f201dc20b82fb1a6e04647f387db1c0209844394077822a3f2c08a851505f634dc83081190fb621ac6804007822a14547f3851507023c742ae8735000e045478190b71e460bec69b906102323b3c3ed812d07d2006c5118076800f34dc043809b013a005c00a8013000e15c424b827d1bf21c74414906084fb13b4830406d87021cd428a855d1e463c7403690b71e06045417d8fcb1a6e418408c8ecf07d23f9c87d84ed025a09f42388ef3089643640438df884fb288c17d87db022a125c04e801b00ef16ac14786a880db0e0439a8f231d9e256403f807700da15740a08f03022a0bec0bf87db0a9627447b885990b56169c1cb8fbd0d7618dc154843b03ae2c4c68c8d89187a36046ab8d5d01da1b6c158827c92b301fc03b806d0a2a2dac08b8f7105f61f6a49fc93f00062562767c1151fd9112e2b8871d1bbe112c2a7489f82ce228444f8e0087d3) (q (ReplayFast.packedGroup 6 0x12a46218115112a0b6482040c59252033c4968561018a033c7de890d15ca222c4438a4d08c6373c24a8ad9093103162b082d91242031447b415d8ada0c1c250855d02ba1194269c16715b511960ae857500ee239406784651152249449587bd0006216c4818e671f6e223c540887288cb057447280cf121a1194479892f11561fec42c885b0fda399c4208fb7120a2244540887688cb169c03b85a102ba197c0678fbd121a134c45188b108ca17bc32190431b9a2294244886489a723942d380770b42057432f80cf1f7a134c0c5890d0bde334c321887e89a715d400188f911d21ef442d8e671f6e221c540886c82bb033c43d815d099224b2223c55d072e0e6c2d385990c6a295c571415d8aba2f7405e8e0b1066137438f8e7e80ef2394067890d00ee21ec48e84930ada0c1c2b384a1088e0fec2ae8adb0c7e22640af8167099224bc489815d1155111e183856d094215745888adb120a062c0b388a4824b2c44444407791ee0494223890d019e21ec49684fd019220240a888ff015220343be87fd0ace1324705807709ba04ec5b584fd112a230c402849d122913260c588ae888f111c43788e50992049213ec3650daa09a413e44c9865e0c1c2d38017040a24342318061099232bc3448caa899301846678c7919b61a342158c8f0987082c5ea448d9a9235b41068dbc888f2c444844125824a22fc4804125819e243443882751232000c45383df1232140c2b384dd024a04ec45d86c109a62dac487438d8a162daa1b1c50916d50b761cb83990a2212344d742119222111447640cf90f6084406789310e660d54836421186c623920d9c3970736158c52d40cf819e130c1b183070e0606cc46f888510d6140410888a11da622d436283411142237c388890d0012004444f838d11b6155483988e1088a23ac16e438d8ae612842b18ada857320240644211819e0d8c0d988850986084446f41b38366132443282b90e7a0be41c642b983660ae4264886506a620cc054890d10e6119c3218447099712ec4bc44c996a6182a16ec55520690ae60d984c310e22d4c45341b38366059409382b91ec6130c10888ba85730bb40d984c30422446c4384211868605942808f2f1c321e34404885d121a2564265857e8367033c44a413383660842067c4c90266033c08a8303060e00642d582af051e054c0f582a2819f13241818307003216ac09982af051e1cc42d380170b42004457782b90cbe3c6409780cf1bfe045415187b70b4e005c0eb8bd685731cf416e82b889931cc41b1886a82671cc41b1886b0e62255c099407f80fe184452441338e6221a418181330991255e1a688688e630d8c41488e48c17002400c801700220552261c3631cf223921b1c363112a182c261856d13ca230a305c4c30e62182c1b18957000e3e9c4984957855e144c2b6813f0d963e9c44b415d8aae057245fcb1110e1130e261892091331c0c498473189860d8c1838f1b1116144c2b984a10aba059c73f873115b5182e48684c3114e0d8c440860b1152004400b8009003215b44f2889906660db418385a70b42001c458865f06d6190c65d460b8e760e02261c60b098622ba3fdc33712b1130e3fd84c312622d840928e7b1c3220246f3839714462452261c335121a130c23384cb899624a23fdc3631129182e1b187fb0c1622523fdc57306c60c1c2d385ab1262225438789e511863c9c42d8eab0ff615445ee47fb921a42cc47b857d08b6119c2658a0b12fd182e0978b6089972434231845b0c1623da0aec337099605743fd44cd8a261cec75444458922182a1b1c90d117e0c1c2d385ab12ae280c3818337115e1c3c0b38bdd0aa215742b08563165a248448a89091bce117c1fd8809208e40d40a888c3099a0d8c222813b1f51289617882691895280e45f89308d930bc436449598e06190c38b49579cd6386440484bb12ae24846f3891492af243445f89311cd61e3442e83350e061c5c32188518a262144494493582ca405245fc8bf115e049c73d8e19101212ec48a8de71cca248245fc8bf06ce230a45fc33305a6399445f8921065e3a6245fc9150a1a2daa3d9c56d0aba05b43d948518e7639fa41ac32f1d0520ae0b6836a83df07bc4f247db8d6e1f6a287c50f097120061cb85ab05ee288c7a047db8a1e20023b9c7730fb520a61818b2a804f16dc1ed80268faf158c0c147d38e063e2c74a90948dfb1d0477044d388ba0eec24e8557073e1f4c3fa84d30fc61f5c3f686fc904709c477148218d820ce409588208f0b1e143e148219f4e255a1d6c3ad029d207e16b81290d820cec72f90c090270eec232864321063e423b5c6cf05e21daa402c1290d8238547ad8dca90070da45aa41178ac2045c842850f02ce3eb47364801823612f23e6c4c71d19101e08d8406817f02fc705476b8a261cec651476994523cb23b0c2ed22351d3e2ae8e0c8483090411f8832899f0b8426746fd87c2016c31246c982761b3c7cd41f5835a06ac0fa406589ee0e7c22e83bb00c91abe36686c90d36400c34c469181fa2c321c6c26d071917c60f282a4827f004400c813f2201172608a851e889703f476a42fb8b8a19ec31b41e1884e280a030c74f00c218b43ed41a58b923ed2082c5df089501860f081a5020a083410b862d05f632a463f8c9903c607940e98b81195a316c2ef80430be2) (ReplayFast.packedGroup 6 0x37b42778eba80ff19741544077831e01dc03f882f10f501fe03f80ab010601dc43d84cf11864094498834b1045020e04180ab018a01fa041c0770fca16ac03f86d90b320d8c35d80770f661c242b680ab0312168426786d7027e144404186fd15b2111c7de8b1305ea0c2a041c0ab00fe15d400180ab00fe01dc43781890db21ecc38485ab0b4216642ae84cf0dae15b409f83970736169c3cf863708661604041418f831e02ac042807e831f01fc055818b10d505862508ada82a31fac42b8812819f12dc15084b8815b42d443d407780ee2352055c077115e23541ae8b5510f501fe03f892d00ee02ac0568e6511ad02b605580ad126102ae496807f10a221ec2d387110b42198432f890d0c8601fc4968513088e3b2c05540ad80fe3ccc496407f80fe2482055cb1319ad01fe03b88d510f63ab4187890900ee2354496830f10f602ac03f80cf121a1b2c6f486411cde117c05688e480ff033c48680771196117c36585711bd219043df88ef0a2e01fc522813e819f243445780770b4e168432f80cf119624ac0a888e102c220a4447416182a2238422f85550ace14040938f4f10123864749876114360d146f186c5032214ac298871b0fe9054622f85550afa20247318f930152286c13387f8819f169c2d0865f019e42943178cd6819f24343218930815b110c35c40ab915e243403b892d061e21ec22288eb0422033c2b381dd11aa09cc0c780ab11b2236c47388b5077613f409583450d8a03244048e190fea14ac7a840ab861e24b443d844511d601dc4868567072207bc485885f11f223142aa83bb09fa04ac19c85791012203470c87af02a21df44128f51015a02ac295816104de1fd43618277112e0b4c76a814f003e1d443ab87950eb2430c13f82b684ef23e427e890b0aaa15e440587e3101205441cb8a23122e189402d83e483df0c3c496887b088a23ac0f788e9116e155464f41ef888a23ac85888091f26230a0c7c273088a063c2808127057209dc2bf880903de398a13bc90b04ee23e215cc1270a02236446d8277877603244048e1902a220940f7c0a90881063e0c78ecd1109063e139844503de221c44b90b1067a20240c7826f01521fe20eec3e30e7a11140ee8867118d07762b383bb09fa0c2446488d70192202470c815111fe02a44148883024e0774198834d1e5e22cc29586c50fe9077613b85a721cd033e22282b904e60d5c06781dd11d223e446c8555068215f20eec7bf03ba0d4c46d4357888a0d5a108c44511d601dc4868641057208441abc8a50f7e228a108c445042223a432088eb00ee07741a9830911b50d4e8588341898e2022108c44511d6243410883098e7a219a108c4bb0c82111433083090682054440480c90ca213f410843418c82111433088530422194c3e688f88613236446e88531f8e194215cc8c9118e13f44298151057109ce365872f1ce907764648f371215033e39e8301202d01ee3458cce80ef033c496807703ba01ec3a0812f84e6384203dc30900f60774097835306820c1c00c85ab051e01dc2d380170e6e0d5c1988205192d0d5e778807686a701ec0ee812f00ee40ac1a0c89512620d0c4a841dd925201ec48681dd0682119c5ec88091c323f0c461434190f624340ee846700f604bc5ec88091c32225403b90e306620b84535430f95b221ea0eec1dd061301ec001890105bb2b6443841dd80ee01ec067812f01061ce449886bf1cfa2252041c3630b56166435d855d20763ef417a8082825f01dc067812f069a0772097c307003216ac1478800824b0bdc595407b915e049403b890d00f604bc1369077069e059c2b9830709422b6c44c85510ac2158c4de89310d7e230c49089090682431215dcd451a62086c67541b39a7e34ac10d8ce4825f01dc3a090911cfd049603b8307094204942b6855d115e3af42694125915e01dc09283570f21049603b834f019e0c1c00c85ab051e059c2b985a7094216643a18adb0ac618d40928833071608cc5898308824b0d4c03b407b9e1e01de03b807b10f62be4490407b824a126403b88e5019e243427f82dd00f613240d98519025e15fc40488651c323f0c43441b3899213fc15d857e80f70b7424c84ff11ca049403b890d036601ec15d8bd90192119c48142bb879e0aec1c6891485770e4444a88c305b2154c24e880d0efa20243d784ff0ace1b0419981291b963b543fa8e99211e0aec1df830f07fe20c203dc07b1d9d0b7616e887a8993119c43942dd921a239403b84990366182c0c5868d06ce22ba0d9c0a30365049648688e500ee126428482dd10f62c44525860b024a0d9c2644125962213fc0928a8f0192202470c8e6b0d1b3b4c458460b97b6117c4844125824a225c22f8bda85bb142424c80770c160b74445868d1622240436a892306ce000c45346d58d7e39f476988a68d1b01dc16e88708c171a3403b450980ee1424305468d9022292c438412f8ae604bc7a68369200d182e16e89208a13126403b88e5121a230c43d82d50d8213fc1cb800900320e6400b80111622124428487c30f8e1ff475586e11bce03242f689d711f9142619982d51df5140e6f389788933033c4964465866624d20aec8a7018b000c4804077819e24b40ae89210b5616640ae890d019e239403b874d018a24a435d8fbd072e119c47b89150bde19446e38ddb101a))))) (q (q (q (ReplayFast.packedGroup 6 0x49c0c648cb96fe320c1ed8c8690cb21944c548c98aba379426e8584918f15747b585849177226445d45938b26167431e48c5814618ea45fca6514e22a1c22e8a90917736b45d988b787b6368a435ca6110d522d61058c0a9093158c42448b3976236941ee8da29057059c415480587320e6c402489f8b8a227a005c00b2061087658c8b35043a2b32458c0871f4122be5e28c090952304a44fceed113d05662718158915702747408fd2914f185c231844c914b185c2f048a189de26b23d1c7a321a5227e882872480a30134028450d8a1a145c71447c38a7a3f6a220c441169d16ae2d5839b0cb61f0a44cc8991b4a0f745d8489987ae0f645da42139b5e34fc1098cfc8fcb1f9454244bf9cae37c425f42eb826a382a0d0c135034107ee17581fa912f0bc47d54211842220da3cec4d909b617ac80641cf839e1e72448c21f1b69170e6248447843e32ba014c5c300520e844cc84468f870e643e143b3879e0eca441c3db1105189618d8624911f06bc1fb8eb091170514081488980020e82443c6851d6522161f38e2c9107008c2dc887fa1be418c864479d923e006a226d0d30f3a113243bc87708da447a1fec53907f921de4b7846f12c121ce2e78fb48c97192c4c648719d8a36e2437c619156921ae5318a6908d629fa434c46b12d9192e32589b286f30ce41bc4867852e0b2a0c6c165031921964d18003134d217e3e087f290bb27bc1cf89f490a7059481c4851954e18bc5444343945e0d0c4f8484f93be3c9c4ea48458b2e38aa41fca5d031627a22b3c7030ace21543c9483980c232ba419c21d189107ce65781f318910bae01582ea811b165c0464785939218bc4db46d594b218bc5214345868a2c3a322c38319690de609482d90f0a0de22f0c5e103821e7432246479d7238b2305c1290f0911362f0864688870924750443f8e16182a1f2c67d08850056005801483c300dc0f040cd819a326a0fbc4e9089906562b78194839710fc1f24119823207dc30286d4831b0cd40c6413d827a072c165483189fa15ea414ca191f4e28d2412c7bb1027196c6f4480588a601da2fbc5f70d31200671886368fcf01dc05947698cd2322a0cfc19f054908ae19e876883e708ac5e7416f866e1fca04bc0e1012e01d40c3813502dd067e3f382a2819b06b40d581f280ff0da403f80cd09de067a3fdcc35195212a465947f19d760d842778f8e8cb7197403b865a8fdf072438247eb85ce3caa0bbc1272221028605081768fcb18bc55047cd8a76152421a47cb8c622d7a2eac5cb0baa1be23e1c45900ed1efe2418f608f6f1b2c39647b589de137417e860d0df107de0fc90e103ed1ece6f684ef1f490b161ac82e7123e0b1488e87ef1d451b8e30c883f0dc63be23d4c09506351e4e1a189588eaf11a485846558caa09d40c380e8828f14040a347518a7a0caa0d9c1b30eae083c3a847578eae33f2127c24f03f11e3602185df20c91e1e3d190be8ec3136426d85ea8987130c6b68787180519561cd86548eb335845fc82151a51130e2618d4904422fc23abc1b3041233c23a8cd3f040e358a395c72b0e631cc4107821b18c91cc6623820918891cae624872198d6081c63f45e38bc61c846cc8d6c8e4341241048cf88e37338c38d87210412088c674472199ea085c670471b99c641541148d928e270a1c71e447f87320e6c03b847f1dc917e632785f90d311b562fd85b08723155c1c8468d8e42265a32ac3990d1a01da24cc7a3093106fe3d181be898b131480242398caa01dc11c45678ace1ed235ccd330d72304c1058d468d7308841048bee8d4b1a9459b8ac7042a2c92352c6a5164e088456146a584160824567468d88fe114a32fc08b21e1104e235839f08251896758854e86130fec18443cd99a2330c1eb8cc881eb164c3f8400d801a03d41e6415782ae04b4874461b854643a40c0800d13a116262ae8588858b0a040e782c48c170a2435245bb8b0a162428987448b0319943368c88889f113c24b457f83c6109471481e507e90a2e14586a48afb26fc4de84f509f6270a2bcc2e9137515ce2e888388a6311f47c145198a32199c3398b668a332db43368b648a13188431e44ff84422d7227ccb6916de1b6c5a844d78562286a269ce3915cd133e1128b588993150c24f8537106e38a41f38438894306bc25184a10c4217442d844c7893e137c26a8807075e00c41fa44b7856212662f081be88bf127c26f84d507e60fd42138836888f16ec2ef85f2888b179425184a10b8a400214cc2990309110e2e68e3e88832b7c0a28ab888672b740a28ab687ff135426b43e58bc2431c3ce864687c71e4c02e421984320f8c1f28223041a2f9a1f2cbeb0412303a1f1c219044a082c1108d4284330f8c10c8be1042e2fda10cc22d043234921f1cbfd1a5e08546b343bf9bce27d21c8c4f71de909ee3ca87a904f50c761e78ff686370c7418d438d97862fe21abc4ff0e5501962ab806486a71cf447d4015802e005217dc61b05f50bde17b85c886972bf403b4095812a28121a0c5690e250c2e28087ca8613155c8174015802a388a15cc5011e2d0aa603e907e84ef01a44224273867a13e2108c121109d07be2b185611c69077601b81fd085e41ec7fb4191987e363a0c7c6651435031685480c50cce19ac66840c59912198c64340ab99ba333c3328cda8107) (q (ReplayFast.packedGroup 6 0x1fa4420839f08d618bc371880f0f12278473c86fd0c7602cc54b448d8fc637f4348447f9cf21b8c5518b530dc615d400189f488f7203c3c48a6716a6203c4f785750006203c73c8a7a88a339e437e8aad0aea1bf43c48b5311b10ef606a8e0a873722645d94399873233fc4488d6487330e6410d82291b010e66687822319e50e5e6c08d65045a2fea1c5cf5907fd0d8e12480e8869f37dc365874c8697146c37c431381261f5a0f9c5c303e50c3e655822d17a10ba635682de85bb286c3178a1282c74424517415d93f618bc4f841559a5a2fa41108d4080c30184664413f913a0214466411385da034c06e88c6817f15747b280dd210d02b63778746810306bc0d5905080ef15748344041a02a20240b18e1900821bfa00cc0090225005e00481af20590046280812706720b4c3bc814e80130ef400b88e500120044187801707160d2c03b839714462dac2b0836309ba02fc0ae818b1102228c40c88a880230d2c458807680130d2c1cb8a2306960d8c1878017069604fc3a68b6b069604fc1cb80090b421664008850b010221a4309849b1b9e37141898bbc802f005c1a58363015a0b740ae401786962dac28588f7002e1d5c1878908802f0d2c5b584dd0012006400b8011101220343fe839911860d3c0aa82e9073615e4498439b9452181c46a439986962dac28588f7072e288c44a84dd071601dc004839b00320e6400b801115e224a443d80bf08a205545b18930871704fc496434b86960e2c49044198446320a1c5c07707320e2c20c887a87170e2c48a813f0e8621ec49485a70b3218dc03b839715b22c4c4848dc908da0e7c6e9847911ed0e2e43b887a86030b8414742ed82ce3ec2056c1670159057609f815d123104fe43d8ad9077a169c2cc8639027e21ec56c834b077a16bc2d58b130e92336a09fc87b04d6004400c8017001204fc878887b08fe16bc3f3880501b601dc1cc839b08b22d4c1de8ad90b4e166431c856f023e0c0420b88232236094423d413f90f62d4c03b856f162e0d2418182ed07161bcc375813e88ff0ef443d8ad90b4e166431c80090032005c008821921e20c0458b447b83f21bc4374813e86970d2c43d43bd88fe21ea1b2c55d08f50c4e1ed886c857f093410c42b79b1635b4142c22919f1047e486848d1a6a085c6c5406f823e01ba13fc6b50baa0ab207fc3591d4502be1b282851085010602080ff003e127409487530eb61db43cd80410f5e02bc13f87f5057e0ef40e0427f8f5a1e6c36186c704fe070415b413b82ce2c6a05bc55d02ce060c74780bd013601dc46382eb09260c4a058c619016e04ec48f80b0921f3a8c14082e71e211f764778e728caf0bf436588131bd2195c2cb81b901990d86504863e81070d8404147898aba1f7227ec3bb08c613f409387892161241612f89051215243624682090446355245fcf0d117e344c10b8cec917f083c1148d548cdf19bc6bc8d810cca360a337c8bf0cde19a46c348bf917e35ea485cabb0cda19cc6ea49058cd619d46e845c38b8608a41138bd28b872f241168c5284ab099412a43838706170c481c90304363b5a481cc470446314a480c22d1b1519165e68bcf04362f2212dc7e704b5170e2e186448f571f9c07343658cb60d921a3c3470f561d0c83644bd852e12f247fc5cb1c2d23f636284f520951f9e06087e6916311e457948778b5e16aa434c87712c621a44bd45fd8bfa318a429cab30653000c54742cd8652073c166469188261a447124753820203fc3a9456b8ad6214c871414380e2050a360c6c1101a409c4584829955620a44fb48ef8aaa154c542487d93ee000c54447db853621f2323c8ef1399101e4fb8a8900062aa215cd1130571046e08d86b7080e28542778f2882931404093814920e912f614a864709791eee35987ba8b5701dc06085990b55067e0d881ab033d101e08d82ff0d6e1f6c2038f5e91cf06c478f48bf8cc635f2322c64518fd020e04188e702e522c640687fd05ae38542f68ffa86cb0d6c1b2467989ee19e2006c541001921ae43588be90e70354458427d9b2209f2373c42f10e5186e780861a82af29540ab46af8dce1aba006c4a5001915fe2bf88368e1b1c347fe48fba0a2378429042559eae0714792825491af0e141c582f90e8523067c08f268e47049c4a4417f810a28f20b0c56302fe05847c446ad8f721d9a036c73d00d90b1e2b182c6877f12ec75583be84df1cbc36582fd04de183475286b51fa20af439186ac904b30f46ba84a91b11204e36588130d622092208c4a9190509be397806c801709bc2b180a30916383c07580b9082205fc08e800a86cb0d94460488b80c2336a41dc00312851fbe4a183d513051e867f9883b0de91e7600f888a80cb17b435380648dbf30e43d08cde860b098418246ad8fde1e72139c6ad04e5159e52f8a43144e29645278a470ace27a2059c47d1b85003e46b89ca8017043c059400582ce001400886de800b059c36f800b000a003c02582ea91f3297c51389e91f4e28322b3c1650acd23ce64686db190d23be4c98003137123b64c5818b134d23ae0a28b7e91d3165483c431381ba0c4a470c93f12b509ce13989eb141d09ce13988e091cf093483748e193b2274a46fc061126d23761c98b8891b716742cf870e86f30b64730837891b327ec0018a8a91af26dc0018990831b) (ReplayFast.packedGroup 6 0xc4ef438b800a204420080c321de2784388836d1e0609cc1b5858b196d0d4629d875082ef1c440bb80b785da02dc06141978b3606ac2d4863d0e3505de00289f1000a05dc1b6818b12e105de002873b1519030e061881112d1030e78481410e6a01dc1768033013203f42ae8e0d102200144bc88790b1625c44c189870272155c71286bf06620d4422d845d021e030c463414180ee0bb4019855d000a161c26e8fb31c150016002879f0f122572002c789099a260c3bc876d0ef6133416c86bf000a05040bb894282830cbc4aa8eef0e0900163bc876d0ef6156c2438077118e0bb446488110c7e29b40cb8005065e3afc4aa40058662065c0198141000a059c28382d91d7e0e2a061c0c312e90e2e4b4895507161c0c39385ed0736226445b47798ef6261a3b6c4871e3a1e2449d475b81fa01da1c5c41f07160ed2371cae70dc6082410b8b408dc72cd41068b58874f1b8c5d34123874e048c72a4757a196206a3a9c059003510e621c8e1d02651cfe54d895c8e670d0c21f4707928a103c4c24705930e260c4a1882112991bf637e8d7a8dff0474087801a8de71bfc38286f317191c1610f8223171d1bfe5d68b9504362eda37ec22919e11bce1148ba48dd7086c68346e384362e42370c21b1a0919163708645044220ca370c64518fe089c62346c78c421b0e2e2863c8d6b043c08e801680ab021c02a801a8d5f008c24d45e580863944869415989aa0562037c5e500dd1a8e6558bd1044e313a33dcc67056231a215ec27105070a0c15e45b18d461c3a201c67b0d0616c2091c40302451a5e1388de88cdf38c42e7863c869f0d3c7f546198a02396a07dc0fb0035180e30c86031ade08246a546038446180a30ccda11a7608346af45af8ba238fa2b5c66f120a19c448544e98d2a1a5c306874689571d1c261449b8b720f5c2ed899a883316e41ed878c86bb39dc25541bb8aea0caa0b8c07706ba0bb2058c1710aea1d0a005c71106562a8479887110976271c49c8575111a02c44c78085031606ec00543bd9d0e379a195c171154e0cac1de8a5913922ac4289897f1eca106449382f713f510662898f6508fa203c3c4855d067a186425d83b1151629dc54a8aa107f612742ab841902da28e4381856a88330e7c654845b0302060c07e80dd08320c221decaa702e20ef4228c1b10356045417f82a2877b1abc1c0435d86ba04e205bc09f016d0cae0b88aa70e8a25fc5568faf11b20c0e73f858909ba0ef417642f787c20bb20b8caa702c311444bf412d86061ccc39f8125022a278c7ee815302620bdc096816d1e0205f42d7853b005618ec326832b0ee607ac14b834a825b0bdc4f181310606054c56b802b02a2394c181815313c604c456b802b025a197c27481711436049428d815103ee006c70281610aa2021c31d815703c634dc0eb8b0b093621a41988b2f04b221443f289810c8223f22d7c0a50b5d1abe56b81150e920ea42ae8e9b1e323efc2a6802b03ed1a462bc86f884570cbc115420795ce1a44104820716311a4659a820f162919e61118c18860305b40b483008caf00cc0bc8e451f2918de5e6822317a518263048bf304122f8a304c221042a348a303ca9f146e2abc86a89f88c07085c693438d8c060e341108223182e306c2548bc6871b2094116838c8c0730ec45782251882369c2548dba8c0305ec75745ef9b5e33f410f8d628bab240c6578c49043e31fa037c62701690026004806e8163002405845c38012195a166c00905990116004804481870024061426f801209ba2d8c009113d16be00488aa839f00240e745ab801221ba2d3c009111d0bae00482ea834300240d041198012046204bc009012d028600480a08b4300243f5459980121f2a162c009058915e60048ec6857b002415e456f80121aba0c3c009030d04d6004813483ef00240fb45358012180a293c0091e75033600480cc89ef002445e447f8012149a09cc009027111ee004882688e3002429a43b780120eda078c00901e10446004811087ef0024304428d80120a321f0c0091edd0f460048fd2868f0024300434380123a9a091c009024509c60048eec84d700243824151801238020a6c00907ed02ee0048e06816b00242d8401b8012006a005c0b50db2002458d816b014605f441780b304d6020447d800b05361d0c1c740b5951e02cc54480b5151602ec5a989f116c62544509833105c2115205dc125136d02d609289b7151e198436c80b30e8602d433088510db22d4c4f88b6312a2284c1a38342816b198438340b38f1202cc547856908f61b8c3c480b3150a13dc24e845116a639e409280b515060eec4f88a8d136e1afc2388150816b11f47b284d9016a15a423d86e30f1202cc54284f7093a11445a9855d1cf215d409289f1001e2a3409385ef0d7e02ec7cb86e10faa211c3bf8271145e0f440a68f0084e31e24059847d1eca136405a8e7916a615d4092800f151a02ec22886e3101e278437e8ff505ea366c33982711ab502ee004890705ae284c30c891f017502ce23d845116a61b8c407878913c21bf42ba862f08d611fc1cf848d0fb20f842f786790776000c31d80b313e50f86228847b0c5e11fc24687d9073e11ac371880f0f12278473c86fd024a15bc4e683e1153211f431d8dc287c30e7c27b846b0c5e0c241f0814505ea32722b7c62f091a))) (q (ReplayFast.packedGroup 6 0x2d7413284b480ab2b545648ad100aa2b02085c2b114390236009862d007a127c41b85d70356128c25284e109aa1b8c01c8ac5084e022c59e801b027a050c30781d900de14540c78b4280ab0ac436d8a1c807300e42678b34807308841168b408027004c2a385370305004e0d48039011a06ac26f84d50026042c37190570116015406a80db0b5a07641f9410b89be1354085401389be1354009810b83ca078c1f94013811a137c26a810b07e60fb406d90570025042e04681ab09be13540f584450c1e07641f790ad021609620acc15916b22cd42208b5b0cce2722046c08d0353151c29b8180811b0a6c01c80550902120c0d585430a6e1354046843b013a1bfc0fd81a9049e07ac0ec86110b5a096c124838484b71d345b88b5d04462d1a127c4d50a8614dc046843b035602744a086fe83f7135437181a983ca2502046c29505360a8402a81ab0946137c26a842b011a0fcc1fb85f10c4204b60368ae6811b0154215848303c6134c036c06d159a0824562406d842a082c59a405589be13541f781eb07d9009631d826d0049014e096821c804b014c3228e3b0b56014c8288025054205f2012c63b0b56014c82885c1106e01b412d84c3004a1a24341867d035207ec11080551a8202346a241fb804a34ac696808d1a6106a60128215041601546b4808d1ac905560aa821504163592036c5ab00a6414415d806d0cc2043c14d8039052a1ae42e8824f0ab606a434e82a5071e1a24341867d0c7a083c0fd86150b6e176c3ff887501021eaa15dc05302f90a9636d84c30d06083a12dc7590416088469e424f8c1230120fdc1fb17d9083e5f48557181907ee5ff8209182106ce2d4863c825b2b1410d8abc811b103422e40559a7e22d46b1405385ea18ec13282cf011a115409786890cfa1a0c132805500a604b4068824e825b03a40eb8258811b099400940558b9a023431d863d0c3e187402a803302f205ec7ba8b2907fe1cf40968f95071e139c2e986fa80ab173431e861d0c4216a431d81b3127a127c2b081fb04ca01ac3418689006a06042a0816b02d23e540c3865500aa07e20fdc12f0c7506ce1a9863a825b13542708ca280d709943b99051036604b42c980a3036604b4035877304ca014c341873707ca416c8288593085e10c42d1859f0b3a081c164870f0cae12e405283d109b2136c0e6c1cd0bd506ce3b9806b0e7a014c2e68265040e414416486bb0ade1a7c21880a30cae0bd45ba412d84ca1dcc0358053040e0b2409685cd036618f42b08e30836704840d9412d84ca1dcc0358053040e4144164853d0a9a04b432b801303671734318838b05ea0a8a096c53d04ca4144096819702f205a408881b305c235aa0d9c26520a2027c3b9805307ca186c1bf825a825b0994051905080d709948288773118a0994828877300a618ec2178f850c3a12b435783e5040e0b2432b806b025a38dc2ac8e5509721d0c6f884db0e5a0dfc0fd412d8ee6014c13290511f0a187410382c90d5e195c31d82f9014a0e141a6861a80d70994828863b085606cc21786af07ca143c71b812d0dda339c33a8669041d014e13282f50ee6414403586af00a6081c1648385055a195c2a6871f05823d6418c82a4841f0aec1078d6885831abc400420f841e33da035c73700a60994103905105921dcc17a8385055a0a940bd81790cae38c418c85b080a70994828820705921dcc059806b0e6e1a2439e868305ea028c0468593013604941c282ad02f605e4337805280d7099482888c50ee5014e4738e690dfe0a94160806b01d20fc428e805280d701ac28e805085830b0c36b405380a6015c27882c10dad1abe218863a879319a435740b38e7202ca065c3c90196114a37bc5630fae421c0b58de08d7f31bc655820f189d1a4601c803502f908a66278cc9045232aa2d6c4e309be12943a9421789b2137402c4213842616b410b822919c916b66a9820f1a1900b60be87d7005a05422d5c26d0c75162e09c80768adf0234431455b97ca2fd41048c068aaf08245fd452b842e3072294c4311e01149e015803302a513366b68901180512fe19d837d0f821f1c7498eab209a3a4224dccb519b608a462a42eb817a0baa243c5551e7911fe2d6873288bb19a424d441991ce1a4212ac34d04a9073e2b081ce8803008c20c430988ba0c221d7c359121d01560d6805480df06bc037410b806a21ca039c07300ce05440c081830216149a1c5c1b10d4202d21c0c1ab006a10bc37380a703fa142c31d82a9078e13942b085d10c7a187c24f861d02a2153a0e7ca07097d05de0d681ce82831b942b740b7875e20dc7ef8520801f003c2ae8ee71dc205040028575016e25c44a189690006049c282898306ca1dac4ba894d077605dc2958529068905de2b486c50fee1ca205bcee1070224ea032c6cf09760b9c4bc86f700ca1bea007c38b0e76003c05b87ef02ed0e6e4a1800313050e2e002838b0b3606ac0d785a90c7a1dca1c5c55d001e421c04d816d030216ac2498276816f3ab4061400f8e2202dc200838b02ee121c1cd86bf0aea05dc0018005092618fc40789e10aba1cec3de885510ae37f43fe800f115a27bc4fa885d220e38942f680fd030211fc19788b2890f001420084930c7e203c4f081770e7628ec53d8aa3073e0cbc654440182ee100439d8982880315d441d439b8aea) (q (ReplayFast.packedGroup 6 0x1e441aa8dff1e4a028c1b686bb06c21d0c330893b04c624dc3d282230eaa32646588c5b096e32420edc0f902f205ec0278001011606bc13286ff03fe38746f08eb10baa070c14d854f070a09240ed41ff84ca0d2477141c3960e088c57a404f800203e4132804f009617520dec5d500bf1ddc2948024809f000407c826505ea012c0f5808b06da0e147858627018a075c027822319a231841248787184d013e04583851e16075c0f5804b0c4e03141b68cad18b609243c38c22809708ec771400181f209943d88025009e10bc2158409000231fc3908c491956324465482f5070a32640258b8103d6075c6568c5b0b720f5c33a85df05621d5c2f9404b9956008c1ec804b18b6010c15881bc8097076465683c904a232c2000c2650f62009420480f9085610bc027873105ea0e14000820918de31b40258b7d07b2017c62b81d918e20f241288c7480bf008c021867b00be1d8c3b287970f9e070c2c683a0809707ac0eb8c7118ae16e41eb86750bbe19ec2f9881b103a1e5c3e788890385000613287b101f20094204842b085e320c642804b0cc21a0c33e8c87191616e41eb85db08ba0f242f9800116fe206c0eb879703823162025c26515d61ec407c82f518fa2bb42e8803503560b040ff81eb03ae3164147804b18410a3e13287b1009e31ec1588c870bbe009407c842b190a10bc64183d70b7231941b685bd1c3619a43cc8c8b0f720f9447982da83ff099407c87b1004a10ac64282f518fa013c2178c8318f60e142048b7f07b207fc0ec8c590562010c01181bd9ca206f20ffcb7f190e07e41e48251191503e613280f9034f069c0ff8221042a31920ffc1ff18fd069e0d38bcc81f3099407a86f7004903d607a8caf191208845e940f581ea08b431b40f598fe08945e7409d82a2027437f40f3906e3ce4714404f80d603d407c81b101e6022417a8265070a05b401a801b05c20d340e3828f108a1a0c33e804f03f10a4e341867d2036166207ac06b01e600942188295030103ce035829502f901ae13280f300d64144290862105c200942e68f8507161cf407a855f05310a2607c831f060244bc147406b84ca03cc03585d50d42099401285cd08620b8411d81811d123dd2079c06b06120b5c012856304ca1ddc144829301e50c2616b82e10fae009217cc77706423912079c385062e0d3407942e18a9a15042a3853d063e09e2149c2931e0206040da85a506010b5e1c182d685bb1c2475842d784ca1c6c16b831707090b5e132871b0a4206d42d2912f01e5007e00f878c859f0bc421e42cb84d21a52161c04307c50aee15d8c1d0446305215dc225044236f2152c269046a1edc3a6428392361b72136c5cd04e215c47c2827906be0a0a12dc5cd0eee0f9434b424f995232c45c08cad18fe220c611422b81fa0c22025c04b02a1089e130895c843b06ac0d7871a83ef07dc1d48005201d07de2ae81151d162b5c17f8f190a3e153429381f683f717bc37e82230436343204ec09d0fad074e0228477003506b60be81811ee605420bbc35f0fa10296052809d02ed06a639d80c3000a15d449d88e1001e1c1c547418f8e7e20e20c2d0f91c5d05760d782030d2d05660d68e8509ed04f619788d08273058c16e833f02b9014e029821d0442089c58a40b1816204f409c88790b4104e609c85751286261c19a800f1452217c195413d827204f44a689431f4e261a09ec0b110f20bf41db40b1927602c409e82d3221d04f64a1813985da01dc43c8138816302c44a6410b8b160bb2058cedb128624ec046c32f1136260a036c2610455015625d85028073012c00d4015828a2702009c039002a004c24f83eb053a175c25182a101620a5c30781e500da01bc0ac8055011a2d0202ac223031d005601c8013007a127c41b81ab0542005201cc03903d2004c01e8039093e20dc0d5829b002900e601c813d0072127c00985470a6e0a5423a80548163137c24f84d5002615fc03685ff09410156252803900aa0a04009803d09c2138c26480b10cbe392c1248f9c81630794371405580720a542718013093e06141f58e0307ce1294251828f0bae138472381d90c1e17fc0f2810b00aa01b4250831700de3fac0ac851901620dd452c40b181620e1a036c49f15ce1b8c0fe806c80ab2c7c21989cb132a0eac159805506922ce2085c10b1665061601c813d852a004c01e849f106e06ac00a410b969e127c11181a903fa2d4200ac547094a14dc26a8185002a109c0a1801a80ab283416b89a88073042c12f8013007a127c41b81ab094a138426a80550dc600e40c78223169e2d2c566842701162d5c00d8673027a050c30781d914360ac4590405580261384723810b04be127c41b85d709be138c26a81fd084a01b457384a10bfe0fd40eb82cb0bd606a402a8e3e83532d3c1108aca80ab19f427f8054831f004c12f803d093e20dc2eb81ab0946129427084d516a22d34371803915a6109c045801b027a050c30781d900de2c8c28c84d68217004c24f84df09c2138c26a818f1c8e06a42bf85f103a62d445a684f90596042c59141a98026063c1e7849f168a2ccc5988b410d3a07f40368ae7094217642ff8b3f0db616dc2fa87a70d55063e0c78b4f166608b42f881e308be2b2a0c7c49f002620dc26f84e109c61354723808d0be2078c0e9845f07ea0b2c2408055045a) (ReplayFast.packedGroup 6 0x3fc100809f05990a0614082bb14e6059c7a68331030a3a2c51685510fa50aee15d89b50e060cdc41a42bb830a28b215bceef056e3cdc53e42b794e60adc15d8a1113de2d8c4da42bb9d5a25a215bc23b08a20d1c4b5823b1e3612ec4bc8de710123864749894b1dd627ba0c2c6d9030a25a2140c08513dd061653d8ead0002062c4f740ff85020b9c1ac80ff0bba061410086fe856b1df43c542b38e9232d2039c0731be50ac6000874d19690aae000818a85330b4c25f412b8256140416990f2852732342088c32851f1a0c342827a8513358c5d283d91ac10a1615586ef054507361e581cc84f736ac5dd83d91b6506860b381a081f7054407d426d85ee3d9a132c0011419098e04d86fe816f02dc7da859520b606d20d9c59b036505fe19a833d02fe098c042833d1309098e000833d0672062c7778a1e84b707e40e38150848f00044d48a5313d20594391421390d6084a00ec01d025f0adc09784471a0504be0978860806700cc29042258dea1bec3668342840f106c70e821883bf11c42fe857908fd06a61108225195d068e3bb83131bc100061328000832334e41068d5880030004708418780522eb2097c223050901962f1862100ca1b0a00ecbdf0bc61ddc31081af01160194316812f048a091c0e3863d0b6617342e785c50dfe0aac156828703be006c00e818710e230bc5dd8db91b7e21fc6b641878d32061c6bb8baf21fe33e40c883db0345061e10d8d09172e344468a8883185504be3bb8621035e022c0d4812f00d2061c31e86ff050e07462e682aa83531884449812f8ae618f2032cbdf0bc61ddc218842b084218cc31885e3035e2c7403240c385c20be2032d08b02da13da027c66100ca013c097406583ee019439a81a880cb019473280c3000a15d41cd897080cb157477381f71276030c002857512ba003c4b5897303a2081c1b2851312f225dc1cf806505fa253c3d082d31b39081e2ba80050186257400784bb03a107d6135874683a326141948944838300043a2415986e605620dfc697040905661598498815b0acc2ef81be80d738ec0028e3880a73cdc87640478bbe011c15a827b038100ce150803300a600045ef4053854200cc82886210b9a18f42b18f8517be014c55f808100d61cbc372815904021ac42cc81d10dfd01ae31085cd0c7a158c7c280051eea1d1c34f826c806700cc150806b0c763e14164820708421874300403380660a8403585e280670a8403582c9040e07d401980ac83eb18740a0c61f0c0102b6150806b040e0b2434185cd0c7a108405686010d3e3dd2056c6ef0c021a7c0fa80b480671a2401985a30b2602b40a08262815b167c2e68f7480d706bc31085cd02aa18f42158421086201ac12d8005036a00cc0bc80a300021d1c056814104c613dc86b895c84c7167c0e8809c80d701ac2cf864f0bee3dd2035c08b0542169c03541d183a20a4a12acc3311d631f2128ccb319b2088c64642438b8e169c1c583268477114400c420f8e7a1cbc47c873b0e5e20a4397820f13fa28fc510846509762a92107c20f109e0efc42d420f847612ec107423b89ea154c7398edd1401083e50b8fa7146507fe17f834a83b7214c4fe41cf84d217520e1ccb5038635541168bf0838708542954135978237246eb84011a4100e609a8b72805700ac0438038837b19cc6474197832e37646eb86671b09065e6ee8d8b0cc619c46c641618b3616a431a821c82b308144a38e1d1c9905562e68e26824b10fc05a41058576133207cc1af032d032e4d489e9141a294c5b18a5e816731841118c5880d71e3c3008ae115d6086c57a405f83862baa027c74102c1012e1108b7a8053088c1168b76804b0554107400184ca017c1c28001004a152470e8e2f052201aa012c265009e2bb40008aeb01f2022c025817b02f2017c1c28033035e153c758862905ba0a6c2ea8c47004a10bc21584091906321437f810f019602cc08286830c66321c0ac83d700523162082c26502c2235a059caeb15da198475984ad1c121da4643405f809609940278aeb15da03e4000808b1e1618a4315860080970994771826501f2000402f804b006a013c619808b06fe3c2c2ca85a50c2a189c64580b30cc21cf412482431842316486380470f2a1f3c08281cb0d1e3212082cc590cc231f46448c870d2a16d40fc80db0d0e19344798409084e1aec64184a7074902ce07c805f0002022c785862704ca013c0258c89016607ac0eb8c87018a31642da816104ca013c000835504921d0c61086d9020902ce00080f904ca013c1bf8c7d0096322461988eb1bfe1e14051893a80bf099407c81bd0001013e02780f9000209940ed805f0baa07fc82b82f5070a0d8c07c82650002076c02f85d5011607fc17a83851e16167482b81250166013c0d7845b01aa0f84128826304aa090c1aa81f9110a1a3c0e789c9047624dc37682230ff61f92131c26501f2000402781db00be07fc2ea82f504a2415c06a803501160e1478585950c4e16940928f01062e42340f782a70d521cf437689c9049e088c49b42518baa022c1c28f0b0c4e031444281d904a2335c6618b89126e31848698023058509461118667196108ee2be89c9154e286c30386c117b107fe13280f90002076c02f808b0ac6060478082050b4a0a242ea80350b2a0bd4153804f035e0f440e381f90dda)))) (q (q (ReplayFast.packedGroup 6 0x320202ac2ef06ce0a8c4a1893b00aa0cd4416405586ce02c4151894312fa29144aa90e31c32202402a808c8163399405842e18786001a058c04f10f202c44bf410b92860f4c4be40b185c2042c0fb82a312860b9c058895485cf07dc49d89831bea0c1c3f082a285c3260c0fb893b05460da44a186d306be255215fc511000d04ce69e8d3f07b20f5c5ce8d4103d61a0c38d80d90265014e15f86948003000402941f5800207d2152c0010549032e00080ca844f000411341f7800207da16dc00109d10b5e000834e859b000418a42cb8002159a164c00111d909ce0008272858b000443242c3800220aa160c001107d0aee00086d4856f00042dd42b38002103a154c00111c50a8e000895c8517000452842858002269213cc0010e9909c60008a4684d7000452c425b8002294a10cc001149d07c60008a5c83cf000452141cf8002268a0dfc001135106c600089aa832b00043a3418f80021d220a6c0010e95047e0008a5e816b00044f4408980020daa02cc001144d01460f581f1055a18340f881eb1c260a8a01ec14d0a7a151c2a0854d04d200f4217805101124142028c03d0c62173c212805900a2183428681950af20b1433e86b7068638a41e28e4303ae17aa028c001007a10bc1348051029a15342a085470a7a0014255808982da09e201ec00104d201440a6800501121f0c29084830bae00f41da84bb0e8e0412044c001029a0224213826900a200140b687b11e4a13a2049cb4917a901660d581af00b2024c00081ab035e06c4028814d0a9a152c2a08547000a04cc45f87470c020a12049c42f0d164272028c26900a2016610e842f010101460288631039e000402886490c62053402c87110cc200f42058151007e071c39f8caf1962229462d405982da0532028c0510c66175c0e74051829a024c02884c3085e047a028c653000205340498051085e1c6c0448427006e09c42a686950f7e07ac0ec85fb1c5202d43dd86b31c3e0a2c25e801b09b2137402c87e7031d024e0498653037d0146138814d04324144201867d007a079c12d9051007a15042a3815100e201440be84b11c51079e212814d0a7a0a6c0f381d505220a7474b85990ec209ac75b8e2884eb082c5ce413d800204f4471426b8ec2390a0a6c14d0fad08e634180648393000413a821d0a7e15140e482bb043a17ec2d382c2839309d410e860d05fa1a5431184190d6e0d0c7bd85e905510536159842f084e10b400282b70356175c0e48239058205341358269000214fc2a284e90c46251c1628747023d0b1630682fd08310b0632785fb084e10bc16542398002022c16e85a704d2193c27441c9856e175c0d582b30582022c75885a70e1617ec0e482390ec10b0615b850d0bae06ac159842f000a09a416082c3800217ec0fa811e8583000413482b70a1a175c0d582b3085e109c00282bb8d361a5432781f4856f10bc0e742b3885e0acc0e7849f002638a2159c41f085a153c010c00100410a06724800684db0a74433423d87e2001a112c00104e60dac301419b99aa333c1eb8cc4832b0bf4112418b9caa001a0c2cfe9000d02fe23686772146121a041c8710d1222ea00cc21921564142003c19b003227bc0038a77010625a2052c451068d020e0418a2d0002029405f816505820cd4539819b031629ec4da84bb032a29bc80a8a10817f00040c580bf08a223c205fc0010316066c1a38a7a814b066c48e804e8107020c05f800714ed020e11e8001030a001c0528a79010627b4732818b14e908f60c2800712c90616425819a817f061405f4019900625a2003c9690032001c4f740199006066a003c01914220b0400383d3047a09b44d9841712cd09b64b4823b136a08f6160800706720636130812a800f066c5398e65000e0b040c4818d05a608f4539819b1cca0b04136910f145509b600082c103160de41978952847b29cc0cd8e65000e06240c682c103360c1c732833904c20df43058a7a831b29cc0c6893a803300640cdc0a514f9065e19a861880330b0400c8e6514f6065c2248968832f0d9c4f7401980320d9c4f78969032b00041608a73031629ec5228a2d1cd6386440484bb1bce29ba00cc9b512d200041b389ef031623d400c8a7a831b1e2432540a5831a0b04052800f050202fe15b8a7a814b23d4160818d14ee02fc539828114f6416c53784f512d200644da80a51422098414c40a591ea0b0405f828114f602940c640bf80021c442ae85bb017e29ec4b4800111ea062c17b89ee817f0b040c6816d1f6229dc2898969017e1e24462826114ce18bc644418d80021c4416082bb056615b42ae81f70b7606343a2858709aa1374136816705da0c0c705819b047a125c22781951eb2236c3098e33032e097c53d8a2d0e3a26d20cbc0010e221d140cb8a76847b021c0b3842b0b2208f408f426d856609b43c4896884db0634159857514f627bc0018a66831b28b415982bb04da0634508426d91ea3e9c4f7826d12d1063600081f7136a29dc1608261065e063436489ee85670b04159832f14590ace00082bb0e220aca15dc2c304d20aea161c2c1001e0a0453d42bb80021c4416082bb1e362c2417f836b09a10aee25d8a6f145a0b040078a730aa626c486a89ef11823b4c50840ff86b20c8c052c0ff05760b9c42680a505890b060008a4085771b3c1ac8ea305ce) (q (ReplayFast.packedGroup 6 0x41643b780070b1e0f6c62d81d91959005611180ef106e0944062829102a60052077cc37044630d2013c0c519862e246688c950746009a062c2231952041c64840b3906e320c61980b305220a7463d810704a102ce6448b7f186631fc41b815304aa31f43c289c105260a5c63d879d01da41643b780070b1e232c0ec80b2803f00fc0c0817d0d22022c2b180a70ac220dc2ae85391e4a081476780ef190631fc6198c89003e09543c281bf20b20cbc346401f9912320c2df8b7f03d207544658c87018a007c62c40ef9d9e05f4046883701de07a40ea82fd018a03ec13c82b1044604d207dd059072a001c063824f01e7088c46e40ef81ee03bc65781bf06ea3282077c2230f0a32d400a893d144a083a01fc691043a0544064803f01de05f40f08277000100fe01f80ef82f203d201fc16b02da03240f48691043a05440e3803f1e4a03bc12a8c59190630cc5bf8c8b2186008c3ca87710206042463d8297052503be06481e91d9e059c07780070c1e184407980f7926e088c07b40f393920984164800081df05f40b5816d040a165406481e90d223b3c10e8151038e16742a581691e4a074c0b3854d01de1c4407989370002028c3f38277042e279c07d89c904c20b2a07dc60d0d1e14bc16440f3843a1a442a5854d02d205b40a8816b1e4a074c10285950b3a3b3c06481e901de1c44111800103d208743488151038e05a40b587e7042e097445089e7058611ec1368015993230d45c087fb002903be0be80f30446000407780f7993230d40a28b8081e705f449b800101df0f3c0e380a30fce09dc45080ef1392125430982611cca06c2077c68f0e4a273a064c16b0d2205b41028595043a05440e3861502d23c9401f80c903f20a6c14e817d0002028c3f38781042e09744a082c3000e1c4407788cb044633441c98bbf173619ac2f040ef995e03bc07985e10cce198c6b240f3977236a41ed8db681df2e6468d83db1a3903261718ede818f031c12487b0818f028c0d580b9022220dc04f87e702d2034406a808d0136031c26e84ed09de11ec07780f71eca0fbc0c08f070a760324079824d088609cc16d886b031e3702079c2570c060894329886b02722cba064c253048a1cb411240c7818e09143d840c7814606ac05c809f01a2026c06480fb0522054c26887b1037e093449b80c704a903260d580b904c5031e15d82230cc232c462d87a3170102fe1f888bb000d02c6356805c811b026c04f82eb035e06ac046872a814b1244003408d82ce39a40d781ab0146027c0cc80d901ba034c08984dd09da067487a8269047e3ad422b821280ff18fc079407187b6001a036cf19021a04c400d405580e2001a027c583031d000602a800105fa260a000c06d0002261c151807f12fa013c4bf808d129a3b6c1828942811b0a8c000898700fe25f4027897f00da098440f407f80da141c36c805505a200044c382a30aea065403f894d06760a641ab84c504be0ef474385ed0d4e25e47b685610242116c33a817d0a661a6c4bf407f85c60152036c055054624ec0fb807f130601b408582e5129901fe49d81f712fa0154179807f129901b6151805505a200044c38f4d066207dc4be811712f2379c40a87c906fa097c4048e9309ea154c36c8357098a1f4c1f481950bda1a9c4aa86410cd6045456b86df1d3a25fc01b88070d25015602a893b03ee01b202ac00100aa02340e0898305460b64652408d809e01b603680551306000415182cd1da60b544a6406d80aa0004151806d009e09a40ca852e80db250c02a89830002261c151806d12aa029449d88210119029615181f702160236777894c80db00044c382a300da25fa02ac055011a0294151897f0002261c4aa806d128502960008987054602344aa86c9129a3c9c42b885b0efa3aac25d8f1b12f224ec6f382d3025213ec4be875b0295023607f894d00aa25fc0008987054612ec4bc808d12fa154c27a8edd12863c6c49d822705310236000898710f207dc49d808d1f2605c44a1408d85460b4c000898706761f04789405580aa25343648001130e013c4be84bb12f201544a6894321aa03fc4aa407f8002261c49d808d00fe25e427a8edd1182250c72c8954811b046c49d407f8002261c29285230aa60d144bc81171285015600089870d8a0a8c19d804f12fa19842b484bb12f212742a984f51bce3b74404880d12861ebc749877d1e363a4438c893b0e020b4c0948ed5029e13043fb81010bca0eec2264001816225f4046893b0a0202944a1807f12ea00046f38f6d019225e423189710242062a000c2a3011a24ec02a8001129a255419982d3102a1f2477d4001814a250c03f897501620da40b3897d011a24ec2808055129a21e41518173040200044bf82d708ce0984320824d1eda02fc0d0880d12e21df422582c680031c2405880a512860da40b987b3054a059c386807f12ea25f4046893b00aa2534329872f00021fc44c186d1018e0914091880d0efa372c02d81188247140443c8bd91bce032422d846312f225c40918006814b023449d8055129a02c44be82a307a60ce44c180a512aa3cdc0c6897e814b01544a682a312760b4c88782a2811b01544a680b112fa0a8c79089430216260c046895508ca132a046c055129a0a8c0588f210216260c052897f0d96250c19c87091ce205dc1af8261054a) (ReplayFast.packedGroup 6 0x2c1ac90d5147103964fd8aa7018a27240728a1b16c62ac2072c4bb15422a9c06289c901fe09ac6f388091c3239ac51c40dd8cc209e206bc611000d01e603c80008193120400340c785560002062c23b000102fe2328dee816f0394000403f804200fa048c201016e006a00bc6210122005c1248713040902f619683d707ba2e7a05dcd511a9e0f645d1403987e2001c05d80bd00722ea205ec3d707ba2e9a05dc3f10176001a053c3f1000e003405e80a7017e0f645d5821b172502fe3758d72817b0fc4003800d017a02fc1ee86e1007102fe1d3800c817b0f5c1ed8b84817735e45d583d91ae500a6014800c816f008425281750c4a1c4a059c21b189902c6628821b190d029e685821b1af102861eb8c82812f313c10d8c84811f0cbc006408d811a023c0d48d6080970e5c0d48679181900a60c380290095023e04681a9045a35d2046cbf9182e088c604407187e201c2041ce4f06b60ebc13c40338aea0b1400786468033200c04683fd027602f45aa83df09da00cc041801908b100ce05e83df02ce02347d8817d07fa04ec1348081012e00cc3da8195003a38ec0824033854200ca00cc24b0cb2090400c408396aa02f40b3808d1f6204ec0c78083046218ec0e1408382ce02347d8813b167501be1a18579024901966648ccb0cce3212031cccf037a336a029d09b1969012601e87cc8087164c0d9863d0c4202ea01ccd7107b635e201bc0dd0001003600082670019009606b8000803f001c24780008027022c062400d8026003400f81fd093e1b9c21780370c7603e401280390c1e077201cc00d0026007c08086e6804b173c0f784e5078e0544337402387e6001a00fc013001a000446280010026007c02440138002004c012800d014600e471680bf004632d2009c025002632d440780431e7e0f0c79a814c8087009400680650ba9004e0128013007a010c13d8049a0b2001a021c025002600f405f905900c5004e01280431ec2004c38d8025049a03a2009c043004a087400680350026416441b85d70092142c30780210d2a050c407809b03de05440ad81c90a9d010e0128007007238b4029827a8073001c00686f303f600e41ee81a50731009600680250922122c021871b003a02dc0294043804a122c2488e2d00a632d2012c00d008632d40128af50f62175400a80c9031e01760bd82950505010e021848f000e003405181030ba9010e65a8025801a1a3c0f085d50046123c01240398de632bc05382888047003402980631702035410e81e9006a0764011809b082e16b44e48c99195e00340f48c7f041a00842e5821d028a03bc635829502f205ec141803f0406077c0e0402398fe172c00681e900a632bc33380230322365c04588ff00de3c9437686e9087d008e6578667041a172c00680531702008c0a28cb101de31ac47f806f0c4e0a84374843f0369008e657866704c208340ec8053170200e469e8d451a2e008c47f804300ba1b641744039995e199c130800d03b2014c0318b8101aa00e404581b51e4a23a468f8da90db2010c01180b105bd00e604585cb006a07a410e82030072077c1604063970232bc0038289043e018c04181fa80c700340038caf05120834050808b00a608740f485cb00c6023c05940638b9600340f48007195e0a2410680a100a6087404d8063011f23fc31381df1e49018e02981d9000e32bc0478aa700c6368c6d488a71a35028669e83d91a7d023e00680e90a62031a032c0c701d1014e3308007195e014c347867f0512087c10681331702018c6d18da919f6185c0f481d91b2a346c0ac81cb1b3e0924616406387b232aa029c00d017e0354340824e801b003407a40258c2209e2006c05320a203ac0478237011e001c029800d004a018c03283db0141023e0758001090a124431d400d81d600343428001090a18ea006c0eb0d0a014c828812d0d4a0004040863b05f63acc2568389085211cc7188cb503b21ba4378800d04b2023c1bb8691003503ae0758000814309d45bc40659812082c69e405380ca014c05080bf0b9e389a050c0531c720194000805301423dfc15840a1891218ea029c0650002014c0508491020e001c00e8e2d003d0286072824d0d31014e03280010d1202fc01e805280cb18847598065000e0004310810901ca02446f080b901021b1c0508249007a10dc2fc853501ee090c21f41098b8a1a14242863880cb18840008065110e0392032c109079e1884759803d0d0638b403241098b8a1884084801f0c710426084800101721ad442441098c42221a083c4250d0a1a24083403f811600fc2c84107890621c400341039c5a2e0465683db1951018e5d280631ac90406248800080a7039402985cf0a1103ee14e87da81cf039c00040ed821e047407640f789b613ac76c40ed8fce0002070c0e10001031616e818e816702cc33986651ad102ce6b186671b61029e0fd821f01070f6467d406387b63582013ccab19520f5c656401f851e020a00ac17d0d22022c01f81810ac6029c2b08837003e0c1c05980ef002a330c03182510952009c18b829109a2054c07b8284804f03bc41b82a703d2009a031cb89106e330c0118caf01de0a7414b815301ee328464a810306ea1dd414281cf0ece0e7c0314015816603bc41b822319522e040118015053a0a5c0a980f7193232443c2810301da))) (q (q (ReplayFast.packedGroup 6 0x1a740234023999208a40f28cc70cc604a2010c0051909005e1268022800b001401080170e5619142ea8621085e01040134017804200140d58045002e069c01a8431085e0324017800d047a082406b80bf04f231e2017c0550139005e0d58e39017e00f411e8055005e01940738049002d0196218842101161ddc048801b021e0f02022c0050f620114126807d01d10116022802300b302fc0054021800a03e4032802101ea1ec4045807d01d202e400a4021800a019402c8e3b0042069c05f807d01d20294043838080cb1cac2ea86210c7618f405f85cf004f01f40534005800a0164013872b0baa188431d863d0c0a0192013c00500b2009c07a8067006a018e0dc83b2804f001402c8e3b0ba2069c01a83b300c60824013406398da0f5c1ec8c7103d62df202cccab012e088c1048cc91c7631ba002c005160232ac57f80970446082411081ab199231bc5e885d10c4238e43bb806b006a10c4210831b01fe333c0ca86830cfa15e403781cd0139001602c81ab000a03d43d8808b00ce00f403f85d7001601140318f2504f2204c0c7406780ce088c013c02703d60032033c3cd198607ac1ec8b88800b016401080050dee069a010c5d10016389c2d7866d1962082463a400580b20084210842f08621744330800500ce009c0cd82090cfa01b46368afb19821ddc0ae83dd063606545c18cb703ae0bf41b88c5d015a3272036c42108620f5c1ec8b87160631c40eb87770636034412e406783d61a0c5c583d91989016639586450baa1884217804100b101962e780598162009c1eb80b2808b01942c08c8b0ce6335a020c2391d65008e2b586950015007e08c84bb0082007c01680750146008c02280df034e068c07a40458146158c21c81230146158c1fe8434805b01a405181ab0059007e02080a30ac6046417e84bb003e28d4011801900ce0164036891f11a2277c519855301c206dc0dc80ef0212011451884fd015202dc51281c501ee002c0fc843b04c217b43e240e1803e0164036810920e10106070809f0136046417e8041022603f428f8117026a01a400d891f140104d608c84bb0046038404f80e50bce2e0a08bc1190976008c070809f01ca0bf403381450bce3272089c01f146a019c0118505023212ec477857b101637f45198e25145d038600f8a3500ce008c2828119097623bc2bd880b1bfa202470c817d01fa044c15c814900b6016407082690016058c519848d145d038607080a906de2a72089c01913ba38944ed401f82321d3c7b38117003e01d403480db01be3ec40b081508047008c51a804f8aba044a011c5750232035c03e8073097601640368897050228cc353835d073a008c05284ed009d0476512800a8083016408e81190e9e010208ec059023a019a08cca3b00b2021408c41338a5a002a064c2bf01921612091c5cf01dd00c601880e482270afc09140d585ca1722033c067133d009617080c708ad007e02c84bb0aba144c3a781130b0a0094519801f022e04cc06a8a308267045c00580e119de09840b18c8881ab00dc0b1817d045628ba012c55d0a26161401280d5010203b607080ed02f902e605c86fe8227157428981110b0901160898045016d0296052823c825b029400540898e9e002a033c1f715ae026c04f80a3025a019c06c80f90036247c044412d83ee205c044c05900db2804020ca350112010456b809b013e04f408c83d300da28ea020ca350aca046419c812d0976267c46988cf14660b4c2808011061601046f3412d946a0f4c51d40898032277c044812d146a30040c9899c811304b4044813f001104b625d8089803204b451982d505a60b4451a855309ea04cc04483391bce202c6fe819f026a002c09c811500f2054a09cc26f133904d651a826106f50226157808904e6329a099c989026301e4767412d946a006451984f5206e277a095c27d001504a6134800a824b0b8422b411d85a6002c08c8339023a157409280fd0302057c3ae41258aba049415a8f16824b13cc2828123803e161208eca350016046e28082d302520984081811906660cbc1d6805b0019046600c89de800f035c03982e1000d002e00c800b04d5038e1708452813b02741e8400181c60002074c0e90001031e0638000814b0294000407d80fa000208bc4890001044e2398000822311f400040a38146000206ac0d50001034e06980008217124c00040df81be000206cc0d90001036e06d800080eb01d400040c181820002034c06900010426133800081a3034400040b98172000204fc09f0001026e04d800080cf019c000401980320002083c231054902c60588cac812f025c6554093812632d2081c3390255027608e809c820315840d640ff86460af207bc41d040d03be1e783b481cb0f3c1d8400787ea001a063c479000d02fe307800680fb01f400340838a16001a039c517000d002e05f8a1b13f6031c000800b124e2ab47328aa70106158c4178073147227247358e19101212ec499408393f6002c0638aad1cca2a9c05f8a1b00022a2c11d89c9222a202470c8e6b010628e205fc9fb0016031c05f8e65155902fe4fd80c70672002c5538927155a03944e480110256016c12f80bf0b8628e205fc0bf13f503964fd80c7018a2ab2005c1bb001500260048000801703940c78aa704d62ab44fd8ab1204a05fc4af8a1b197a) (ReplayFast.packedGroup 6 0x1040cb8109013900460088197012a116c02080310046006c02840118072021c011810300220f4c12f805b0162007200bc08d002e012c019800901aa012200bc4a70102005c00f8091001d005e040808d003e15d4007802700460cf400b4081811a007c05380330102008a053c553066a05943c18062811b007c01983d3018a007203fc07f0172041c04640a5806e0184076849a812f1be437a86cb004d01de0638184801b01842ea4003853e029c05280770aea029c14e80610baa07b404b800d065e000a052c03f053a0a7c052817d006e0002053c29d0dde018424d40a580c204ba051c6cb016500a60fb8032800b00a4002402d800a00b405f4095817a0012009c0130009024e0b78004812300b43ee408f890e0012044c48d0009021601684068107001401680ac80f7104c0024079805a02aa03ac793000901c6764800480df028c002406d805a20da035c02d012901a61a0800480cf20f400240638fe60012030c02d1342001202ec57700090166420800480af098400240558c860012029c62f000901460168a82809700b45424049805a22e2023c461000901162358004808711b4002404188de001201fc0dd000900f601681e6807300b44834033805a26da018c467000900be0308004804f014c0024023805a284a00fc02d13e100760168a8c8037197438a85490309005e0258cbc801f00b4547400b822a0bfc156803d03d6054a002c02d0032002c0028575008602242c4800f00e2076a002c017003a036404f809b02520344005800100420014011832f00ca39a400f81fd00ce006c6418c8700720f5c02a401f805a002c0948023065e019473480050042175441b806b003e011c052401d805a002c094812d01b2027c06d808f00ca39a4072801d00de01b40234017805a005c0948aa9151a035c013807d01b6032200bc017004f002c09480d7011e0194734801d032a009c02087b100be017400a40278016023c0328e690252035c2ea80bb00da07f4053401d825203ba00bc079003a04a400580170042009c016805b01a200640be80e700ea01a407e80f1030600bc4f84017805a016c068801901b6005c0be807500d203f40a88183005f101c4db85510291007600580850252002c00b8021003a009e04d8023065e0014048801e803b00b400c802708d221f200bc02d00b6034400c80db02fa01d403480fd02a2060c4c884070aa20b640a3400b805a04a4018801d002e002c71d832501360e04019400b802e158400e802f006204c4094800b01d600fc06780e1010500fe0168561093e084401f8090801700b400e8691025a018c016812d002e158424f801d006204c4094800b012203ec01fc121037e00fc46f4017805a00740188129106e01040228017025a01bc023c00d01e6232a00bc02d006200bc00e8041106e04a4074801701c20162022c12901d901060168837025238ec019c05101d9007601781310032024c094801d006601ec0654033805a04a4017801d006203440ca85710066164c036806701d603a4053809f03fa131c2e781dd01ee020c31e81f500ae0504080403382521752017c0190aea02240014017802e00ba018c02d026200c40218019011216240388032806304a401880db01ad00c6070807c803f00b409480d100fa01140188046803700b4032801b0dfe01240c08041003e38ec0e840f7805a0c72070c02d04b603240f34093826204a407780e1012604ac0ca4093812604a40e2806b05e21d7c14a82a1059d024e09480d102fa026c04f8093023a01a40a881370035024e1e0809301c204a40ca80ef803a03b60168cb5191e08241118c791c76336a070c02d0032022409980338066006404480b5005a079c15981f0800700b400181f081af00b406b40d9805a04a406bc0f5034e38ec32240d1805a03e2064c469004101460368067005d01160228050817702ec2ea40c3805a2a22014c56d0ae2014a005c029001502fe33090dc817b0c1c08d403f860e00fa052c0a50015010e085800a806700cc00540138cc2004a00fc043003d007600e800a80a3014400540bb8472002a05cc177003d003e007800a816f0c1c32f40b39bd6007a058c5c3003d02b633082ba81571ea400f40a9a10e007a051c661056d02861838156813b1fe400f409793fe007a049c7df0015024682d801e811b39c400f408b851a007a043ca45003d020672e801e80ff1c2400f407b8e5e002a038c735001501be347800a80db1a24005406b8c1a002a033c683001501960b6801e80c319840e040538cc2063a025c359003d0126143801e805300a4046810507b61a3c025402d8212028c3eb816b0ac6421c04088fb005a03b2017c00d0072082401740478142321a022c0690dfd00ee01d842309660392020c351003d00f617f8fdd03fd00be11e80bd0175008e0028c7e800702d400181e68003008c01e802f008200041198092808309a4051863a805f09a4017800a807b03640f18052805f02ac11a888a804f01f40754023800a323a010c02100461afa010c02318de32ac0108061042a078c5e881e5004e10bc03d863a804f331c5c28071197d008e0118027001609a4010402380461a8a013c66100460c3c71c8cc8804700841198c25004208bc11a8ccb15fe2c0462f80230c421ddc1348231060e18ec75981551972030c6638ccd1926)) (q (ReplayFast.packedGroup 5 0x344e08015001d00362b080098002003400a801b00c232bc008801d0151000e00990850012000c2e44013803e0004418880b002a006c033800f018a2a8a008ccc9006e3222003c061002a336a000c01b002a01846448001009e001c00880370041004600a8061009e336c01f807302fa01840f982a10025001e00380111525003e044800e800b39ac002402380c6001200fc555001d007619780048037015c0024017866a001200ac053001d0046023800e801b011400740078086003a000c0c7001e002c0278019000227dc02180208003002c003800100ee049429c854b01a6060a000c04f00021974013400b804a003a003c00f000e002c02280108017013c003c00f000a0624005807d000e0034042804300ae35fa006c07d000e00fa005c005001e0114030805700a635ea002c109003600a4732825b001a006c17e80050b2a165c0dc80cc800b003c00d82fd0032002c00a8043005203447328005016a091c00e8331015e0992006c07d001e006c25d800d00da010c00a8651101637f43f18e25072203f4353806101060e3404c807a8017006c01486cb05fe146c08a827f01a2001456b8f19001604347df80a1006a00ac02686b103ae02dc32d8258802b006c25d8218800b001400d80291cca096a002c061001e005404c8043000a194440587e30aaa020c20a83f90046005c063801e802f003c00a809900860014328880b0fc61554041841507f609c200ac00f000a15d40218651101637f427a817d01fa12bc353801b004601cc07a81f300270a6c14a85f1012d001600780230aea010c01080c7002e036c05280370f62017c2ea8005002601ac3008014802f006c00b80a90ac20a2c365807f01e9008e00780430042006c01486cb0aea008a014c017023d006e00c80b5001e07c41ea803f003500960228020804702cc016401d801e0cfc805808e802f005c38881f70039005e00b81be803f0304071401780321c4400b86d9005e006a00bc017009e007a00bc00f002e0114011802d0041008e0078505002e15740f880b5055209c4093807100b201a413287ed0d7a216403a80a905e2027c04d808a802f005c00fc711003b009c00dc0610106336a00bc7110aba0444037401182220082007c03d0032007c008800f0052030a007c127002e006c03280310aba060402b80fd001e00740128339010e008a018c0110185009616c8404803b003c732801c803739ac70c87c1066a018a00bc01714521f04049401780221c4419e80c30ada1574054806100ae01bc088803700be1ec403c8c808023005c00f8011001e0cf45b183111852008c42d87170c82015402880c1004a) (ReplayFast.packedGroup 2 0x2157400440018016001401b817d01be097c001801f00020054030800900ba2e2401d830c800b005400d80611911000e001801913ee001c00280171c321f04011400780320214000800b005a028c01380068017002c000400380060ee44e24003803e0004418880b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23902 : (runProg 6 (evenMask 217) (s23902,get4 s23902 0) p23902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h80 h84 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1082 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1918 109),Z6980,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2665⟩,⟨⟨Z189,Z4056,Z189,Z189⟩,⟨(R u90 Z1281 90),Z5819,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2086,(R (R Z7335 u16 16) u80 80),Z2086,Z2086⟩,Z2874⟩,⟨⟨Z474,Z4632,Z474,Z474⟩,⟨(R u84 Z1457 84),(R (R Z6272 u16 16) u80 80),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2249 43),(R Z7457 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4900 u8 8),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1660,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1660,Z1660⟩,⟨Z2478,Z7678,Z2478,Z2478⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1109 22),(R (R Z5707 u62 62) u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1979,(R (R Z7056 u16 16) u80 80),Z1979,Z1979⟩,(R u113 Z2714 113)⟩,⟨⟨Z286,Z4216,Z286,Z286⟩,⟨(R u90 Z1353 90),(R (R Z5858 u62 62) u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7358 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4704 u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1510,(R Z6366 u94 94),Z1510,Z1510⟩,⟨(R u45 Z2299 45),(R Z7563 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3246⟩,⟨⟨Z776,Z5011,Z776,Z776⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z7772 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1184 87),(R (R Z5759 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2015,(R Z7261 u94 94),Z2015,Z2015⟩,Z2787⟩,⟨⟨(R u87 Z336 87),(R (R Z4507 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1398,Z6046,Z1398,Z1398⟩,⟨(R u43 Z2212 43),(R (R Z7378 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z565,(R Z4775 u8 8),Z565,Z565⟩,⟨Z1585,Z6478,Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R Z7600 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3310⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z5045 u62 62) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1807,(R Z6880 u64 64),Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z7807 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3974 u8 8),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1216 22),Z5789,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2052,(R (R Z7316 u16 16) u80 80),Z2052,Z2052⟩,Z2840⟩,⟨⟨(R Z400 u80 80),Z4576,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1440 90),(R (R Z6234 u16 16) u80 80),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2233 107),Z7411,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z4868 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1614,Z6616,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7653 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3339⟩,⟨⟨(R u84 Z1026 84),Z5267,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1859,Z6959,Z1859,Z1859⟩,(R u49 Z2588 49),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1097 22),Z5666,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1943,(R Z7002 u94 94),Z1943,Z1943⟩,(R u84 Z2670 84)⟩,⟨⟨(R u65 Z225 65),Z4092,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1287 90),(R (R Z5830 u62 62) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2090,(R (R Z7339 u16 16) u80 80),Z2090,Z2090⟩,Z2880⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4644 u62 62) u126 126),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1467,(R (R Z6280 u16 16) u80 80),Z1467,Z1467⟩,⟨(R u107 Z2269 107),(R Z7473 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z6775 u16 16) u80 80),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R Z2485 u80 80),Z7683,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1113 22),Z5716,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1983,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1983,Z1983⟩,(R u113 Z2725 113)⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨(R u90 Z1357 90),(R (R Z5866 u62 62) u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2175,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2175,Z2175⟩,Z2949⟩,⟨⟨(R u43 Z522 43),(R (R Z4716 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1516 u94 94),Z6420,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2307 45),Z7571,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5019 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z6823,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R Z7779 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1188 87),Z5773,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2021,Z2021⟩,Z2815⟩,⟨⟨Z344,Z4524,Z344,Z344⟩,⟨Z1409,Z6058,Z1409,Z1409⟩,⟨(R u43 Z2218 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z587 u16 16),(R Z4839 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1600 87),(R Z6492 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),(R (R Z7604 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z5052 u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u107 Z1828 107),(R (R Z6917 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7829 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4004 u8 8),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5797,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2060,(R (R Z7322 u16 16) u80 80),Z2060,Z2060⟩,Z2846⟩,⟨⟨(R Z404 u80 80),Z4592,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1444 84),(R (R Z6244 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2237 107),Z7419,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3083⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1618 87),Z6674,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7657 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3357⟩,⟨⟨(R u84 Z1030 84),(R (R Z5275 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1876,Z6966,Z1876,Z1876⟩,(R u113 Z2613 113),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1101 22),(R (R Z5678 u62 62) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1965,(R Z7006 u94 94),Z1965,Z1965⟩,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1335 90),Z5843,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2094,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2094,Z2094⟩,Z2886⟩,⟨⟨(R u78 Z492 78),Z4680,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1473,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1473,Z1473⟩,⟨(R u107 Z2273 107),(R Z7482 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3211⟩,⟨⟨(R Z749 u16 16),(R (R Z4935 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1678,Z6786,Z1678,Z1678⟩,⟨(R u49 Z2505 49),(R Z7701 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1176 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1989,(R (R Z7175 u16 16) u80 80),Z1989,Z1989⟩,Z2763⟩,⟨⟨Z328,Z4252,Z328,Z328⟩,⟨Z1362,(R (R Z5871 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2196,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2196,Z2196⟩,(R u90 Z2976 90)⟩,⟨⟨(R u107 Z547 107),(R (R Z4732 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,Z6450,Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z7575,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3296⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z6849 u94 94),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z7784 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1192 87),Z5778,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2043,(R (R Z7302 u16 16) u80 80),Z2043,Z2043⟩,Z2821⟩,⟨⟨Z380,(R (R Z4546 u62 62) u126 126),Z380,Z380⟩,⟨Z1413,Z6082,Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z591 u16 16),(R Z4849 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1605,Z6554,Z1605,Z1605⟩,⟨Z2329,Z7618,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R u87 Z981 87),Z5247,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1841,(R (R Z6926 u16 16) u80 80),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z7837,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4032 u8 8),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1244 84),Z5807,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2077,(R (R Z7327 u16 16) u80 80),Z2077,Z2077⟩,Z2853⟩,⟨⟨(R u65 Z437 65),Z4610,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1448 84),(R (R Z6254 u16 16) u80 80),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2241 107),Z7428,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3095⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1627,(R Z6698 u64 64),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7667,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3413⟩,⟨⟨(R u84 Z1035 84),(R (R Z5290 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1886,(R Z6970 u64 64),Z1886,Z1886⟩,(R Z2650 u20 20),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1105 22),(R (R Z5700 u62 62) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1969,Z7027,Z1969,Z1969⟩,(R u49 Z2694 49)⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨(R u90 Z1343 90),Z5851,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2100,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2100,Z2100⟩,Z2891⟩,⟨⟨(R u90 Z499 90),Z4700,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1505,(R Z6314 u94 94),Z1505,Z1505⟩,⟨(R u107 Z2277 107),Z7508,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z772 u80 80),Z5004,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6797 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7747 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1180 87),(R (R Z5748 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1993,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1993,Z1993⟩,(R Z2783 u86 86)⟩,⟨⟨(R u87 Z332 87),Z4482,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1382,(R Z5994 u94 94),Z1382,Z1382⟩,⟨Z2203,(R (R Z7371 u16 16) u80 80),Z2203,Z2203⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 Z556 107),(R Z4747 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z6462,Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z7588 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3300⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5035,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1784,(R Z6853 u94 94),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R (R Z7790 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3585⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u87 Z1197 87),(R (R Z5784 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2048,(R (R Z7308 u16 16) u80 80),Z2048,Z2048⟩,(R u87 Z2829 87)⟩,⟨⟨Z391,Z4556,Z391,Z391⟩,⟨Z1432,Z6120,Z1432,Z1432⟩,⟨(R u107 Z2228 107),(R (R Z7393 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3052⟩,⟨⟨Z615,(R Z4860 u8 8),Z615,Z615⟩,⟨(R u87 Z1609 87),(R Z6586 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2356 109),(R Z7643 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3324⟩,⟨⟨(R u84 Z1019 84),Z5258,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1850,Z6934,Z1850,Z1850⟩,⟨Z2575,(R Z7847 u64 64),Z2575,Z2575⟩,Z3653⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1254,Z5813,Z1254,Z1254⟩,⟨Z2082,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2082,Z2082⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4620,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1452 90),(R (R Z6264 u16 16) u80 80),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),(R Z7433 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3102⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6722 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z7673,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3432⟩,⟨⟨(R u84 Z1040 84),Z5307,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1890,Z6975,Z1890,Z1890⟩,Z2660,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1083 87),Z5662,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1925 109),(R Z6981 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2666⟩,⟨⟨Z194,Z4080,Z194,Z194⟩,⟨(R u90 Z1283 90),(R (R Z5821 u62 62) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2087,(R (R Z7336 u16 16) u80 80),Z2087,Z2087⟩,Z2877⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4636,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1458,(R (R Z6274 u16 16) u80 80),Z1458,Z1458⟩,⟨(R u43 Z2250 43),(R (R Z7460 u64 64) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R Z4901 u8 8) u62 62) u126 126),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1669,(R (R Z6772 u16 16) u80 80),Z1669,Z1669⟩,⟨Z2482,Z7679,Z2482,Z2482⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1110 22),Z5710,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1980,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1980,Z1980⟩,(R u113 Z2718 113)⟩,⟨⟨(R u78 Z288 78),Z4220,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5860 u62 62) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7359 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u90 Z505 90),Z4708,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1513 u94 94),Z6386,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2300 45),Z7567,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5013,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6813,Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z7776 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1185 87),(R (R Z5766 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(R Z7286 u64 64),Z2017,Z2017⟩,Z2795⟩,⟨⟨Z341,(R (R Z4508 u62 62) u126 126),Z341,Z341⟩,⟨Z1399,Z6052,Z1399,Z1399⟩,⟨(R u43 Z2213 43),(R (R Z7379 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3015 43)⟩,⟨⟨Z567,(R (R (R Z4782 u8 8) u62 62) u126 126),Z567,Z567⟩,⟨Z1588,Z6482,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z7601 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3311 u126 126)⟩,⟨⟨(R Z960 u20 20),Z5048,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1815 107),Z6905,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z7819,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z3976 u8 8),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),Z5791,(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨Z2054,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2054,Z2054⟩,Z2841⟩,⟨⟨(R Z401 u80 80),(R (R Z4582 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z6236 u16 16) u80 80),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2234 107),(R Z7414 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z4871 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1615 87),(R Z6628 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7654 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3351⟩,⟨⟨(R u84 Z1027 84),Z5270,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1862,Z6960,Z1862,Z1862⟩,(R u49 Z2591 49),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1098 22),Z5668,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1944,(R Z7003 u94 94),Z1944,Z1944⟩,Z2671⟩,⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1290 90),(R (R Z5833 u62 62) u126 126),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2091,(R (R Z7340 u16 16) u80 80),Z2091,Z2091⟩,Z2881⟩,⟨⟨(R u78 Z486 78),Z4648,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1468,(R (R Z6284 u16 16) u80 80),Z1468,Z1468⟩,⟨(R u107 Z2270 107),Z7474,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z746 u16 16),Z4927,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R Z2486 u80 80),(R Z7684 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1114 22),Z5722,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1985,(R Z7081 u64 64),Z1985,Z1985⟩,(R u113 Z2726 113)⟩,⟨⟨Z315,Z4244,Z315,Z315⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5868 u62 62) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2176,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2176,Z2176⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u43 Z531 43),Z4720,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1517 u94 94),Z6428,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2308 45),Z7572,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5020,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z6824,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1189 87),Z5774,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2025,(R (R Z7299 u16 16) u80 80),Z2025,Z2025⟩,(R u87 Z2817 87)⟩,⟨⟨(R u87 Z345 87),Z4540,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1410,Z6062,Z1410,Z1410⟩,⟨(R u43 Z2221 43),(R (R Z7385 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z588 u16 16),(R Z4840 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1602,(R Z6498 u94 94),Z1602,Z1602⟩,⟨(R u109 Z2326 109),Z7608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3315⟩,⟨⟨(R u84 Z970 84),(R (R Z5054 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1830 107),(R (R Z6919 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z7833,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩,⟨⟨⟨Z174,(R Z4012 u8 8),Z174,Z174⟩,⟨(R u87 Z1235 87),Z5798,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2061,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2061,Z2061⟩,Z2847⟩,⟨⟨(R Z405 u80 80),Z4596,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1445,(R (R Z6246 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u107 Z2238 107),Z7420,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3085⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4875 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1621,(R Z6688 u64 64),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7658 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3359⟩,⟨⟨(R u84 Z1031 84),Z5276,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1879,Z6967,Z1879,Z1879⟩,Z2626,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1102 22),(R (R Z5685 u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1966,(R Z7007 u94 94),Z1966,Z1966⟩,Z2675⟩,⟨⟨(R u65 Z237 65),(R (R Z4114 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1336 90),(R (R Z5845 u62 62) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2095,(R (R Z7347 u16 16) u80 80),Z2095,Z2095⟩,Z2888⟩,⟨⟨(R u78 Z496 78),Z4684,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1477,Z6300,Z1477,Z1477⟩,⟨(R u107 Z2274 107),(R Z7485 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z750,Z4936,Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6788,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z7708,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1990,(R (R Z7176 u16 16) u80 80),Z1990,Z1990⟩,Z2772⟩,⟨⟨(R u87 Z329 87),Z4472,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1365,(R (R Z5872 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2199,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2199,Z2199⟩,(R u90 Z2982 90)⟩,⟨⟨(R u107 Z548 107),(R Z4739 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1573,Z6454,Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z7576,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3297⟩,⟨⟨Z883,Z5026,Z883,Z883⟩,⟨Z1780,(R Z6850 u94 94),Z1780,Z1780⟩,⟨Z2522,(R (R Z7786 u64 64) u94 94),Z2522,Z2522⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1193 87),(R (R Z5781 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,(R (R Z7303 u16 16) u80 80),Z2044,Z2044⟩,(R u87 Z2822 87)⟩,⟨⟨Z382,(R (R Z4547 u62 62) u126 126),Z382,Z382⟩,⟨Z1419,Z6086,Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z612 u80 80),(R Z4850 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1606 87),(R Z6568 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z7619,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3321⟩,⟨⟨(R u84 Z1016 84),Z5248,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1843,(R (R Z6928 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u113 Z2556 113),(R Z7839 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3649⟩⟩,⟨⟨⟨Z178,(R Z4036 u8 8),Z178,Z178⟩,⟨(R u84 Z1245 84),(R (R Z5809 u62 62) u126 126),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2079,(R (R Z7328 u16 16) u80 80),Z2079,Z2079⟩,Z2856⟩,⟨⟨(R u65 Z440 65),Z4612,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1449,(R (R Z6256 u16 16) u80 80),Z1449,Z1449⟩,⟨Z2242,Z7429,Z2242,Z2242⟩,Z3097⟩,⟨⟨(R u109 Z660 109),(R Z4882 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R Z6708 u64 64),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7668,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3415⟩,⟨⟨(R u84 Z1036 84),(R (R Z5296 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1887,Z6971,Z1887,Z1887⟩,(R Z2651 u20 20),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1106 22),(R (R Z5703 u62 62) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1972,Z7032,Z1972,Z1972⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 Z275 78),Z4208,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u90 Z1347 90),Z5854,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2101,(R (R Z7354 u16 16) u80 80),Z2101,Z2101⟩,Z2892⟩,⟨⟨(R u90 Z501 90),(R (R Z4701 u62 62) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1506,(R Z6316 u94 94),Z1506,Z1506⟩,⟨(R u107 Z2278 107),(R Z7532 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3237⟩,⟨⟨(R Z773 u80 80),Z5006,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6802,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z7748,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1181 87),(R (R Z5750 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1994,(R Z7229 u94 94),Z1994,Z1994⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨Z333,Z4496,Z333,Z333⟩,⟨Z1383,(R (R Z6040 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2204,(R (R Z7374 u16 16) u80 80),Z2204,Z2204⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,Z6464,Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R Z7597 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3307⟩,⟨⟨Z936,(R (R Z5040 u62 62) u126 126),Z936,Z936⟩,⟨(R u43 Z1789 43),(R (R Z6855 u64 64) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z7792 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u87 Z1198 87),Z5785,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2049,Z2049⟩,(R u87 Z2831 87)⟩,⟨⟨Z392,Z4560,Z392,Z392⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z6172 u16 16) u80 80),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2229 107),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3067⟩,⟨⟨(R Z616 u80 80),(R Z4865 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1611,(R Z6590 u94 94),Z1611,Z1611⟩,⟨(R u109 Z2357 109),Z7645,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩,⟨⟨(R u84 Z1020 84),Z5260,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1853,(R Z6937 u94 94),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z7848 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩,⟨⟨⟨Z185,(R (R (R Z4044 u8 8) u62 62) u126 126),Z185,Z185⟩,⟨(R Z1276 u26 26),(R (R Z5814 u62 62) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,(R (R Z7332 u16 16) u80 80),Z2083,Z2083⟩,Z2867⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z6266 u16 16) u80 80),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2246 43),(R Z7454 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3103⟩,⟨⟨(R u78 Z715 78),(R Z4894 u8 8),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6727,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7674,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3433⟩,⟨⟨(R u84 Z1041 84),(R (R Z5308 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u45 Z1892 45),Z6977,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u84 Z2661 84),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1093 u86 86),Z5663,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1931 109),(R Z6983 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u1 Z206 1),Z4084,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1284 90),(R (R Z5826 u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2088,(R (R Z7337 u16 16) u80 80),Z2088,Z2088⟩,Z2878⟩,⟨⟨(R Z483 u26 26),Z4640,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u84 Z1459 84),(R (R Z6276 u16 16) u80 80),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2251 43),Z7468,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4902 u8 8),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z6773 u16 16) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R Z2483 u80 80),(R Z7681 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1111 22),Z5713,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1981,(R (R Z7062 u16 16) u80 80),Z1981,Z1981⟩,(R u113 Z2719 113)⟩,⟨⟨(R u78 Z291 78),Z4224,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5862 u62 62) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨Z512,Z4712,Z512,Z512⟩,⟨(R Z1514 u94 94),Z6404,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),(R Z7569 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5015,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z6820 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7777 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1186 87),Z5771,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R (R Z7294 u16 16) u80 80),Z2018,Z2018⟩,(R Z2809 u23 23)⟩,⟨⟨(R u87 Z342 87),Z4512,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1407,Z6054,Z1407,Z1407⟩,⟨(R u43 Z2214 43),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z579,(R Z4783 u8 8),Z579,Z579⟩,⟨Z1591,Z6486,Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z7602 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3312 u126 126)⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (R Z5049 u62 62) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u107 Z1818 107),(R Z6908 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z7822 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z3984 u8 8),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5792,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2055,(R (R Z7320 u16 16) u80 80),Z2055,Z2055⟩,Z2843⟩,⟨⟨Z402,(R (R Z4584 u62 62) u126 126),Z402,Z402⟩,⟨(R u90 Z1442 90),(R (R Z6240 u16 16) u80 80),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2235 107),Z7417,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3079⟩,⟨⟨(R u45 Z634 45),(R Z4872 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1616 87),Z6658,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7655 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3352⟩,⟨⟨(R u84 Z1028 84),Z5271,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1863,Z6961,Z1863,Z1863⟩,(R u113 Z2602 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1099 22),(R (R Z5670 u62 62) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1956,(R Z7004 u94 94),Z1956,Z1956⟩,(R u84 Z2672 84)⟩,⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R (R Z5835 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2092,(R (R Z7341 u16 16) u80 80),Z2092,Z2092⟩,Z2882⟩,⟨⟨(R u90 Z488 90),(R (R Z4668 u62 62) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1471,(R (R Z6288 u16 16) u80 80),Z1471,Z1471⟩,⟨(R u107 Z2271 107),Z7475,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z747 u16 16),Z4928,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1676 u80 80),Z6781,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2490 49),(R Z7686 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1115 22),(R (R Z5723 u62 62) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1987,(R Z7138 u94 94),Z1987,Z1987⟩,Z2734⟩,⟨⟨Z318,(R (R Z4246 u62 62) u126 126),Z318,Z318⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5869 u62 62) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2177,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2177,Z2177⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u107 Z542 107),(R (R Z4724 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,Z6440,Z1518,Z1518⟩,⟨(R u45 Z2309 45),Z7573,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5021,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z6825,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z7782 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1190 87),Z5776,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2026,(R (R Z7300 u16 16) u80 80),Z2026,Z2026⟩,Z2818⟩,⟨⟨(R u87 Z346 87),Z4542,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1411,(R Z6066 u94 94),Z1411,Z1411⟩,⟨(R u43 Z2222 43),(R (R Z7386 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z589,(R (R (R Z4847 u8 8) u62 62) u126 126),Z589,Z589⟩,⟨(R u87 Z1603 87),Z6518,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),Z7612,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3316 u126 126)⟩,⟨⟨(R u84 Z972 84),Z5055,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1833,(R (R Z6920 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z7834,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4016 u8 8),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1236 87),(R (R Z5800 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2063,(R (R Z7325 u16 16) u80 80),Z2063,Z2063⟩,Z2850⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1446,(R (R Z6248 u16 16) u80 80),Z1446,Z1446⟩,⟨(R u107 Z2239 107),(R Z7422 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3089⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4878 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1625,Z6690,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7659 u64 64) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3385⟩,⟨⟨(R u84 Z1032 84),Z5281,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1884,Z6968,Z1884,Z1884⟩,Z2628,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1103 22),(R (R Z5691 u62 62) u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1967,(R (R Z7008 u64 64) u94 94),Z1967,Z1967⟩,Z2681⟩,⟨⟨(R u65 Z239 65),(R (R Z4116 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1341 90),(R (R Z5848 u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2096,(R (R Z7349 u16 16) u80 80),Z2096,Z2096⟩,Z2889⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4688 u62 62) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1489,Z6302,Z1489,Z1489⟩,⟨(R u107 Z2275 107),(R Z7487 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z764,(R (R Z5000 u62 62) u126 126),Z764,Z764⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6789,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7734 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1178 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1991,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1991,Z1991⟩,(R Z2781 u126 126)⟩,⟨⟨Z330,Z4476,Z330,Z330⟩,⟨Z1371,(R (R Z5968 u16 16) u80 80),Z1371,Z1371⟩,⟨Z2201,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2201,Z2201⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z551 107),(R Z4740 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R Z6458 u94 94),Z1575,Z1575⟩,⟨(R u109 Z2313 109),(R Z7577 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3298⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z5027 u62 62) u126 126),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1781,(R Z6851 u94 94),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z7787 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1195 87),Z5782,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2046,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2046,Z2046⟩,(R u87 Z2823 87)⟩,⟨⟨Z383,(R (R Z4548 u62 62) u126 126),Z383,Z383⟩,⟨Z1420,Z6094,Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u87 Z1607 87),(R Z6572 u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R Z7629 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3322⟩,⟨⟨(R u84 Z1017 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1847,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z7843,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4039 u8 8),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1246 84),Z5811,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2080,(R (R Z7329 u16 16) u80 80),Z2080,Z2080⟩,Z2859⟩,⟨⟨(R u65 Z443 65),(R (R Z4614 u62 62) u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2243 43),Z7430,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3100⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1636,(R Z6712 u64 64),Z1636,Z1636⟩,⟨Z2435,Z7669,Z2435,Z2435⟩,Z3417⟩,⟨⟨(R u84 Z1037 84),(R (R Z5301 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1888,Z6972,Z1888,Z1888⟩,(R Z2652 u20 20),Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R u22 Z1107 22),(R (R Z5705 u62 62) u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1973,(R Z7033 u64 64),Z1973,Z1973⟩,(R u113 Z2712 113)⟩,⟨⟨(R u78 Z282 78),Z4210,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1348 90),(R (R Z5855 u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7355 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4702 u62 62) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1507,(R Z6348 u64 64),Z1507,Z1507⟩,⟨Z2294,(R Z7534 u94 94),Z2294,Z2294⟩,Z3239⟩,⟨⟨(R Z774 u80 80),Z5009,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1731,(R Z6809 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z7753 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1182 87),Z5751,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1995,Z7234,Z1995,Z1995⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨(R u87 Z334 87),(R (R Z4505 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1384,Z6042,Z1384,Z1384⟩,⟨Z2205,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2205,Z2205⟩,Z2999⟩,⟨⟨(R u107 Z558 107),(R Z4750 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,Z6470,Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R Z7598 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3308⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5042,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u43 Z1801 43),(R Z6873 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),(R (R Z7793 u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3886,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u87 Z1199 87),(R (R Z5786 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2050,(R (R Z7313 u16 16) u80 80),Z2050,Z2050⟩,(R u87 Z2833 87)⟩,⟨⟨Z395,Z4568,Z395,Z395⟩,⟨(R (R Z1437 u20 20) u26 26),Z6186,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2230 107),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4866 u8 8) u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1612 87),(R (R Z6598 u64 64) u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7648,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3326⟩,⟨⟨(R u84 Z1021 84),Z5262,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1856,Z6942,Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7850 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4046 u8 8),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1278 u26 26),(R (R Z5816 u62 62) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2084,(R (R Z7333 u16 16) u80 80),Z2084,Z2084⟩,Z2868⟩,⟨⟨Z459,Z4626,Z459,Z459⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z6268 u16 16) u80 80),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2247 43),(R Z7455 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3104⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R Z4896 u8 8) u62 62) u126 126),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6766 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7675,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3434⟩,⟨⟨Z1042,(R (R Z5312 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u45 Z1898 45),Z6978,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u84 Z2663 84),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1096 22),Z5665,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1939,(R Z6992 u94 94),Z1939,Z1939⟩,(R u84 Z2669 84)⟩,⟨⟨(R u65 Z221 65),Z4088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1286 90),Z5828,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2089,(R (R Z7338 u16 16) u80 80),Z2089,Z2089⟩,Z2879⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4642 u62 62) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1466,(R (R Z6278 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z7469,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R Z4903 u8 8) u62 62) u126 126),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1673 u94 94),(R (R Z6774 u16 16) u80 80),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2484 u80 80),Z7682,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1112 22),(R (R Z5715 u62 62) u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1982,(R (R Z7064 u16 16) u80 80),Z1982,Z1982⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z296 u86 86),Z4236,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5864 u62 62) u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2155,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u43 Z519 43),(R (R Z4714 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1515 u94 94),(R Z6416 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2306 45),Z7570,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5018,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z6822,Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z7778 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1187 87),(R (R Z5772 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,(R (R Z7295 u16 16) u80 80),Z2020,Z2020⟩,(R Z2810 u23 23)⟩,⟨⟨(R u87 Z343 87),Z4520,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1408,Z6056,Z1408,Z1408⟩,⟨(R u43 Z2217 43),(R (R Z7383 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R Z586 u16 16),(R Z4838 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1599,(R Z6490 u64 64),Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R Z7603 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3313 u126 126)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5051,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u107 Z1819 107),Z6913,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z7826 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩,⟨⟨⟨Z172,(R Z4002 u8 8),Z172,Z172⟩,⟨(R u87 (R u84 Z1233 84) 87),(R (R Z5794 u62 62) u126 126),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2057,(R (R Z7321 u16 16) u80 80),Z2057,Z2057⟩,Z2844⟩,⟨⟨(R Z403 u80 80),Z4588,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1443 90),(R (R Z6242 u16 16) u80 80),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2236 107),Z7418,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3080⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4873 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1617,Z6662,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7656 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3355⟩,⟨⟨(R u84 Z1029 84),Z5273,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1875,(R Z6962 u94 94),Z1875,Z1875⟩,(R u113 Z2605 113),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1100 22),Z5671,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1964,(R Z7005 u94 94),Z1964,Z1964⟩,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z231 65),Z4108,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1306,(R (R Z5837 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2093,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2093,Z2093⟩,Z2883⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4676,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1472,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1472,Z1472⟩,⟨(R u107 Z2272 107),Z7479,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z748 u16 16),Z4933,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6784 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2496 49),(R Z7687 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1175 87),(R (R Z5730 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1988,(R (R Z7144 u64 64) u94 94),Z1988,Z1988⟩,(R u22 Z2750 22)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4248 u62 62) u126 126),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1360,Z5870,Z1360,Z1360⟩,⟨Z2178,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2178,Z2178⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u107 Z545 107),Z4728,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u22 Z1521 22),(R Z6448 u64 64),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2310 45),Z7574,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3295⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z6828 u64 64),Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R Z7783 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1191 87),(R (R Z5777 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2032,(R (R Z7301 u16 16) u80 80),Z2032,Z2032⟩,(R u87 Z2820 87)⟩,⟨⟨Z348,(R (R Z4545 u62 62) u126 126),Z348,Z348⟩,⟨Z1412,(R Z6068 u94 94),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z590 u16 16),(R Z4848 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,(R Z6534 u94 94),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z7613,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩,⟨⟨(R u87 Z979 87),(R (R Z5056 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z7836 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩,⟨⟨⟨Z176,(R Z4020 u8 8),Z176,Z176⟩,⟨(R u87 Z1237 87),(R (R Z5805 u62 62) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2066,(R (R Z7326 u16 16) u80 80),Z2066,Z2066⟩,Z2852⟩,⟨⟨(R u65 Z434 65),Z4608,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1447 84),(R (R Z6252 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2240 107),(R Z7425 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3091⟩,⟨⟨(R u109 Z657 109),(R Z4879 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1626,Z6694,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7663,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3412⟩,⟨⟨(R u84 Z1033 84),(R (R Z5283 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1885,Z6969,Z1885,Z1885⟩,Z2645,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1104 22),(R (R Z5696 u62 62) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1968,Z7018,Z1968,Z1968⟩,(R u49 Z2682 49)⟩,⟨⟨Z244,Z4120,Z244,Z244⟩,⟨(R u90 Z1342 90),(R (R Z5850 u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2098,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2098,Z2098⟩,Z2890⟩,⟨⟨(R u78 Z498 78),Z4692,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1503,Z6304,Z1503,Z1503⟩,⟨(R u107 Z2276 107),(R Z7492 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z767,Z5003,Z767,Z767⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6792 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7738 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1179 87),Z5747,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1992,(R (R Z7184 u16 16) u80 80),Z1992,Z1992⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨Z331,Z4480,Z331,Z331⟩,⟨Z1381,Z5982,Z1381,Z1381⟩,⟨Z2202,(R (R Z7370 u16 16) u80 80),Z2202,Z2202⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z554 107),(R Z4742 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,(R Z6460 u94 94),Z1576,Z1576⟩,⟨(R u109 Z2314 109),Z7584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3299⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R Z5034 u62 62) u126 126),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1782,(R Z6852 u94 94),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z7788 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1196 87),Z5783,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2047,(R (R Z7307 u16 16) u80 80),Z2047,Z2047⟩,(R u87 Z2828 87)⟩,⟨⟨Z389,Z4552,Z389,Z389⟩,⟨Z1423,(R (R Z6108 u16 16) u80 80),Z1423,Z1423⟩,⟨(R u107 Z2227 107),(R (R Z7392 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3047⟩,⟨⟨(R Z614 u80 80),(R Z4858 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1608,(R Z6578 u94 94),Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z7639,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3323⟩,⟨⟨(R u84 Z1018 84),Z5257,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1849,Z6933,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z7845 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4040 u8 8),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1247,(R (R Z5812 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2081,(R (R Z7330 u16 16) u80 80),Z2081,Z2081⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4616 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1451 90),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),Z7431,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3101⟩,⟨⟨(R u109 Z664 109),(R Z4888 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1647 u64 64),Z6719,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2456 u64 64),(R Z7672 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3418⟩,⟨⟨(R u84 Z1038 84),(R (R Z5305 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1889,(R Z6973 u94 94),Z1889,Z1889⟩,Z2659,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1108 22),Z5706,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1976,(R (R Z7055 u16 16) u80 80),Z1976,Z1976⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 Z284 78),Z4214,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u90 Z1349 90),Z5857,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7356 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z503 78),(R (R Z4703 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1509,Z6354,Z1509,Z1509⟩,⟨(R u45 Z2298 45),(R Z7536 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3241⟩,⟨⟨(R Z775 u80 80),(R (R Z5010 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1742,Z6811,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R Z7769 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u87 Z1183 87),(R (R Z5752 u62 62) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2006,(R Z7237 u64 64),Z2006,Z2006⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨Z335,(R (R Z4506 u62 62) u126 126),Z335,Z335⟩,⟨Z1385,Z6044,Z1385,Z1385⟩,⟨Z2206,(R (R Z7377 u16 16) u80 80),Z2206,Z2206⟩,(R u43 Z3005 43)⟩,⟨⟨Z559,(R Z4774 u8 8),Z559,Z559⟩,⟨Z1584,Z6474,Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R Z7599 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3309⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5044,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u43 Z1802 43),Z6878,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),(R (R Z7795 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3970,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1201,(R (R Z5788 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2051,(R (R Z7314 u16 16) u80 80),Z2051,Z2051⟩,Z2834⟩,⟨⟨Z398,Z4572,Z398,Z398⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z6198 u94 94),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2232 107),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z618,(R Z4867 u8 8),Z618,Z618⟩,⟨(R u87 Z1613 87),(R (R Z6600 u64 64) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2360 109),(R Z7652 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3327⟩,⟨⟨(R u84 Z1023 84),(R (R Z5266 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1858,(R Z6945 u64 64),Z1858,Z1858⟩,(R u49 Z2579 49),Z3658⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4048 u8 8),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1279 u26 26),Z5818,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2085,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2085,Z2085⟩,Z2871⟩,⟨⟨Z463,Z4628,Z463,Z463⟩,⟨(R u90 Z1455 90),(R (R Z6270 u16 16) u80 80),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2248 43),(R Z7456 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3105⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R (R Z4899 u8 8) u62 62) u126 126),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1658,(R (R Z6767 u16 16) u80 80),Z1658,Z1658⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7677 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3437⟩,⟨⟨(R Z1068 u23 23),Z5653,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1905 45),Z6979,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u84 Z2664 84),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23902 ok23902)
