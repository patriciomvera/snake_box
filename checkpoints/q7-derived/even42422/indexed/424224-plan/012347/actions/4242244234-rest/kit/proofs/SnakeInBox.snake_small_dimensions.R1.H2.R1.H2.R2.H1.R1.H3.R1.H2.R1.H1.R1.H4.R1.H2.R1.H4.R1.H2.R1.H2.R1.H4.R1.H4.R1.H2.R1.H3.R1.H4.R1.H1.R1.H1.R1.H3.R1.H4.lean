import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s26727 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33356385) (lf 3589) (lf 3589)) (node (lf 7394316839) (lf 7189451003418640) (lf 7394316839) (lf 7394316839)) (node (lf 31748649) (lf 15417621921846) (lf 31748649) (lf 31748649)) (node (lf 126615) (lf 13080607613964) (lf 126615) (lf 126615))) (node (node (lf 22722974343) (lf 208171) (lf 22722974343) (lf 22722974343)) (node (lf 5372024291182269986) (lf 6767377047903256) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954184879) (lf 8952252160589908) (lf 25954184879) (lf 25954184879)) (node (lf 54887) (lf 8596688995374100) (lf 54887) (lf 54887))) (node (node (lf 12853775) (lf 201065) (lf 12853775) (lf 12853775)) (node (lf 8468059663) (lf 7894102402167838) (lf 8468059663) (lf 8468059663)) (node (lf 8106588688450694) (lf 16797529598002) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31333126312) (lf 8386821859342372) (lf 31333126312) (lf 31333126312))) (node (node (lf 14863981684872) (lf 26220230710) (lf 14863981684872) (lf 14863981684872)) (node (lf 16655125669538) (lf 7190416834196524) (lf 16655125669538) (lf 16655125669538)) (node (lf 21274185) (lf 8175711867140104) (lf 21274185) (lf 21274185)) (node (lf 65923827) (lf 8597242509288496) (lf 65923827) (lf 65923827)))) (node (node (node (lf 83595) (lf 31769153) (lf 83595) (lf 83595)) (node (lf 7661178405) (lf 13213498376208) (lf 7661178405) (lf 7661178405)) (node (lf 5660817893911712794) (lf 7895892866672698) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 56988313) (lf 16795500060684) (lf 56988313) (lf 56988313))) (node (node (lf 3938827) (lf 210235) (lf 3938827) (lf 3938827)) (node (lf 6588487181) (lf 13214572118040) (lf 6588487181) (lf 6588487181)) (node (lf 98881) (lf 28369254412) (lf 98881) (lf 98881)) (node (lf 100003) (lf 5992772710976548) (lf 100003) (lf 100003))) (node (node (lf 23660403848) (lf 211325) (lf 23660403848) (lf 23660403848)) (node (lf 32128197295) (lf 8951420279105566) (lf 32128197295) (lf 32128197295)) (node (lf 31325523593) (lf 5991119685426184) (lf 31325523593) (lf 31325523593)) (node (lf 121453) (lf 8385585177187366) (lf 121453) (lf 121453))) (node (node (lf 58030741) (lf 26894725192) (lf 58030741) (lf 58030741)) (node (lf 30702137) (lf 7895890987624492) (lf 30702137) (lf 30702137)) (node (lf 30253882057) (lf 12938336279564) (lf 30253882057) (lf 30253882057)) (node (lf 32946899156) (lf 8317829114798128) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 43324037) (lf 208137) (lf 43324037) (lf 43324037)) (node (lf 14107828777) (lf 14587887921168) (lf 14107828777) (lf 14107828777)) (node (lf 8809175004832922) (lf 14594330372160) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128715) (lf 7330463102296078) (lf 128715) (lf 128715))) (node (node (lf 9434640309819908) (lf 213321) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 14641547789) (lf 15413596438552) (lf 14641547789) (lf 14641547789)) (node (lf 25953925296) (lf 15348377084964) (lf 25953925296) (lf 25953925296)) (node (lf 61196965) (lf 8385584908751908) (lf 61196965) (lf 61196965))) (node (node (lf 40184467) (lf 13770107686936) (lf 40184467) (lf 40184467)) (node (lf 6589010449) (lf 12529525877800) (lf 6589010449) (lf 6589010449)) (node (lf 105037) (lf 8174062599686152) (lf 105037) (lf 105037)) (node (lf 17074789935) (lf 8386822127777830) (lf 17074789935) (lf 17074789935))) (node (node (lf 8139281) (lf 30097326147) (lf 8139281) (lf 8139281)) (node (lf 8470160935) (lf 7190829419495470) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523140) (lf 13078728558604) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271069753) (lf 8175718309591096) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 43855495) (lf 218399) (lf 43855495) (lf 43855495)) (node (lf 31321313957) (lf 6133646028722200) (lf 31321313957) (lf 31321313957)) (node (lf 8471211567) (lf 17481623730248) (lf 8471211567) (lf 8471211567)) (node (lf 48719) (lf 8600948797657102) (lf 48719) (lf 48719))) (node (node (lf 23529856647) (lf 221525) (lf 23529856647) (lf 23529856647)) (node (lf 16243074880676) (lf 11840987879454) (lf 16243074880676) (lf 16243074880676)) (node (lf 28641168005) (lf 14527771484202) (lf 28641168005) (lf 28641168005)) (node (lf 61197991) (lf 7330603494040612) (lf 61197991) (lf 61197991))) (node (node (lf 48053911) (lf 17480961031198) (lf 48053911) (lf 48053911)) (node (lf 6767586187497616) (lf 14591110195240) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 16247378252996) (lf 7330462296989704) (lf 16247378252996) (lf 16247378252996)) (node (lf 29151793) (lf 8175441552633898) (lf 29151793) (lf 29151793))) (node (node (lf 85667) (lf 8947295231422480) (lf 85667) (lf 85667)) (node (lf 8668436978558118) (lf 7894105623393334) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 36375) (lf 15965762901004) (lf 36375) (lf 36375)) (node (lf 32823869) (lf 8317830725410876) (lf 32823869) (lf 32823869))))) (node (node (node (node (lf 34315) (lf 33354305) (lf 34315) (lf 34315)) (node (lf 5299825683971458054) (lf 8948669620967440) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25952611993) (lf 17479207809078) (lf 25952611993) (lf 25952611993)) (node (lf 23374409) (lf 12943973445644) (lf 23374409) (lf 23374409))) (node (node (lf 22722974341) (lf 202035) (lf 22722974341) (lf 22722974341)) (node (lf 25144679083) (lf 6556820569615384) (lf 25144679083) (lf 25144679083)) (node (lf 34276212399) (lf 30097338464) (lf 34276212399) (lf 34276212399)) (node (lf 124645) (lf 8597101312237588) (lf 124645) (lf 124645))) (node (node (lf 10876099081) (lf 209261) (lf 10876099081) (lf 10876099081)) (node (lf 14914706983) (lf 13215377424414) (lf 14914706983) (lf 14914706983)) (node (lf 14112034313) (lf 16385215880254) (lf 14112034313) (lf 14112034313)) (node (lf 28628555) (lf 8598477849266212) (lf 28628555) (lf 28628555))) (node (node (lf 14868143220872) (lf 25007288378) (lf 14868143220872) (lf 14868143220872)) (node (lf 16020019) (lf 7190829151060012) (lf 16020019) (lf 16020019)) (node (lf 21273161) (lf 7331424369671176) (lf 21273161) (lf 21273161)) (node (lf 125557) (lf 8386548592046128) (lf 125557) (lf 125557)))) (node (node (node (lf 6836920372497540) (lf 199939) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6587436553) (lf 7261743893483536) (lf 6587436553) (lf 6587436553)) (node (lf 25416263323) (lf 15418159841338) (lf 25416263323) (lf 25416263323)) (node (lf 6237280849675981850) (lf 16799258171404) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 40705675) (lf 220475) (lf 40705675) (lf 40705675)) (node (lf 14641550885) (lf 13764328984600) (lf 14641550885) (lf 14641550885)) (node (lf 8740172337) (lf 31730751500) (lf 8740172337) (lf 8740172337)) (node (lf 30724709) (lf 6626091413294116) (lf 30724709) (lf 30724709))) (node (node (lf 27963499144) (lf 221565) (lf 27963499144) (lf 27963499144)) (node (lf 32123999911) (lf 21238968350) (lf 32123999911) (lf 32123999911)) (node (lf 31325522569) (lf 6694807132445704) (lf 31325522569) (lf 31325522569)) (node (lf 16805829165) (lf 8315628749348902) (lf 16805829165) (lf 16805829165))) (node (node (lf 57768090) (lf 27431598156) (lf 57768090) (lf 57768090)) (node (lf 16009749) (lf 15416280793132) (lf 16009749) (lf 16009749)) (node (lf 15421268400328) (lf 12114504722444) (lf 15421268400328) (lf 15421268400328)) (node (lf 31254071) (lf 6627330242932786) (lf 31254071) (lf 31254071)))) (node (node (node (lf 51726981) (lf 206093) (lf 51726981) (lf 51726981)) (node (lf 24874667685) (lf 8952243033784336) (lf 24874667685) (lf 24874667685)) (node (lf 96829) (lf 8952249476235328) (lf 96829) (lf 96829)) (node (lf 113245) (lf 6627325411094542) (lf 113245) (lf 113245))) (node (node (lf 10615529999) (lf 212301) (lf 10615529999) (lf 10615529999)) (node (lf 31856089771) (lf 17475181279256) (lf 31856089771) (lf 31856089771)) (node (lf 36419) (lf 16247770109988) (lf 36419) (lf 36419)) (node (lf 64342725) (lf 6626778608066596) (lf 64342725) (lf 64342725))) (node (node (lf 55913093) (lf 20432586264) (lf 55913093) (lf 55913093)) (node (lf 12868113) (lf 8949634914874408) (lf 12868113) (lf 12868113)) (node (lf 5984586550283113540) (lf 6626087655197704) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288279215) (lf 6486041923969066) (lf 34288279215) (lf 34288279215))) (node (node (lf 25443857) (lf 42793080) (lf 25443857) (lf 25443857)) (node (lf 25684176563) (lf 14042159683630) (lf 25684176563) (lf 25684176563)) (node (lf 29181184661) (lf 16377276024844) (lf 29181184661) (lf 29181184661)) (node (lf 128635) (lf 8316593237949496) (lf 128635) (lf 128635)))) (node (node (node (lf 9804452357) (lf 202021) (lf 9804452357) (lf 9804452357)) (node (lf 31319216777) (lf 7189177199251480) (lf 31319216777) (lf 31319216777)) (node (lf 17062196783) (lf 14595942033484) (lf 17062196783) (lf 17062196783)) (node (lf 114383) (lf 6274108103346196) (lf 114383) (lf 114383))) (node (node (lf 7259957204161670) (lf 221527) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468586027) (lf 6556271619103774) (lf 8468586027) (lf 8468586027)) (node (lf 8036632798268098) (lf 16795916888106) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 60657319) (lf 8597240898675748) (lf 60657319) (lf 60657319))) (node (node (lf 6564361) (lf 14041901471788) (lf 6564361) (lf 6564361)) (node (lf 13217941770384) (lf 22581145640) (lf 13217941770384) (lf 13217941770384)) (node (lf 28105873039) (lf 6697281033626632) (lf 28105873039) (lf 28105873039)) (node (lf 55913) (lf 8175716430542890) (lf 55913) (lf 55913))) (node (node (lf 11817509) (lf 10877036149776) (lf 11817509) (lf 11817509)) (node (lf 94777) (lf 13218598649910) (lf 94777) (lf 94777)) (node (lf 114393) (lf 12255702310924) (lf 114393) (lf 114393)) (node (lf 33349183) (lf 8600954971672636) (lf 33349183) (lf 33349183))))) (node (node (node (node (lf 75397) (lf 64121) (lf 75397) (lf 75397)) (node (lf 31052353159) (lf 7893825645210640) (lf 31052353159) (lf 31052353159)) (node (lf 25818393752) (lf 13768891338810) (lf 25818393752) (lf 25818393752)) (node (lf 31765065) (lf 13081949796364) (lf 31765065) (lf 31765065))) (node (node (lf 27022144137) (lf 214325) (lf 27022144137) (lf 27022144137)) (node (lf 6556273527833738) (lf 7893826718952472) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25684696735) (lf 14522662278152) (lf 25684696735) (lf 25684696735)) (node (lf 124647) (lf 8315763772384276) (lf 124647) (lf 124647))) (node (node (lf 12853769) (lf 211321) (lf 12853769) (lf 12853769)) (node (lf 23802500775) (lf 14040011151390) (lf 23802500775) (lf 23802500775)) (node (lf 14114132489) (lf 16799286225004) (lf 14114132489) (lf 14114132489)) (node (lf 65919723) (lf 8319476771639332) (lf 65919723) (lf 65919723))) (node (node (lf 79499) (lf 14594751899712) (lf 79499) (lf 79499)) (node (lf 16016933) (lf 7472853885685804) (lf 16016933) (lf 16016933)) (node (lf 21271057) (lf 8317823746088968) (lf 21271057) (lf 21271057)) (node (lf 32830069) (lf 8175717235849264) (lf 32830069) (lf 32830069)))) (node (node (node (lf 9703941) (lf 206083) (lf 9703941) (lf 9703941)) (node (lf 14103629321) (lf 13763255242768) (lf 14103629321) (lf 14103629321)) (node (lf 25684698795) (lf 17479744682042) (lf 25684698795) (lf 25684698795)) (node (lf 128733) (lf 6625951021549582) (lf 128733) (lf 128733))) (node (node (lf 53302923) (lf 209815) (lf 53302923) (lf 53302923)) (node (lf 8200149541) (lf 7473263518194712) (lf 8200149541) (lf 8200149541)) (node (lf 33337) (lf 15349981936654) (lf 33337) (lf 33337)) (node (lf 28625477) (lf 8596416264948772) (lf 28625477) (lf 28625477))) (node (node (lf 40708755) (lf 11222518873104) (lf 40708755) (lf 40708755)) (node (lf 25681546895) (lf 11842330056744) (lf 25681546895) (lf 25681546895)) (node (lf 7614145052117128) (lf 7328538151626760) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16317982808236) (lf 6627328632320038) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 16530959) (lf 27700033614) (lf 16530959) (lf 16530959)) (node (lf 10844766130431012) (lf 17477865633836) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 15421267873936) (lf 16237689055244) (lf 15421267873936) (lf 15421267873936)) (node (lf 64874167) (lf 8597929972496434) (lf 64874167) (lf 64874167)))) (node (node (node (lf 18616839) (lf 211225) (lf 18616839) (lf 18616839)) (node (lf 23800925833) (lf 5921852599843864) (lf 23800925833) (lf 23800925833)) (node (lf 32799277) (lf 7262026287585352) (lf 32799277) (lf 32799277)) (node (lf 32815701) (lf 6909075267811342) (lf 32815701) (lf 32815701))) (node (node (lf 21378702987) (lf 215375) (lf 21378702987) (lf 21378702987)) (node (lf 25413638821) (lf 7048440515153950) (lf 25413638821) (lf 25413638821)) (node (lf 100933) (lf 15348109172774) (lf 100933) (lf 100933)) (node (lf 118375) (lf 8174890991509540) (lf 118375) (lf 118375))) (node (node (lf 14433815) (lf 17480959458328) (lf 14433815) (lf 14433815)) (node (lf 23802501777) (lf 7472853348814888) (lf 23802501777) (lf 23802501777)) (node (lf 31863445189) (lf 6485625043702792) (lf 31863445189) (lf 31863445189)) (node (lf 17486886575278) (lf 8174891796815914) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 25461273) (lf 5921439209238544) (lf 25461273) (lf 25461273)) (node (lf 25684176551) (lf 14591914453038) (lf 25684176551) (lf 25684176551)) (node (lf 8600134121530564) (lf 12941557517324) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66975475) (lf 8319479455993912) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9808654857) (lf 200999) (lf 9808654857) (lf 9808654857)) (node (lf 8175441434724488) (lf 11565305712664) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 17062194719) (lf 17482160601164) (lf 17062194719) (lf 17062194719)) (node (lf 49745) (lf 8314801699702804) (lf 49745) (lf 49745))) (node (node (lf 74257) (lf 207763) (lf 74257) (lf 74257)) (node (lf 6589009423) (lf 6556821374921758) (lf 6589009423) (lf 6589009423)) (node (lf 8036632797480068) (lf 15349990849584) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27562537) (lf 8175440747327524) (lf 27562537) (lf 27562537))) (node (node (lf 5047131659050690568) (lf 13426113413166) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 14444051) (lf 7189592200469548) (lf 14444051) (lf 14444051)) (node (lf 32132402831) (lf 6627324605788168) (lf 32132402831) (lf 32132402831)) (node (lf 53841) (lf 8317003675764778) (lf 53841) (lf 53841))) (node (node (lf 30781297317) (lf 6415119933788176) (lf 30781297317) (lf 30781297317)) (node (lf 31748663) (lf 14043232376886) (lf 31748663) (lf 31748663)) (node (lf 108231) (lf 13492657610764) (lf 108231) (lf 108231)) (node (lf 34290392767) (lf 8601230118017086) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 75399) (lf 64065) (lf 75399) (lf 75399)) (node (lf 8104935117636742) (lf 7894100523119632) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471737899) (lf 14043770296378) (lf 8471737899) (lf 8471737899)) (node (lf 56994505) (lf 16243057784844) (lf 56994505) (lf 56994505))) (node (node (lf 7048439726935172) (lf 213303) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8245948290253962) (lf 7894101596861464) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34275684015) (lf 29973563404) (lf 34275684015) (lf 34275684015)) (node (lf 120515) (lf 8597651068055572) (lf 120515) (lf 120515))) (node (node (lf 23794622089) (lf 219513) (lf 23794622089) (lf 23794622089)) (node (lf 25682075303) (lf 14177451154462) (lf 25682075303) (lf 25682075303)) (node (lf 5912387943877871624) (lf 12112894105608) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772939) (lf 6204154091426854) (lf 62772939) (lf 62772939))) (node (node (lf 49102491) (lf 26222850112) (lf 49102491) (lf 49102491)) (node (lf 30696997) (lf 14041890199596) (lf 30696997) (lf 30696997)) (node (lf 28105874065) (lf 8601222870259720) (lf 28105874065) (lf 28105874065)) (node (lf 32946899156) (lf 8316592164207664) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 9710085) (lf 222127) (lf 9710085) (lf 9710085)) (node (lf 7661177353) (lf 14038133151760) (lf 7661177353) (lf 7661177353)) (node (lf 25145726619) (lf 14044574554176) (lf 25145726619) (lf 25145726619)) (node (lf 114331) (lf 6626088460504078) (lf 114331) (lf 114331))) (node (node (lf 9432437527680004) (lf 202053) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14645748269) (lf 14588961663000) (lf 14645748269) (lf 14645748269)) (node (lf 25953661617) (lf 14522669618212) (lf 25953661617) (lf 25953661617)) (node (lf 26511909) (lf 6626366291203108) (lf 26511909) (lf 26511909))) (node (node (lf 76309) (lf 26210269200) (lf 76309) (lf 76309)) (node (lf 8386960790473870) (lf 11979770059816) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 20748875) (lf 6203737748031496) (lf 20748875) (lf 20748875)) (node (lf 122479) (lf 6697972254930982) (lf 122479) (lf 122479))) (node (node (lf 15277104901262) (lf 30107562080) (lf 15277104901262) (lf 15277104901262)) (node (lf 93751) (lf 8949360842271790) (lf 93751) (lf 93751)) (node (lf 124627) (lf 12116652214284) (lf 124627) (lf 124627)) (node (lf 17487962426550) (lf 8599304362041394) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 43848327) (lf 220441) (lf 43848327) (lf 43848327)) (node (lf 24876765861) (lf 7047752515075096) (lf 24876765861) (lf 24876765861)) (node (lf 49641133) (lf 14595404113992) (lf 49641133) (lf 49641133)) (node (lf 115421) (lf 8386818906552334) (lf 115421) (lf 115421))) (node (node (lf 23529857679) (lf 212309) (lf 23529857679) (lf 23529857679)) (node (lf 12942929384612) (lf 8948396622106654) (lf 12942929384612) (lf 12942929384612)) (node (lf 5840189336935760900) (lf 14524550246442) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29150759) (lf 6486178557617188) (lf 29150759) (lf 29150759))) (node (node (lf 48050839) (lf 21918969886) (lf 48050839) (lf 48050839)) (node (lf 25950509737) (lf 14041353328680) (lf 25950509737) (lf 25950509737)) (node (lf 8318658068976836) (lf 8315212405953544) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 56941) (lf 6697285597029418) (lf 56941) (lf 56941))) (node (node (lf 20003) (lf 6765864145661968) (lf 20003) (lf 20003)) (node (lf 24608853655) (lf 8952247060316206) (lf 24608853655) (lf 24608853655)) (node (lf 48729) (lf 12667215434764) (lf 48729) (lf 48729)) (node (lf 65918651) (lf 8316593774820412) (lf 65918651) (lf 65918651)))) (node (node (node (lf 4758337233298133510) (lf 197931) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7931189803) (lf 7893139524179992) (lf 7931189803) (lf 7931189803)) (node (lf 25954186935) (lf 17482429034574) (lf 25954186935) (lf 25954186935)) (node (lf 30257297616) (lf 6204151675507732) (lf 30257297616) (lf 30257297616))) (node (node (lf 10876100109) (lf 202083) (lf 10876100109) (lf 10876100109)) (node (lf 14911036943) (lf 12528182651934) (lf 14911036943) (lf 14911036943)) (node (lf 54366919) (lf 14524552343602) (lf 54366919) (lf 54366919)) (node (lf 31333140680) (lf 6697971986495524) (lf 31333140680) (lf 31333140680))) (node (node (lf 29165431433) (lf 15419383005238) (lf 29165431433) (lf 29165431433)) (node (lf 25146779283) (lf 8948810818018348) (lf 25146779283) (lf 25146779283)) (node (lf 8389164117101710) (lf 8316174478635016) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 124531) (lf 6486180168229936) (lf 124531) (lf 124531))) (node (node (lf 8033879178167428) (lf 7892863572529168) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17068585) (lf 7895892329801782) (lf 17068585) (lf 17068585)) (node (lf 126687) (lf 16378886643724) (lf 126687) (lf 126687)) (node (lf 17556546632894) (lf 8601230923323460) (lf 17556546632894) (lf 17556546632894)))))) (node (node (node (node (node (lf 5639) (lf 33356353) (lf 5639) (lf 5639)) (node (lf 5298136284355380230) (lf 7259819748120592) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 31748633) (lf 15417622970422) (lf 31748633) (lf 31748633)) (node (lf 8670640303869078) (lf 15966836646924) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 27017941639) (lf 220463) (lf 27017941639) (lf 27017941639)) (node (lf 5372023466279846922) (lf 7893276963134488) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954184863) (lf 28486725716) (lf 25954184863) (lf 25954184863)) (node (lf 6381115388755739682) (lf 6274932737073172) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10884489743) (lf 207209) (lf 10884489743) (lf 10884489743)) (node (lf 14914706987) (lf 12803060560926) (lf 14914706987) (lf 14914706987)) (node (lf 102985) (lf 16247775352888) (lf 102985) (lf 102985)) (node (lf 31332602024) (lf 8597928093448228) (lf 31332602024) (lf 31332602024))) (node (node (lf 14868143221908) (lf 13426116558906) (lf 14868143221908) (lf 14868143221908)) (node (lf 16654588003474) (lf 7894104281216044) (lf 16654588003474) (lf 16654588003474)) (node (lf 10892382737) (lf 8316449356544008) (lf 10892382737) (lf 10892382737)) (node (lf 64349875) (lf 6908804953305136) (lf 64349875) (lf 64349875)))) (node (node (node (lf 99979) (lf 49729) (lf 99979) (lf 99979)) (node (lf 5513169417) (lf 13213499424784) (lf 5513169417) (lf 5513169417)) (node (lf 25685227187) (lf 14593525065786) (lf 25685227187) (lf 25685227187)) (node (lf 15422343712920) (lf 16248963387404) (lf 15422343712920) (lf 15422343712920))) (node (node (lf 11278859) (lf 212283) (lf 11278859) (lf 11278859)) (node (lf 14642600491) (lf 13214573166616) (lf 14642600491) (lf 14642600491)) (node (lf 8740698673) (lf 28369779724) (lf 8740698673) (lf 8740698673)) (node (lf 8530729332999330) (lf 6203878945082404) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27955371144) (lf 213919) (lf 27955371144) (lf 27955371144)) (node (lf 32124526223) (lf 15414400696350) (lf 32124526223) (lf 32124526223)) (node (lf 31327621829) (lf 6202225919532040) (lf 31327621829) (lf 31327621829)) (node (lf 32823885) (lf 6486041387098150) (lf 32823885) (lf 32823885))) (node (node (lf 49362068) (lf 26894727240) (lf 49362068) (lf 49362068)) (node (lf 14961173) (lf 14591646017580) (lf 14961173) (lf 14961173)) (node (lf 28105347729) (lf 14312731057164) (lf 28105347729) (lf 28105347729)) (node (lf 64342228) (lf 8319478382252080) (lf 64342228) (lf 64342228)))) (node (node (node (lf 51712645) (lf 198925) (lf 51712645) (lf 51712645)) (node (lf 14105727497) (lf 14587888969744) (lf 14105727497) (lf 14105727497)) (node (lf 8809175004828826) (lf 14594331420736) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 104091) (lf 8315625528123406) (lf 104091) (lf 104091))) (node (node (lf 73231) (lf 214345) (lf 73231) (lf 73231)) (node (lf 14645746189) (lf 8952244107526168) (lf 14645746189) (lf 14645746189)) (node (lf 25953923248) (lf 14524548673572) (lf 25953923248) (lf 25953923248)) (node (lf 64346853) (lf 8596691142857764) (lf 64346853) (lf 64346853))) (node (node (lf 55913107) (lf 14182424550424) (lf 55913107) (lf 55913107)) (node (lf 12869137) (lf 8949360036965416) (lf 12869137) (lf 12869137)) (node (lf 10891856397) (lf 8314800089090056) (lf 10891856397) (lf 10891856397)) (node (lf 34288293551) (lf 8177090283216934) (lf 34288293551) (lf 34288293551))) (node (node (lf 17055257) (lf 30115952736) (lf 17055257) (lf 17055257)) (node (lf 5586648824694721558) (lf 7894516866514990) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6128138514200037396) (lf 14315683858444) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31773241) (lf 8316455798995000) (lf 31773241) (lf 31773241)))) (node (node (node (lf 52252295) (lf 200993) (lf 52252295) (lf 52252295)) (node (lf 31317117577) (lf 6415121007530008) (lf 31317117577) (lf 31317117577)) (node (lf 8471211551) (lf 7895482965728332) (lf 8471211551) (lf 8471211551)) (node (lf 65119) (lf 5851895635134484) (lf 65119) (lf 65119))) (node (node (lf 27829026447) (lf 210263) (lf 27829026447) (lf 27829026447)) (node (lf 16243075668644) (lf 11840988928030) (lf 16243075668644) (lf 16243075668644)) (node (lf 30791801541) (lf 15971283161130) (lf 30791801541) (lf 30791801541)) (node (lf 64872167) (lf 8175028430464036) (lf 64872167) (lf 64872167))) (node (node (lf 48049799) (lf 15415754145832) (lf 48049799) (lf 48049799)) (node (lf 13217941772456) (lf 15415742873640) (lf 13217941772456) (lf 13217941772456)) (node (lf 16247379040964) (lf 8174887233413128) (lf 16247379040964) (lf 16247379040964)) (node (lf 56913) (lf 8316179042037802) (lf 56913) (lf 56913))) (node (node (lf 87715) (lf 5921851526102032) (lf 87715) (lf 87715)) (node (lf 8668436978558102) (lf 12806281786422) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 60951) (lf 16240641856524) (lf 60951) (lf 60951)) (node (lf 16807942717) (lf 8388199470112828) (lf 16807942717) (lf 16807942717))))) (node (node (node (node (lf 4650039322884967428) (lf 65121) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5299825684776764422) (lf 7893275889392656) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 24878338713) (lf 17479207811126) (lf 24878338713) (lf 24878338713)) (node (lf 31765077) (lf 15967641956364) (lf 31765077) (lf 31765077))) (node (node (lf 22722978441) (lf 205107) (lf 22722978441) (lf 22722978441)) (node (lf 25144153739) (lf 6767926803721240) (lf 25144153739) (lf 25144153739)) (node (lf 34276212383) (lf 17484844953696) (lf 34276212383) (lf 34276212383)) (node (lf 117443) (lf 6486176410133524) (lf 117443) (lf 117443))) (node (node (lf 12853773) (lf 218023) (lf 12853773) (lf 12853773)) (node (lf 14910508559) (lf 13215378472990) (lf 14910508559) (lf 14910508559)) (node (lf 14114132549) (lf 16247781644368) (lf 14114132549) (lf 14114132549)) (node (lf 28628523) (lf 8177090014781476) (lf 28628523) (lf 28628523))) (node (node (lf 15482395) (lf 26221277242) (lf 15482395) (lf 15482395)) (node (lf 14968357) (lf 13217256472620) (lf 14968357) (lf 14968357)) (node (lf 25469517) (lf 7331836686534664) (lf 25469517) (lf 25469517)) (node (lf 31779443) (lf 8597654826151984) (lf 31779443) (lf 31779443)))) (node (node (node (lf 68101) (lf 201607) (lf 68101) (lf 68101)) (node (lf 14105727527) (lf 7472850127589392) (lf 14105727527) (lf 14105727527)) (node (lf 33738290867) (lf 8952248670928954) (lf 33738290867) (lf 33738290867)) (node (lf 114397) (lf 5992632319232014) (lf 114397) (lf 114397))) (node (node (lf 44899979) (lf 198973) (lf 44899979) (lf 44899979)) (node (lf 8199099917) (lf 14039205845016) (lf 8199099917) (lf 8199099917)) (node (lf 17070649) (lf 31733897228) (lf 17070649) (lf 17070649)) (node (lf 27576901) (lf 7329778860313636) (lf 27576901) (lf 27576901))) (node (node (lf 13380115) (lf 211867) (lf 13380115) (lf 13380115)) (node (lf 25681548943) (lf 17475986583582) (lf 25681548943) (lf 25681548943)) (node (lf 31329723081) (lf 7328125834763272) (lf 31329723081) (lf 31329723081)) (node (lf 6561611424266754092) (lf 8597103728156710) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 29577262228) (lf 27680349219) (lf 29577262228) (lf 29577262228)) (node (lf 30702117) (lf 8952246791880748) (lf 30702117) (lf 30702117)) (node (lf 14390073069712) (lf 12251944200204) (lf 14390073069712) (lf 14390073069712)) (node (lf 33353271) (lf 8175442626375730) (lf 33353271) (lf 33353271)))) (node (node (node (lf 69127) (lf 208141) (lf 69127) (lf 69127)) (node (lf 22726658697) (lf 19359920144) (lf 22726658697) (lf 22726658697)) (node (lf 16021037) (lf 25802371136) (lf 16021037) (lf 16021037)) (node (lf 25475669) (lf 8316175283941390) (lf 25475669) (lf 25475669))) (node (node (lf 6316367371) (lf 216397) (lf 6316367371) (lf 6316367371)) (node (lf 25412589221) (lf 6133646834028574) (lf 25412589221) (lf 25412589221)) (node (lf 101059) (lf 16795915315236) (lf 101059) (lf 101059)) (node (lf 64342693) (lf 6697147352768548) (lf 64342693) (lf 64342693))) (node (node (lf 14588969297028) (lf 26212364312) (lf 14588969297028) (lf 14588969297028)) (node (lf 17064489) (lf 7894516061208616) (lf 17064489) (lf 17064489)) (node (lf 5984585725245949964) (lf 7329775102217224) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17486886587598) (lf 6626779413372970) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 25461279) (lf 51181688) (lf 25461279) (lf 25461279)) (node (lf 24878343847) (lf 14179597589550) (lf 24878343847) (lf 24878343847)) (node (lf 32940337813) (lf 16789594458124) (lf 32940337813) (lf 32940337813)) (node (lf 33356411) (lf 8176268065409080) (lf 33356411) (lf 33356411)))) (node (node (node (lf 5509489161) (lf 207141) (lf 5509489161) (lf 5509489161)) (node (lf 6486041818646664) (lf 7470652178059288) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 17062196767) (lf 15420575760460) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 6485214337452052) (lf 130783) (lf 130783))) (node (node (lf 7259959083474570) (lf 210267) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 6589011471) (lf 7893277768440862) (lf 6589011471) (lf 6589011471)) (node (lf 7473132551373956) (lf 15348380230704) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119401) (lf 6627328363884580) (lf 119401) (lf 119401))) (node (node (lf 14955029) (lf 14044990838828) (lf 14955029) (lf 14955029)) (node (lf 13217941246096) (lf 17477328760872) (lf 13217941246096) (lf 13217941246096)) (node (lf 32132931271) (lf 7330599735944200) (lf 32132931271) (lf 32132931271)) (node (lf 28627505) (lf 8316453919946794) (lf 28627505) (lf 28627505))) (node (node (lf 11815429) (lf 10877037198352) (lf 11815429) (lf 11815429)) (node (lf 17068599) (lf 13218599698486) (lf 17068599) (lf 17068599)) (node (lf 111303) (lf 12668020744204) (lf 111303) (lf 111303)) (node (lf 6885977045520137278) (lf 8390123615475772) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 83589) (lf 32830049) (lf 83589) (lf 83589)) (node (lf 6415535501558918) (lf 12526303603728) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 24878076056) (lf 13768892387386) (lf 24878076056) (lf 24878076056)) (node (lf 23368217) (lf 13494268229644) (lf 23368217) (lf 23368217))) (node (node (lf 5921439234722948) (lf 219445) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8245948290520738) (lf 12527377345560) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275686063) (lf 14527762571272) (lf 34275686063) (lf 34275686063)) (node (lf 118467) (lf 8597238751192084) (lf 118467) (lf 118467))) (node (node (lf 21242377) (lf 213369) (lf 21242377) (lf 21242377)) (node (lf 25682075307) (lf 14040012199966) (lf 25682075307) (lf 25682075307)) (node (lf 5912387943877872708) (lf 9776422983688) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248651) (lf 8600951750447140) (lf 62248651) (lf 62248651))) (node (node (lf 95899) (lf 15418975371328) (lf 95899) (lf 95899)) (node (lf 16016917) (lf 13767012290604) (lf 16016917) (lf 16016917)) (node (lf 25469457) (lf 8388192490790920) (lf 25469457) (lf 25469457)) (node (lf 31779413) (lf 8316454725253168) (lf 31779413) (lf 31779413)))) (node (node (node (lf 18092549) (lf 209815) (lf 18092549) (lf 18092549)) (node (lf 7663276581) (lf 7262018771392528) (lf 7663276581) (lf 7663276581)) (node (lf 25684698779) (lf 7472856570040384) (lf 25684698779) (lf 25684698779)) (node (lf 113307) (lf 7329638468569102) (lf 113307) (lf 113307))) (node (node (lf 13904191757451) (lf 222127) (lf 13904191757451) (lf 13904191757451)) (node (lf 6588484109) (lf 14176644799512) (lf 6588484109) (lf 6588484109)) (node (lf 25954187961) (lf 16385203297294) (lf 25954187961) (lf 25954187961)) (node (lf 28625445) (lf 6204153822991396) (lf 28625445) (lf 28625445))) (node (node (lf 47000211) (lf 14044983498768) (lf 47000211) (lf 47000211)) (node (lf 32128196263) (lf 11842331105320) (lf 32128196263) (lf 32128196263)) (node (lf 8177644761352328) (lf 8313700577454088) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31871047852) (lf 6697697377021990) (lf 31871047852) (lf 31871047852))) (node (node (lf 5155429569463331854) (lf 28496949332) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 10844766130430996) (lf 6556823522405422) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 43603) (lf 16787446966284) (lf 43603) (lf 43603)) (node (lf 66973415) (lf 8316592432643122) (lf 66973415) (lf 66973415)))) (node (node (node (lf 10231303) (lf 213273) (lf 10231303) (lf 10231303)) (node (lf 31319216807) (lf 6062590089247768) (lf 31319216807) (lf 31319216807)) (node (lf 11126791401141292) (lf 7895344989902920) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 32815693) (lf 7331287736023054) (lf 32815693) (lf 32815693))) (node (node (lf 23526186635) (lf 216399) (lf 23526186635) (lf 23526186635)) (node (lf 31856089765) (lf 7892865451577374) (lf 31856089765) (lf 31856089765)) (node (lf 11428729413) (lf 15349988228134) (lf 11428729413) (lf 11428729413)) (node (lf 29151847) (lf 8315628480913444) (lf 29151847) (lf 29151847))) (node (node (lf 40185491) (lf 13425303909406) (lf 40185491) (lf 40185491)) (node (lf 25950510761) (lf 13766475419688) (lf 25950510761) (lf 25950510761)) (node (lf 31864494789) (lf 6626362533106696) (lf 31864494789) (lf 31864494789)) (node (lf 17486885526702) (lf 8315629286219818) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 25461265) (lf 6132545443344400) (lf 25461265) (lf 25461265)) (node (lf 25683650215) (lf 14591915501614) (lf 25683650215) (lf 25683650215)) (node (lf 7755433910044820) (lf 16240104983564) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66975467) (lf 8600954434801720) (lf 66975467) (lf 66975467)))) (node (node (node (lf 4757210232804084740) (lf 202023) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8175442375036040) (lf 8948395816800280) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17062190623) (lf 14596209420366) (lf 17062190623) (lf 17062190623)) (node (lf 15491736383696) (lf 8596276678510612) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 2285640201) (lf 220075) (lf 2285640201) (lf 2285640201)) (node (lf 14911036967) (lf 6767927609027614) (lf 14911036967) (lf 14911036967)) (node (lf 20746823) (lf 16246162642992) (lf 20746823) (lf 20746823)) (node (lf 16267907625) (lf 8316178236731428) (lf 16267907625) (lf 16267907625))) (node (node (lf 20574972553) (lf 14044991363118) (lf 20574972553) (lf 20574972553)) (node (lf 30174771) (lf 7893279647489068) (lf 30174771) (lf 30174771)) (node (lf 8389164252632262) (lf 6697693350490120) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 53809) (lf 8599303288299562) (lf 53809) (lf 53809))) (node (node (lf 30780246661) (lf 6555857423192080) (lf 30780246661) (lf 30780246661)) (node (lf 7664849433) (lf 14043233425462) (lf 7664849433) (lf 7664849433)) (node (lf 126675) (lf 14317294477324) (lf 126675) (lf 126675)) (node (lf 17557085609182) (lf 8317831799152708) (lf 17557085609182) (lf 17557085609182))))) (node (node (node (node (lf 83591) (lf 32817729) (lf 83591) (lf 83591)) (node (lf 8104935922943110) (lf 12801181512720) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8202774059) (lf 8950874281383994) (lf 8202774059) (lf 8202774059)) (node (lf 56994457) (lf 16380497262604) (lf 56994457) (lf 56994457))) (node (node (lf 7048439728771718) (lf 214327) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 88621) (lf 12802255254552) (lf 88621) (lf 88621)) (node (lf 34275683999) (lf 28364526604) (lf 34275683999) (lf 34275683999)) (node (lf 120483) (lf 8597925945964564) (lf 120483) (lf 120483))) (node (node (lf 28089589385) (lf 221561) (lf 28089589385) (lf 28089589385)) (node (lf 23802498703) (lf 7895889108576286) (lf 23802498703) (lf 23802498703)) (node (lf 31325523653) (lf 12662652016648) (lf 31325523653) (lf 31325523653)) (node (lf 62772907) (lf 6626366559638566) (lf 62772907) (lf 62772907))) (node (node (lf 49100435) (lf 25812596800) (lf 49100435) (lf 49100435)) (node (lf 30696981) (lf 14041891248172) (lf 30696981) (lf 30696981)) (node (lf 30253883081) (lf 11289062546444) (lf 30253883081) (lf 30253883081)) (node (lf 64349412) (lf 8598067143015472) (lf 64349412) (lf 64349412)))) (node (node (node (lf 18098693) (lf 198921) (lf 18098693) (lf 18098693)) (node (lf 14107824677) (lf 7895474912664592) (lf 14107824677) (lf 14107824677)) (node (lf 33737762475) (lf 14044575602752) (lf 33737762475) (lf 33737762475)) (node (lf 108235) (lf 8385307078052878) (lf 108235) (lf 108235))) (node (node (lf 9434636550935556) (lf 206149) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 14642600461) (lf 14588962711576) (lf 14642600461) (lf 14642600461)) (node (lf 13288409755824) (lf 14523474927652) (lf 13288409755824) (lf 13288409755824)) (node (lf 62247653) (lf 6696735035905060) (lf 62247653) (lf 62247653))) (node (node (lf 22293011) (lf 17480957361168) (lf 22293011) (lf 22293011)) (node (lf 90673) (lf 8948810281147432) (lf 90673) (lf 90673)) (node (lf 54368971) (lf 6274106492733448) (lf 54368971) (lf 54368971)) (node (lf 33349199) (lf 7331290957248550) (lf 33349199) (lf 33349199))) (node (node (lf 15281266963606) (lf 30115950688) (lf 15281266963606) (lf 15281266963606)) (node (lf 8470687283) (lf 7894104549651502) (lf 8470687283) (lf 8470687283)) (node (lf 108179) (lf 12254091692044) (lf 108179) (lf 108179)) (node (lf 31780457) (lf 8319478650687538) (lf 31780457) (lf 31780457)))) (node (node (node (lf 52236935) (lf 210207) (lf 52236935) (lf 52236935)) (node (lf 23800924809) (lf 7892177451498520) (lf 23800924809) (lf 23800924809)) (node (lf 50690733) (lf 14595405162568) (lf 50690733) (lf 50690733)) (node (lf 58043085) (lf 8317824551395342) (lf 58043085) (lf 58043085))) (node (node (lf 27824824975) (lf 214357) (lf 27824824975) (lf 27824824975)) (node (lf 8316454742348964) (lf 6133921711937566) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 28642218693) (lf 14525087119402) (lf 28642218693) (lf 28642218693)) (node (lf 62771943) (lf 6626916047021092) (lf 62771943) (lf 62771943))) (node (node (lf 41758355) (lf 26213937182) (lf 41758355) (lf 41758355)) (node (lf 23801975441) (lf 14041354377256) (lf 23801975441) (lf 23801975441)) (node (lf 15146256012484) (lf 6486037360566280) (lf 15146256012484) (lf 15146256012484)) (node (lf 29153841) (lf 8315766725174314) (lf 29153841) (lf 29153841))) (node (node (lf 22051) (lf 7891764060893200) (lf 22051) (lf 22051)) (node (lf 33199842983) (lf 23386452014) (lf 33199842983) (lf 33199842983)) (node (lf 42567) (lf 12942094390284) (lf 42567) (lf 42567)) (node (lf 17488499299514) (lf 8386962519522364) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 4758337233298133508) (lf 199979) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 6320051723) (lf 11840182573080) (lf 6320051723) (lf 6320051723)) (node (lf 25954186927) (lf 17482429036622) (lf 25954186927) (lf 25954186927)) (node (lf 30257295568) (lf 6274520420209684) (lf 30257295568) (lf 30257295568))) (node (node (lf 4464137) (lf 207203) (lf 4464137) (lf 4464137)) (node (lf 8468059687) (lf 12528183700510) (lf 8468059687) (lf 8468059687)) (node (lf 52792967) (lf 16247773780018) (lf 52792967) (lf 52792967)) (node (lf 31333140648) (lf 7331290688813092) (lf 31333140648) (lf 31333140648))) (node (node (lf 29173822101) (lf 24470417462) (lf 29173822101) (lf 29173822101)) (node (lf 32664022707) (lf 7893829403307052) (lf 32664022707) (lf 32664022707)) (node (lf 107089) (lf 8386543223336968) (lf 107089) (lf 107089)) (node (lf 30729779) (lf 6626917657633840) (lf 30729779) (lf 30729779))) (node (node (lf 15690632610948) (lf 11564230922256) (lf 15690632610948) (lf 15690632610948)) (node (lf 17068569) (lf 14592988194870) (lf 17068569) (lf 17068569)) (node (lf 114327) (lf 16791205077004) (lf 114327) (lf 114327)) (node (lf 8989227831901374) (lf 8601235755161704) (lf 8989227831901374) (lf 8989227831901374)))))) (node (node (node (node (node (lf 9735) (lf 65145) (lf 9735) (lf 9735)) (node (lf 5299825684777029154) (lf 11839108831248) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16255308313) (lf 8952248134058038) (lf 16255308313) (lf 16255308313)) (node (lf 111193) (lf 16241715602444) (lf 111193) (lf 111193))) (node (node (lf 20573393541) (lf 201009) (lf 20573393541) (lf 20573393541)) (node (lf 5372024290913567754) (lf 11977621527576) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34276212407) (lf 17483234340948) (lf 34276212407) (lf 34276212407)) (node (lf 118501) (lf 6486038971179028) (lf 118501) (lf 118501))) (node (node (lf 4463113) (lf 199021) (lf 4463113) (lf 4463113)) (node (lf 14910510607) (lf 12803061609502) (lf 14910510607) (lf 14910510607)) (node (lf 14112034373) (lf 16795920558136) (lf 14112034373) (lf 14112034373)) (node (lf 120427) (lf 8316590553594916) (lf 120427) (lf 120427))) (node (node (lf 7612489329617032) (lf 15418170064954) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16655124874386) (lf 12804939609132) (lf 16655124874386) (lf 16655124874386)) (node (lf 25469519) (lf 8386818101245960) (lf 25469519) (lf 25469519)) (node (lf 64874163) (lf 8175442357940272) (lf 64874163) (lf 64874163)))) (node (node (node (lf 83603) (lf 197891) (lf 83603) (lf 83603)) (node (lf 14103629349) (lf 8950044010512400) (lf 14103629349) (lf 14103629349)) (node (lf 25685227179) (lf 14593526114362) (lf 25685227179) (lf 25685227179)) (node (lf 48733) (lf 16798721298444) (lf 48733) (lf 48733))) (node (node (lf 11279883) (lf 215355) (lf 11279883) (lf 11279883)) (node (lf 8199099941) (lf 7472851201331224) (lf 8199099941) (lf 8199099941)) (node (lf 17071677) (lf 29980392460) (lf 17071677) (lf 17071677)) (node (lf 117349) (lf 6274247689784356) (lf 117349) (lf 117349))) (node (node (lf 14317311564936) (lf 215421) (lf 14317311564936) (lf 14317311564936)) (node (lf 25681548967) (lf 15414401744926) (lf 25681548967) (lf 25681548967)) (node (lf 28104297097) (lf 6483700898339848) (lf 28104297097) (lf 28104297097)) (node (lf 32823853) (lf 6626778876502054) (lf 32823853) (lf 32823853))) (node (node (lf 57750676) (lf 14183643782220) (lf 57750676) (lf 57750676)) (node (lf 30700069) (lf 14591647066156) (lf 30700069) (lf 30700069)) (node (lf 30253882001) (lf 11289867855884) (lf 30253882001) (lf 30253882001)) (node (lf 33354359) (lf 8390122004863024) (lf 33354359) (lf 33354359)))) (node (node (node (lf 43330181) (lf 199949) (lf 43330181) (lf 43330181)) (node (lf 14107824649) (lf 15412521648144) (lf 14107824649) (lf 14107824649)) (node (lf 8809037429298330) (lf 15418964099136) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128667) (lf 8386131711779854) (lf 128667) (lf 128667))) (node (node (lf 6316368399) (lf 216393) (lf 6316368399) (lf 6316368399)) (node (lf 23801976485) (lf 20433661976) (lf 23801976485) (lf 23801976485)) (node (lf 25953398960) (lf 15349987703844) (lf 25953398960) (lf 25953398960)) (node (lf 62245573) (lf 6274934884556836) (lf 62245573) (lf 62245573))) (node (node (lf 40184453) (lf 20432569880) (lf 40184453) (lf 40184453)) (node (lf 12868137) (lf 7894103744345128) (lf 12868137) (lf 12868137)) (node (lf 14651005453) (lf 6203875186985992) (lf 14651005453) (lf 14651005453)) (node (lf 34288291535) (lf 8600952018882598) (lf 34288291535) (lf 34288291535))) (node (node (lf 25443865) (lf 17484854656096) (lf 25443865) (lf 25443865)) (node (lf 5588619561984091158) (lf 13217524908078) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128983214411523092) (lf 15964957591564) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31765049) (lf 8386824543696952) (lf 31765049) (lf 31765049)))) (node (node (node (lf 6977933276680327) (lf 198949) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 24876765833) (lf 6555858496933912) (lf 24876765833) (lf 24876765833)) (node (lf 17062196791) (lf 14183625169996) (lf 17062196791) (lf 17062196791)) (node (lf 48671) (lf 5992633124538388) (lf 48671) (lf 48671))) (node (node (lf 6132957785691270) (lf 217431) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 89647) (lf 8948671500015646) (lf 89647) (lf 89647)) (node (lf 28642216581) (lf 16246161070122) (lf 28642216581) (lf 28642216581)) (node (lf 62770855) (lf 8315765919867940) (lf 62770855) (lf 62770855))) (node (node (lf 6414433838244998) (lf 26216558632) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 12186746441872) (lf 15415743922216) (lf 12186746441872) (lf 12186746441872)) (node (lf 6020685853485732934) (lf 8315624722817032) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 56881) (lf 8597654020845610) (lf 56881) (lf 56881))) (node (node (lf 91811) (lf 6766276462525456) (lf 91811) (lf 91811)) (node (lf 8668436978551958) (lf 12806282834998) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6165082517612825622) (lf 16378081334284) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6849877879488034876) (lf 8319479992864828) (lf 6849877879488034876) (lf 6849877879488034876))))) (node (node (node (node (lf 69253) (lf 65089) (lf 69253) (lf 69253)) (node (lf 24607806119) (lf 11976547785744) (lf 24607806119) (lf 24607806119)) (node (lf 25952604825) (lf 13219135520826) (lf 25952604825) (lf 25952604825)) (node (lf 23374361) (lf 16242520911884) (lf 23374361) (lf 23374361))) (node (node (lf 27017945737) (lf 211253) (lf 27017945737) (lf 27017945737)) (node (lf 31590275755) (lf 7190139271932952) (lf 31590275755) (lf 31590275755)) (node (lf 25684700831) (lf 17484844955744) (lf 25684700831) (lf 25684700831)) (node (lf 117411) (lf 6626913899537428) (lf 117411) (lf 117411))) (node (node (lf 21242381) (lf 212339) (lf 21242381) (lf 21242381)) (node (lf 14914706959) (lf 13765133242398) (lf 14914706959) (lf 14914706959)) (node (lf 10890807817) (lf 16799258171475) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 8317827504185380) (lf 29152811) (lf 29152811))) (node (node (lf 81563) (lf 25007290426) (lf 81563) (lf 81563)) (node (lf 14968341) (lf 13217257521196) (lf 14968341) (lf 14968341)) (node (lf 21273105) (lf 8176261622958088) (lf 21273105) (lf 21273105)) (node (lf 30729813) (lf 6909079831214128) (lf 30729813) (lf 30729813)))) (node (node (node (lf 3412485) (lf 203659) (lf 3412485) (lf 3412485)) (node (lf 7661178377) (lf 7895062595801104) (lf 7661178377) (lf 7661178377)) (node (lf 25416259227) (lf 24997064762) (lf 25416259227) (lf 25416259227)) (node (lf 113363) (lf 6203738553337870) (lf 113363) (lf 113363))) (node (node (lf 53288587) (lf 197951) (lf 53288587) (lf 53288587)) (node (lf 14645746219) (lf 14039206893592) (lf 14645746219) (lf 14645746219)) (node (lf 17068593) (lf 14522663851022) (lf 17068593) (lf 17068593)) (node (lf 27576869) (lf 8174203796737060) (lf 27576869) (lf 27576869))) (node (node (lf 4938833749578622995) (lf 215423) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32128196267) (lf 17475986585630) (lf 32128196267) (lf 32128196267)) (node (lf 29180138121) (lf 5991532002289672) (lf 29180138121) (lf 29180138121)) (node (lf 31871060172) (lf 8175028698899494) (lf 31871060172) (lf 31871060172))) (node (node (lf 57768084) (lf 27680349251) (lf 57768084) (lf 57768084)) (node (lf 30702101) (lf 23118016556) (lf 30702101) (lf 30702101)) (node (lf 15421268400272) (lf 12664262633484) (lf 15421268400272) (lf 15421268400272)) (node (lf 31247927) (lf 8316180115779634) (lf 31247927) (lf 31247927)))) (node (node (node (lf 3936775) (lf 206095) (lf 3936775) (lf 3936775)) (node (lf 31317118629) (lf 17474107535376) (lf 31317118629) (lf 31317118629)) (node (lf 32799291) (lf 17480549986368) (lf 32799291) (lf 32799291)) (node (lf 32817757) (lf 8386544028643342) (lf 32817757) (lf 32817757))) (node (node (lf 10615537167) (lf 210255) (lf 10615537167) (lf 10615537167)) (node (lf 31855040165) (lf 6415121812836382) (lf 31855040165) (lf 31855040165)) (node (lf 102083) (lf 16797525927972) (lf 102083) (lf 102083)) (node (lf 60132005) (lf 6908253586874404) (lf 60132005) (lf 60132005))) (node (node (lf 8139287) (lf 21917399064) (lf 8139287) (lf 8139287)) (node (lf 5478632320136138768) (lf 13216719601704) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 5984586550283110412) (lf 8174200038640648) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17486886587566) (lf 6697148158074922) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 17052177) (lf 34142485624) (lf 17052177) (lf 17052177)) (node (lf 24878343831) (lf 14179598638126) (lf 24878343831) (lf 24878343831)) (node (lf 32941386389) (lf 11704602217484) (lf 32941386389) (lf 32941386389)) (node (lf 32831035) (lf 8317005554812984) (lf 32831035) (lf 32831035)))) (node (node (node (lf 9804456457) (lf 208165) (lf 9804456457) (lf 9804456457)) (node (lf 8175442375036068) (lf 7892864646271000) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 8470158879) (lf 27412983884) (lf 8470158879) (lf 8470158879)) (node (lf 114335) (lf 6625951826855956) (lf 114335) (lf 114335))) (node (node (lf 7259959083474566) (lf 215387) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14911036971) (lf 11978426833950) (lf 14911036971) (lf 14911036971)) (node (lf 8036082504795268) (lf 15349185540144) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31773257) (lf 6697697108586532) (lf 31773257) (lf 31773257))) (node (node (lf 7656974857) (lf 26217607212) (lf 7656974857) (lf 7656974857)) (node (lf 91699) (lf 17477328762920) (lf 91699) (lf 91699)) (node (lf 32132931215) (lf 8315762161771528) (lf 32132931215) (lf 32132931215)) (node (lf 55889) (lf 8386822664648746) (lf 55889) (lf 55889))) (node (node (lf 5263725831013024772) (lf 8947707548285968) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14970409) (lf 13768355516470) (lf 14970409) (lf 14970409)) (node (lf 126681) (lf 12942899699724) (lf 126681) (lf 126681)) (node (lf 34291445487) (lf 8601229849581628) (lf 34291445487) (lf 34291445487))))) (node (node (node (node (lf 99973) (lf 32830017) (lf 99973) (lf 99973)) (node (lf 8104935923207842) (lf 12526304652304) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25818386584) (lf 7895343110854714) (lf 25818386584) (lf 25818386584)) (node (lf 31765017) (lf 14318905096204) (lf 31765017) (lf 31765017))) (node (node (lf 7047339141565572) (lf 220469) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8245123388097674) (lf 12527378394136) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275686047) (lf 15352396292104) (lf 34275686047) (lf 34275686047)) (node (lf 118435) (lf 6627326216400916) (lf 118435) (lf 118435))) (node (node (lf 10884489737) (lf 215971) (lf 10884489737) (lf 10884489737)) (node (lf 23802500751) (lf 8950870523287582) (lf 23802500751) (lf 23802500751)) (node (lf 5911824443228325896) (lf 10188741416968) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248619) (lf 8390120394250276) (lf 62248619) (lf 62248619))) (node (node (lf 41760403) (lf 15419385626688) (lf 41760403) (lf 41760403)) (node (lf 30702131) (lf 13767013339180) (lf 30702131) (lf 30702131)) (node (lf 28105874121) (lf 8599298724896776) (lf 28105874121) (lf 28105874121)) (node (lf 32827989) (lf 8386823469955120) (lf 32827989) (lf 32827989)))) (node (node (node (lf 9705989) (lf 218023) (lf 9705989) (lf 9705989)) (node (lf 6587435529) (lf 7895337473710096) (lf 6587435529) (lf 6587435529)) (node (lf 25684694683) (lf 13769696645184) (lf 25684694683) (lf 25684694683)) (node (lf 114379) (lf 8314800894396430) (lf 114379) (lf 114379))) (node (node (lf 10339228171) (lf 198981) (lf 10339228171) (lf 10339228171)) (node (lf 14642600485) (lf 14176645848088) (lf 14642600485) (lf 14642600485)) (node (lf 25954187953) (lf 14522665423892) (lf 25954187953) (lf 25954187953)) (node (lf 30722629) (lf 6274522567693348) (lf 30722629) (lf 30722629))) (node (node (lf 47001235) (lf 15419373043728) (lf 47001235) (lf 47001235)) (node (lf 32123997839) (lf 7189591663598632) (lf 32123997839) (lf 32123997839)) (node (lf 8177645701663880) (lf 5851894024521736) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16317982808236) (lf 8175441015762982) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 25677346447) (lf 28505337940) (lf 25677346447) (lf 25677346447)) (node (lf 10844765591980052) (lf 6767929756511278) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 109267) (lf 11429454825484) (lf 109267) (lf 109267)) (node (lf 66973367) (lf 8598067411450930) (lf 66973367) (lf 66973367)))) (node (node (node (lf 37556871) (lf 217369) (lf 37556871) (lf 37556871)) (node (lf 24874667657) (lf 6414433812757528) (lf 24874667657) (lf 24874667657)) (node (lf 25953662637) (lf 14045649344584) (lf 25953662637) (lf 25953662637)) (node (lf 59095765) (lf 8175712672446478) (lf 59095765) (lf 59095765))) (node (node (lf 21378702983) (lf 221519) (lf 21378702983) (lf 21378702983)) (node (lf 31859237549) (lf 11566109970462) (lf 31859237549) (lf 31859237549)) (node (lf 5840188786643076100) (lf 14523476500522) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27577927) (lf 8385997225615396) (lf 27577927) (lf 27577927))) (node (node (lf 41759383) (lf 13426109218846) (lf 41759383) (lf 41759383)) (node (lf 23802499729) (lf 13766476468264) (lf 23802499729) (lf 23802499729)) (node (lf 31867642573) (lf 6696731277808648) (lf 31867642573) (lf 31867642573)) (node (lf 8953285932850350) (lf 8597104265027626) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 19804110994448) (lf 6414020422152208) (lf 19804110994448) (lf 19804110994448)) (node (lf 25683650199) (lf 15416548180014) (lf 25683650199) (lf 25683650199)) (node (lf 8600134121530516) (lf 12117457523724) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66975419) (lf 8390123078604856) (lf 66975419) (lf 66975419)))) (node (node (node (lf 4758337232222555140) (lf 204071) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8175442375035016) (lf 6133920906631192) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 5730834862954798110) (lf 14596210468942) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 15491736383696) (lf 8174201649253396) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 4464141) (lf 197987) (lf 4464141) (lf 4464141)) (node (lf 8468585999) (lf 7471615056047134) (lf 8468585999) (lf 8468585999)) (node (lf 27038279) (lf 16247773255728) (lf 27038279) (lf 27038279)) (node (lf 6489412817325690920) (lf 8386546981433380) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 24870465161) (lf 12806293058614) (lf 24870465161) (lf 24870465161)) (node (lf 30176819) (lf 11980305882156) (lf 30176819) (lf 30176819)) (node (lf 7825252091006094) (lf 7331012052807688) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 27566641) (lf 8319477576945706) (lf 27566641) (lf 27566641))) (node (node (lf 11842341913732) (lf 6766963657297936) (lf 11842341913732) (lf 11842341913732)) (node (lf 16255315497) (lf 8950873744513078) (lf 16255315497) (lf 16255315497)) (node (lf 108183) (lf 15966568210444) (lf 108183) (lf 108183)) (node (lf 17557085600958) (lf 8319481066606660) (lf 17557085600958) (lf 17557085600958))))) (node (node (node (node (lf 99975) (lf 62049) (lf 99975) (lf 99975)) (node (lf 86569) (lf 12801182561296) (lf 86569) (lf 86569)) (node (lf 8471209515) (lf 14181208202298) (lf 8471209515) (lf 8471209515)) (node (lf 59093705) (lf 16243326221324) (lf 59093705) (lf 59093705))) (node (node (lf 7048439728771716) (lf 219447) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6588487205) (lf 12802256303128) (lf 6588487205) (lf 6588487205)) (node (lf 34275679903) (lf 28366102540) (lf 34275679903) (lf 34275679903)) (node (lf 124611) (lf 8598063384919060) (lf 124611) (lf 124611))) (node (node (lf 28097979023) (lf 199555) (lf 28097979023) (lf 28097979023)) (node (lf 32124526247) (lf 14589766969374) (lf 32124526247) (lf 32124526247)) (node (lf 31327621831) (lf 12937530972168) (lf 31327621831) (lf 31327621831)) (node (lf 65918635) (lf 8174478943081510) (lf 65918635) (lf 65918635))) (node (node (lf 49100427) (lf 26222852160) (lf 49100427) (lf 49100427)) (node (lf 16020005) (lf 14179329154092) (lf 16020005) (lf 16020005)) (node (lf 28105872017) (lf 11701380979724) (lf 28105872017) (lf 28105872017)) (node (lf 64349396) (lf 8176266991667248) (lf 64349396) (lf 64349396)))) (node (node (node (lf 18106885) (lf 200969) (lf 18106885) (lf 18106885)) (node (lf 14103628297) (lf 14175571057680) (lf 14103628297) (lf 14103628297)) (node (lf 6697975103968410) (lf 14182013508672) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128723) (lf 6626363338413070) (lf 128723) (lf 128723))) (node (node (lf 4830535838627795972) (lf 209221) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8199096845) (lf 8951419473799192) (lf 8199096845) (lf 8199096845)) (node (lf 13288409755824) (lf 15348108648484) (lf 13288409755824) (lf 13288409755824)) (node (lf 64344805) (lf 8174478674646052) (lf 64344805) (lf 64344805))) (node (node (lf 22295061) (lf 11222520970264) (lf 22295061) (lf 22295061)) (node (lf 8737021485) (lf 6556822717099048) (lf 8737021485) (lf 8737021485)) (node (lf 53843595) (lf 6625950216243208) (lf 53843595) (lf 53843595)) (node (lf 33349167) (lf 8175715893671974) (lf 33349167) (lf 33349167))) (node (node (lf 15281266963598) (lf 30097326115) (lf 15281266963598) (lf 15281266963598)) (node (lf 7664854567) (lf 12805209093166) (lf 7664854567) (lf 7664854567)) (node (lf 109141) (lf 12666410125324) (lf 109141) (lf 109141)) (node (lf 31779433) (lf 8601228507404338) (lf 31779433) (lf 31779433)))) (node (node (node (lf 43851399) (lf 213279) (lf 43851399) (lf 43851399)) (node (lf 31319216805) (lf 10878109891608) (lf 31319216805) (lf 31319216805)) (node (lf 25819444396) (lf 26876112968) (lf 25819444396) (lf 25819444396)) (node (lf 113365) (lf 8599299530203150) (lf 113365) (lf 113365))) (node (node (lf 27829019279) (lf 217429) (lf 27829019279) (lf 27829019279)) (node (lf 16241464267940) (lf 6415396690745374) (lf 16241464267940) (lf 16241464267940)) (node (lf 30789702341) (lf 14525355555882) (lf 30789702341) (lf 30789702341)) (node (lf 64869095) (lf 6697284791723044) (lf 64869095) (lf 64869095))) (node (node (lf 48049811) (lf 21918971934) (lf 48049811) (lf 48049811)) (node (lf 25950509713) (lf 14178792283176) (lf 25950509713) (lf 25950509713)) (node (lf 16245767640260) (lf 6626774849970184) (lf 16245767640260) (lf 16245767640260)) (node (lf 56937) (lf 8597241703982122) (lf 56937) (lf 56937))) (node (node (lf 26147) (lf 10464719286288) (lf 26147) (lf 26147)) (node (lf 25683644055) (lf 17478134067246) (lf 25683644055) (lf 25683644055)) (node (lf 61011) (lf 13079533868044) (lf 61011) (lf 61011)) (node (lf 32828013) (lf 8317006091683900) (lf 32828013) (lf 32828013)))) (node (node (node (lf 20573393543) (lf 203051) (lf 20573393543) (lf 20573393543)) (node (lf 14373640747) (lf 11840183621656) (lf 14373640747) (lf 14373640747)) (node (lf 25954186911) (lf 15421648453716) (lf 25954186911) (lf 25954186911)) (node (lf 52837) (lf 6485626654315540) (lf 52837) (lf 52837))) (node (node (lf 6581132809) (lf 209251) (lf 6581132809) (lf 6581132809)) (node (lf 6319525391) (lf 8949358694788126) (lf 6319525391) (lf 6319525391)) (node (lf 54365831) (lf 16795918985266) (lf 54365831) (lf 54365831)) (node (lf 16042568028328) (lf 8175715625236516) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 29173822089) (lf 26220228662) (lf 29173822089) (lf 29173822089)) (node (lf 32664020627) (lf 12530061700140) (lf 32664020627) (lf 32664020627)) (node (lf 10892384841) (lf 8597649457442824) (lf 10892384841) (lf 10892384841)) (node (lf 6669628066400871474) (lf 6908392636441648) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 15691169481860) (lf 11564231970832) (lf 15691169481860) (lf 15691169481860)) (node (lf 31752761) (lf 14592989243446) (lf 31752761) (lf 31752761)) (node (lf 126663) (lf 12668289180684) (lf 126663) (lf 126663)) (node (lf 33356409) (lf 8601373194116200) (lf 33356409) (lf 33356409)))))) (node (node (node (node (node (lf 34311) (lf 33354337) (lf 34311) (lf 34311)) (node (lf 5299825134215644166) (lf 11839109879824) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25952612009) (lf 24460193846) (lf 25952612009) (lf 25952612009)) (node (lf 25473621) (lf 16791473513484) (lf 25473621) (lf 25473621))) (node (node (lf 22720877189) (lf 199987) (lf 22720877189) (lf 22720877189)) (node (lf 5372024291182003210) (lf 11977622576152) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25954180767) (lf 17483234342996) (lf 25954180767) (lf 25954180767)) (node (lf 120549) (lf 8315626333429780) (lf 120549) (lf 120549))) (node (node (lf 6581131785) (lf 203117) (lf 6581131785) (lf 6581131785)) (node (lf 8468057615) (lf 8949633572697118) (lf 8468057615) (lf 8468057615)) (node (lf 9816541705) (lf 16247776925758) (lf 9816541705) (lf 9816541705)) (node (lf 29153899) (lf 8598065532402724) (lf 29153899) (lf 29153899))) (node (node (lf 14868143221896) (lf 15419384053818) (lf 14868143221896) (lf 14868143221896)) (node (lf 8527424342803602) (lf 12804940657708) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 21274129) (lf 8597924335351816) (lf 21274129) (lf 21274129)) (node (lf 65922739) (lf 8316179847344176) (lf 65922739) (lf 65922739)))) (node (node (node (lf 99987) (lf 199555) (lf 99987) (lf 99987)) (node (lf 7663276583) (lf 7191375148781584) (lf 7663276583) (lf 7663276583)) (node (lf 25416263339) (lf 15418158792762) (lf 25416263339) (lf 25416263339)) (node (lf 47691) (lf 16386939738124) (lf 47691) (lf 47691))) (node (node (lf 19668491) (lf 219451) (lf 19668491) (lf 19668491)) (node (lf 6051088909) (lf 13764327936024) (lf 6051088909) (lf 6051088909)) (node (lf 17071673) (lf 29985120268) (lf 17071673) (lf 17071673)) (node (lf 28627557) (lf 6485353923890212) (lf 28627557) (lf 28627557))) (node (node (lf 27963499150) (lf 219517) (lf 27963499150) (lf 27963499150)) (node (lf 23533014671) (lf 8952244912832542) (lf 23533014671) (lf 23533014671)) (node (lf 31329718981) (lf 6624438387743752) (lf 31329718981) (lf 31329718981)) (node (lf 28613165) (lf 8174891259944998) (lf 28613165) (lf 28613165))) (node (node (lf 29577262228) (lf 27431596108) (lf 29577262228) (lf 29577262228)) (node (lf 30700053) (lf 15416279744556) (lf 30700053) (lf 30700053)) (node (lf 30253879953) (lf 11702186289164) (lf 30253879953) (lf 30253879953)) (node (lf 31780407) (lf 8601228238968880) (lf 31780407) (lf 31780407)))) (node (node (node (lf 51718789) (lf 203021) (lf 51718789) (lf 51718789)) (node (lf 23800925861) (lf 15412522696720) (lf 23800925861) (lf 23800925861)) (node (lf 8809174868251802) (lf 15418965147712) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 8811378329097370) (lf 8597237945885710) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 10611335695) (lf 211277) (lf 10611335695) (lf 10611335695)) (node (lf 25413638827) (lf 17475181277208) (lf 25413638827) (lf 25413638827)) (node (lf 35395) (lf 16246159497252) (lf 35395) (lf 35395)) (node (lf 62245541) (lf 6486041118662692) (lf 62245541) (lf 62245541))) (node (node (lf 55915157) (lf 21917397016) (lf 55915157) (lf 55915157)) (node (lf 17064493) (lf 12804403786792) (lf 17064493) (lf 17064493)) (node (lf 14649952781) (lf 6485350165793800) (lf 14649952781) (lf 14649952781)) (node (lf 34288291503) (lf 6274935689863210) (lf 34288291503) (lf 34288291503))) (node (node (lf 17055249) (lf 17484863044704) (lf 17055249) (lf 17055249)) (node (lf 5588619561984085014) (lf 13217525956654) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128982939130169364) (lf 16239836547084) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 6777679273082794040) (lf 8597930777802808) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 70153) (lf 199973) (lf 70153) (lf 70153)) (node (lf 31321318057) (lf 6766964731039768) (lf 31321318057) (lf 31321318057)) (node (lf 8471207455) (lf 14595940984908) (lf 8471207455) (lf 8471207455)) (node (lf 115423) (lf 6203739358644244) (lf 115423) (lf 115423))) (node (node (lf 7258857692533894) (lf 218455) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6589011495) (lf 6415534129699870) (lf 6589011495) (lf 6589011495)) (node (lf 30789700229) (lf 16383600024618) (lf 30789700229) (lf 30789700229)) (node (lf 64868007) (lf 8386134664569892) (lf 64868007) (lf 64868007))) (node (node (lf 78361) (lf 14041878648867) (lf 78361) (lf 78361)) (node (lf 13217941772432) (lf 8952246255009832) (lf 13217941772432) (lf 13217941772432)) (node (lf 6020685853485730830) (lf 8385993467518984) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29139505) (lf 6697972791801898) (lf 29139505) (lf 29139505))) (node (node (lf 84517) (lf 7892176377756688) (lf 84517) (lf 84517)) (node (lf 8668436843023510) (lf 8949636793922614) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111315) (lf 16790399767564) (lf 111315) (lf 111315)) (node (lf 130687) (lf 8389848737566780) (lf 130687) (lf 130687))))) (node (node (node (node (lf 71301) (lf 33342017) (lf 71301) (lf 71301)) (node (lf 31052354215) (lf 11976548834320) (lf 31052354215) (lf 31052354215)) (node (lf 25818393768) (lf 13219136569402) (lf 25818393768) (lf 25818393768)) (node (lf 31769177) (lf 16792278822924) (lf 31769177) (lf 31769177))) (node (node (lf 27022140041) (lf 212277) (lf 27022140041) (lf 27022140041)) (node (lf 25144678027) (lf 7471614250740760) (lf 25144678027) (lf 25144678027)) (node (lf 34275686071) (lf 34124396664) (lf 34275686071) (lf 34275686071)) (node (lf 120551) (lf 6697282644239380) (lf 120551) (lf 120551))) (node (node (lf 10884489741) (lf 203659) (lf 10884489741) (lf 10884489741)) (node (lf 5444222897855681550) (lf 13765134290974) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14112033289) (lf 16799258171487) (lf 14112033289) (lf 14112033289)) (node (lf 62773995) (lf 8599302482993188) (lf 62773995) (lf 62773995))) (node (node (lf 79507) (lf 26221279290) (lf 79507) (lf 79507)) (node (lf 30700083) (lf 7191378906877996) (lf 30700083) (lf 30700083)) (node (lf 25469513) (lf 8177086256685064) (lf 25469513) (lf 25469513)) (node (lf 16808995413) (lf 7331292299425840) (lf 16808995413) (lf 16808995413)))) (node (node (node (lf 5509637) (lf 205711) (lf 5509637) (lf 5509637)) (node (lf 14107824679) (lf 13763254194192) (lf 14107824679) (lf 14107824679)) (node (lf 33738290859) (lf 17479744679994) (lf 33738290859) (lf 33738290859)) (node (lf 113355) (lf 6274107298039822) (lf 113355) (lf 113355))) (node (node (lf 44906123) (lf 201023) (lf 44906123) (lf 44906123)) (node (lf 14641550861) (lf 8950869717981208) (lf 14641550861) (lf 14641550861)) (node (lf 17068593) (lf 15348102881294) (lf 17068593) (lf 17068593)) (node (lf 30726757) (lf 8314941286140964) (lf 30726757) (lf 30726757))) (node (node (lf 39660179) (lf 13420736819216) (lf 39660179) (lf 39660179)) (node (lf 32123999887) (lf 6767241756432424) (lf 32123999887) (lf 32123999887)) (node (lf 31327621769) (lf 6624850704607240) (lf 31327621769) (lf 31327621769)) (node (lf 31871060140) (lf 8597241167111206) (lf 31871060140) (lf 31871060140))) (node (node (lf 81439) (lf 27700031566) (lf 81439) (lf 81439)) (node (lf 30689813) (lf 17477865631788) (lf 30689813) (lf 30689813)) (node (lf 15421268398224) (lf 15962810099724) (lf 15421268398224) (lf 15421268398224)) (node (lf 66973427) (lf 8597655094587442) (lf 66973427) (lf 66973427)))) (node (node (node (lf 10228231) (lf 212243) (lf 10228231) (lf 10228231)) (node (lf 24876765863) (lf 17474107537424) (lf 24876765863) (lf 24876765863)) (node (lf 32801341) (lf 17480549988416) (lf 32801341) (lf 32801341)) (node (lf 24422989) (lf 6697969033705486) (lf 24422989) (lf 24422989))) (node (node (lf 4865508142411944966) (lf 213327) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31859235499) (lf 6555859302240286) (lf 31859235499) (lf 31859235499)) (node (lf 104131) (lf 14522670142502) (lf 104131) (lf 104131)) (node (lf 8601235784829092) (lf 7330466055086116) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 14430743) (lf 26212366360) (lf 14430743) (lf 14430743)) (node (lf 25950510765) (lf 13216720650280) (lf 25950510765) (lf 25950510765)) (node (lf 31864494795) (lf 6204150064894984) (lf 31864494795) (lf 31864494795)) (node (lf 16455422287022) (lf 6908254392180778) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 25440785) (lf 34142485628) (lf 25440785) (lf 25440785)) (node (lf 33200369331) (lf 7895891256059950) (lf 33200369331) (lf 33200369331)) (node (lf 32939281045) (lf 12116920650764) (lf 32939281045) (lf 32939281045)) (node (lf 33355323) (lf 8598480533620792) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9808650761) (lf 197927) (lf 9808650761) (lf 9808650761)) (node (lf 8174891678910600) (lf 11565304664088) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17062194735) (lf 17482160599116) (lf 17062194735) (lf 17062194735)) (node (lf 115297) (lf 8174064210298900) (lf 115297) (lf 115297))) (node (node (lf 7259959083209862) (lf 218459) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8468586023) (lf 8948808938970142) (lf 8468586023) (lf 8468586023)) (node (lf 8036632260609156) (lf 14525088692272) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31773225) (lf 7331015810904100) (lf 31773225) (lf 31773225))) (node (node (lf 14955017) (lf 26217609260) (lf 14955017) (lf 14955017)) (node (lf 15494707) (lf 6767379732257836) (lf 15494707) (lf 15494707)) (node (lf 32132404879) (lf 8597237140579336) (lf 32132404879) (lf 32132404879)) (node (lf 55857) (lf 8316591358901290) (lf 55857) (lf 55857))) (node (node (lf 23264053893) (lf 6133644954980368) (lf 23264053893) (lf 23264053893)) (node (lf 14970393) (lf 7895342573983798) (lf 14970393) (lf 14970393)) (node (lf 111255) (lf 13080339177484) (lf 111255) (lf 111255)) (node (lf 34291441343) (lf 8600955240108094) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 71303) (lf 64097) (lf 71303) (lf 71303)) (node (lf 8104385361822854) (lf 7471888054907920) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 95803) (lf 14043769247802) (lf 95803) (lf 95803)) (node (lf 59093717) (lf 15968178829324) (lf 59093717) (lf 59093717))) (node (node (lf 7048438653193348) (lf 210231) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8245948021818506) (lf 7471889128649752) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25683648159) (lf 28362950668) (lf 25683648159) (lf 25683648159)) (node (lf 124651) (lf 8316176089247764) (lf 124651) (lf 124651))) (node (node (lf 21258769) (lf 217465) (lf 21258769) (lf 21258769)) (node (lf 32124526251) (lf 14177450105886) (lf 32124526251) (lf 32124526251)) (node (lf 5912387943877872648) (lf 11700575672328) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65920747) (lf 8601226628356132) (lf 65920747) (lf 65920747))) (node (node (lf 41760395) (lf 25812594752) (lf 41760395) (lf 41760395)) (node (lf 13388309) (lf 7895341231806508) (lf 13388309) (lf 13388309)) (node (lf 30253883085) (lf 8600947992350728) (lf 30253883085) (lf 30253883085)) (node (lf 30722645) (lf 8597929704060976) (lf 30722645) (lf 30722645)))) (node (node (node (lf 18094597) (lf 220075) (lf 18094597) (lf 18094597)) (node (lf 14105727525) (lf 14038132103184) (lf 14105727525) (lf 14105727525)) (node (lf 33738815147) (lf 13769697693760) (lf 33738815147) (lf 33738815147)) (node (lf 128735) (lf 8596275873204238) (lf 128735) (lf 128735))) (node (node (lf 10346570253) (lf 200005) (lf 10346570253) (lf 10346570253)) (node (lf 8200149517) (lf 7895888303269912) (lf 8200149517) (lf 8200149517)) (node (lf 25954185905) (lf 16787447004692) (lf 25954185905) (lf 25954185905)) (node (lf 30722597) (lf 6485628801799204) (lf 30722597) (lf 30722597))) (node (node (lf 47003283) (lf 26210267152) (lf 47003283) (lf 47003283)) (node (lf 8386960926002318) (lf 7893279110618152) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 104011) (lf 5992631513925640) (lf 104011) (lf 104011)) (node (lf 31869474988) (lf 8316178505166886) (lf 31869474988) (lf 31869474988))) (node (node (lf 25677344399) (lf 28505339988) (lf 25677344399) (lf 25677344399)) (node (lf 10844766130423828) (lf 12530330135598) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 108227) (lf 11704333781004) (lf 108227) (lf 108227)) (node (lf 64868023) (lf 8317829383233586) (lf 64868023) (lf 64868023)))) (node (node (node (lf 39654023) (lf 218393) (lf 39654023) (lf 39654023)) (node (lf 31321313959) (lf 6766277536267288) (lf 31321313959) (lf 31321313959)) (node (lf 50690747) (lf 14183087250504) (lf 50690747) (lf 50690747)) (node (lf 59095757) (lf 8316450161850382) (lf 59095757) (lf 59095757))) (node (node (lf 23526186631) (lf 211285) (lf 23526186631) (lf 23526186631)) (node (lf 31859235493) (lf 11566111019038) (lf 31859235493) (lf 31859235493)) (node (lf 5840189336398889988) (lf 14523744937002) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27577895) (lf 8597103459721252) (lf 27577895) (lf 27577895))) (node (node (lf 40185479) (lf 15419376713758) (lf 40185479) (lf 40185479)) (node (lf 25950510737) (lf 7473128226723880) (lf 25950510737) (lf 25950510737)) (node (lf 31867640517) (lf 7330049980126216) (lf 31867640517) (lf 31867640517)) (node (lf 29153897) (lf 6486179362923562) (lf 29153897) (lf 29153897))) (node (node (lf 18979) (lf 6554757911556112) (lf 18979) (lf 18979)) (node (lf 33201942195) (lf 15416549228590) (lf 33201942195) (lf 33201942195)) (node (lf 8600133718083732) (lf 12254897001484) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65922747) (lf 8601229312710712) (lf 65922747) (lf 65922747)))) (node (node (node (lf 4758337233296296964) (lf 207143) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 87595) (lf 7048714587756568) (lf 87595) (lf 87595)) (node (lf 5733016363415923758) (lf 27681419342) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 30257297624) (lf 8596414117465108) (lf 30257297624) (lf 30257297624))) (node (node (lf 6581132813) (lf 200035) (lf 6581132813) (lf 6581132813)) (node (lf 14914708015) (lf 7893827524258846) (lf 14914708015) (lf 14914708015)) (node (lf 19172871) (lf 16385212210224) (lf 19172871) (lf 19172871)) (node (lf 31332864681) (lf 8597653215539236) (lf 31332864681) (lf 31332864681))) (node (node (lf 24870464137) (lf 15417633194038) (lf 24870464137) (lf 24870464137)) (node (lf 5516420955310408722) (lf 11980306930732) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 8389164252632206) (lf 8175436989231112) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 41521) (lf 8601227433662506) (lf 41521) (lf 41521))) (node (node (lf 15691170269858) (lf 7048438636105744) (lf 15691170269858) (lf 15691170269858)) (node (lf 16255315481) (lf 14180672379958) (lf 16255315481) (lf 16255315481)) (node (lf 114375) (lf 16241447165964) (lf 114375) (lf 114375)) (node (lf 17557083503806) (lf 8600956045414468) (lf 17557083503806) (lf 17557083503806))))) (node (node (node (node (lf 75403) (lf 62017) (lf 75403) (lf 75403)) (node (lf 6587436581) (lf 7894512839983120) (lf 6587436581) (lf 6587436581)) (node (lf 5660817894048293914) (lf 14181209250874) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59093657) (lf 16245742149644) (lf 59093657) (lf 59093657))) (node (node (lf 71179) (lf 220471) (lf 71179) (lf 71179)) (node (lf 8200149547) (lf 7894513913724952) (lf 8200149547) (lf 8200149547)) (node (lf 6768549873409182) (lf 29976715276) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 124579) (lf 8601224480872468) (lf 124579) (lf 124579))) (node (node (lf 28097979017) (lf 201607) (lf 28097979017) (lf 28097979017)) (node (lf 25682075279) (lf 14589768017950) (lf 25682075279) (lf 25682075279)) (node (lf 28104298121) (lf 14311925749768) (lf 28104298121) (lf 28104298121)) (node (lf 61707947) (lf 8315216432485414) (lf 61707947) (lf 61707947))) (node (node (lf 49624725) (lf 17480969944128) (lf 49624725) (lf 49624725)) (node (lf 16019989) (lf 14179330202668) (lf 16019989) (lf 16019989)) (node (lf 30253883025) (lf 12113699413004) (lf 30253883025) (lf 30253883025)) (node (lf 32946899156) (lf 8317004481071152) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 39129733) (lf 206089) (lf 39129733) (lf 39129733)) (node (lf 7663276553) (lf 14175572106256) (lf 7663276553) (lf 7663276553)) (node (lf 8809175004832938) (lf 14182014557248) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 108187) (lf 6626775655276558) (lf 108187) (lf 108187))) (node (node (lf 9434640309031940) (lf 211273) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14645746213) (lf 15413595389976) (lf 14645746213) (lf 14645746213)) (node (lf 25953925304) (lf 14523743364132) (lf 25953925304) (lf 25953925304)) (node (lf 61196997) (lf 8315216164049956) (lf 61196997) (lf 61196997))) (node (node (lf 22292997) (lf 13425302336536) (lf 22292997) (lf 22292997)) (node (lf 6589012497) (lf 7893828866436136) (lf 6589012497) (lf 6589012497)) (node (lf 8247326714725514) (lf 7329637663262728) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29138479) (lf 8316453383075878) (lf 29138479) (lf 29138479))) (node (node (lf 15281266961550) (lf 30107564128) (lf 15281266961550) (lf 15281266961550)) (node (lf 8470687271) (lf 8949635720180782) (lf 8470687271) (lf 8470687271)) (node (lf 15725791765) (lf 12941289080844) (lf 15725791765) (lf 15725791765)) (node (lf 31779385) (lf 7331293373167672) (lf 31779385) (lf 31779385)))) (node (node (node (lf 52240007) (lf 217375) (lf 52240007) (lf 52240007)) (node (lf 24874666633) (lf 10878110940184) (lf 24874666633) (lf 24874666633)) (node (lf 97855) (lf 17481623728200) (lf 97855) (lf 97855)) (node (lf 113357) (lf 8389842563551246) (lf 113357) (lf 113357))) (node (node (lf 23529856651) (lf 218453) (lf 23529856651) (lf 23529856651)) (node (lf 16243075668650) (lf 7893140329486366) (lf 16243075668650) (lf 16243075668650)) (node (lf 30791799493) (lf 14526160865322) (lf 30791799493) (lf 30791799493)) (node (lf 61198023) (lf 6908391025828900) (lf 61198023) (lf 61198023))) (node (node (lf 41758343) (lf 26213939230) (lf 41758343) (lf 41758343)) (node (lf 25950507665) (lf 14591109146664) (lf 25950507665) (lf 25950507665)) (node (lf 16247379040970) (lf 6697143594672136) (lf 16247379040970) (lf 16247379040970)) (node (lf 29151825) (lf 6627329169190954) (lf 29151825) (lf 29151825))) (node (node (lf 84643) (lf 10464720334864) (lf 84643) (lf 84643)) (node (lf 6697699689188502) (lf 17478134069294) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 60999) (lf 13491852301324) (lf 60999) (lf 60999)) (node (lf 32827965) (lf 8177093236006972) (lf 32827965) (lf 32827965)))) (node (node (node (lf 22720877191) (lf 207147) (lf 22720877191) (lf 22720877191)) (node (lf 5370334616419582986) (lf 8948670694709272) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34276212411) (lf 15421649502292) (lf 34276212411) (lf 34276212411)) (node (lf 54885) (lf 8315214016566292) (lf 54885) (lf 54885))) (node (node (lf 10876100105) (lf 199017) (lf 10876100105) (lf 10876100105)) (node (lf 14910510631) (lf 7471889933956126) (lf 14910510631) (lf 14910510631)) (node (lf 60657287) (lf 16791473536562) (lf 60657287) (lf 60657287)) (node (lf 16042568028328) (lf 8316453114640420) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 12664958429320) (lf 24470419510) (lf 12664958429320) (lf 12664958429320)) (node (lf 12806297306258) (lf 12530062748716) (lf 12806297306258) (lf 12806297306258)) (node (lf 21274189) (lf 7331286930716680) (lf 21274189) (lf 21274189)) (node (lf 64875251) (lf 8315767530480688) (lf 64875251) (lf 64875251))) (node (node (lf 85543) (lf 8948394743058448) (lf 85543) (lf 85543)) (node (lf 14963225) (lf 8951423500331062) (lf 14963225) (lf 14963225)) (node (lf 102039) (lf 12943168136204) (lf 102039) (lf 102039)) (node (lf 65149) (lf 8601373730987116) (lf 65149) (lf 65149)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8449b2a1d39aea1309b1e13b8a6a124a06e6a5843a6b0a07a36b83be0fe802201580921c19a3e6c58d2e8238a822a38e6a6c861130ef8d963c183fa0088705843ca6a6b083e28439aea1309b1e7fe85ae82edafe1d6a1092b1c4ee10e8a6a6b08ac6843a0ba6ba610f0f8874e842db2a83fcf063cd4ac783b9aea1cf874e6bf8ac66ca60ef13ba0bf10e8a6a6b0a0bb12484c26a5a06e6c78dae10290e241590f6827da3e822c14615084fd2b1c43a29a9ac20ef8d963c183fa008802a01580928309a3e6c5884605185426c485d213f90f243d904e41590e22b19a961269b1e8228ed62a0a0ed2b1c40a3688db28228d466c98a8e3879b2129ac3be29aa0ba6ba8ac6698871a827873e1d3a0be6b59aae6bf9b2a10e848e12e8f060ed8d966a59b1e0fe8dae008a0c21c19a3e20b88461dc9b1281f840a83fa107438a10348f90f582fca6a82c9b160ef83ee82f83e983fc1461438e0a3858e5e6c8607f17da07e6ab51170ef801e0fe505f417911581fc5ca184860e81f60fb0ef83f983dc9960248d9a27660f3265809236689dd83bce666c860eb0ef8d820fb60cb48e90f12b1ca6a0ef808a2b19b2236383f92b1da3e29a83be2b1a09e6ab609b00b85292b1c55e390808a29aa0ba6ba83be0fe8d823668d966c79b166ca8a8e3e097322aecac63178ab929ac3be16985a21629b226bf9a3e6aba0ca8269b162658d9a0fd84b212e9aea83a9a6283ba0f227789f629a60f32e787426ca4a6b2658a6a27860ef09987126b54a6b0148cbe29e8abd27dc03227d82963108a6983adaea1cf9afd839d1e242460e330ca0df32e8ba9836c50a835e0d643c60d3423921e45c609b68f806e1699b222a38d6226385a26bf858a6aba0ca0518e160ed85360efa0d20fd8d123659b2a3f18e56482920e413905a43c917214289b220b88362df9ad68269a61834da3e01b85a66c88a8e168858a6ab814614d83be12384ba6a59b1e36ba0d2835d04e82260d36c89a3e358898e0518e160ed9afe43c91ea1428d0620b88363bc9ad61c28266833c26e0d160cb0518e160ed85360ef802201580920229b16698898e3588a8e05f9086423904e41690f245c850a26c882e20d8b7e6b5a0c76caa0c33c1870982ec4b20efa0b26c5a0ba0fba0bf0229a6268f8056008801e26383be3438d123528d823638d966c79b226ca8a8e2df89b245a9172413905a43791ea423a0be6ab8146157817d82fc52a172862e18a86226c99a566a58e0e36980a60ec8d061058ef61dc87066b560bb12ca0b70ef83e982cc3be0248d9a0fc52d348790d14b3d2d21c6872e6ba9a7e82783fa0fb9ac213084924b39b1d82bce3e058852d829c2663c1884e1c2609f8279a628299aea12c83ee0fa8d0e365801e6ca852e1cd875a6b5a0ab2139afd829c73e1c6874e6bf9ad66ca884e828cd963c1870a00883f9827c08a0fa83fa12c8d123659aea6ca87421c79afe6b5884e826c2661c2609725c88b9820d2d281e83f94b3e0826a5845636b85ca4b392d2008805668f8e6e8239aae197a0933b09b25823c146822904e43790f210284fe1dc86de20b86fe6b5608b421817d821d0fa386905a47c8d05820da964b486765b8a06e17885e681fda566c9815638d852981ecd8e7feced66c854031bf87020088d120fe4e6f68f8676695824a07b940133accaa30b8ce9399ce663438e6d42dce0236da02e37c9b2a35d8f7e6c89aea3b784ce6b041db49590b5075c1d600b81d96afcf063cf58a369f9afe1d49a61514d4522c88b126af54536289abe2bf9451628cb1a2c398a1690da427fe60770f2831e0c987097ffd4823ca9495690da423ac9ff57feda427fe5abf5198b025135aab0278dae1035a535988de25c95a433b48eba7ff523313984d63608df148bcbd22f38322462c162323506f41b918a6aa85d6694518b17a85d2690506f6af9a461809a9d41ac15638a8531381ce065688dde5864bc348b923241a906e46290ae28b8bc20b86073485918981bda966b085ce6ab606b3338c3a2d38ce906ac1aa2934e073788dda56a4e033818d0a3805a83115843e6a060670a58349293c31a0dc4a372938a36301594b38d8e9d651d9466528c05818ce3a14a4fb33ec8fae351605f0cb8051816cdae10460572658b9e36489e1814c3be36683f938cce3238b8c8d813c31e0c88051812cc420c3604749191b180fcc3a3338b3680f8c5e339604333489f229d8b2a2ba603f27c8cce2cd8ae980ecfaa3fb60373338b4232b8ce53a9cfaa3c387093a8ce3614c487f3a98d1e3a84313148852a0c98e3a38f8c8d0bfc3122f782fd216c85a057852d21ec87e322887980cc66a10d602f35e8df180ac3320dd60271b78789312cc4a80996460e39489809c3960e993d1312d61262283925104bb32d98bb23128b89808c31a0dd601f80787f61f797d1807d5421f59525806da620b59ae9805db266c88eb66b0601334d8d0e803c08a0fe600b0ed860620c8501801c2661c160030eb83d9) (ReplayFast.packedGroup 6 0x6c88a6a3b79ac13bdca6a6b0859a1659b226bf89fe6b5a0aa84649ff29a9ac227f8266698873e84649ff1bb800a20b8a6a6b083be830a11d254d23a43746ef29a9ac20ef83b20ed83ba6a59aae6b586ee1249aea3bd83e21659afe1cf87422549a626ca82668308f06145851a144886221d887227f4ef70ec9a961bb84926ba83ba6b583b66ab83be8459a6202282660fe8d12365870a6ca884e1d09afd1bbc3b66ab83be1bb8d8e16683ed1bbc3de38286ee6ca400b29a9ac20ef800a3bd853684d83ed3bdc00a0ef8ef636383ee0fd85ae0229afe698875a1c99b2a413e0fe6b54ef70028e6e6c583be6c883de6ca83ea38286ee6ab8ac60fd805668f81462a3a0d92b1db2229a8ac66b04e6f0ef809236683f5357cd5e263806e2a389b23ca8e55382db2229a9ac20ef83ee2b1cd8282e43eb0f79b2a6c88a6a6b083be3828e0e3859b266ab86ee82c83ea6c5801e14a9a3e2ae865e2a38e6d1bbdb2229a9ac20ef85966bf9a3e1d0872a1d69aea6b59a6202282660fd8d123608d9a801870a6c79b162ae87961e485122a39a961bb9b110f7ca6a36583dd1bbc45617796690f7db226b08ed68059b1e003cdb637d400b2b19ad684a800e6ba87121c7a0aa4b89afe6ca9aae0f885ae84b9b2243d90fa415905a438911210e8a6a6b08ed66c7849a3cd9a963bc877a1bb800a101400f29a9ac21309b1e43a800e1669ff9003cef61309b1e1249a9636ba12a2b19ad610e9aae607a12e1b990f641590e2103800e0f79b22353905d0f7c4926a584c26c78dae10ea12a43a9aae84b90f641590e2103800e001800243e905a47c90f241390862b19ad660786e60f783e23bd8a6a6b085ae6bf9a3e1c9872a6989b2a4439b1681592cf2a0817d443d0863558d06382910e0858179443ca8239650eb3bd84c26c784926a58dae84a8ac66b5843a29a9ac20ef90ea007802201580920f9808a68f9b16698898e35587261cd9afe6ca910e6aba0ee822a08e1b990fa2a08a8e4169b2247c8d063828e69443c2566c58d562638dae47e8e2a14b8e6a2128a826c4878210290de438904e415916a44389b21bb8b7a3bc8f3d47edb1668f9b222ae8a8e4b350eb3bd84c24199b1d439d05a43950670ef83fa3669b163639b2229a9ac268f8aba2a3a081417dabe3859102341906647e4ef729a9ac23bda10e6ab4ef714d84c26c784926a58dae84a8ac66b5843a29a9ac20efa13a81e9b2641783fa3438d4a3638d9a365852e6c89b166ca8572383898e3bd9afe341884a47b9b1241587824388409417e13a14d84c26c784926a58dae84a8ac66b5843a29a9ac20ef83e60229a3e698857615b87360959b226bf9b2a38a852e2129b121e08f361028ef243a905e1bb607b84e85361249a9684a8ac66b5843a0ef8e3614a865e1969a566c480a61e084064389056414a07a0fe8056024808a68f9b1669881422638256005607b1309b1e29aa07a6b0613b14d8a6a6b083be00783fa84dda3e36385766c852e30ef871a1c79a624b89b2984acac66b58a6a6b083be84aa06e124849a6ba9b1e1c4871a1c79afe6989b2a0228d960fea13316b9ff984ac5ca29a9ac20efa0aa6ba84921309a9617985e26c99a5638d815614a859a6c79ffa6b060ab0ef87121c6871e6bf9a626ca85964b8c08a36583f92b1ca6a6b083be2b19a6202292e20fe8d823639ffa6c7602f82a9aad6afce1614052e329a9ac24b89aea1308ee66c752e384a8ac669883be4b8a0063c19b2a1d0a02d4b8e12a0f886f64b885ae6bf87423cd9b29388ce223898c8d4b8d2e26ab8a6a849a12e43d905643890f2413916a1dca12a2b19a626afa02f22c9afd6afdb220f8843a29a9ac21d09b2a3b5a0166c78db61269a9680b9abe101840a2818b7a2e780020038cfa26b9b1584bca6a8279ac1849daae8499ac184ad2e26ab85362b19a620998a6a6b083be83086fe6ca87726079aea1d09afe16b9a3e6c88146385850a43d9056438a122849e06e17487a66c4612309983be1c28f0e34e86fe022843a29a9ac2848849a82e61231dc992664a9a9610180960298052695815a054a0bf0d08c8d607e0be6ab52e32b19a620998a6a6b083be165859a6bf9b224b8a0c21bf9b2a1d08fc66ba880e1e49b12251981d4b8c59a6c885966bf83e229a9ac2218887621c8512145851a4b88f06847db2a1d0a11b6ba84c282eced66c752e329a9ac26bf9b122519b220efa00627f9b2a1d08fc66ba84922039a96177978d27fc3be8019b12099808a649992a27f84222678c8e2e68f41108cd4601484224b852e768f9b222659b162ae8a8e4b952e335180523db82c61f249ff0efa006099808a29a9ac2649992a124880e1e6879e2059a960a585de2e592e23018d4627f80512b1cac66aba11616583e282e61170efa1163438d123659b2a1d69afe213870a00f852d845c3be0fe801e008a1161c28d2e14b611709c884e21c9afe1d69b2a6af8cba0d54ac729a9ac22b1a10f1509a3d2b1cac61dca10e)) (q (ReplayFast.packedGroup 6 0x81b86526c9a0163b09b1e2b1cd7612b8ac581bc7960f2a06e820842610d84ae372a0926c760a30f2800a69f83ae14e85da386850243e921e43483da01ca00669860831e5a07b0f280321c1606f20b87960f28d223c184366ca80ba6958da66ab884e8034da70029a7e35b83ae175853a05284fe43e921e4348fcd004ce1a3698011802ce1a8025ad72518796482c3ca0029a7e1c086fe3c182666ca875e69849476b083ca6a5894617285e281b85e61779a566c99b120558e362188531251dac20029a7e0eb894648e90ca482a08e3f3ccfa0f64da309983ca0029a7e0eba0061c2877220b884e1019aae438a10213f4cff0029a7e33ec06a68f49476a59ac233f915a43c90de0f2800a69f83ae1dc8cfa1e484063688d0236c9b1200180a66c99a5648285066ab8e36197815614c882e2139afe25188ee3f38e99482c00a69f856668f4cff6a59ac20f2800a69f8cfe1bf87063c19b2a6b5800a69f882e0eb904e6ab884e1d59afd413d0f2437850213f8d02001840d33fd0f26b083ca0029a7e0999a624138cfe0029a7e4829ad7158853a80b520b20b800a69f83ae1409209413c00a69f826643c90de6a59ac20eb8d021038006413882e415920b6ab884e62850570eb853a13f504f0029a7e0999a620f28cff1c08f061d79b2933ec00a69f83ae1dc87966a5843e10244ef051800a69f806a6c483ae43284ee14184fe33f8e1620b883220ea0026c89afe6b5843a16a83ca6b0846e119843e6c79aea6a58dc21e5843200c86fd13be07a6a590f641590e2482916a43284ee0029a7e01a9b12649992a33e9b2216e85c23858d66800843a110844a6ba9b1e25c8f626ca87321d78d5e6b59a626c582f735f881e20a879a1e782f63dbca363018dbe37f4f636a5800a69f90ca01a8d66800844a6c784426ba843a35e881e20a82b236e9ad61f3872e3db8f62698a0aa3cf8b9e6c54dbb35ea0fd33ec00a69f83ae8209b2a3618dba8008cfa10287824134dbb361800a69f992664a843a10f84421129ac26ba9b1e16a9afe6288df638087223488d2a36f8dba6b5a0063cf879a30c8c05820c00a69f8d6e1d5a0026bf843e16a9ac181ed0ca0029a7e01a83c281e9b1e370a0826b5a08e800843a8289b1682a9b2282e9b2a1d287561d79aea6bf9a621e582661bf88aa20760bb35da0fd82ac98e0029a7e432806a800843a482916a3858a8e35789aa6ca8a0635e8df9828cd7e37083c20029a7e649992a8289b2a1d2875e6ba9a621e5843280180c23c28a3637e60a335fa0fd823c00a69f8d4a35ba109820e07a6c78dc245a800a69f87161cb87326ba9a626ca84ae35e8dfe281a0826c5a08b2e78f45820c00a69f806a2638d7226b8b7a3d1607b0f090ca42181460029a7e01a8d5a800843a11b84766b09aea80385aa25c9b223ab9b26372863a1b4842a078879605e9ad62a08a8e6c5800a69f872e1cc9a626caa013023a055803c3c20029a7e6bf98a21c887566b59b2a1e59ffb3c1a005004c5060048d05607ce1e39743370ce8336014566b438905643d9669422d23e422566b14194030519a3d4b8d25648851fb2428e9947ccd2e3a6504b412801547bc64e02e852a3478435414d05200551133c19b29443cd8e39750eb250882135ac98e35a8b7e26c50b30efa00d2abcaae2a88c8d41cd07242c50673208abd0fdc3be36083f5416cd8e382c3be0fd4ac73708df502fc0be3014a6b26589e127fc0ba10b48370558ea11bbc42610a802e34785310fecdc26c743ef0c983450facd960f7c3be0fb400b0ef86ee002882e0fe89fe2b183f600883ea6ca83de830859a16b9ad66ab88366bf43eb0fe83be2b183f60229a6268f805600889fe14d8e6e6c586ee002882e29a87361d69ad66bf86fe16585ae8499aae6c883ea0518a8e83585052b1cd8e2b149ff0fe83be0fb8d8e38243fb1bb800a20b83be27f83fa6ba92e26b586ea6ca874e44346eb0efa0a10fec9fe1bb800a20b83be1ba8d960fe8022022a0c26989ad61c99afe4169aae20e9b1225988b9416c3be1bb800a20b8d960fe80228309ad60229a6268f80920078a6a6b0852e38a9b2215d91f91bac4c26c789fe1bb800a0ef9b2a1ba9ad64169afe43a875a6ab906669846eb1309b1e35484926a58dae27f843a1bb800a29a83be1ba86de1cd9a6202283fa3638d9a6c89b1626390666aba06e385840a34190e248f91ed419e01202286ee002882e0ef852e84e9065416c9fe1bb800a20b905a3bd510f698808a09983fa3448709416c9fe1bb800a20b880e22e4ef70ef940127fc6ee0028a6a6b083be3bd9aae4169ad627f9aea1309b1e43aa1326bf50eb20b88326c487921c086fe3c182666ca875a69849ff4169ad61bb800a20b83be27f9b2216b9afe1cf87426989b2a417c26683049ff4169ad63bd9aae14d86ee002882e29a83be38589fe6bf9a3e051905e6ca874e69882661bfa12614190f641590e2848505f4169ad60f8a0fd416c6ee3bd800a6ab88366bf85ae) (ReplayFast.packedGroup 6 0x6ab854a64a9926004882a35780060259b161059aae01c87966a587926c49afe1dc800a69f83ae13f923a4328cfe36e9b1e13382f5105cd8a21c887638a8aae39a40970018d5e6bf80721e59a961e49b1220a86f61dc800a69f83ae2688d7201e80966ab854a10590ca48e84ff43790f214044176bf800a69f83ae0f68dba1d5843a6c79b2a35d8dbd02fc00a69f854a0eba00a13f9b26052864669540970f280721e59a961e48d5e20a8772004881e6c4a07e6bf80965b7889e5bb40970029a7e01e8d720eb862e18a9b266958db20298416437923a43283da10e82461b540073579afe01c87966a587926c4882a1bc879e1e6877200483ca0029a7e0eb9b22359857e33e90ca434923a48790de43c920e423850268f9aae001a07e0259b162ae8a8e5b8971218b889e6c98e0e395409781f800a69f9a3e01a9afe6c8857e1dc899602380be0258296147815620582461b040bf6bf800a37f9a7d001c00a69f83ca20a80721e687921bc87966a58d5e6c88cfa432923a4379a3e01a83ae1dc9afe15f90f26c485026ab90d64789176359879e649992a1458d021839a560018b7a3d89b16265808e2e480be01440070029a7e0eb80721dc8d5e6bf857e33e90ca48e90f21e59a961e49b1243785026ab882a14485160f280121bc9a3e434921e42380062a08a8e6c5899602389e2275805235f89f5001c00a69f806a0eb817e06080060789092104843a1b4509336b9b1e415c4ce1b44d030029a7e0eb80721dc8d5e6bf9b2215f8cfa432923a43c87966a587926c490de1409aae20a851214583ca1e686f268f806a43591e245d90d2487908e4838d661e792e642480966c58aba2a3978205f889e0018e563408415025c00a69f83ae023805202590561058d7e36b9b1d424c00a69f806a6c88d666bf8b7a3d89b1637fcb9e37f4cfb0029a7e33e8d5e6bf800a69f857e359807220a86f60eb992664a83da36e875610e9b1e6ca8d7a0bd8dbf3cf8df63808b9636f8a613d8c98e2a389b1357c0721e59a961e49b1220a879e1e6882e00483ca823884e6ab85f620c91126c89a3e0029a7e0eb9b126a585f66af9102458921243f91e242490fa487917243490f248e8e1625c992664a806a05184ee0f68f621129b2a6c7875e3579a626c5920a265808e28d8d7e07889da2a08179444c9720029a7e0eb85aa68f806a81b84fe43f91e2424a016482483320a881f8209a3d01cc82a0029a7e20c9b2201c857e154a02d01cc8326c8800a69f80728259b2a35b882a20b80120eb9a3e01a91126bf884e25c9aae38581462078509444c072444483320aa0920c98831825c3ca3c18705824c072421c3ca3c3870520cc07220a80120f2800a69f992664a88322a08aae6c59a3e35c807a81b9086820c00a69f854e15ea02d421c82e0f2800a69f83ae05f908e421921e48e90d243c83da10e91121c19afe348884e2119aae6c484fe17285f610a9a9581bc13e05181426ab9a561648e2a816c62a14a483301c801220c85aa6bf91130f2800a69f87564448705805c1e205c600f35d8e596b5e01668f4dbb0029a7e35683ae36e520b0029a7e0eb86d61b3843a13385ca6c784fe35690fa4b483d93f3c3ca344870536ec3da8038fcd20cc0720f287063448d2e39a407320a800a69f807220c9afe2139aae1539a3d01cc00a09998a20029a7e0999a6201c882a1be803220b80120f283ae823884e21189726ab9b1236e875e6ca8f6e6c89abe207d0fa48790d20f6843a2074fcf1129a953dbcd863cd4dbb17285f66a5849e1094837385814613ba0ca141482b004800a69f882a25c9afe20d9b1e36e8dff1d59b2920dc01220a89720f2800a20d86fe09998a120dc00a69f8d5a004882a25c9afe25b9b1237f83ca0eb87721e59a9636b844a3f390ca48e90de43c883610485020299aae0559a5520dc00a69f83ae43790f2102850217286126ab8ea26c9482b37f83ca0029a7e0eb920a1dc87921e59b126a58cfe20a9b1e3568dae11283da432923a437841210280a617285f61849a566ab88366c9482b482879e1e680120f2992664a84ce6b59b2a3c1a0c235e82663cf882a32e8c363db8ba56b5c0120f2800a69f875e69882661c28d123489ad5805c14605c5ad71338df5415c00a69f83ae649992a27889de2a08a366c7844a816800605f9a3d37fc01214d88328259afd20cc00a69f857a68f450317d883214084fe34080061054da725b863e1b449472638b7e26b40136b0800a69f801210f9a9610e87960f2846e6c78dc210c80c20318032649992a1c18d123c28c062098c4237f40136b083ca0029a7e0eb89461e59ad620ba06e172a0166ab853a369a08210c84ae8239b1e8248ef23f390ca48e90f247a9056004814a6c9866a6954fcf0029a7e0eb8fcd824c00a69f853a17283ca0eba0068289a626c9807219a83da69590ca052923a43c84fd820c00a69f8d223728dc26c99b1e356a0a1369c82e02ea0826958f063699b29805dac22519ad6))) (q (q (ReplayFast.packedGroup 6 0xd3489f0a2828201448771b7876521cca32219d1b2215d246460483748a91b520cc91a0b0a02920ad1b249190a5207cdb63f947b747990c11ecc2b23da87c51ebc2aa80a47ab3338ce91e9c32e0dd43db01e83d91e7cc3232e8ba51e6c0ea437923a41d46ff3748dce30146b738d8e99189cfaa3da8fe9174cd2e34d826e1c2451347990ad140cd9282243ff35d8df501cc536397406b3618e5d004cd223cd400b34b8f35001c0720019aea0029a7e00483fe6ab40131e780126c4806a6b085d220b8856214806a6b0800a69f853a0019aea11983ae1d1874a6989b2a33f85020f690ca48e90f2827450b3618e69140c00a69f992664a8501004c0066ba800a69f8846004406b0019aea0029a7e01a873a01c88466bf44170578c8d102c62638a852501ac07220780720019aea0029a7e01a873a22b9afd01ac40a6c4806a0019aea253965e2009715102c07220b9b1201a80066ba83ca0029a7e0eb992664a843a1029aae1059a9681f904e48e90ca1d1874a1ce9a626ca9afe33f885621483da140cd723599b166c8808e2aba055105c43a0019aea0f2800a69f84a6105841a1d1874a1e69a61105c00a69f9b1e356840a6ab806a0eb8cfe0f690d2487908e1b381e26b5440b01c80066ba800a69f83ff21380110fecdca38da09a10d417f34b8e5d01cc0066ba800a05f9a7d01ac0066ba800a69f83ae14d879e16385aa6ab9b2268f8d66385806a05180726c784760f690ca48e90f2142882e05fc7461d29a621029b2901cc6b61e7858e6ab9a3e051800a69f806a16a9b223858d6601c85360019aea0eb992664a83fa211896a0ff9a9611083da43290d248e921e43c908e14185ca14484166c58a8e05f44174b385010ffc3ca1e98dc2129863210a43fb1e7858e6ab80066ba83ca6c484160ff9a9618083f91adc79e1639aae01c80066ba83ca2f68c023c2830a099870a80188461ed84166a545130aa87aa24f450335f899628d89d22768c360238309102c3ca41743fb18f9a55025ce1a182814a14140731e7809601c9aae5008501025c0966a5851202e86360fe80066ba800a69f840a004463f18d8dc212989fd0fec0066ba83ca0029a7e10e84760fe842d102c0726ab9a3e051800a69f806a16a9b223858d660259a96144863602e85360019aea0f283ae0f690ca48e90f2142882e18f9b121819b26372843627f87b21ad840a64a803e09b8376072463f16a9b220259a96144863602e83ca1e9842610d84a63729b1e3ab9b25144c0966a580726ab83ca695851217286021829b126c987a6372843600c863e6bf88461bf463f0019aea002873a69f451301c9aae05280066ba800a69f8012140c0966a580726ab85360019aea0029a7e0eb85aa0ff9b2268f86321e9896a3598e1601a850643e921e43483da1fc87da5da409701c9aae14d80066ba800a69f84421058096695814a17e80a61d1874a1ce9a626ca9afe3c18da1105c00a69f9b1217d80120ffc5360029a7e0eb85aa6c8883668f40970019aea0029a7e02580726ab83ca105879e21183fe0da85128068266102c74a83143ff0019aea0029a7e110853618f841614080726ab840a6c9879e16a9b2235983ae68f806a0f690d2487908e051884624f87aa1eba0160019aea0029a7e0ff992664a81d62b886d230184e21d1874a6989b2a3c18d7a2e58f3d1e7c0066ba800a0049a7d102c0066ba800a69f844214d83ae38685fe36c966a102450318f84161dc85020019aea02580726ab87de144479b7fe9b291bdc2661bcc3ca1bf45136ba896218f800a69f84420ff992664a950253385fe1ad84e26c993b236d8e9a3a78fe23f78ade2b88c8e14494ae0db8c061bc953e40b95451bccc3a42d9541144c39232c953d140c8660da893d105c0066ba800a69f896a00440970019aea0029a7e0259b2216a8011025c00a01c8e421709a7e34b80066ba83ca22c870a099809502fccaa2ea40971d19a6101cc0066ba800a69f858e004c73a6bf400764a801220a80721e687921e586f26c49a963578006204a02a02580be1a786ba10585f61839aae695887214581ca00684fd105c01200180be1ae869e025883264a80721e4882a1e6a02a20489423579afe1e59a966c486f21dc882e1059aae21c85921459b223f088a645584fe48e801a45681ca23a836269544ff0a584ef32e8351105db120029a7e0eb84fe48e84ee68f40bf20c992a01c879220a879a004800680a88122508d5e6bf87966a59b121dc882e0f2a07e1059aae14080be43d923e45788ea23b83623f49a561919b25140d4ea56d838a5b98cb233c44170f280721e59a961e49b1281f883264a882a1e6801280a879e21d8fea1408362695862a0bd96f238d8415140d5b6572862e105cfd26c942f7055a059025cd5e02540073578006025c00a62840073579afe01c87966a587926c48772004800a69f83ae001809614d85926ab9a3e17d84fe48e84ed025c0063579afe20a800a69f992664a80966c58416) (ReplayFast.packedGroup 6 0x3ca958981bc0da0e798ba33b9911818d9063ff9909816cf263c897f9815cf263c89575814cf263c8900a643603b44489662f78375461c9a64616037322834980cd536226958e54988ca1b7a02f7da89667d849c33228c620d2479f27082921e7412b007812980acc1256d60270558051477c15647760232b68b5d443ce2a44350bf42f8acd806c99e3236017400975d282ca0a3e3600b2448e923fc5aeb40e9ae9801c6a610684d97fece1e3515b2b2448fe96c9cfaa2205b2319a8e9d6c5c90a2e48fe96c4d0225d45aeb40b9759436d1624365ad730f9abd6b0cf4e1f88f8d6afccb2444553f2e0953e2a652533e69179454c83e45492516abca7a2b05aab3c08f356a5cfaa3fd4ae727c8ae56a0c2ae0c05a7f1979949698cbda3008301695c9d63675a3f2798ac9070c9de3628abd06fc1be0708051459c0ba459550332f950164ac1160bf48ef0aa88ee06a889d649c1160c34a6b3668a69628cc020c357832fe8af15dac9360dd48732698c9e21c8b855c6c29e1f782e15c5ccb230b91115c4ccb20d456f33008375384ce1248e5247328827a49156e33208ac15b7cf6a24d8ff559ac92a599cfaa3fa50bf36e90bd28bcbca81c8a2d598c07e04a48672198b81412d04a4324e3338c8ade29f565f02189d5572ccb281a50b732f90b556dc9a62e18a9254fd19646e513f32789a644f8b85540c31a0d2485728988562a454eb0ad8051276cd922764f4732c8cf13cecf463448f3952bc31a495ccba0d252473ca8b8948fce323a7523b00591d548acf6a3fa521b35f89d9485c0928144acb29c8ac947dc08e27651ef10687bd47aca9e32351e739d8ac9478cafe3918a922b290fe46347a70b087a52f0cc262f043130f18311455c75a45543db35c83d91bbc3c61bb51df0f191ed102c3c610243fb0f183f9476c4526a051d31189aa9101c3b210151670f0a031103c3b210345070ed8505143c3b614349ab26389a926bc98e26b49b326389b12e3cb662e34b8b2d98b892e0cb662e0436733283653f5ccc63f54acf3308acd2b2ccc22b25153459915144ad16644a51cb47991d1427d1e6427505348f905145bd23e45b50cf48f90cd465d216465512348a91213bed2463be425b4918259447d246447517b49591c9450d25645051634589179426d1e2426507f478907d341d23a341504b48e90493bed21a3be4d0747a8d05475d1f63414c534768c51474d1de31451cb4758c512f2d1ca2f251cf4748bc9427d1ce2f2425b4278259500cdae104c3b21044863218852634b85224b9c03e1c249b730c8cb626d52e30c692cf0aa8375207ccd6207479f2da879d35ac07635a40970ed80950bdc3c60bd49ff0f089fd06accda06a4a4f3368a4d41ac3c641a521f0f2a0c1484c3c6818520f335a0393a9c3ca3a94ea30f18ea1274c99627449df26589dd216c3c621643f30ef83f110cc3c210c44370f08435148c3c61484cf33338cf1339ccce339442f0f0842d10ac3c210a44270f084252ebcb6a2eb4ba72da8ba529fc99e29f49d726589d5276c9962764aeb3348ae933dccce33d4a032668a0114cc3c614c45270f1852514bc3c614b452b0f185292bbccd22bb4ae73348ae52bcccd22bc4ff73358ff53f9ccd63f94fef3358fed1c2c3ca1c2470f0f2870d1c1c3ca1c147030f28701482c3ca801437f336837d0dcccda0dc437733683753faccd63fa4ff33358ff118fc3c218f51c70f1a0ad46fcc3a80d51b75c590225c651b332c8cef3338c3a33b51a709c8349466ccda808519332f8349461ca722a4517700c82950deccda0de515f335915d45ccd2237d515f0b08936808481f3d9881d456cc020c151571d3875e77548ef33688ed451d1024934857215919137ecd8237e513f2198a252acccae2cb8ab144dca3e04d512f48a91852e1cb662e151133338ced441c9e628b50632698a25005c0164789061189ccd618950ab81c90a9440d1e646f50ff495919943ec0d603794ed26dcb6a26d4c233798c2203789e62c18a2d1ebc92a33587ad43dccda80a50f345991051e3c4021e347c329d8c8d1efc7be30087c1247cc62319888120cccda20c46272478625437cada07550d30618241430c11a8124fe33338fe142de04e0d250af04280fa01450a72daa0e1424c83e44c905f4919145413d25644b4fe330f8ced229ccba2294fc33a18e0d3d8d2e244b4e5749591c62f24e0f3d78f663514dff59890225994dcf3358ba22458c023fa4dbf2daa0dd36ed2164694da33d387e28094d5f336892a80a4d030c6893d33ec1be01449073368cf91e9ccda241893e1e9832a0144cff2fc8c0233ec8fa80a40bf2da80bd33ad22a44d4bab33589163fa8c8a0dd4ba333589168084b933e98fa23514ae31829f2928dccd63ea892a3fd49b726d8ba128cccbe2cc8a762ad49f735d8e5d04ecb6a2e8413704d801a04e49e335d8df9268ce863a38d4524fccda24182c20dd491b0c6835106ac2be06a48ef0cb81a20dc48eb459913d229c28e)) (q (ReplayFast.packedGroup 6 0x1f4891a2248dce4448f923e9899214b8dee4938c9a32898425fc9742473956e4d6979d493cf223f2924e49291024488b8a1d99026473d8421b797f137bcdce3208ba22f791123c889160c6837a30095ce20386f63908ac240991ce4d586de7da9c0e7748dee23085825b9535760a8e525c151cf5bd8e525f74bbb23a8f3a2068bca838827220387d24d58bba5f195265fd8f9a3068ca23ca889a49191c220d912a492876e3f291863738c6224688b647396f9461d52657c838a0e098025098cb233c8b4a39197e12eed356838881a09c87d22ee984654d8ca23ca8c1a2e291ba470919644a960e581838a0e0922650d8cb233c8cee2d28b3e2bd982260b983a3919185583c2724d5a0e22ee9846328881a54d8c1a3ca8b8a20d924a470912a23a8f3a2f287d2245831a2e8837a30082b60a5808a573970a228876e473891a574cc623fa51cf25c8dce3e48fa63f2852e154856a7aa4bbb1b793563e68f3a203a0e21bd881a09c87d2473a13a22695d255c963a0c588c60e2883e63e914a4538cea1e28bba32c963a3328cf284b8b4a2cfa11a63398e629c91c9574c89a1f48ca23caa0827d8912625991027da8b8a2318c1a52e51cf23a881a83889160c68ba20de8c020ad829602291ce573c6b222d85b2171835241a8c621978ff5473d35609c881a1f495ce53d91ce5d155cf4d5889a20688ea2e882b60a5808a023807e00a80262458f3a2f2880e83886f609c87d255b85224d697a254291cf3068f2a47355b7823a08155bc6a637b9bfe7bd856676d4def0c689160de81b207186a62e88c022f783424448dce3fc8c823a3866a2e484de35d8dee2b094522d79f723ee9f6d4d5c8ea2068bca203a0e21bd985a603958a1b79356644838a59489160c6837a3738c623e9891a22d975a14b935a5ed81b20e794954d6c8c213c9eb14d5c81a562990630688ea09c8cb24448cf233b8bda2f798ba2ea8f4b8308af62d28b3e63698ee331c9e627a48eb8388272206880e1f48cc63d2985a6479906603958a1b788ca2d98c1a3d5829e1e2913a14482e24d6a06e525935633ca06a2cf98ba23a98ed4d6ccc6203881a8388f4a6478cb24d5d0166444f4b1bd82721f4a0323d2a061489e0826134f4b3caa07d331d022489881a32c911230e8c0a203a0e209ca0523ce86f61f48f4a331900a643959260598c20a786de67f8841331cf4a5f2986254e9826612829e33188413d2cf4e3d29815496cbde4445227203a0e220682721f48a0e4968ffa4099226602525b40e900a6464a0f28398624039851025c096283960a54e92370e29851283cffa4099855025c0962838ffa4099809283d52a2839805025c992489923602598fd48dd00e564838a59640973c98b663d39582646964a0a788ca02552272648ffa40999025618f22473e082823924545ddeaa3de9ea13cbcf2e47391767a5857a6ea51cf14e85661589bb545dc54a1539bd93cbcf2e7649b721559d653cbcf2e6db856e75c50a314e856a1589ed53f5c54a1549f253cbc54214f9b7d0b2c53a1599bcd097c25e0b24f1b00691753bec08a36acd9683e4d5b3568daa23988d25784dab57388d65d94d5b30788ca23895d1307c8da23088de5834bcb007803e0a54bb354d8a130e29605283c38a2834a0b3c997f1264cc1e55b48432d98a0a46b91c28118e5641c92260b88a123e340970c58f9e3318da21b7913244e904e33a8efa447905e1ed909e488925a21d876a21083662648f8e3f580960eb8d5a36aa085283d5ee40395f927bc9e644f49eb3278a7244f8ed256d40d32d98cc623a962e60e935a4d583161b78f9e1e2913244e8cea850905e09685121ed909e4968f2e3c688425c6836627a89ee3f58e1a05280d248e48eb3318af627991ce2f2907223a8dba5c6878a03686de50d8b4a39d8aca60b4a0b2d98bb22e38a0e0b890a241c8e5648d8a09283ca0e287a13d850cb6644c913a81185122ec8b8e0b88a0e427613f39592223e3613b0a8829e52e556f3058c2a55b61373278b8928eca5628e8c0521dc89621d61333658f3d84bd572827948184ac3825886127570838a53d611754895ee0e09421842e116842612364788e25944b872698b85847c382594611b3288ca663355eb55c98fa0e29639547d51e0e295e9845e11652e839255f61170e7a10f0e09645842d3ba4f4838a52261033c29209838e0e220688ae0c9880e26086b21a983520c98c622478886482826634b829683fc01e14a60e320688fa23fa0c632ca0e24088ffe56396560e29915838e0e282b60ef594838a64460e34029592596838a64660df2288f223058ca22e291c220d912a492876e15a8fc9836cc1a4918e52835c8364928fc9831c32622b8351830d58a594a0bb0e0949582bd91282ad58a828c38a594609f0e09639826ccbe0d460931ac85c5146c51a35160333ce95723caa031823d102449608b402959181fcc1a49191c244aa07e8208ffe6176083226887581fcffe604603380c958981cd572) (ReplayFast.packedGroup 6 0x5bc87851e2d02252747872458fe9144ccc22798a2d09fcb4a33c40d3203881a096851203487861e28c163d388ea32c88761f48f261b78b8e09e829e3ce996e09f88424469126413910236892462318cee5874b8f3c9878a30588ea32c8f3a4448bda3268c9e2ee89a62e091ae20d904e450924a2e394be2efc2a25d04b8f1b788762268f9a3fe8bbe3f288b639494a653f83162318b8d326ccb233c8c162d988ea32690223d394be5568cca0a888c62cb8da255a913a279909d326ccee40895512eec6de3c98cb221d8c9e33b95522ee889a3948bbe22d94ed2eec6de55494b22268f9a0c588c64548fc91e2c8ea32c88761e2902227bd60a54e838250e478b32c887681a8cf22bd8b4a2cf8c164089832609953a60f8dda09e89ed1e1c512034825a32c887620387861e29022612478b32c88ea21d835a32c8cce25988b633c91122d28b3e2f3878a1c086f234b8f0e00f831e29f8c8d1e2ce661b7902258f974a63488c63939f651e1c0d2144825a23a8cb221d880e1e295fe1b791122f68bba5908f3a58f8f222268bbe25987852efc34e7d8831e1bc4bbb09688ea1e280d23fe963d1e2ccb22068cee1e2954a0e094551e2ccb20968876206878a50b952d1e2ccb24448c0a14482a20348f4e20687d21b788c61e2904e4888bba0e08dda8159ac12eec51203488c60a88f4e1f486de1e2904e4888cb24448c0a3769ac23c894852e3c892259883e3e48fe9034c25a23a881a034a12e03487d2206825a32c88ea14488766118b8e642880e4448bda33b98b233c8af658e88c61b7a13a1af8b4a2cf98ce63989e62ee896622d8fea6418e663e88e461c09f652eec87661183160d3898232289123f997a239c819a1d84b8f58e88c60c586de84e8f9e3d5878a44c905e20f88920d640d3206880e09680d2144476342f8365034c8ea32c88761f4814e09e8c1a33c8cee0348f2a3d298b9034ccb24448bda33b8cf21f4887623a80d21d8878780d8fe91d8c9660d640d30538c1a09ea13a81fa0c262e991e8488b3e3d580d109fdd261d986f2224831e0d3414f2d9a13a4a4928a54d94ba56286de0c588c63328ca23ca8f9a226883e452914e450912233a87b6472924282087621e1878a0d98fca09f82763d48f5a05380a63598e11144c25a32c8876206880e14497c654997f609e8b8e25997f63ce980e3ca889a74d4b8f20385125fd881a5498c1a09688ea57c8cb221d97c62e388ce5db86a6260980e46188923288f2a3e6a0d64914b8f20385125fd881a549827a0968f3a6038f2a74e4513203825a23a851232c835a32c91122f689665fe8ffa5ff8a0a3228fe9282ccb20d248eb32c831a80e834d144c25a32c851221dc32622b834d1dacc9e269953d144cf263058cb2096881a20387d23ce8512332902254a827a0a6838250aa06a5f688423768bbe33c8af62d2913e5f945133c987d257d95e252a8f9a226827a74d897222d95ba744425b3318c9a2ee880e096851257d902657b4513203881a8388bba326825a14489923ce82721f4876a60197c25488a0a3288f9a22692464708836845912a49286be1db8fca0f38e4221d96f622d85c521de0de1609bf51dad0260e29529144d51e5fc425b2068bba2648c9a23a8f3a203a0e21bd82721f4970e065825a409838a55d425b63f98424738f2222695d1065c81a1f4843a40880a32d982a23328f4e5e7937a56093826148f261b783162318da27da913244e8912447a04609685121ed909e5eb88761da8b8e5c6836606583da01980a2412579f32582a23c98b8a46b904e0e2953a5d0c8c6368570f264970e5d057670e793d55d0d63e40996355c3d60e5b9d03a592560f3288f1e2e29026470960244aa08156ee0de56e55d3231a02d50bc38250b4cc72ee902233155cf22686de7d889727c04cc72068cb24448c0a33b8c9a2ee8f3a3c6880e83886f609c87d2331966257395d254e952a81593be1b788c67da9ade25b82227c055d3574838250a55d3574838252155d33d3829a3328f26210838251855cf57d960a58794be4f5963e1b780da3c99add331c81a32c91123028cf22bd8cee3268bba203a0e209c87d21af8b4a2cf960e33195ce589961e58f95d258c4cc755d95525568cc655a560f5fe97da5f997ee574cdda27b55cf0a68cca09c8f4e57398266128f2621055cf3d3829a09c83161b788c61e2913a14487b60b8836603390d155bc1de2cf81c94d5c52214b865e3e98ff5326c81a83888ea245831a0de8ba230082b60a5808a5738bde2ee8f3a2f2880e1bd82721f48c9a3738c623e9891a444852e22489722649356574956e3c98c9660198521b79c0e77485667c055d35d28c965d453574d596fe5d2970e1b78f262e2a08e1d953574d5956f40e98fd4d5cf262e291c244a876e0b292d36fd854e7aa524f1b79359326c8ea2458ba230095d23264def4b4908d326c81a83888ea245831a0de8ba230082b60a5808a573808e01f802a0098bde2ee8f3a2f2880e1bd8272)))) (q (q (q (ReplayFast.packedGroup 6 0x27840d077c5ca186861265781de668553f17285f2179996207799a554bcdca10b551f410902a6465507029861610354ff231977d36ccb9e1da440f36c840d356ccd63368d59536c1563a853a34e895a6528839e4f153a3536838a0e493a1536d4da0e093f153ccdca27f41df3348cda05580ba077473f1cf874678154ef055864e14a406f01b89aa53ae0d205d42f738a85920bd54b33878dca2b69b2152ac65e14a508345890812eac90e2ea54a730f83051eecc023f98fea37286661ee8435524cd3233e9b2a3a5436f0db8985515c7461c69d8950bd42e1d1871a772542f779872e7d653833878e591daca5235f808627742633048769054c26205480514dec28e49553676f69d921609f254d5c5c6149529338a8d8e1668e614a2c62e14a524b0a38ba5489ddba0d89c5d42fd0be11b84561219a6942fd0be11e844a6a250bf42f9a71488dc064829b5d479cdfe3779a5104cc07e04c51cf00f8705472caea3a7514347291426ed85526df51431579141472dc3277f854e7b55187461855615e9d7d461dbc61529b8d459de7a756854a78e51531128456764512344897c5453cf86704514b1948429450c58275c513f025882544cc6de1f7953544ac5767b751271949101448d03a5f0476f470912a1db511f6e59e2e15d9dad446c62e440ce361494113044810201450bf1189d45427c4b682d40a302895f1413d84e1b79801412d04a41385521539c09413ddca1579b75412deb675a85826eb4fc33f0904a774874e734504b1d287467494fc37d79d161d79db13ebcfae6dd853a6f44faf15385427624f9f6eb9e8e1599d693e4cd8e0f74f5b37291653d4cfee3fc8f662e44f0b3468d3e3cd4d673458d3a3cd4cfb3498d323a74c973438e9d303ccba04e487732e8875284c3260d442bf1c08f0e3c28fe90a4c19652b919a0c6837a0a482be33e49933cd8d922e9478724589810d6ccba0a483591d9ccba24646db6a782d273c43ef81384ed0d3c1960df837a0afa05d06bce0e3fc41a706981ae01440ff04380fe01443470d18c660d6432b2d182510adcb9209acfea3f08fed096cd121c041a32f78bfe29940d340390265964097025903a034414f40994bd034c14e203881a09699065fd95724d9936a02580d20c6834e61186de0e7948206a826a24581960de86f206c81a25e88052230810e74782d26b4426b4009909034c14e20680d257a41970ca82b60dd414f096904a0258c96303825a206880e0658f2a3ce814e09e9246470883644a924a09a8a120c6839e50d86be74483460c687d2224896622d876e0dd837a5c2853a4008c020689d024d5985d09ac7d22268f9a8209d361db8fca25c88b6744856a5be414f3ca87d2549814e09a8916400958d09ac31a54d95261b783760de91020ad88c21bc950a57390be06c94f61a493b9065c096096881a203958a603827a828831a61686de42789660dd837a0ad86f2747839e230949606c97b5028c6de5814097034825a206880e1f48096600957e63e904a6448c1a09e8f2a491a08e4894097034825a02580a263f831a3fe99021e18349028c0d220380965fc825a58d904a6108b8e63f409709a8d66034825a206880e10e80a20fb809622b9851025c25a3ce8f26359827a0fb889210e880e20680d209a80a226487d249191c244a87661b688ae58097c206580950fbcd66096843a203881a034826a02890220fb9851028cf3a09e8f2626487d220b80963d49d36226964a60180a283386f13d4c82e3c987d225c89667449d3a3d488c658396493d4d80622d8f9a3d4426b359827a3c980d2096880e1f4826a3ce98060d397c22268f9a74d897222d9d123d4e0de5bd434f0c68f9d09ac26a359827a3c980d2096880e3ce8f521ac84b225b89727399d360d387220cc8f5a749837a1c18d2e3eb82f62214f533c987d27448f5222b985228388b637397063e4a0dd3d4c34e23e89810d3c31a0d38c623738a0d09acd6609e8f26034825a203882e1b78f3a74987021bc826a3488d2e00c803e0ca8376259896e2439d36744843614c889a73b9d0217397ad359cf2620680d2203952241395323d48d664ed911e52d911a448919a06c82b654186f22308f3a7da511f54c95225608b8f0c5889a3e68b8d359c81a0348f2641395322039522447912252d88c6424818a08095061a98d662448f3a7cd51230c6911a0de511f3ce880e3c9904e20680d25489532061909252d825a446919a0ad86f23d4910223095061a990be7c0869253c511b2458d65440d19a7da82b61bc5093231909142fc8b6427c31a0d150930a88bbe0c5913a1ed8365413c25a412c3263e7c8ae0d14f5b0ad89053d5c5661609d0d3d4d5221b795313d2d52a1b79539384d07e4814cff3ea8cfe3fa4da32b68b59359d00a5614ceb4029491331cc823fb4c9b0af94e92eecb1229c89e64794bab06c837909fccae09f4b8f1b788c64248bbd28bcb3e33c48eb1e191122f68bde2ea478b40287891e1cc663188916) (ReplayFast.packedGroup 6 0x80bce4e1a4816e6fb5fef0e0940d7f7cc2a0a682e1730c16214c58574718c8d5f0dfde0d89cc1313ce2a14b4a9b0ef83c616c4a9722d8e65238ca963138a99235c8e223588c660248e361588e25f05a676999add684c8fe6849111486cc8a0d44a472919219366cd9a42c5f7332ca0c57dbcd767ac83fd539d3fe0e094e57cecad23234e273628e263965f371ac89897accd1e3965e9f022829578ecbda2f787c574ecf023ed400b3438009747ccb222d8a11745c0aa0495b3374f82d26cc5cef2429229699c2d60b79a6572fc7be1f282ba1c25cbb1a29f45701c7167485bff3da8ff16d7cbd23235b2b3c199fd6c9cd863628bad6c8cd1234b8e596b7dd2e0b49af1494ccca4945ad338a8525314cd8e83e483720d8c51662c51622144ef0c984ed5eccd9638257775ec88d623997755ecd85623397b1429ccba42999896b1ccba3234dbf0e0948d264c99236f5ac3055866d6a7c8fe2605a9b23f920d6a2c8b60d157db5f680da50a5a7309e8f2684d5a6b0e493bd694c8fe25f59036409ee9688c8fe59941870618af1684cbda5995a0f32e996d67fcd963cd4aef2bb8af227c8b6167bccd63ea918a22159e31a78979669c28e0d159a309c8345662e0f62eb50f730d90f565bc32622c83514fbcdda37793ed1a5c01a00781c91a3c6961a38dfd659dda63f59ea5658cf223c99885657d616551838251159470c88351640dec63e09eed618c52e343a0f9610c99a2db8c0557fc3fe35d95fd60fc63a18c8ff5276d24a30d89da43d583b60e856a14e9eed60edf4e1549ea91dbc76e84d582b6fd8b7e6d4547751d85761509ee151ddf3e1579e9d456cbce2fa830544acbda4564aff6d89b4a15a9b51219c54244a40f72c68b162bf947503cc866289400303c800203d52530c59251609c2ae041830143dc28e36f492324890f5496c37a0df8c6649658173da8f5e1c157ff52f838e4ef4ce72cf8ce62f58bde2ba8c860dc4b873278b8544cc7e244c415b317815921ccc1221c473f1d3873d33fc92a33f4fd714e8fd55feccb228b54ab36494a9102c5aa102576b36d83fd452cdca45247bb03087b94a2ce364a2509f020909d491c2c25da43db30692450ebc3ae0f643fb19483f953fc3ca82949070aa890538ccc2e53f415b0568e31478ca7232991e15fcc3320dc577f2658d3a3458cba5df57ef5fb903640993315fbd33a41093952eac31a2ea57cf5f397ee1d0875677957ef7e19fda1d29dfd5f7c8ae262577322d97714b7d2d64b78e4e4d457cf7eb9e2e1ce9fd9524cd263458df54dbcf263c8936d514d9f66648732688534b0cf9141351cd323458e5e4d14d433458d3234e8d423499ad635152d73918e4a4b5534732f94914b2c8ae0c988fe6c9526734e8d163d0524b32e9249476cd3a3458f3632c91da4998cee5f752674b29265476d2ca476926749c83826b5929d476ccb24768cee49951db32c91da265899e2b0934d499ccb24b2934647689962678f222b080460d7803a0738b56514934a499818e72e53474768ab24d1935240897ed4d1cd1634997ce37c899632a97de4e593464db8dda2698f267fb4ab3265899e2ac57ef265899e2ac934d5f7c99632a91da39190224d0936a2698f2a7fc57cf30e8b3633d52cb47692c932acc2e32a81395f1c99634e8d1630b8caa5df52cb2658d26345971609f95ca37c92ca4e5936e4d4934637689a67fa8ede3939f3a1ae92dd4b2d2ca5e7d0224d352cb39192ca5e790224d0579f26990224da52cb2659fea3b990227cf93421af8de24b2579b32b91115dfcf3604e52833ed8c8d476cd1634c8e5e39689962678d2622d8cbe0d48ab6322970e2d291be2cb91da4448bda4a051db5df8fe2476577f0e09272408926d5c3cd323458d3a3508d263515493265899e2b052873f09d321c59ce5497c4b60fc51db3498d323a580460d7803a0738d1637c92a249791da4a18e760639cbd4a0d4923f951db4a58dda4a050bf42f970e4769d5a11a9a99068c1a281257731ae89895d0c3ce450857e461486b21a8c8d4e6cf6a5d0524b30d9249407d772410901e4e657734cc900e4cf576f6f59c1a1519bb15c3d0be6b19da21119e4d351d70e40b8d465c293952e9ccba2e957430ac8c055c7c8461c2571b83e86b2382570f35193765c2d03a408938553fccaa2e954ab2e789dd474c15638d94a9356ca522ad4c1f3358cda35694fe4748c1e23397cd574d5d2405900a5ea55fb370848e36083f2006842d474ccd633694fe3078d5a57e43b30ec91d157dd98a2fbcbee2fc8bf62f495f665156f36768576681440b2128409590cdc210a563736084c602083f1583c0ea41f90d557fcd1e39855f71609a0d57aca8e5c755e339d9799577cdca10a55d35ee903a5ec55cf02e842553fccd63368d5a57794fe5dc55bb02c842d54fc0b21094def370842d17bc5ee4008ffa5b145ef5b4900e5b245eb079809a03941df17a8dee17b81dd37bd53e67845eb6599a1217a99ed186cdee05c440f)) (q (ReplayFast.packedGroup 6 0x7f4c62687191023f94fd77f490a23f59e957f4dd9277f854675c5eb33e18f7e7f4447311c845a7545cc379d844277d515773091567ac620f1d59db17d4c72a8755db77d4871e1d29db57d4ddd61cc9f51882c4ba83a62075ea97af40897ad662c0520cd99893a9c90a3da87b23a98fe986fccd62428f6a3018c7a3fa617b0178d522878b7e26ba17a37a44cb0bb84c9462c32621791895b5c4b25b55d17168909d132c07e132823274557f30aa97f1864ccb22465f6323e897d521cbda44454835209022521415386f81520dd5d270b09199041c2ae041a049746cfaa22e5cd314a88f614b589335f89dd5e1cc3e33d4e6314d8e6128eca3a380551f864951e40e900a62456d716883dd5b1d7ee5a9d32a4e1902a4dd475b1d6902e5ea902a5e1475b5ed97ae410978d04bc02e007812d1d4c2ee0d147231d687525a987561c89d251d6d6c61d69e061cd9db51d6c7261d69dd15b1dcd2736872a73956a71d49d1a1cc9d351d4c75e1d4872e7d85647591964a3fe964d561d5865608ffa55f4ceb33a900e409949d461c02e0078125450d14246185861569b6d295ca5638055ab88194de5a993f60e6969a0e095aa87a96c623a96d63ff96d15aec8b624656a787a96c688194de57296a6309a20a5ac97fa5c596ba5af89e609e83ed882e1ea09f96c5881dad6880e1ea5b14367811836506dcb3e06d48770a3887587fc96620861fb1e486f187dc03200f81d1864e1924069046645551f404951d864e192622569787a969640f96c587cd02260161c323da1c187bc28a6a261eb40e902e5b461e7595900259450834c392f24dd93862e392ad26ac8aa26240033558a1e000908226a435b011804200b83590c1c2aa2e841530c3830602a807e05461e302083f5469c15614843674698b850a8c3160a888c60d961df35583b226a916e43861a386885c681885b1868c08a4168e0a16f8d0e055865614c4563158a1a16b0c5266b0852d876ce3a14b61d78759dd27d8873a7d761d78759e061c59f8d875c7121c89ded85fc2fe0c3828a2fa8bf60aba17d874ccda0c6a019873c28a0d160337639de21159d4d735dcd61cd9ded4d9c31a0de45638739366158a0314d9e1ce6fb857a4d961cf15f858215a9bd9868e1ce8689b721619365868c57286861cf7699b8e15b9dfd872c9421fea01d871ce3a14961c31a788aa25d4ce72da8b723d0478f3d387ea1e34bff1898f6a14c8e3a3f941b706d8ce63178c662ba8bfe0dc61bf0aa837d414cfaa3f9416b26390e243b916e414907e26a816a03a61bb008801e213859614b8d2e1c24d4f0168d4e2a3a1b728789a986cc59a3145cc374a9d321d59cd55bbd0225bb4e3f38f852944fc2c61f1461f062861d389d13e208415b32181592a8caa23894b873048b85609cc4260949eb38f9cc1210cc2621043ef2c089e90d6c35a0fb5b173da9b15853e14e2ad57835e08ff1106c41a72f61af3ca98455e5c18e062979586acdca1ad61a73728e9d868c5766df619f013802a0a5618336090b12e7cb9e860484721187c9866cb762dc8705865d02e62561936269002625618f40b9495862d01640b9591861d02e405991d092cb32092618301a8ac1545c8061f895151f3cbde1f3601b2dba01963acf2663a617f8138c8d2aecac22ae8a762d747c333487c185ed16e4804ae729d8b2a2b9461f233861d7a1cf6a2428ff1187c67e13c861d785cdde5a05b1f6c79e161119e8585dc6aa85cc1a6090616f3218349628cbda62854cf2018802533616b462815e14a54ab02394a9859c08a82d4453114840d858c3ca0f18879857c08a5ec615b35f8df5855c9e62be8a291e3c2a2236878d04ecd8a361813942ac2e242a91051d8cb02279819a1d8615345e8d76852614f3628e5d852cd1e39761430c9a141851ce2a216614322ba09984fcc860d447632338e7e1d8613b39b8ac184dce425db855e15d9e91143c60a14341c30708ab51eacb4a1ea612f29d8b322af4a6f2698a6e68fcafa68f61231068f6a24c87c9845c11a0ca5a833c69661272d37a30d828e49283220c789ca01490ae6a060f76b588212d3cb4e1ea60e32718ca9837c3268264bb71338e01276cad6301408749289da0a380860bf4a6f2ed8c163278b81061c1da0a8831623192520d98a6e06149d336289d1439cf223c998fd423d0e642350632c4906129fce3e29f4a2744b8a25834ccb265b40bf30b80bd833d08a41e518b462831145ecd7637c479b0ec809e1e64dbb3a89cc20c88c8d2edcdba46e4acb29c90fe45e8bb62b260c781d8349004cd0a0045eb37e3875277b46ff1bf8431610cd0a7ac4f733498d3a3dc98414a0cd3a34c899e4a04d2b3468d2a37d60c31648e65829c0967cd4a6b0248a69828c9d6023834513ac9d6274a0f60218d7e13a608f7e5965e6bb60873438d1e37d60830228e0981fca5e38060631959069817c08a314605335d84e980ecd0e3448fb580dc2661c260331599c3127ec9fa30140c3109842a03086fd) (ReplayFast.packedGroup 6 0x6ec4a2f2058349096c25a38249230c6a09921cd42e74b482b20a9d2a0b79a5d20ac2d60b49ae11fbc6a626147bb1109f0913ac08e29142e30aa8921061c6461909365048c18604882e240897610b8d00a061c1225d78ffe5d64123048970646d41230489aea0b881865d684ea502827e57297163999732426940639189a67e6881659788726b794f513adaea23a818657083826c441876ba88ea30681861fb97560e08829061daea0b8827e5729716061909a50189a613a882a30f8fe23188a2e380881e1af811664987ba48c4a2f0b89aea09f95ca5c588723f88c6230f81227e591e61af811664987ba1394873205965e0bf44eb6ba95ca4269716501827e06189a604882e213a8dfe38091e6038a08d13adaea572909a5c5940609f81862698e6604882e21af84ea7c18ede7e647ef408940d048daea23a812257087ee30f94f621c83825fe940921cc1226ba87ee30f94f623a95c253e82e221c96fa1f98dfe1af90f921ccbde2f69cee2429bfe1f28fa618ea1a51fbdabe6ba41236ba9abe21c81226ba82e22f68bde30f882a1fb880a41b8dfe73b890a84887ca3e9841e3a748730489aea23a8c1a3df8f865c594fa0b88e9221c906e3da9cee2428c6228b911233c86ca2f78ada1f284a63ce97c121cdaea1fb9ad620a41874089735048daea23a8c1a3e28f7e3e197165018b6653e82e26a69e8641b87ee1fa882a37f8fe25e186be3188c9232b8af63f98c022fe912a628812209c80ce4268b562e2887246b973606197016c6cbda3f954fb53e9aea0b88986242906e1f79b136b594f553ed0226ba82e2261890a41b87ee6b594f96bdccae3f85a4b5fe8e9d03ccc122698afa27980f15d4c62a469574b0ab830d5d1c6de7d7417305081715cfc70a1f14a274688f7a289573b019a1b556dcf2a09e83da1f795b55cadaf66a8860a692572779a846e79156ff11c9a915bdcb462af56eb7929c7e17e9e95571cc8a0dd55bf19995dd44ec07e0a5481702389d50a4c90e0a447b744e87b60a842e36ba82e220594136b58825501d7464089749426d726408972941bd6fa40896fd379c9a66c642e35c191b62049aea0b896ea240906e379975a3ff975e3da88ea73b9bfe80295c23188e725ce909a43ec382502509b81a971609f97265d1a24a5cc4de74088de64029761379d70646d9aea0b896ea204906e4088f6a23aa00a5cf8de656f42e35c191b620482e241bd4f620ad02253e42e35c191b60b8882a42682e220a85ca6ba970646d88122058d0230694123da890a73b9fd23fc8c6241b8382501506f17286ca37f971633c911233b8f3a2b68a5604d8dde41b97c243e9961306d022571482b6ba882a40897fa5cf482b5fe97390b8daea5c191b62058dfe1f496f65c595ca3408de65d697465c995c209e83da30680e20a6882a0b84de76ba95ca09f97162058dfe408974a5ca973609e80e23798afa21c56f75c191b64268d0240895bf503838257154135048ffa7fb54130e09411426d40a0e08d02570481742695be20391b62059d265d4481756f880e20591b65bd902a0e194f956fd5be5d5dad66ba5753570902a571570740c903e5d656f740c975956fdaea5c58e25426d09a206880e89195be5bd97065d58ffa5d45707409900e5d856f75d3a0165d655bf23f891656fa1265d355bf6c496f656f97062e397516c4d026571838a53e5aeb6ba9b125d3509b893a0f646d8816426902a40494fa46d83865d88936571509b46d94f6426975e4019759426c936426624f46da24e40d902a5d3624f5d490425d6624b09e96dd891d716025509b0e195c1067c19e42690ed877dbfe3da863a72f552f18e952d251ca1e0198e4e877407701d8945890c09e36b846210440af02b82ea0494a531da84d229490f604d525f020925d831e0368314e1337a8e1203b50db0028e690ebd0da0eb623b2708fe9598d6620d256df88e8b85491d24632296dd88fc8123da87c92c1c6be04582412b3c9e62c18acd88ed1ae43f9a3d5e0ce92331ccc65e0623732b8b2e2ad596f1ab89855aece923fb56935c58e26261568732f96b923bccbe0c688ee0d2567b2b6887d59dccbe65b559f32fa13e2b055974ff8ffe4fe53df6059a21239d3de59b83920e795964b894c1237d67623488e6237959e340967959dd6764ff96ce5a4839223095b2340968588cc3ca0f087bd86dcd5686d41730828171755ded279e85fa72a5b1f88c9d561189b1d88cc3ce11e9b1d812d49a4009489048c122812619740ea19588bd1c638a841614b49b72d689b62d7622b1c59f7986be1ae61662272dc8709888d0f628f61730a283491a4d0ae85c468f1a391b61a286924fa621f3ca98cd4dbd36e691621b88696523ca9639886cf223c9963d885c1f607a9a314e6ccd64e66213378945d852ca8e01b5fff1579d657cecd0a85259637ff8f265204a3f65898963ca988102dca3e02d8a01691d36a3ca93955e9da460829b3d5bbcf223c997a50dac36a7ce56eb5bb96e9))) (q (q (ReplayFast.packedGroup 6 0xce99ed28acc9e80a49b31fe94cd01ec07a26c48530b680ed1eec0b254b466b19a94f109bc85209b921d1ebdde23de9ded1e9cb565e68b5d17bc5ee5b3450b1159b8a1e99e21119dde615d9b79113df5a1e09f910e8c4660e8a032113845e768446714297261198476793450b7539d461209d590e8c43e11287b90a4ccda3238bea0dd41c754094ae22d8292071843a08b8a2a3f0850a0e8896a0d3852218a9365142ce2a14243a32618c1a24391a644087ae0e84a2b2598d024b88e2523edcce6d29ce21e9c576048434f0f1801e01181560d342930f18292148852e2438d2e06587090a4c02e007803e01187a61bc422f0f7a0b6343801e14b41c722d88fa28a822e46983c6071804e0a4809618a8985300cf22887470f6d69b661c79b550dbdefe769872e743422f22d8a2a23e91a618a822e2618d02504422f22d8a2a055852e38a8d2e34388fa46981c6876862a06c91d24718dfe0658cda340831a466870e2fa8c020f78c8e3fd8cbe2d6836e33f822e0869b726d4872e6f44cff2e7821676785827d04b9f6f99b8615a9c3d28ad36623ec8b625a8c1a2439ad214991a61489102343801e1eba0fa0e847af04887ae15a85826e79bf21859b3d1ebc7ae7949f4a1859c851ebc5666e985e671343a30e888fa1eb812123edd4676a861671647af15d9b6a1799b910e8dda675785e271a436f4ff93f240093f90ccc65e53642e33449171061ccb62e7404f0cc804e0b897ee061933a4ca97063ea8ffa4cf41875fb82e2061902a4e1418701382e25c18faa357404f061836e0cc804e4c393066b583a10dbc1860cc93060e5804d0ccca2a476804f0b8818601383324c1902a4c7433323e8186350804e4c38cb20c68cda2db836d013cd4223e82e201393860cc8ffa33f938d0ccc04e35096a5013c7ae23e97c60cc802a0138cb28194d5f40a90124e747af23e8cda0aa8eaa1eb8f7230f8d5d3dcc7ae23e8eaa2418d420b8932a404938d1ebc8fa1eb8eab35081866b5930d350cd4223e4d5f20c8f7128dcd5e28d4d430b881864108d424c1901e3a9d66a357cc023574d430b89026061931e0b8900e4098cfe4e748fb23e8a2b5c282e123ed2be0b888fa40a92a923ec1864a982e232c9a1240292c10e8c38649f436737891050b8c2e2061931634c8d164d1967639742e3350935e06193160b883664dd929606193160e283a24ad933223e8d024668bde5df8d3a3458f324da92fa4a58e26691a19e09e87de74c43674a5934e29c832632ca0d257293965f192da4d0a11a4da8e522798afa30989a60d9a02a4608a290b8c1864c582e27dc8ea50b8c2e24a5926e0e693313a9c2e24a5926e0e793750b8d26e0b892b63a983924dd4ea749b82e24ad838e47693310b8c1864c5804600e97f20b881d1061d70e3aa81863a981863aa8cb220b8d3234e8fb68748e813a9c8ea3a0d1da4ad4cfb24592cd2e8ce727a141870618eaa476970925dc8123a9436f23a9281061ceaa20b8b6e0618cce32c836e23a93210dbd0224af4187061903a4ab41873aa804600e8d0235092660db89165df936606180962e889761af92692e8cd3a3458f3220b804e1c3802a22da0fa8678fc1061ceaa0db8ba230089163408ff233e81862098985349d00a501436f349836e3458cda4998d323a5882e34e831a2db92825df8f3232f975d0dbd2665df8eaa3408cda4998f7234c8d263a5882e0138d3a1c3831a00a8b6e345803a0258f3e4a08cbe3968e822ea86be5dc84360dba0fa4db84d60938a5e37c4e830258d023a0804600e9366261926b1a981d13a0ce8240392753a0d2f24e38e8249a527749d839e4a852673aa8d0220b802a34c80463498d1600e8bde2e88a4e4668e96243843607492661af9736311809604784d65dca0f95cdcbde2e8831a3368b6e5cd52670c68cda2db92665cdccba4a05267499831a5cd975f3458d2637d8d32396936f4db9a414e6cf3e1c84c4331093994c8c31a4a04eab3aa903e40c93953aaceaa4cc52873c793213aad0224ce4e3338c8efa32a47630c587613a0c1e24d78d320118d2600e8c1a24381923a08eaa07484365d74fc34a18fc21c7873273557373368b6e5cd575f7229c9a1de9c755d6c91267857432448979450d74245056fb5be9d9675d85426e0575787592528839db5494e1d61d09db546bc33e82f4b833298b662698c12494918e46b8a923ee8b815cdccbe4a057073338cb20c9a0194d8c0e26cb52873f092861c6872e77b535f4d890224d75703131a1e131bc90a25f4c0731e8c6e30156fb5be85661539e995bedbde14e9bb953ece2a53b540f6de9bb21549c19501d03a5b3523316883e9479dc1e3e19c49478c63627f50fb7b1883a7d6458f16386221b1509b38889f501dcd52287807528ac2d228a506f27989a64784f8b165884e6184c9312f97b128cce663878e5e3428d8a28c8e9d306c90e2458c1a5ee890e2458c1a40897bd306c90e3ff900a5ed4bfb6ae8b8b0809a4d291dbd66de853a) (ReplayFast.packedGroup 6 0x2878dea47f9206254907e10487de03b4127018a16665c40e7018997231f8c5a03999b204999c636096d60d5412765a806265c80e666c84b282c99be2df809a2fa8bce0c08be22f3809a3758a6664899be2878b6a0b49549039c09a648996a017806265c8b6a2fa8bce1f482da0c280e610e848e12e999e671809e36b8d523e0a17a66fa0f22818e11039c09a64882da018997231e8c762da8be22f9a0b266f8b7e535845a122999e67195fa18f863a60f99ce2bc957a39d9561026c06265c909e018997212d80e685799d202699b2168874266d40e7018997231f8c5a039996a02699b2018997202084b62da925e58da0b236599c666f99d22df8f825af845e667915a049409b0189972427806265c809a31f8c5a039c5a20d5409b0208b6a2dd82ee0a540631ce99b201887564bc40630b399c264880e665681fe02680620f38a0605e960e352417b05e82ce07e99aa1ce99b21338a610f3c1fa66a873a66c8bb605e40e70b399c205e81fa66a9922018863e66784460278d4a435907e0f381e203980ea0b48a06286996a66f808e27543cf648817a07e99aa18f999e11183ce0188d4a43289523f4873a41599b10f3c2ce67081fa66a873a66c817a13399221908c7a2f9896e1ae8fea08995950b3c1fa66a873a66c817a1339316648806231f8c7a2f982ce08e863e369999e66e844635290ca2548fd21b489723fa888623788e50b3c1fa66a931664886421ce99b231f8c7a2f98bea65682ce25b86ba0dc99ba3fa81f60d893da40593cd0b3d92205e81fa66a873a66c84ce0f386d20b391390f3d922656817a07e99aa1ce99b2133864207886a264d81420f3844666796421e599ae1cc8d6d0f3d922018864214d861a35242cf64881fa66a873a66c817a133894a1b4417b671817a2db992105ed922018847a35290d641fa0e607e99aa4c5864214d873a66c82ce6708eba673817a03a809a027995a667849e37291e105eca0664d83ce2a0817a050995a08ea0210f3d92228799be2818b6a20592f10b3ca2203a809a027995a667849e19a8ebe67341fb07e99c20b38ece67342cf07e99c20b38eea67142cf64881fa670822a018846a35290d641f8b6a36d82ce4c183c2009999e02780ea2818a1a62499bd0b3c67627841fb648806211a8d4a433910a435907e432895219d83ce28189d26718452656809a07e80e60b384ae66742cf0b3864214d873a66c85e2101869a1dc90e9114d9220f38452281806211a8d4a435a0e64c5864214d8ada2d78b520788a820609935114d92219d83ce27499c6281845267343cf648806211a8d4a435907e19d86421ce99b20f391b6656993616e820e03a809e6678eb62b199c53add9aa19083ce16e94b23b099cd274c6420f389d216e49e319083ce16e44af1ce99b212b8e01114c06211a8d4a43289521ce99b2114999e12b8dc22788eb667244531798451274cb6a2818a1e66f8aa62744d933648f3d44ec06231f8bea35290ca435895241f8fd2656837202681f64f192ae4fa4d4b1908536352a0013f4c5ca1918636673840e6674b6f0829935252c64231e8be611e8446671999e18f983e18e863265699ce66e8fd23ac99ca16a99b664d894a0799449298d9222f88bce11e8446671999e3808dc28568a61049cb6e2dd83c202c805231f8c76049823205947572da8b761b1c2ee44e46431d59316547873a66c8c7a2f98fea3f9930e19087564c786c613399c63b48a32672531f31e8be63f98fea19086cd4c5cc5a2f391111d5d3164c3873a66c89721d599b54c5d9d22da8f394c3d9aa048856664d53072dc8b6e35d9ff937fc5b237f52fb3878e9d4bccc7e316834946dc09a07e80e935bd2da674473b2dc873a1d1874a1c599b665a99d266b8d6e80d99ba45c99ca64d858222c88ae25391b54b6cd7a33952c331f8c5a0d44d6f2dc8b765c749d731d8b6a31681c22754d4b3528d6e33999d14afc0a618384054adcbce6d752af0e180e54aad2764a89b614a9c53e70c52a314d854642c9b4d4a5d2964a89baa1569bd94a8c5861579e954a5dbee7a985567c9528384d976e1509ec549fe1367c3527749d856615d854275f527749a9b8e14e9bc549ac54615a9b6d499c56615d998d476c74a88a51733618ce5455cd0a3438e99443cb6a6b1501b4069032647501f4078b1a2c59459407d44e2c998a51cfd156407873e736874a74d510761b89a662150ab42a9db687550ab7d49755407d1561cf873a1d09ce5141ce1a17f840e841850521ac86e21a47bb12887b9403d82a6f84a47291900e763854275b500f159854e7a449af28789ad000c06600043ef27983ed17ac05a17a4597165822d03ccc9e03c50030aca23d3fdcf6a7f44d7322b9f6101ecd7201e4f8b166910d3dce1ba3e24eab38789f538fc5aa399415b31d8159324c0823244dbb167a14529fc16229f4d5f0588e3d2accab201349ff19389fe34794ed108e2321084d4330990a933fce3636e4acb3308ac90fbcc120fb4cdb)) (q (ReplayFast.packedGroup 4 0x838126671806265c87d2026996a0b6847e66f80022a399ca1d391726744127648806265c87d2026996a0b68bce2fa830a01799aa11f812612699364b0806265c8c76316a0ea39b85ae66f8ac26728a8e53441271f492c203b871a66b40ef2dc8b762f98bea1c288461c140e713083f5026cb6a2dd8bea2f3808a0c38295017c06265c8b722dd805e16899b603984b266c809a1c2871266b409b02699220189972039848e667809e12e99c6017843a64d805a16999ca1688c7e31e8b722da8b76222820a1c1877250090e243b916e41f8d4e03a99be281a0f1039c06265c805e1688c7e31e8b722dd80e603b870a1c1879222140ef018997201785a266d99ae01899721c9872a65aa15e67440e7018997201785a667285a266d9936026992266c80e66748fc603b820a4fe86ba255969d03bc06265c99b20269922116848a66799c63708d8237d40e7018997201785a231f8c5a8578355017c06265c80e60fa809a648806265c80e63be996a017843a12384b212e999e66c99c60278dae03b99be287885241d895210487721dea11266b40ef018921665c40e7026806265c99d2039812610e848e12c84ba66799b26718d523e08d9a6718dae648809e66f8066) (ReplayFast.packedGroup 3 0x39cb722daa131026cb6a018997283c80022928a6a4b08c763168abe16b9215000c06265c92c200099b2648805e66a809a36092da13080e6674a0ea39ba082015993614d85ae66f996a08399ca2a38d6a4589096060409b01899724b0805e66a99c602699c601899726488be22f3921666f8a66287817a45ca05e674812665a417b66f993601799aa31d8c5a6728ac215d95e9049d922018997200099b248599be287805e66a84862da8b7e01d96a25c8916a02584922549866667867a0ec400364d8126671806265c92c201799aa0009216026c5ae3b599c9000c05e66a9922))))) (q (ReplayFast.packedGroup 2 0x2da8b7631699c602699be64d80e667480ee1d584be65a905a2df99ca2b08a8e5ab84561cd999e66b87961c140ef03b806265c80e667499c666c8f8201799aa120993602699be31d8c5a36399ca2b085762a396b20f8973103bc06265c92c200080e667499b20208e0a12580ee1c799ad) (ReplayFast.packedGroup 0 0x3018997200097020189972000808201799aa31d8b72)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14317711826952),(2,125675),(3,32139233448),(4,125671),(5,7298155903778819076),(19,105667),(26,32945591468),(27,1804118820294498826),(28,31871060013),(29,11407790846519817),(30,22276404709925),(33,14664681484441),(37,28504847017),(40,6556821391173150),(43,6520674013221508),(45,15833585258121),(47,32808217236),(48,4006810749039628455),(52,17475985261086),(60,4088545417140809),(61,15420849431117),(63,3500750621911618697),(65,27026076295),(68,3500750622851404937),(72,88108),(74,7047339142091398),(75,13766481745545),(76,7048439730082438),(77,13766483845257),(78,16317309628629),(83,5569592416287768),(84,1995749850968336708246),(86,16453804856975),(90,365434437400631317535345871876),(92,9432437393461764),(95,32677152940),(97,4421775442708093077),(101,49888915),(103,5315868105148994566),(104,8176613294420616),(105,3500961728144154244),(106,41755271),(107,4602061611485199522),(109,30253334161),(111,3500961729889246852),(112,3970641080187719812),(113,3483441563472314004),(117,14179607584911),(118,211743),(119,4295286040600321071),(139,12804953034917),(146,7297276175522952),(150,6556824222386820),(151,6414433838246534),(152,2093475991198667276),(154,4602483407068946082),(155,32932980379),(159,59087505),(164,8811238468959898),(168,19661703626254),(173,4601779719627169442),(175,17549016788147),(178,8596684682844709),(184,63820456),(189,31856088719),(191,24736245896),(193,34276195993),(196,4006951485453719178),(202,14114516705928),(204,32126883471),(205,6838640511356036),(209,96404),(211,25546276491),(214,55933067),(217,5911824444034404872),(218,1182643179880373492203151),(219,4257672983148025904),(220,21381065870),(221,25543128214),(222,25543128206),(223,25543126158),(232,8175442374248489),(235,22343102517285),(236,20217631100425),(246,45666839065),(247,30646816933),(250,32928518309),(251,5851778945556),(252,15691170269828),(254,16448427742887),(255,31870799016),(258,16312201208491),(259,10351839440555529),(261,4511425704497862283),(262,2273315703342833163945),(264,586227236880787430946968708),(265,12530342776454),(266,15829952975015),(267,15828877659782),(268,15829951401606),(269,15829952974470),(275,2180145022585570094631),(281,4257883250225338916),(284,3392558803611570697),(306,12736898866825),(314,16039743163029),(315,55933115),(319,6625265192346756),(320,64326293),(321,2001149307240846345),(322,2180901204140507811364),(323,5372203513187933706),(324,558200063828146558086152),(326,2236207379969595496098),(328,12805221734026),(329,16105367754923),(330,16103756617354),(331,16105367230090),(332,16105367754378),(344,16243075663917),(355,6768411223609511),(357,13012990513317),(372,31590016667),(378,9291426235685385),(379,17484855951400),(391,5444222691562503697),(393,66942647),(410,32122162831),(419,13217269096497),(420,917765569385338763547780),(421,11978433175173),(429,17486885510315),(433,14593398482057),(438,3176525669672703001),(442,16861283309733),(443,6556823552086183),(444,25012299410),(445,25012299413),(447,2051487103507484191878),(448,32529542323),(449,32528492178),(450,32529540754),(451,8597655102957580),(456,16792832002196),(463,16792833575060),(468,25281507977),(470,30115191854),(472,2784589848002070),(473,55933087),(474,31328406153),(475,1071499419315083429908),(481,17549419962527),(482,34129113616),(483,10915477798539807),(486,969752721797568008708),(487,55939717),(489,14871512584336),(490,30254930577),(491,4403688677065388068),(492,8985096327357593),(493,21379690544654),(494,32124522121),(495,13081444705446),(496,8811239547181722),(499,8670293209736358),(507,13288408702633),(517,14595962014357),(519,34291176167),(522,6627326236325913),(524,49114783),(525,6147208857128571930),(528,293118359199224309131521044),(533,261619953289292855430646852),(534,16105769883291),(536,13149490731179),(537,4258094769580038669),(538,4006951489216804523),(540,4257884226819512376),(541,28639065753),(542,13081982624938),(543,34154060974),(551,6836921314907270),(553,28637738137),(565,4583551327031819807),(568,11688643994617868),(570,34284602015),(571,7226149641728657),(574,4257602339525904404),(577,25953123993),(582,57768095),(583,15212555105970),(584,53835935),(591,25952075418),(593,1967268544432590345),(596,199463),(605,17549418640018),(612,16659698002580),(616,4602202692570930850),(618,13288006049965),(619,5840366359381545476),(620,13216728019513),(621,8600408595733648),(624,128660),(626,7508384828437137),(630,2273262788112292355734),(631,15696547383940),(634,27295046827),(635,6555171324753978),(637,31871062700),(638,4439367835583327367),(639,11842745355919),(640,15833181032070),(642,59061396),(643,17484860682810),(644,57768123),(649,3092013497195602152516),(650,1948551218563944980),(651,7755157821557402),(652,16455810242705),(653,34288006815),(654,4439755275993698454),(655,28504549952),(657,6486041952284717),(659,41757838),(660,8601024915120265),(661,31329723048),(667,2183831177381321289),(671,27702433451),(677,31863177917),(678,25279158947),(680,62232261),(683,4511953607518947994),(684,31734471363),(686,4259294493437692048),(690,3811454284453059009050),(691,11759150042456590),(696,2198555448270330287631),(697,31998188233),(698,14321487285390),(699,4295322396969738382),(700,16383071587470),(703,4257601787595597836),(705,13285581988494),(723,30254928529),(736,1154455548531271038495),(737,23376050819604),(738,3391712454533980680),(739,8606190431775),(740,8989294401258658),(743,4258728514292832780),(744,34276208239),(745,29046966420),(746,25949978257),(747,16797136160916),(748,6555171318448698),(750,22969371630153),(751,21319293627935),(752,3479087575113048270856),(754,28494080651),(763,8318861773920805),(766,3392909145705292296),(767,8988394725660298),(768,14595942312524),(769,17281662946454),(771,32805857988),(774,25954172462),(775,15349455608895),(776,11548799724179985),(784,8986473002528409),(786,15418974085240),(787,16311525660298),(788,31854774916),(795,17549419966647),(804,32931924617),(805,16454885153966),(806,6836922120737924),(810,32808217284),(817,17555464748174),(822,4601426638418310795),(825,64342227),(826,17484849672720),(827,59095241),(828,59095248),(829,59093200),(830,17549412349081),(831,2310156276534583319723),(832,50687647),(833,7011619336587609122),(841,17484855964200),(842,61165731),(848,491865409691184547768328),(849,53839532),(854,4205109735787696777),(855,27291900075),(857,125635),(860,25953136799),(868,32946890949),(872,8424486197076111),(874,32928516740),(876,16867596249737),(878,31859234459),(879,7891211620728345),(883,34291155615),(889,2143357926891024847368),(891,16035036089990),(894,16042560671909),(895,3392911074172885032),(896,61182120),(897,13766485398046),(899,8989020060222626),(904,8354875116201114),(905,28502748312),(908,15490522110117),(911,31863175857),(917,7444104811786046486),(920,16317982808109),(921,62232748),(928,15488105397368),(936,16448965138058),(937,66942623),(938,32140284588),(957,12806297311397),(958,32928516757),(962,125603),(966,28494080647),(971,12942928594989),(974,125652),(977,115408),(978,6556820586915352),(980,8988400770710690),(981,4257600674257446925),(982,32125832847),(984,193335),(987,64349421),(988,13012050987658),(994,62215845),(996,31854776485),(999,3212767088511310378),(1003,6274934884555307),(1004,8847113526539938),(1008,16792295131284),(1011,30783661714),(1013,4258024827678390317),(1016,59095193),(1017,34291182830),(1018,34291182782),(1019,34291178686),(1020,34290130110),(1021,17548074113195),(1024,8985303291088025),(1027,4402421487757451276),(1030,66646081),(1031,7895345002488392),(1042,8315766739854381),(1043,7894105629704243),(1044,34290130107),(1047,213819),(1048,5912387944550011462),(1049,17280321822925),(1050,16311526184591),(1051,4405617082800713),(1052,221977),(1055,207625),(1056,7894724658150496),(1057,33736451730),(1058,201485),(1059,151309),(1060,8322989964814),(1062,4277625690750802074),(1063,23801711241),(1064,8316453904472613),(1065,16796194261652),(1066,16792833582244),(1067,3500503712831706249),(1068,30646815381),(1069,7226149638835332),(1071,8174891275718697),(1072,13837351070865),(1076,23660400655),(1078,16868141275308),(1079,8423450695245967),(1081,15421648726624),(1084,221999),(1085,64072345),(1086,2180036724538526692920),(1087,211791),(1088,16448965138603),(1089,3826102569230699072),(1091,17209721459866),(1092,59095256),(1093,30646815371),(1094,16448965925035),(1095,4403828864796613156),(1096,15418175026230),(1097,16448964613799),(1098,33200091796),(1099,215881),(1100,12802238737971),(1101,7367231530934409),(1103,8668436978558087),(1104,16243074091053),(1105,195413),(1106,16448427479207),(1107,6627322604320780),(1108,3392910653373043239),(1109,34154072750),(1111,66940575),(1113,2143215012242817833510),(1115,201541),(1117,4403688128114876458),(1118,31870799048),(1121,11565311006345),(1122,2051559161585110440107),(1124,53818516),(1125,217933),(1126,49888918),(1129,12805221734031),(1131,8811376984816277),(1132,115401),(1133,4758337853920645636),(1135,59087561),(1137,27295045803),(1138,2208609392785905769614),(1139,32528492171),(1140,32123213455),(1141,7281835314229838882),(1142,8601228505281061),(1143,12530075127439),(1144,15829280312975),(1145,8600954436118540),(1146,2310120247737570400922),(1147,6697699689193129),(1148,17487424769198),(1149,15695473642133),(1150,4313690218268815022),(1154,32528492181),(1155,34288008379),(1156,17271987721866),(1157,51730597),(1158,65910972),(1159,32932193938),(1160,4367659734535776268),(1161,3429009824099616799),(1162,34291154103),(1163,17209454057099),(1164,16861685436581),(1165,7894097828789785),(1166,276136600307031751799606276),(1167,2208537054542600690842),(1169,34288004767),(1170,55937177),(1171,3429010225277722157),(1172,8597930794108985),(1173,55915668),(1174,30248877710),(1175,15691842407049),(1177,8318033647131149),(1178,5992627891886604),(1181,16240656540205),(1183,4257884090161717293),(1184,4257884090161717805),(1185,3825926647516031552),(1186,16447756654218),(1188,31863166629),(1189,8316454741499949),(1192,2105997085067906918412),(1193,4258020138482423308),(1194,2180829075078215116812),(1197,17209454072986),(1199,10348541979414031),(1200,108220),(1202,34276210354),(1203,25543128217),(1204,4401717383694146085),(1205,14044990863981),(1207,27431622765),(1208,49888921),(1209,32529540747),(1214,16455824940206),(1221,115411),(1234,4257390682329872429),(1237,2180937797416389269156),(1238,1755653235342194531885),(1240,2254686910506806301209),(1241,49888910),(1246,55915673),(1248,32140282060),(1254,4367521069939640468),(1256,7892865466310696),(1271,17549419701906),(1275,7048438648984080),(1280,10351428197436934),(1283,4257883677039548940),(1291,8316180130486293),(1300,8601234563483756),(1301,6274934886391829),(1309,4258306302629927437),(1312,28491950096),(1313,64864988),(1316,61179560),(1321,15486618512532),(1322,32935873173),(1324,16455819415183),(1337,4581578660640215071),(1338,11440145759998980),(1342,16309646347919),(1343,16861685962389),(1344,53821076),(1345,20218434833935),(1349,6767926818668601),(1351,66699456),(1359,12530342776457),(1371,4060605176832922758),(1377,17484851757080),(1381,17477333438480),(1383,31729223868),(1386,44101672),(1389,8601358593561),(1390,15828877659785),(1391,16449638322343),(1393,33738538646),(1394,59085457),(1395,12530342776463),(1396,34150112302),(1399,16448428265639),(1400,7259954917465646),(1405,8318861800668205),(1407,16317842282664),(1425,17484853329950),(1431,14595962014345),(1432,3970215149742133894),(1433,34290105531),(1437,53835437),(1438,17486880005263),(1441,27565316767),(1444,7929772128166040),(1445,30115188776),(1454,17557075360943),(1457,58820288),(1463,3876132708717076),(1464,17280321821380),(1465,15414401757726),(1466,1737170469836129591343),(1467,14591914732078),(1468,4259256831234300429),(1469,8318657665536657),(1470,6697148184820781),(1471,1736990112672211292710),(1475,114883),(1476,59078810),(1477,115413),(1478,15693991201412),(1482,2198483185216870440456),(1486,22279223282185),(1487,2273315703342833151122),(1488,8985303022919855),(1489,4401999408429559863),(1490,14868143214727),(1492,12805624387215),(1494,8985303022919341),(1497,5569043063127065),(1498,32140284584),(1501,4583551325958077983),(1503,56732355),(1504,17551299534478),(1505,59089049),(1509,7259953953513999),(1511,27431598668),(1513,6202225919533582),(1515,15416548442158),(1520,4403689086428172319),(1523,8601229867436140),(1526,3609293169878381065),(1527,25953136816),(1534,59088529),(1535,5569595510391320),(1541,34290362002),(1543,32140282028),(1545,27017947271),(1550,4403828865601919525),(1552,62246604),(1557,2309849960700758283930),(1560,6556135953077380),(1576,33200091784),(1594,7473259769817678),(1600,2254762350482360162346),(1610,12667106699409),(1617,57768075),(1618,16454879108267),(1623,6766277557286976),(1624,28491966992),(1625,2180108711771348426797),(1627,13288408702609),(1634,605380804738976608546262148),(1640,96277),(1641,55933081),(1663,64349349),(1667,55932589),(1668,17553723327163),(1672,34290107067),(1679,22967089928777),(1682,8425176215936145),(1684,17549419968184),(1685,1154438325033162529392772),(1688,33191962760),(1689,8316176096614425),(1690,5357936830594584),(1692,11971013400369689),(1695,16454879106703),(1696,7472851218407561),(1698,50682516),(1701,17556546616507),(1702,34288009915),(1703,17549419968176),(1706,65923812),(1707,16247378249867),(1711,115416),(1712,2199384611858842474150),(1716,16311526185131),(1717,115353),(1725,59087513),(1733,4601779719627959970),(1734,34291178713),(1735,2143575159334315774473),(1736,63822540),(1737,16317309627028),(1738,64317093),(1740,4403826936893200409),(1791,34288008375),(1793,4257671051462593044),(1838,4259572931713063465),(1839,4440069733091471014),(1840,1921853942472090087977),(1844,8246431608559242),(1851,34291155639),(1861,25413634697),(1862,17557205645996),(1863,30249678509),(1870,17488500085946),(1877,2143215012239865051183),(1925,6415117267030582),(1934,14937676148402),(1953,34288009911),(1959,14590714915474),(1964,8600954972960825),(1997,13288140266153),(1998,62246572),(2011,31870785704),(2039,5048292744135714824),(2047,1626381703966952278029),(2049,4186143707004490404),(2050,17556538491567),(2051,31871062732),(2052,32936921749),(2055,13218607067193),(2057,3500820990655270020),(2059,16241439037969),(2061,32529540757),(2062,34157218490),(2063,30253355662),(2064,27836912270),(2065,213845),(2066,8952243033534480),(2067,13353362459780),(2068,4277482336005998728),(2069,14588961942040),(2070,14592988473910),(2071,31854774933),(2072,16312200418959),(2074,30256763537),(2075,7749099187347977),(2076,14588961679896),(2077,63530651),(2078,32528492167),(2079,31327604873),(2080,30645766805),(2081,61723304),(2082,17475180753432),(2084,8316799950344868),(2085,32931145362),(2086,53835930),(2087,7469960688316945),(2088,14595962014396),(2089,14594482461353),(2090,10878110986337),(2091,15414409099384),(2092,26486067365),(2093,23129574020),(2094,9912279121433),(2096,31863169707),(2097,32538457267),(2098,199467),(2099,137993),(2101,6147316337618237500),(2102,591423154660242772482585),(2103,53835963),(2104,16798347274957),(2106,31317905573),(2107,15414401757209),(2108,28506688165),(2111,16103756617349),(2112,33199580821),(2114,15414409109624),(2115,7892173156528657),(2116,16860746438821),(2117,14114516710033),(2119,10874351792657),(2120,8984683874177686),(2122,7188485709509137),(2123,16247378778769),(2126,8318657665519781),(2127,57775804),(2128,53838523),(2130,1967092831809968650),(2131,4277660736072029356),(2132,31870783660),(2133,5911824375046506504),(2136,25550747299),(2137,23129574037),(2138,2310066204542032763051),(2139,57775764),(2140,29568348805),(2141,1792492652200057966724),(2143,1182624660796196881248904),(2144,31317904021),(2145,66646113),(2146,34131198488),(2147,19358859792),(2148,59078815),(2149,50381376),(2150,55405747),(2151,28505354389),(2152,1765057322370145004175),(2154,17486870828711),(2155,14593525082682),(2156,31854512772),(2159,8986884915424918),(2160,13288006049453),(2161,17273598859435),(2162,24467505721),(2163,49361541),(2166,17273598334602),(2167,2356326051674526147247),(2169,17475984998942),(2170,44089896),(2171,25949450885),(2172,15417622183990),(2173,14179604701327),(2174,13150433142418),(2175,13150835797144),(2176,30108872744),(2177,30110433326),(2178,31319218341),(2180,7046786156089872),(2181,12112894108175),(2182,28495637022),(2184,16793362295360),(2185,28368791186),(2187,2310120247737564354731),(2188,25549696675),(2189,15489719178436),(2190,34290105492),(2192,20217633197577),(2193,30249677481)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26727,get4 s26727 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26727 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x391ce463ba98d5391ce4a391972d05fcd1205f4e3b38e8fb544eddd61539ebd445dc1277585827e147971598795442c72a82d808a0bf50eb3928e4e55650db3ca90d78159589433c7166f450cb6e3873270250bb7809c361539ed937dc8061f7981129bcabe0918a7a42b451b3ec8519289ca6e2899a3d250cd8e4e0451b146888524dc94237d42c324d82c1428c57649a49af35589ad425c23a3684e331f49251056cc6a0564d87191823a437416b0168169142c43e1424af3189a1dd22cc8b2462436b3348369266cd8643640cf0339b1d24bdad65a442b34858e31064d796576819258b41bf0ac892e06f4413266899e2bc426b1048269421c4f25d350777e29ebe1829c91417d35611a505b4508121113c44e79b50573888e5d39dce765b741a701381a5400dfbe77d844a79d4b4332b85c22b08abe2d0a0f13f5cf2a6444fd33938e4a6364fc72699619167c59e6b44faf2f68bde3eb4c9736d8c960034ae371f8ae27a5417b05e9c7d3ebd5c63fa4b0379e8ed279f43672c083653e7cc625214f3f24496b93bace4e0484ed72bb8b590dfc91265b41bf06581be0df4af32bc804d3b3d8d240898cd3b0ce4a39396b5309cc263b09dfa1619b893b0c57e1609c2d309dc46788857a7f2436730980e20d94e7b39e98f639f97bd39ece7a5784eb73939cb90ebc3ae01e4dff3cb8dfd39bc3ca0ef8721384c55e6bc4e0b7429f161cd9ef137dc9b21fd87f253745b716d9ec6503854e7794dd73758d9a15a91d9375c7161c7911d369c75e7c04d9b6dd9d8a15d9dc935bc81a64a4d6b3eb8f9d354ca46352849d353d5ce54f8241352c7161c78845349deda17c9c79336cc5e3198165235cfd62358cda14f857275f4cdb769855a75948d73f590a215f9965232c8d657b9602232964d32ac4be2624b5f2d7977657588d25934c774a58c7632a85424a94cab31d9ed615b9bc531dc57215d85466ed4be31789e352eddd6620e9d892dcc522149802e00f8d1e34b842e1c287bd2dbdef276c856a7d64b5f5dd96012b1e0b6859871129aca6a0b482d66a84a6b69682de73e467b49d86790dcc522469815e0dc4a6715d9e8d298ca6273e9eca1cd9ead298ca62740871a7ae4a631d3871e73d4a2b1c78a19288dcf215d9b4d286deaa6f385767bb49e327885421579d0d278db521519b61275d0b2344a035274c5261488d0e44549bf31489774a0927d222df667e4871e7f8467b19e888a1609ffd222db721549ba9211db961509d851f2c7ca211993121cdc0621c485315a9c0a1c59c19211c84615a99f61c59a05211d9da1c599d51f2d6f21f2883f664857665e47cb1c5858267d47b31ec87ca742872e7bc47cb1d1871674147b3763945673345ef17b9bdd1e6c71e65f479715d9de51decd0e34492e614b472b020a0b51c9c7021bc8d2e00f852d1a8ca7228a45ef70e856a6e043e36c680c10cbc7be37288890b0cf6a0b087ca491866a0df41d302a81d6074832e4b391850b3c79a0b388fe1ac95aa40287950b3c9761e686ba1ac82ce1a8890a56542cf1ac86ba1e689761a787260f8872a0e4966e06282ce24285ed0b3c6b21ae88460c588be21482ce0a890ba41796ca1ec8f9a20f472b1ac86ba25d869e1c9879a0f886b225d95a640b95ad0f8c72a6b594a246c95aa3818e02568813620183e11cac3826b594ca530818a56a9092402872a2428779268d7166b5829525dc79a25d896a86449771e689161ac895734995a9252cd2247c48e721e908622148df3218c6684e488b10a842e3da913d211c8464f948534f8839259f48470e496891ecd68a22696c91e6c72622d897d0b1c2c648a479740896d91e4dcee1d5cc6248647271ae86b21d588121c98d024e847271ac86ba1d588123408cde56a879240887251e4d5aa402877b53995b11cec73a88047571ac882656a87436b5873b87a90225b2472b4f894c60e095991c9d4e24fe96ca0e088ea56b41af3428d1e06b471304282fd1a8d3e64fe93e24fd8b8e4f1411320681120bf469b3ea888d19ed2767699ea61539bed190c84a18fc85a615461b186863e75d855e6e0463f16085526ee461b70e9e0a1539edd16dd40e157858275b45af1498cda14a449f12785ae7c0871676b45af1d2871e76244af6f4871e6fd449f7c59d8e1cc9ef102fccaa47d80bd126c65e02a8ada08d815607444970168799121cd8212e8df5120c48240f90225e344835e290325ed42b70138e9e0ad8e9511ecd8e16b90b111ac5b63f58121114ccaa83889be2d5441b4089571104cfa23e989a206b42c73e88faa3da9cbe7a18dca10b80320b1973d101d02284243f71cfa03642a40ef03b9a91099c90a0999e850f8c0da6bb43cf203a0050d5c80e106430b203a121099c81240089761ec898609987ba0bf430316c82db3cb81210b3d67e1b7968903bc0ee79e41ff3c88f2a5fd41fb17e860a7a0417b79286167ca41278538e6503bc47a75440e72dda225026c6564694063292965d017c7a219895cd) (ReplayFast.packedGroup 6 0x1a597190ccc0ae2c88b2a05c40af4ca936a2c88172131914a1b2933e0b38e860cc844211780ee4c78346294807e0bb8b6202b9136296a1be20944433a184c6380800e32589f235f84420d1860e56784462a184ca2ba460f3178a1227a44474b690964179b426e8860e7084443110a07e1114e873a18e2d452c62e4dd8e2d36ccdca4528db210b42c724282c5370ccd64a087560f8448737084853b6c7ba7a1953d36cc02e1898ea12cac69e4564a5332f9676290d9463a84333824862e25b904623f8a521118e0232589ea0cc8a862908ae9185c8fe1858b29294c6ba25b904611183465678db229445c36a6893a02685c12c0ceda2c0532b4caa1866458ffe644532b402903a408991938bce2e7f28eb27f34e873a1a07e4ca53773a1a07e4ca8739472c6be2c84edb7558ed27b585fa72b4e2f3ae8ed27f543e37a183e1031cdca19a95de10b890a3da80c63fa8c8238b91c9110d3763b69dfe79f84427e153777309f7d4d5d66e40b96714b6d2da3b693554dbdebe7e1855277552db4b69afd4dad35e40e9022523535f86394894cfd33e5ea902e5ed533f40e97ad407c96e407504725b845e0b3501f11182cd2c8d0462c8988a40c99112c8d03e4cf44732c8901d111c4465bf9e61111d35e1118472775535f69e84426b8532b4ca8eb24d5ddfe79f84466c1532b7a09e021119b094c7d31e7f08ed27ef531f3b68ee27f24e873a19fc63ac9fc13a1cec63b69fd52cedaa63a19b09117cb3a1179f821109df94b6ddf61119e75180c6024b646171838615112dcaa1129c614c3db7e1129c2d180c60271c85f671e4603183860278d52f369e9b061549aa54b6dc9e79c85fa7b3521b75c9d5217e9c61117c45e2ce47ff26c89361ff9541455dfce7b4860a72a445f117844a775505f07a820a6934be370d9ba217f9bb503bcbe203b505b4438f412cadcae6d08582718461777c9fb21609c21170c5c22ca85827f5861672b4e973f99052871493b483a1c63fb463324e9e7d06bd27618c81ae10c4be32f8844a1189a793a1c5fe6a44be377e9b021119e79184cbe21849e8217d9ed92f8dece7ed85fe79c40c34a08cd66ff8ff22f680c12cede7a75484767984613184860678d4b2b7808616718493b6e8858275445c370d86166d044c7170905907ec1fa7a09e361829c7107ec4c607e85fe72c44c77b6861671e446b3ba8ecd05cc172455846a7c984c64c892d9131df2611a84c64a992d911ac4c611a92f211a84c67c9905e1ad8db64b644c77c98b2a5478ed23b69f227c796c636d85c636084c637c9aba24e8e8609a493b16f893a6529bda71f8b3a0798be13a1c65a16f4b376f681ea71f4b2b0ef83c611a4483120843e1159df9120dd5211b9e7905cd1561208171197d4424089445120c65e2ca8e923a38e8617185be0ef865a1204b2b17185be4c3932a36d8d826528b2a37c417345585c63a5915617185be05c8e360ef8ede3bb930e7f08db63608df22cd9219257c6260cc4173455931e16f85c605c935625784c24c3535726284be0909347260897b23f833105cd1564c785be38d85c60ef81721968e923a384830ad8d824c3417310e91564c785be38d85c63b78eee4c39c327f084c613084823688b626c1897a72b8a0623f81724d0c5361495047411a195257cede7e1895e865988a4cfd022623505f11a8e366a7905d120cbe22d686863a484814c7d156197c5be19785c53a5d3224c3465f4c38e3636d8d821ad8df23a5865a197a03e4c7532b3b78eee7f05323360800d4c7c982547530f3b78ee67f24cff21a8cfd491dc2607b9ca1326cc9a2934d2700b85292f8d24634943fb3fd83f9175c5d671e85ce71c45e307b85e26e845d71758be1083c22a0839c294c1d10e3ce52f3196898121bcf0221b8e394b6ced27c852cf6af8c2e3ce52af46c8e01455d1567c98eb27ca52a71308989024c0922b052975c5a0f256752832f98c7a3f9527f506941e409941503ac05a03a527724c9bfd179c5e67a085e272c4c77820834516fc5be31d812133accea812949549accb26b583460d49716496c31e0a552536b591b204d52474919496410948d491d02a40d9489349d446510902650f4b8b0888b89176cd2617685d672c522b192898117cc4aa26245e717985f271c45c715885c604851573b78eca7f546d3387859218b9ad285a8faa4558e5d074c23e1918ada361967a1b48916074508f01681e6541908e05d4a5f14da0b5131ca5e13141330bb8131486c2b61968e9d47fc6660ad51b7358a1492a1ca5e2a151632c9916105cc05a05ca0ce46d51f714d921547ccd8e169925d476c14207c806d462c3f237ec08a0d144c736d84c637e51632c59161285cc5e84f406f285806d2a1c23e2d8406f2a18d5601b517314d8e65458cb1e513515b859834524ecada69f41b306c893a49646d714d86d5450cb1251a4b1b2c6943d44fc9122604fc75888fc658e453338a89ea1058531174c5d2323508761390865ea4fb70e09625)) (q (ReplayFast.packedGroup 6 0x2c880c603b800e043932a7a18d4d043c00e48a80ee02b86720c040c700380ae03b810e2c88dca387863a3a692fa1ae80c62cc8e65043c00e03b81f202b8e1e0c08d8e07b8206092810e547424b3728e9e56e8249081c1f2250830107ccdca19485f907bc00e03b80ae387898237295be19991f903bd1ca03b41d371e854e718417b01989ad03bc00e03b86fd043cdca0f08e9247f40ef12a8241003cb2205e810e07c800e02b81ee1b28592169873a5da933e4da844603b904607441ef02b810e1ac8e6600381f23878e5e34292fa29d932a0488d8e4cf817a4da81ee07eccbe04941ef3358ada2aa84a61b4911a2f99a2105ec1f202b800e04386ba28c410f00380ae043817a5da82f905ec10e4ca800e07b936a05e81fa4d1830107eccaa07e41ef07b8302260897a093410f07c932a02b800e04382060eb89822a78aaa170891643782b61208dfe4d584ba4da868667743af081810e02b800e4ca8b5a3a2840e003894202b420704380ae003932a07c85c2387843a0818a822a98aaa2a7898a0258b7a2da844a1378302126933e4da84ba16b8536175924617883ae71844bb3358fde33f444b12f844a4da42b73e284ba4cf420704380ae00381f21708b62368898a0258c3208184de2929b223db8c0d081c4be166410f02b800e4ca81f21708e1e0438b322aa8e9e3719a2208182b61208a4237f42b7081800e02b8e1e07c810e2cc8e9e3428c75081d32a00380ae38781f20438b323a78dc66888d223428aaa1708cd6262880e02587022da89823f7853220689163cd933e08182b67cb9ef67c88f7a41342b73b99e7a1739ed1081d02e40ea0a9043c0ae00381f238782b602b800e4ca81f21708e8a043840e02b800e4ca81f2170810e2b68d8e4a484ba0819355043c94213784da045810e260830223f8ea200f815e87e84fe6c88f6e1c845c33878db645e8e9e2b6a042803459b4a484ba07d927d0add8423a741f34ca80ae141869e0038eaa19186ae1a989123a48e8e0ad873a07c9369141d13e4ca42b738783be36382b5132d3b640593c1129c4a6486854e07a9c79129dba26509b421b485c10bec2fa3bb8ee27c842fb7c78ee67ef41d318081d2086900107cc2fa07a844507bc98a12f825105ec17a07b81f1081cc76120417b0819b41003c0ae0038e2a4ca84a62c89a9a141859a05e906a244975a3fc8fee2f68f66318840e025977e04e84c9103c73a0ff848105ec00e02b932a1298b220f1841205e840e35d87923d445076b0891214944cb38a83c63838f52414a06107cdc7e07c9f1d129d32a02b800e38a85922c89a9a14b815e826a0c1081dbda0819c29112c4a6112861104ac02e04a421f00886f1084cad229f41ef08781ee729420f23c890214941fb07e82127c7820e6bf4213084821e6ae444b08584a507edbda0839a39003c44a07e800e2c88caa1a5400f07e800e103c40e7ca8eba7c8440f3b28ee67f3400f07e844a003840e2c892a602b83fe38098422d185fd103c75600381e207e80ae1128d8e0ef9e4a7a59f2a1329aba6f68146207843a141840e14d90ee41f80ea281a151207d4923d48b221e4c9124cf475707e844a54787564a989551d5c0ae1128d8e10e8c75003c44a00384c207e86ff2628b21003c0ae1128d8e0ef94924ca8f522c89f6e244800e4cf469711280ae19ccd8e31d46130889a3907ec0ae11285a607e8b221af8f9107ec44a02b85a607e86122c886a64ca84b225f89161a58c5107ec6122c886a607e461302b844a1698d8e46245ff17f8ec63bb9f2917fceca7f1444b0c0844a472844a1848b221ac812242e933e2f88eba17f936907ec1fa4cf45ff0828b3a1349e7a17f9ed10a5c0260128295184c44a1a98b21112c44a1ce445f77e9c2e1539ed1112c3022c886fe03b845e25b861211287563fb444b25b95d211286711bfcb2202b8d7634a8e020ff9492347932a27d9f6e3d4881e4078c62320a07e35644cb7929e9617f9f29120c48279291527c8444b13283450bec44a71c42eb02c82ea20482fa1bf46b73bf99fd176c5da2b846332428981185c95e3d6460f4539c2d17ecdb21ad45e73428d0e349842d175dd920eb9f1907dc1f62fe44a71299ab907dcb8a07d9c7d170c5fa6ed44bb17596e905ec5e605e44a70829bd903ac09e03a44874179b4207d9a39003cd820038e0218481fa2b9891607544474c39ba1110c3de82d8d0e83f43fb31890650cccc625b8417332fa12d02bc1722c880ae0cc848e121932a38b863a1e495dd0ccc0ae2c8817213186220cc84a61ac8e2e0fea1a90ccc0ae05c84c62c8932a1888db237040af2c8817202b86be1ae915a05c8b2202b86ba04886ae0cc40af2c8817202b86b21a9844212e931e38b932a4cf84462c091024a292ca688803e6054447368892243744432c881721ac81221a9833313186324ca933e1709102474861502bcb2205c932a02b83321b2933e16284424c8931e2c08da25a190dd110c6ca1628e2e18481fa3608916) (ReplayFast.packedGroup 6 0x1769495056ccb206380da056915e3d191b22d59abe3eb8bce2f78a4e0da8fa21c09ad6208803606b8476111902207b41af1fe902a6b581ae0e681ed03bc0ee13845db0e69589170c9a630489e6289432f0cb9e8516bd10224e459329c89e62be8e564638a91126cfb655641db3ff98bd036c89206380da1269ad607691b222d97160488592637949a563990a62f97fa09e83ee63c45936b585ae5fe85c23ff8591175cfca45183d9164d58a1649905170cffe63645af51b93ba52599625208c9e3e5a0d9164c27a63b8e7662e449b036818e6b591b25c5878a5fe85ae166900a07d9022630837663843e309e86a10ddc27a0fb422329c8afa2e041db406822104bc2d285540db5c59ad60dd80da076818e22b88b60f8812205b848255c812e827448305b8e5232c8cf22bd91b2120812e0e0961a886826104bdabe2f791b232c81e234080364668e2625a8c1a19f812d120d0da098954d04bc12e0b79a310f8d5563b3982e56d97e2340a1290ddc0da07682a36b5818e636958a6418cb246c88b609e8cf262e81222e18af6269816e46e91963f488e1036dad640280da07dd02264340db40881da0a8900a5648cb246c9abe201827a07d98c22f791c2036837641c9fde59643770788d0200d919a389848225a83e10a8c18e0a883760e0955d0ddc2a20638ffa0e095590a8c18e3b381da402962a638955e34088ae5fa95b660d41db6b582a208881da0a8c39a126418f32b8fe206342236268ffe62541db408900a627418f09f8cae46f822233c8af62cb818e07681ff4ee90224ef41db5c599625209abe2f788b622b889207681fe328902250d940a0f68f9a17041ff52593d6518943a51f8cca0a68dda201827a40287623508842527941e0388f4e4fe830a50a41db5c594826af8bde22b8d020c688ea0dd8a4e87f890e87d86f2076878a50d95b650941db525880607b418f32b822233c8b2e2bd9abe2f7971622d88ae46f889207f88ea16485d64089572553956652e953653d8ca23ca818e3e68e4a3f2924207690fe0a88ace2e89525175c8ea55494be55a958a048953a063909254a9e8639c8ace46891aa44b90f2308861e538830a543459323a97166af88b622b889216483828869022581963a5708f9a32883da170ce4a835459323a8c0a5c5a11e0e0a21a58c963e587880609e80da16441ff07f84ff16b958a3ff958d07fc38207f84db13685c259444db408900a59641ff0888cae33c8b2e5c58f3a6af8bde22b8d020c684fe0dd8a4e87f896a306890e1a1887e87d86f213685d63ff8df607f45d781b8e7a6b344db40888061364223088865e088851340c903e5254223088851214cd5424089545144c22240f9032562449b126958e40a9591126d01240195890a7c93209a42230a7839a1269022088429f17580da6af8c2e3028f462cb8af60e685324578ea60a7902262097d256d98190a7d89661f98865f58dda2d9829e3d3851114cc5324088ffe62645d70e691be173d86a408986d14cc53262745c33ff965516bd022822459b408900a63d45933768d422f08bc63e345334029895043cca204345072cf9fe513fccb246f8035138d03e56241ff3ce9f167bca1ae1b781fd136df167c496ee39f98e912fc582765412b64e854e65d403b26f8a4500dc31a00d803a59840370c6966204a801a00d80aa32644a77d3856671444832018481128ce4e3ad9fea26996a9112c44a4ec449b0e09615120c7e254a4477545a01d112c806510424b620986a5e2987a0929871111ca3e3ce9afa0829c1d088c3825844203080a2165e9420308882020859a2510dc64e55b440f679926665443e304b82160889a350ebc622138438f4fe838256b42fb43e9f910adcf1e3b3424b39f906d081c9261a641f730a9a71056c31a3ea892a28d8292056936507bcf3a50a99625d1943906bcf3a8158f4a7d7412f6ad820a6f5410f3298ecd030c0c603040df0379a3503bc38659440df3849aa1031c39a5ff40c34f583864ef40b351096120e0954102bc0ae0e6838e52e40af4ee83864f4405f01780d6037954d017d45e03893b9003cb2200380b2017863602b866a5739e864ca40af00380b2017863602e80ae1ac932a7ce84367a1890a3da8e1e52c8e9e2b78fea3188125017c00e02c80c22c8898a0178981030c0c603080b200380ae0c0906a2c8932a1859a99031c00e12486fd030cb2200380b2198898102cc00e02b80c604381f602c80ee12887ba47c953e37b812e1b085925a5875a54781ee45580c211d87a241d412f07d800e04380ee1288eda4ca40ef07d810e031800e03b95ba54f8dca37481ae1d6951e17692822ff9186310812d06bc00e07d810e03b95ba372953e0319e86574895633a86822cd410f2c8800e043863a10483c21a981f602c81ae4ca41f703184864da410f1418b2103bcb2200385f203181f64da40c703180ee00380ae043932a2c8928233586ba1ab9e860f8842a3188c8a342905507bde02718860a75c410f))) (q (q (ReplayFast.packedGroup 6 0x5c595ca3c681320d7435b03f880e22d835a32c902211c97164448cf246c9252295838e3ce836603583828868e066cb43673ce996251883664d8447332c880e20494e252f8dde13f97164448cf22429e863cea056295898236197c1118c89a6c3435b03f881240882870a1848212642874ef847256040ff22d8446176861603f97160d6828617fa0ed0d6cbb2613428756285fe54d414f50d838258140ff18585da22d844618786ba6a2835a5c58a9a0a18826118814e03f90225b940ff40892360e2909242080fd053c5c2053902654e929e42480ff03f90d1187c6165c586361879022592461f18d861e111838212e46371879026120461f1768446170861e05345c31709531187d02669a46171768e25184c38257c460b522a10e55f45db22d99a61764603609a04d178c39265845db6b5881a22d844617885da1ae9a8a0bb835f0d78981178c8b611184e2178991217fc89a00345e320687d2439800e12f889a3d396ca59298fe3778bbe3058f623e344e31389851176c8b617685f24d7800e22685e117ed6520e4949517cd36a40985e30e483d9176c4460dd45d70e49609170d58252d95222e3957d096cf0a39b421f0878259145ca0e61344531149801138d02261344bf118980112ed43252393ce2e39421128e18a561444774784450cece0e599430b0ce803e0c2444711186264ca442b10a8426348a079126cdbe592449740ea109120c38a5d944730e494bd111c44620984724ca447722a834511cc8aa4b293de0a08345118c36a87c44536028ffa60144476838095106e16266243e304d8485034c0d287943db40e96510eade16603437740e902e616436b40b903a60343674fba2110d7e1a209043572f68f5e2644317405903a6044313405903a617430b14588e50bacafa17040c707880c50aac81a0ba42a319684b90a7c43a1ff427b304906106cc57606c42638728475092c1e211c423700d897d088c03669441ef00d8345071c676375418f0638b4106cd2a242841af2408355056c9322bc41531188495043c5a623740f30b2884503bc45226d40db0aa8151030c57612f40670a7806601340b3622839e55040af06e9781018d1de071403700d88b6048803622d818e39980da5c58f3a6af8bda22b8cb233380b203b80ae0438e52056902201897fa802941a0309435018d0223d188ea5c591b26b58b56018841a52e9536553822255940634089a1a68797160438f4623a91b20189ff23f181ae6118f9a03c41af26998ae06b9821030c0c206c406320580626cc41af29c83da3e6831620d415b23a97166b59962886902286b8f9a3ca957203cd71646c98b25fe98e60c58f462bd9abe2f78bda0a687625e889121ab8ff224b8e720c28aca5af917e0d940af03b80b200d88b60638e6603697163ce88ae46c9ad603c81ee056956a554957602b9589056c0da00d88ae22d97163ce818e39980b203b80f207b91b205698ba641837663b415b036803622b88b65c58f3a0638e6602c80ee03c81ee05681ad07bdabe2f68cb233397fa802943a030941e39381b313c9eed06bcf3a46c98b63ba88063769fae7fda246380415b063803646c8f462d580da5c580b203b88ae22d8e6603c8f3a6af8c0a32c8cce2248e4e05680c209e88061db9fae25c9839056ce4e6af8bde2f68f465c591b232c89121ab8fea24b9f4e322830a3b98a2e29584a103cd7166b59962435971639397fa23aa21a3d18af646c829a03c98ba64183e263b40f323a971688697fa6af8bde3d191b23de98ea3c998b661287625bb89121ab892e0c28a563ad96c103bc0b200d818e22b9ad622480f203b9716300810e3b3902260b8fd23e685d503cc0da00d97160638ece3d18af66af8bde23a88ae46c9ad6636962655698aa60c9472201827a3c98cca0a68dda5fe88426328f4e1d88d425f99792038830a5ad40b300d88b60638e66036971623a9ad602c816e03c8e520568382106902212041833caa05655c415b3cea21a71440f302c816e00d80da06391b23d18af65c588ea6b582a203c815a0e090ea554826255d415b0e0a05503ce21a58f961e393826102cc036036818e23a9ad612680b20e080ef4089555030cbce0c4a1c648b40b30639ad600d80da23a849a408962102bcdda03c40673a4927500ddad6063971600d95ca5fe80ae019988261c954261e837661a406701980ae6b5903203b40af5c580365fe95ca6b5818e40f902261d986e55198860dd987d019d71600d97fa5728cb2036818e0c681b20d2827201980ae092818e5c5803657297fa03681b20c68cb20d28272019903202bd8ba63b98da64197b639f96dd019d71600d80da3a988ba14d8f466af8bde29382366b5915e20895ca0638cb20c68a2e0d781e23ce8cde40f8a3e11d9f9e7079afa01983aa431908a060902244140376b5803603080b200d80c26b580ad030c0366b580c2408995d030dad640a80c100dccb26b580da45791b200d8822056a01e06b844651041af6b59032) (ReplayFast.packedGroup 6 0x4a3902a4a6404300d835100ec0264c9938a401937d009c0060488d3e0f183be0f08d1a0f2804201280265be8d6a08687821cc8f360b29e55009c04a01081fe25983be07f800604883c600983ca22b8d6a00e86de1f89311086c3c60ef83c20f296fa35a87827519d421509b69012c1fe012896601080060488d3e0f183be0098d1a0f28f361278d6a3528039012c1fe00d804a4bb92fe40992f5012c04207f8036001812234f83c60ef8d1a0f2a23220388123cd88ae3408d6a012821e4df404b01290264a3838a4ac404b0f183be4c292c64dc83d23c8821a78340433c2802a0ef81fe25c83ca34d804a25a80260108d1a34f842200181220f188ae397904a18685b61dd871e1c592ea086c83a76141ff34f83be012802634683ca07f9716268939907fc00604883c60f281fe21e800e22888964c641ff07f821a001812234f83be34683ca25b800e42a88a22258f424df931a21d8d72087d29a0e292b9086cd3e0ef8d1a0f281fe25b90aa5c58f4107fc0060488d360f183be3468e5e23541b700a83c680941173e485bd041c57a75e404f139a182135404700a8d6e04582820a2a17500ad70e5c5802a40c802a40f939500ac0464ce80063518046013927200a933a001812234e8d163cc8d3239a935205b92de714404f5c397fa013402b5c3804e5fe804649c933a00181224e5970e00d802a34c8d163978ab24b7935205b810680b83f23df84b2706404701181fe40880060488e4a34c8d16397970e013821a06d8e81086d70e2ac821a001812200d926e05b8fbe70c41ff01192864cc4047011979e07f970d011ca825c3803634e8d163cc802a34c8e5a011821e00181224b59fda714810615b83f21a99f4d011ca820878d1634c8e5a5c3803634e8f32011800604892d614a9fda7bb8556714421f4089331086c2b64d341070488d3201184c6158810614a41ff0138996267a23506edd8a76b873673341a732c8036284418b00d9711060ccb200d8919053c62a1b2413b29a9a66156882904dc1563579212323410f32d8139041c62e18a8411001c8b6001410306e81a5001c0061ae814d03fc24a458914251640e357480122d788ce0c4405f0c59801004c0d2591400703f8006340801201784da0d99ad6035c38213f405f2428235004d32a22d80fe31b800722d800632c891a03f800601788b600491b25c5810e829925238080d6408880a37797da6bb40d71849425004c05e22d800632c994603f801260393024bf952a87b8c3e035889e0a38f3a816810604096820ea8e022009fa5035d4a60ab8181017c00632c88b624680fe0018cce22d80d66b58f466af91b25c5898a043897e82992522f38bda2f7869e28e88be04d87e601794961e294625078222038413713f94be4ef958a54382220629539035c0fe0018cce22d81360048f466af91b25c5810e82992522f38bda2f78a3a1f9805f0359aee0e08e05004c006004805d063d9a22e14183282825a813405f22d9ad65c591b2043a0a6494a0a238090220178359004c0060049ad613f401322da09a3228c8631f967632c80fe5c5846208d84363d19abe2cb8bda3f982a206385a64be80120cd4137001813606081fe0d980fe22d846208d91b204388be11c80e2408945d060dad600141377478005038c43a1f980e210081366b99a8e1bb95be5739729043c0fe0b38989001d32a00188b603f821a1a782ce25f88fe245810e06084e20c28609043c8b603f897e24580061254087178a219001c8b603f9f364ca821a0b3869e00188b603f810e0218f3a0c182e21208182138830a63e991241383363ca821e7d7430b88184be408818a59242e30c188b600185f20d785f9043c21a00188b603fa09a0d1810e0a38f3a0cd421b22d814f03f8989033d0e63f598f9021d0f602188a63c28d66053400722d80fe7cd84464ca82ce03fa1c2241832659da1ee22d8cd64b28faa23f83ca866842a2218476162828248298163448d2234e82e26a5830a10681060bc8b620019162120838e086822668d40070338005120c8021f698010cdd0aa1bd873d0c2c30a3ec833601488821be8519040c1025d2441b2218882858851a65286fa10682ae27e447340894190dac36a12f446303f97590e3d3ce0e394890d9c78a0d99499111c0fe26a443700d89890e3d42250587ea10088da79943673ff94950d6d55655c954e3788de5062c78e06287b5060c4ba522414f0a3879e18040ff05388b603f81820b387864ca418310e831a340882633e9329053dad622d80fe340876638940ff03f8812203835a0d9814e594958a5b4838e82e414f0d680fe20395aa0d9835a03f880e20488b6111838e5c591b24948f3a017818205384626588382886418354d8182118438f22d8cb265186ba6a297165728a9a0d4a19e3c68e028138132022824209485b210d90bd0d9c35a03f881282b835a22d84460d7c00e40b889a613435b03f88b60d686ba0d786324ca435f0d69a8a1ae88b603f880e2048446)) (q (ReplayFast.packedGroup 6 0xc282b5034c00636a801e034430b0a8815270e9ba620e8782448415351d85427cc9e526b29f4617d820a05442a37a99ee27b79e3e6ac9eea0a89bc5054ca1e05442cf2a5805e0b388ae0c2833625c803600181220d38ef6077836a42986de0259efe1a287390d3c0364ca8f6a88e433700d8006261825e7458ef60bf9a6612889c273b430b22b82ce001805e2a58036259825e3bd830724293290b3c8ae0178a960b342c30b089750b3c006275a166860803607782ce0c1896a12386a622287be4cf88c20da4307077932a0018122261891224289d20da86de0ad42cf00d8972203836a1b79efe3b99f750b2c9760ad871a0a5425f09782ca7d687367eb42cb097874e1c69f790b0c2b61c79f4e71485427bb42b77bf9c0a1509eb50a8c21628785de05442972789cfd097dd3e748871e74b406378285ee1599f31012c8ae001831a4d98d020d3804a0d08061017c8ae01741eb3938e4a5f941af3d58afd065c2ce16084a5038cc5631c8349029d1ae20f9931017c006009805e02987261de80b60198ff5017c0a62a58036001812219e896a25c85b609780e210e88021f6805e02d82c209982c61aba109017c0360af805d038c0060488a9619e896a18680361ce86a606b86f20af819603841af00d873a1a981ea2a5803600181224ca933e340826613c81ae75f425f001812219e897216d80361d287460a5825e09b92563ce429700a80261bda0363448d226c59329097dd021539b65093dcca738855e6d2422378b855e6e540a700181222a580a619e904a25c85b61c5871e1c6896a186877607a883a7329d863ce8a9675f80360da828e34081ad07ac036077c37613841af0018122391813343a838a39283d9047ce4e392983103dc0f61cb874650b85527ab40f721c855273e871673d40b700d9329029c0b60a589720c182ca00180a616b80061498d2e3438522057910246991c600d95d20779059029c29625c8a9602d80a603d830a00d811e0859369047c0062a5897200d9da63918ce27678b5a3cf932903dc29625c80060488a9602d91c603d840e04785660db99ea46b411f001812203d840e4719956702872e46b9b6103dc0064718122160856a64e9bd264f872e46b9b51029c0060b280a6034c00a14b40af034838a86240a70a5897200181220c18036055824209380ae02983d21ce40a700183060a589722a581220298d9902bc11e02b40a72a5815603d8972093824204f85ca00d80a602bcb5202b9329029c1e22818a4a02940f725c830902dc02a0a589720c182ca2a5802600181223188c8a871a1da3c085ca00b813e055834e38e834a09aa0123428d7a0a891263a48fda02d821a0f490be36682ee04c918628181e20299b721429b69029c9720299da646d9d9902dc0068768c62322834a25c81222a5815600b8f02871803620681ae02584de0978b963018a0202d811e03d82222e781ea4da42a300a802609a8d0a25c803619b9e8610c84aa08082424da42970c182ca2a5800604882a20cd829600181222a582a20cd911a0f4830600d8fee0ad86a625542b700191c60c182a20488a960cd975244682b60b28522149815e3438d2e41642b72fd8bf21f18cd22a5803600181222fb8c1e1ab8ed603d9a16160994d0a8c0060d7911a5d483060b291c62a581220a58fee0a886be1ab85221498b720c88d0e34b8f420ad910d0a5c006446975200d8f020a58e390d7c30626143370cd835e16090ce6f5435f7bf87167c3433715988510c1c96a25982ca00191c62a581220c183360d787ca4c1435f0cf87b2159856a50b8afd0cdc2ca0c1800625a89662a581221f28d9a0cd834223e87b21c684650cdc0060488a9625a835a00286410c1c006871891221b42cb2a5800604882ca259896a0a442cb00191c62a581220b28306366911e1cd88fa0d0833e0cd835a323945265e857664c435b65d926664b43372a58006048a1c687685ca04f81560d3830a0299da67659c5a3ee8362067ce4e58940a7001812215d82167829c6a0d8868a3b29e2a4499d5e1e080a606792bd0c2db8e3b79b710c1c0060488a960b282e30b885661609f4e1cc9efd0b8c2ce432873215a9bd10b3dc5215a9bf50b2c03600189725d4911a0a593290adcc1e57d42a300d8aee3b58cea03d822207a9b850a5c0060489e8624e8cc60df86a60da873a2d680f61f683d2777429312781c62db879670787326de425b7709e1e1c79ddd092cd5235a422300181222a588ae72d9b4615d85827209c66087c9d21a9822d03dc0f60878b0a2c39469087c0f65198b26631421b00d873907fde3215d9b9903cd4766ef40bf03c92d276b404b471809a876829100ec5ba0484027009804a4cb804a009803a4099335012c03a40d90424e4403b086803a4df902a4dc403b00e80366b5821a00983be0f28f0a07f90aa2089ad602f838601240bf6b58d1a457927a0e692622d387aa02f421b009821a4c9403b00e821b6b580365c581ff34f8d1a3d0829639b404b) (ReplayFast.packedGroup 6 0x3f80320148a7a5bd92b6070823e85f41b700a87120bf80fa0d1804600990b5059c8ae21da1425f78f3a00186be4428e6601781223b097cd040c56216f910a06d8b05017dad601781020038006048932a09988960779a224b2a102698410f0019159017c1021d4805d034c006427405f017811a08f810200181225e1810e427843a3808c260038ee2034410f10e811a380805e08f9786040897e1ab800647c810a0439f3a56e81fa001812238a8e1e4ca933e24288fe0da81de10084f24598eba790410f0408a15042c00639940d3034857e1619b85040c05e25c804625a8036040810e08f8232059810a0a09129059c02a0098cbe29b410f04080060178972011896a00d86ae62882fe04382a60ab82da014c02a0098c8232283fa0cc823a0238052059885e871410f01786ae00d896a011897204082fe62890c20c38bce2f48c360438c62322833284b808e2778d0a48f8ff24ca410f00d82d9042c3fa0b64103017809b25c8031017c09a00d932a00a81f2017800610e8f92204809a0118966042802633581023fb8fea3878bda2f98e0e043802a001817e3db804600d812222b8cbe23ba22e5be80be886836a23181dd040c02610e8c62322919285c82ee0a090be090810235341f3017809a00d881200181220c1867a4ca836a0f481f2318885e3e8a0c607786de36641f30018122017809a0c180364ca867a0118966042843a3fb81f238d90be21682ee4644307017809a0018036011896610ea0b2859872a0cc9a620b6cfea4ca410b10ea116380409b10e80060268e02046810a0ca95fd042c43a026800683a8305026c43a0018312026805e10e80061d490be27f8241026c43a00181160b6405f262802a261802610e80062b1805e048a1422728cbe00c867a471809a2b096f6090810a1da89de0e8864a1794197065911d0c5c3161144313873a0b50c2c0060c1c56204842fb15f85866de42cf26c89365a642bb08b9986682873267c422f08b879a665422f1c5874a67e40cf00d80cd086c21a70787326fe421b1c5874a70341eb32d8f6e2eb419f0c48515039c0e61744033001817e04880363db81ea06783d208688ae0778032092873a1a9933e13c81cb0729eca1c59eb9072c74a1cc9ead00cc02a00d88ae011800632f812206783d207a932a335817e7ce80261c080e681d870a80d8d027a19b16388909a00c803e0ae9b26362873a0f38a323a781ca810822e0998c4508bc0364ca9cee3209e86011a1be2b58ab5086c8ae001812206783d200d932a16789121fb8739067c1ea00d932a001817e067822e22b859e244821a261422f22b81ea06780364ca800605f8f6e04881de08b82ce13c933e0be824a086c6a6056821a1f683690bec0364ca800605f82be05689850b3dd861c7874e75aa036732422f00d81de4ca8006048890a244836a1c0933e1b784f275a41eb00a80364ca800605f8f6e7ce81220098c523e28d8e11e80223979b162e487063878fee2989a9a24481de13c933d067c19e00181227638a4638a89f63b99de1067c00605f8122067896a77a81ea75b88ae77680364ca81de13c883a4cf9db205682bd07ac00622b9119067c5aa080819e75b8e2a27d81e9080c0362c8419f25a9dda181819e1a985aa7ce83fe07aceba778419f00d933d04cc12222e8f2d03cdd8215e9bc9034de1a15e9c3d011c03603f8046034880e0c18985034c8ae03f80d2080800601792162a58122859822e03c404703f80d2080800601792162a5812204c804685980f342980f211a404708080060488046259803639180d20179216025881a30390ea2f7838a46682cd04cc0462598006048820222b8036391805e08b804a2068131011c006048820222b811e07a86de0178ef600d8e4603f80d22a5802626182fa08b89d2244890e067838a0e490ea0118ce90bec006048821f25d82d6151855e12b40f30878a1a03c8b7e288421f151855e40340ff01780fe22b800608740ff22b80fe25c8006017a20a08080360488e46047838a0b38d023bd81ea1b787de3b49f550b3c2020018122067ce4a06740ff080800604880d225c805e8829d1625a921600d8e4643a910a49292e206886be0218b6203f9ee61579c41034c02a080805e009800604883ea3be8daa007802204480d243a41b30b382d61c681b273c42d72999bad0b3c9e2151855e1c69bd1034ca96017820222b80060fa8efa36a80820b38d9604882d627880d206c86d90b5c00636a80823be812203482d30b482d61b6857668b42d7151855e68c42cf001812225c86a62748a6a15782ce03782d26d642cf0b582de68a420322b802a01780060b38efa36a801e0fa802600881120208a9600d81221ba830a699820225a848e1a986be1ef89d20cd82fa6b6820a70242fb1ef82fa544913211342fb1b782fa546871a05b9b610cdd3a64ea924e4eb4203699800604889860b289d202689120808242132430b00186ea36a80820fa921600d812225c8966130880e12480d2)))) (q (q (q (ReplayFast.packedGroup 6 0x69d849e08a847e0ae8fc208b8e320cf83420a481c209282de256814271781220e8865675284d61ef9dba1df93e1050c05a00d814217a907a42281762a08a9613940ff08682ba1f48fc208b8e3207180fe0928d9a09082122a7803214840ff0ae81c60869a7603f8e321f482de71781c2079814201681fa01b9dca41282f617a907a4228e4e05d42f710e845a1639d4907ec03625a804e4d9922652f902e52d40ff69d8e321f482de71781c2079803603f81fa25a936648993ce40b93d507ec7d2070814201b81fa1b59dca412862218b843a0bd9d4a4239dcd03fda761f481c207981420168e32771848a17a907a42281762a0836e03f81fa0eb86d5084c36e38c87d21278d9a38a8a96398a0520f341c71f4828e12782ba0db81563f0822e38c81c636e83ca217850608491ad0a3c2ba0db815638c87d23f0822e18a833a0a391ad0dbc36e1f4806e412436f1f482490bdcfc22a08a8e2a29dbe13a8259086c21a0aec4e238c421b1c5874a1f481c214985827c0806e7de4207081874a1c59a01081d99a1c79981070c21a146406f42a84e20ae8fc214a833e0d081c201b871e6609b760db8c820f091721188aa277187c21419dbe09691da3af9c5e77386464be406f07090aa1388fc214a9b9605c82ba0cf8342666836e32082f621281ca0518206666836e32090aa1388fc26e583420cf82ba38f8aae14183c207e9e12096806e789420742a84e214a81720ae8fc20cf8342070999a0db8c820bd884a00d820654742f7774999a2239e0e0bd88b21dd894e71b837a18883621ef95e5070d0aa3f084e214a83420cf81720ae874a1c581c26809eba0bd840a22c9c8e0de9f6a188836225387be797877e579452b00c90a90dbd0aa13880360ae8fc246b836e54745231488171149c566086452321791ad146db761c79b9501bc1e201b41bb06e85171459d061cc9d11145c72e369450b33489d9141caaa47a44e72c58b19138c0360018b21021c08603343fb21383f9137dd62731873675244cb7b09fa21579c1512fd4260e9980112ec3060d244ab00d951d129d1f62b0449b00281f5125c2da2b0448338d81f111ecd8e05344770ea834911ce16e2b0446b2869f4e1579bf5119de8e0ad855e6f440c324280c225f40433228c62010411714d8115053c536607413314d813104dc536053412314d8135001c006048446314d9f39113c53624e444714d8e95083c536083444314d915905fc53605f442b14d90850acc5360ac442314d8779107c536860441b14d89d1104c53685a437314d8371103c53644943fb14d87250fdc53618f43f314d86410fac53627d43df14d9751049c53604943cf14d868d0f2c53631343c314d90990eac53685943a314d94f90e6c536266439314d925d0e3c536882437f14d83e90ddc536734436f14d9d190d7c536876434f14da1c50cec536357418714d81850cdc53636a406b14d80690cbc5366b4432b14d91190c4c5364a2430714d8ef90bfc53621842ef14d90b10b6c53647142af14da1110a8c5363bd428f14d92110a2c5a2048427f14d885909ec5360f7426b14d83f108ec5361b2423314d852107ec5361b341f714d852d07cc53614a417314d88b9030c6262428f6a3fa8fa231880468318c8a31e9e86335803272f837e0cb8172107923d018c5ee030806107ac4b2130809614d82b200381f207d834614d8efa817808a32e81ea618815e0d441eb07a91763de855a7d341f714d82b2003856e15c83463bea05e7148f7a71141f322588a261641eb07c81ea7d141f314f85727ba41eb1569ea1076c5420a841cb0729d6a761871e75b41c31538219045c44204541bf001812206b88f900ac02a0ce40db00a80d906dc02a3d4418f00a81bd044c02a044416700a826904bc02a6c5410300a90ad03ec02a22740bb00aa04d017c006485847a3e4803205f81ea0254053014827e01798de40898e1017c27e0148ffe40298d9014c05200d805e03e918202e8dda09e89e65fe859902ec03601480060488e4e01780fa46089a62c49716572827e828804e02e958e04098f22cf8e667f941032698c122c480060488e4e04b86a102ec03603e919e2ee89a62c480060488e4e5c58036572827e82880ba399850663b40fb811818d02ed71600d95ca09fa0a2001812239988a27ee405f5c5805e64297163ff9905017d71640281f5014d5ca014902240298c1014d5ca07698b9013c052206804d014c05201795a9014c05e1d0404f00a800605981b60a0828e0a280260138052813a09a39980ba1ab86be44284c61498d0e34b8f420fd40bb00181020484053013898a06d828e3ce802e013816600186ae1af852244284c605f83f5013c05e00d804e1af8739013c02a01480fa00b81b6009828a0a0816600181221a4824214880ba013a16600c8679014c04600a805206d80262278a7a06d83420a2828e059800604880325bd8ac283c89de52a867a1de8291014c02a06d802622783420cf828a0a3828200186ae) (ReplayFast.packedGroup 6 0x5084b60f982a2044813a298950a13c9535044c9a20c78189034c0d22448d1a3438d0a23a800630f8fe25e18c623f98e9e361823a1428cda0f982a62688111053da2200180ca5d0934101fda22001803601f832e032974101fc0ba35d8d8e04288ea00180363d1897e2cb891201f40bb009803626280ba46f814e001807200d9295053c0ca001818e01cc0720538fa63f940bb02e810a00d84c6032da22001832a3fc891211140bb02e80423f940bb00183926af88ea00d8cb233c818a06c8dfa36180ba12380c9064cbda6af4177228800d034cbea2f38176034830e31f8c5a0d28b6a2dd9e9d034c0d24c58b2105dd2c212c828a3168c7e11d411b47d828901fc102075811a064807e1838f8644e411b075811a3e1807e066855605d411b0468556071417715e9c55043c10e05d857a1eb8f7e3e19e2503cd0ba03c85561529b91033ce2634080cd074d43a1759851033e21a033838a815a071046c11a70441c316085860829a7906ccdfa09a40cb2f58bde03241a769b855a6a14193074819900ac1b2069800600d810a131814a5c581920258c2600a805208e8ed23ae862e070402b5c5809625b83c60018036072832a18b831238d9a1200a8626247823a007803e572a09669541cb3fc8f9e3fb419313392ad052c14a445410311781021558191071dd6e6ec857a7af41a706981b3001803645c85c5069c1a61a9800645c803632c81b228484c60d4862e0c881c207d8e4e392a0865ad8dde30941b332c81a61a9800645c803628484c60d4832207d8d0e34ba0863cd8c263e08eae06c41c37139fd615e9e2906cde2e714857a7f641a7069800606c8232057818906cc00645c818d066db3a6cd854a6d041931529b89041c33a21a8105063c036131417705d9c4a3df9c1505dcf7a47941430438142161855664040832158f7602041530ac8005052c2fa706857a77941430509bb21569c19050c1421568f8671141433e19bc1046dbb21529b79043deb27e08f7a7e341070ce834e1058231040c1066f040ff297827a0088fcd03ec2ee3449209036c4b204340b307a800502ac20e001403b19e803901ac06a13840870dd8005020ccc2164407f064947a4f4819a506405f4db805e75b857e7b1405f152855a7794057386814a143401701580161f491f60c19b2a3ce805e01f811a02182c9017d1f60c18f3a2e98bd232e8d966aa800a6ca8ce601580161f49e3a0fc82ca0e6805e05c8326495405f1f4805e0b2405701583360078f7200587d247d837e3ce800a07d81f221291ee046807f4928261015ce4200583063659b2a06c401701599fe3c18015015c09205c837e040849203e833600791f60c18f7221280fe0488821005c37e04084c202a80da01f8466005855e3b49ea1005c0aa47d807e51d898e0ee837e04084c2124843a0cd808201583060a59ea66b29e527d182560518a1e0278dae35580b2005816a1b983b213e91d5036c14215d80d9050cede3b99c45048cbda1f340930df810202483064958095040c10202a8976046c33600788ae126410302a897636583be12a8172212800a00a40ff2e98f3903ec0924de8f3902acd9602a8cbe0028e6102ac4ba024c09205f99fd024c336008801e0df83060ef80aa04480aa0cd8c66321809209b8c8a02091f60df80360c18d9622b831a00286b609f8976124880e13089663fa80fa23280fe01f846651d81020549ea5040c55e07f8a8e1b6878254640ff03f92aa04082d286241030ad9ba61e0831503fc57607640fb0c5819e1b784662199c01036c5423b99ee902cc37e10e833602091f601f9aca7cf9e527d1809e5008d56287816902ac32605c4087002806901fc3360209a320c19b52015801e0df91f66f8898e6fb8d6267f8d2e3bc8f066f483ba1c682566f584c21249bea6e7807e0278dae17281f26ea8e1613d923901fcc9247d9a322519be101bc20601f871e08687d2072824a01b822101fc08602a8122098807e0ae821a38c87d23f0822e0928d9a38a8172212885e47b834210440ab1f4807e127821a03f8fc225680860ae822e38c802605c81c209283420a0821621288b24b8851e04080fa4f280aa48940870ae807e38c87d200c829101fc0fe0869dd238c87d23f0802601f896a0219dd21f48e323df803601b9dca3ee958a64487de0e2980e3409651021c04e0bc80da43d808501fc7d208680fe01f823e0969dd238c803602c812204681421fc88026228b1e61a41433df95a9048c29e0b340b31f4807e0ae8fc208b8e321aa806e412833a148407f03f82ba0869dd238c8036050807e04880b2112412300d87f605d83a655f407f0869dd20ae80fe05087d23f0807e38c803600982e60488c4a07187d612f83a6063883210a837275a41c7086a22277441433e09dc613486d5048c96251088023e093ea1349dc503fc21a1f480fe0968122050417711287fa4ee414369d9dd238c80360898f7e3389489048c12203f828e091412303f82521f4821a03f825a)) (q (ReplayFast.packedGroup 6 0x1ce83fe88e801225989723358be63da82be389809e0aa9a61000c3420cf8cd6004800a00d820222b8972259803a00096fa38883ea077806a05f80be80d8d6a20e873275e8ee62ed4013138800a004805a04c800a004803200e4013080896a02d801e004802200285b6412806e1c687161dd802e09340230028619004c8ae00480b625a82be73b82c63c38159004c96a00780361a986be22b8022004803e0af915e012c4060a1403f22b8022011800a00d8cea57484a206784f20e7803e5408b5e0a18e4a7b7403f22b800a00d88924d286f6186893e2d7401325a86a622b80221af801e0028036004861a16d904a01b87161dd802e33a95d2128819e234839e13c991a3929d7d00bc04600d85020da833273b402300280364cf81de4ca82660da82be4934013007800a03d824e16d871a412400b138800a004801f0268201004c05a02d800a05c896a0f7832a0b68026032844e3fb81b63318bda1ab8c620d780466ab8abe26e87a5002c20202d800a22b83ca0048dba0428cbe0d2859e01d896600981661088d8a007896622b88126ff8bca1038122303401f00288ae1678012259803607780260598d763428dba0428cbe0d283ca007a1b200f802e0da86de00880961b1843242f8739008c00a0428cbe38a88ae0b6859e004896604980260598d8a35d84223448dba0d2807609c83ca007a1b204f8a822de8c0e2f6a00a03b81e200883d60129efa6f494ea01e404b1598ee648840237628ee6771401300c800b22b800a004896600889020fe829202e91f603a8045008c2fe1068291002c8ae0b68f3a0028b6a32e827e07d803e4878022015910e3e8812a011402300587ca01d80e1004c8ae0088342004805e0114013008898601288ae0b68036018819601c82e2366807e0d7834e05580860d8801201980a23c883da59240670098812033806601189c603a40877169b3615d9c6901cc8ae0b6802600d83fa80d80de108880e04b8f0e25583d201f402326188ae00891f616580e64298095008c0e2270819606f80d21cd835a36683fa008881232e80cd017c2da129405b22b8201015c1f674e82da10540530d1925a0d4402b6b58056001802a22588a200d92c201688263408042014803632c8a1227b405b6af8bde2f68f4632c805a001802a22588a200d8cce28e92ce0438a126164057016971600d80960158f3a42a405700d9716025897e4b0800626286a63338cb204191b2010805a01580f2348894a37c8071016c0060158036016402b015800600d802a016c2ee0d1402b5c58f3a5c58042014803600a810a32b91be6bd8cf22cb805a1c88bca3c69a8224681ce1218365016c036001802a042817e32b80f100ac05a5c5800600d84c600a80961a990aa0bf897d00ac03600184c601697160108052017802a56a83d26df9dfe781996249481c1017c042014800600d91be6bd81360f88365016c056001971600d898a025827a26085c60c0810a38a9af602a8e25015c05607b808a0444057015810a6bd8cae010805200d84fe0d9838224684d9015c05a5c58cb200d92c23ce8056367405b5c58cb233b803682889ce01640575c58cee3f8804200180363338e02025897e2628086134805e01582de13f412b32083322708186364408734380860578162001810621a8c8e244a039040c4ee02540f381d835103ac00622b834212540a7029825d027c1ba02784de11580e9027c51611b843e03c401b00682c1024c092298855e097401b087801a027871e15d846903cdcea79687367a240a7029854629840eb7899cde1cd9dc5008c84e0b68021039ccbe11c40df3478d224b981f5034c75e06b40bb097809215d80a70298e09024c0921c340a7029874e1c69f01029dd121c79d05027c9760b084ae1518a2a0b540930249c0e1c69c1d024c74e1cd9bf901fc35a02940773ce8b9a2da850200280361f4806a0808006011897202483322b0803a31a932a53f92ca0fd4003000812a14e854264b407303c8eba040405b00d9269015d2f2069857e1529ab1008c0e60fd401b1328ed225d85b67b19c1a0ed85560519f86745811a0379f9a287805a2638d560069fae48c830610e848e74b9e6e0278022438816a45b827605e40230278dae0eda2420ec877213e82ae7d686e21b99239006c5567e1811a7e68d563c480720ea827a2979d2e0978d0a344801a00880761c280fe45a882e1dc8952832a24279b842e478863a72580567ea4073287898e0ed843a1239e6e36b807237a8f263c5817a45a895234184fa0ec40732879202481916e41f973a05b80e9010c07e001804205480960ea81ed010c04200d85c6010807e001803625b81ca5c5809613180ca18b8bda3d98cf66528b3e08e4043042800632b807e00d91122f38bda01c8d8e02e80423fa40bb0018cd625b8912041830101fc19202e8d0a01f84361ab8d0e0109a4a3f9407f08d80ba00d8d0e053807e1318436242891201f803602e8d0e0539a2200180d208e80363608d96) (ReplayFast.packedGroup 5 0x34003000802e014800200c8016000838600880026b58045005c0020e58031000d032000801500bc00200b4047000955900cc002589402363580030039ad606080020089032408804a00140030118cbe00c800e32c9ad65c58002002402303180220e08019011c04600340030238001004ccb2004405b6b5800d011cb4a01140572cf8045009cc120094013004a06a01140530c6818a003403300c8ab5011c512011404f30e8011012c38200740070018531011c0061974043001987900fc006620403b001987d00dc006621402f001987500ac00655040230019545007c006584401b0019615005c0064089871004c01640c8011005c01240f98b9004c006173400f2c8800700480161af803a00a801200586be003a142042801e0068022255804e12888f235c800600d80ae1f98451007c01200586be00a800e013801e1898825007c02a4ca401700a804600b4013004800600a800e00588f6147802e0c49a9a4ca401700a800e00480064ca88fe599920e18992ca3d791ce120401300480426b5818200f4013005810a004800d005c0160074047008932900ec03a001403f0d980d6136402301088fe003401700a800e00592ca4ca4017005800e008801a00188f203e8009000c002014403b000844100dc00205240330008a15007c002131401b000897d005c016000800e260800200188f60408115003c002006800600388a22259851006c01a0008176001401b006803254e804e0748032006953a0c68cfa067401b0e28002001801a0078dfa29780b225f89164ca401f001801e582401b00d8032006401f225801d006c002001960a34097ca006839e50e8baa06a830a5de86be047968e10983d21009d5d00dc0020428032248960900cc0020018896003402f0008981009cafa29c89e62d98c9e2698081008c002036401f000800d006c00224840170008989004c002837400b0d1800302d8002080800647d80460029e8673b847a0cc400b08088ae0018002002802600d82a20da81de1b78016259935a4cf8166363801200282b63b78465005c0120008006005800a00c80a61078019004c20202d8972000828a002803200786be0308011007c20225c803201180020a2838e0469d1600d8cbe008801e0688ab9008c20225c80b600c8046000811a0cc8dcd007c036012401348c83aa03f8091000c0b61388202004800a25c803a0048966000810a32f801e0d5a239007c012259817e3db846200088ae00d8096))) (q (ReplayFast.packedGroup 2 0x56240130019651002c386000400740c8003016801a000800e00183820158f45000c0520039ad60058c2e000801e010802a00f838200240030148012000800e008804e30b9ad6408800600d829a0ba8eb200940234088039006c05200780134088019002c002002801209c83ed005dabe) (ReplayFast.packedGroup 1 0x14800e0049ad6000800a0014013004800340f8001001c006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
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
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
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
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  intro h16 h26 h56 h64 h70 h78 h90 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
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
  have good : Claims4 f s26727 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z941,(zp true [7,21,37] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u26 Z1428 26),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z175,(zb 20 5 (by decide)),Z175,Z175⟩,⟨Z1064,(zp true [11,22,31] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1603,(zp true [41,47,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 51 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1162,(zp true [14,28,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1833,(zp false [24,57] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,29,54] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1302 u90 90),(zp true [21,28,37] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u56 Z2055 56),(zp false [3,29,51] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,24,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z991,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z991,Z991⟩,⟨Z1492,(zp true [28,41,47] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 28 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1098,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1098,Z1098⟩,⟨Z1625,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1625,Z1625⟩,⟨bk113.1.1.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zb 61 0 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1183,(zp true [14,41,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1873,(zp false [3,6,20] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2734,(zp false [18,20,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1320 26),(zp true [21,41,47] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2086,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [23,39,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 3 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1007,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨Z1515,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1515,Z1515⟩,⟨bk109.1.2.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 35 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1114,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1114,Z1114⟩,⟨(R (R Z1675 u80 80) u128 128),(zp false [17,24] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,35] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1207,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1207,Z1207⟩,⟨Z1943,(zp false [3,17,51] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2807,(zp false [18,29,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1371,(zp true [22,31,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2176,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨Z3067,(zp false [27,29,51] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1030,(zp true [11,19,22] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1583,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,51,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z343,(zb 41 5 (by decide)),Z343,Z343⟩,⟨(R Z1146 u70 70),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1772,(zp false [20,39] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1248,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1248,Z1248⟩,⟨(R Z1994 u70 70),(zp false [3,23,39] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2847 56),(zp false [20,27,51] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1408,(zp true [26,28,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3173 64),(zp false [29,39,53] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z960,(zp true [7,21,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1445,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1445,Z1445⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 24 2 (by decide)),Z181,Z181⟩,⟨Z1070,(zp true [11,26,28] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1607,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1607,Z1607⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z366,(zb 53 5 (by decide)),Z366,Z366⟩,⟨Z1166,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1847,(zp false [30,54] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨bk49.2.2.1.1.1,(zp false [17,33,57] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1308 26),(zp true [21,31,37] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u56 Z2061 56),(zp false [3,30,39] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(zp false [23,27,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z995,(zp true [7,35,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1498,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1498,Z1498⟩,⟨(R u45 Z2312 45),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 28 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1102,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1102,Z1102⟩,⟨Z1636,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1636,Z1636⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zb 61 5 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1187,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1187,Z1187⟩,⟨Z1879,(zp false [3,6,30] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2754,(zp false [18,23,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1324 26),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2096 u120 120),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk43.2.2.1.2.2.2,(zp false [24,27,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 5 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1017,(zp true [7,47,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1519,(zp true [31,47,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨Z2329,(zp false [6,27,29] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z310,(zb 37 1 (by decide)),Z310,Z310⟩,⟨Z1125,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1125,Z1125⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [17,53] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u56 Z1217 56),(zp true [19,28,62] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1964,(zp false [3,18,29] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2833,(zp false [20,23,27] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1387,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1387,Z1387⟩,⟨Z2196,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2196,Z2196⟩,⟨Z3105,(zp false [27,30,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z156,(zb 17 2 (by decide)),Z156,Z156⟩,⟨Z1034,(zp true [11,19,37] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1587,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z349,(zb 42 5 (by decide)),Z349,Z349⟩,⟨Z1150,(zp true [14,22,28] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1778,(zp false [20,57] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [21,37] [16] 1 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1252 u120 120),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2026,(zp false [3,24,30] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [20,29,51] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1413,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3220 64),(zp false [29,51,57] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z982,(zp true [7,26,47] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z187,(zb 25 2 (by decide)),Z187,Z187⟩,⟨Z1089,(zp true [11,26,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1612,(zp false [3,20] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 59 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1175,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1175,Z1175⟩,⟨Z1856,(zp false [53,57] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [31,41] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1312 26),(zp true [21,35,41] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u56 Z2068 56),(zp false [3,39,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u26 Z2959 26),(zp false [23,29,51] [] 0 0 (by decide)),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z999,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z999,Z999⟩,⟨Z1503,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1503,Z1503⟩,⟨bk109.2.1.1.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1106,(zp true [11,38,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u64 (R u16 Z1644 16) 64),(zp false [6,30] [46] 0 1 (by decide)),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1191,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1191,Z1191⟩,⟨Z1885,(zp false [3,9,39] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2783 u120 120),(zp false [18,27,29] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1329 26),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R Z2101 u120 120),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 11 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1021,(zp true [11,14,19] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u26 Z1537 26),(zp true [35,37,38] [] 0 0 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 38 2 (by decide)),Z328,Z328⟩,⟨Z1132,(zp true [14,19,35] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1731,(zp false [18,23] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2575,(zp false [17,23,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1230,(zp true [19,35,41] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z1975,(zp false [3,20,27] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R Z2837 u120 120),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1391,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1391,Z1391⟩,⟨Z2202,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨bk109.2.2.2.2.2.2,(zp false [27,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z161,(zb 18 1 (by decide)),Z161,Z161⟩,⟨Z1039,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1039,Z1039⟩,⟨Z1591,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨(R u64 (R u16 Z2455 16) 64),(zp false [9,17,53] [] 0 0 (by decide)),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨Z353,(m.conC 4 (by decide)),Z353,Z353⟩,⟨Z1154,(zp true [14,26,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1782,(zp false [23,30] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R u56 Z2647 56),(zp false [17,27,51] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z589,(zp true [22,31] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u26 Z1257 26),(zp true [21,22,37] [] 0 0 (by decide)),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2041,(zp false [3,27,29] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [20,33,53] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z922,(zp true [7,19,26] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u26 Z1417 26),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3255,(zp false [30,53,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 64),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z986,(zp true [7,28,47] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1468,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z191,(zb 26 1 (by decide)),Z191,Z191⟩,⟨Z1094,(zp true [11,28,47] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1616,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1616,Z1616⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z385,(zb 59 4 (by decide)),Z385,Z385⟩,⟨Z1179,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1179,Z1179⟩,⟨Z1863,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u26 Z1316 26),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2079,(zp false [3,53,57] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [23,30,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1003,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1509,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1509,Z1509⟩,⟨bk109.2.1.1.1.2,(zp false [6,18,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨(R Z268 u14 14),(zb 33 2 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1110,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z1662,(zp false [17,20] [40] 1 0 (by decide)),Z1662,Z1662⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z459,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z459,Z459⟩,⟨Z1200,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1200,Z1200⟩,⟨bk45.1.1.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2787,(zp false [18,29,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1360,(zp true [22,26,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3047 u124 124),(zp false [24,39,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1026,(zp true [11,14,35] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨(R u78 Z1553 78),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,29,54] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z334,(zb 41 1 (by decide)),Z334,Z334⟩,⟨(R Z1142 u70 70),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1756,(zp false [20,27] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1238,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1238,Z1238⟩,⟨Z1990,(zp false [3,20,53] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [20,24,30] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,11,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1400,(zp true [22,47,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z166,(zb 20 0 (by decide)),Z166,Z166⟩,⟨Z1044,(zp true [11,21,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1599,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨(R (R Z2485 u80 80) u128 128),(zp false [9,20,23] [] 0 0 (by decide)),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z357,(zb 48 2 (by decide)),Z357,Z357⟩,⟨Z1158,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨bk107.1.1.2.1.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [17,29,30] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z606,(zp true [26,47] [32] 0 1 (by decide)),Z606,Z606⟩,⟨Z1292,(zp true [21,22,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2048,(zp false [3,27,53] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2893,(zp false [23,24,27] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z932,(zp true [7,19,47] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u26 Z1424 26),(zp true [26,41,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3262 u128 128),(zp false [33,53,57] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z957,(zp true [7,21,38] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u26 Z1429 26),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2241 107),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z176,(zb 22 5 (by decide)),Z176,Z176⟩,⟨Z1065,(zp true [11,22,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1604,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2505 49),(zp false [9,23,24] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,(zb 51 4 (by decide)),Z363,Z363⟩,⟨Z1163,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨Z1837,(zp false [27,53] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [28,31] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1304 u90 90),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2056,(zp false [3,29,53] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,27,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z992,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z992,Z992⟩,⟨Z1493,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1493,Z1493⟩,⟨(R Z2294 u124 124),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 28 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1099,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1099,Z1099⟩,⟨Z1627,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1627,Z1627⟩,⟨(R u113 Z2521 113),(zp false [17,18,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(m.conC 7 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1184,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1184,Z1184⟩,⟨Z1875,(zp false [3,6,23] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2748 56),(zp false [18,23,27] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1321 26),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2088,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [23,51,53] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 5 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1008,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1516,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1516,Z1516⟩,⟨bk109.1.2.1.1.2,(zp false [6,23,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z300,(zb 35 2 (by decide)),Z300,Z300⟩,⟨Z1115,(zp true [11,47,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R (R Z1676 u80 80) u128 128),(zp false [17,27] [40] 1 0 (by decide)),(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,38] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u56 Z1211 56),(zp true [19,26,62] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,(zp false [3,17,53] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2828,(zp false [18,39,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1381,(zp true [22,31,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2177,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R u64 Z3070 64),(zp false [27,29,53] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 15 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1031,(zp true [11,19,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1584,(zp true [37,38,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,17,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z346,(zb 42 0 (by decide)),Z346,Z346⟩,⟨(R Z1147 u70 70),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1774,(zp false [20,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1249 u120 120),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1995 u70 70),(zp false [3,23,51] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [20,27,53] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,19] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1409,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1409,Z1409⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3176,(zp false [29,39,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,(zp true [7,22,47] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1447,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1447,Z1447⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z184,(zb 24 3 (by decide)),Z184,Z184⟩,⟨Z1076,(zp true [11,26,31] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1608,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1608,Z1608⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z367 16),(m.conC 9 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1167,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨Z1849,(zp false [39,53] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u26 Z1309 26),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u56 Z2063 56),(zp false [3,33,39] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u26 Z2950 26),(zp false [23,27,57] [] 0 0 (by decide)),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 1 (by decide)),Z35,Z35⟩,⟨Z996,(zp true [7,35,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1499,(zp true [28,47,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 29 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1103,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1103,Z1103⟩,⟨(R u16 Z1637 16),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 6 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1188,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z1880,(zp false [3,6,39] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2759,(zp false [18,23,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [38,59] [16] 0 0 (by decide)) u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1325 26),(zp true [21,47,62] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2098 u120 120),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [24,27,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 5 5 (by decide)),Z88,Z88⟩,⟨Z1018,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1018,Z1018⟩,⟨(R u26 Z1524 26),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z314,(zb 37 3 (by decide)),Z314,Z314⟩,⟨Z1126,(zp true [14,19,22] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u56 Z1219 56),(zp true [19,31,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1966,(zp false [3,18,39] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2834 u120 120),(zp false [20,23,29] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1388,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨Z2197,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨bk45.2.2.2.2.1.1,(zp false [27,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z158,(zb 17 4 (by decide)),Z158,Z158⟩,⟨Z1036,(zp true [11,19,41] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1588,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,17,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z350,(zb 44 0 (by decide)),Z350,Z350⟩,⟨Z1151,(zp true [14,22,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1779,(zp false [23,24] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨Z2628,(zp false [17,27,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z577 16),(zp true [21,37] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1253 u120 120),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2028,(zp false [3,24,39] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2853 56),(zp false [20,29,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u26 Z900 26),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u26 Z1414 26),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3237,(zp false [29,53,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z983,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z983,Z983⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z188,(zb 25 4 (by decide)),Z188,Z188⟩,⟨Z1090,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1090,Z1090⟩,⟨Z1613,(zp false [3,39] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 59 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1176,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1176,Z1176⟩,⟨Z1858,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1858,Z1858⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [31,47] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1313 26),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u56 Z2069 56),(zp false [3,39,54] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u26 Z2962 26),(zp false [23,29,53] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1000,(zp true [7,37,38] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1504,(zp true [31,35,41] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk109.1.2.2.1.2,(zp false [6,17,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R Z244 u70 70),(m.conC 11 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1107,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z1652,(zp false [6,54] [46] 0 1 (by decide)),Z1652,Z1652⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1192,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1192,Z1192⟩,⟨Z1887,(zp false [3,9,53] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [18,27,30] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z750,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z750,Z750⟩,⟨(R u26 Z1330 26),(zp true [22,26,28] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.2.2,(zp false [24,30,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1022,(zp true [11,14,21] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R Z1543 u14 14),(zp true [35,37,47] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 38 3 (by decide)),Z329,Z329⟩,⟨Z1134,(zp true [14,19,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1742,(zp false [18,30] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1232,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1232,Z1232⟩,⟨Z1981,(zp false [3,20,29] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2838 u120 120),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1397,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨Z2203,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨bk109.2.2.2.2.2.1,(zp false [27,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z162,(zb 18 2 (by decide)),Z162,Z162⟩,⟨Z1040,(zp true [11,19,62] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1592,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨(R Z2482 u128 128),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z354,(m.conC 10 (by decide)),Z354,Z354⟩,⟨Z1155,(zp true [14,26,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2648,(zp false [17,27,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z593,(zp true [22,37] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R u26 Z1258 26),(zp true [21,22,47] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2043,(zp false [3,27,30] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [20,39,57] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z925,(zp true [7,19,28] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1421,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1421,Z1421⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3258 u128 128),(zp false [33,39,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z988,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z988,Z988⟩,⟨Z1471,(zp true [28,37,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z192,(zb 26 2 (by decide)),Z192,Z192⟩,⟨Z1095,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1095,Z1095⟩,⟨Z1617,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1617,Z1617⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z386,(zb 59 5 (by decide)),Z386,Z386⟩,⟨Z1180,(zp true [14,41,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1866,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1866,Z1866⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u26 Z1317 26),(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2080,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [23,30,57] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1004,(zp true [7,38,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1510,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1510,Z1510⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,18,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 33 4 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1111,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1111,Z1111⟩,⟨(R Z1672 u80 80),(zp false [17,23] [40] 1 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u26 Z469 26),(zp true [7,62] [32] 0 1 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1201,(zp true [19,22,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk109.1.1.2.1.1,(zp false [3,17,24] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2795 56),(zp false [18,29,39] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1361,(zp true [22,28,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z3057 64),(zp false [24,51,53] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 14 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1027,(zp true [11,14,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u78 Z1559 78),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 41 2 (by decide)),Z335,Z335⟩,⟨Z1143,(zp true [14,21,22] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1768,(zp false [20,29] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1239,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1239,Z1239⟩,⟨(R Z1991 u70 70),(zp false [3,23,27] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2844 56),(zp false [20,24,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,11,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1401,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1401,Z1401⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [29,30,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z167,(zb 20 1 (by decide)),Z167,Z167⟩,⟨Z1045,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1045,Z1045⟩,⟨Z1600,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1600,Z1600⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [9,20,24] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z358 16),(zb 48 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1159,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1159,Z1159⟩,⟨bk107.1.1.2.2.1.1,(zp false [24,53] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [17,29,39] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z607,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z607,Z607⟩,⟨Z1293,(zp true [21,26,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2049,(zp false [3,27,54] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk49.2.2.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1425 26),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3263,(zp false [51,53,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z958,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z958,Z958⟩,⟨Z1433,(zp true [26,47,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2242,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩⟩,⟨⟨Z178,(zb 23 1 (by decide)),Z178,Z178⟩,⟨Z1067,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1067,Z1067⟩,⟨Z1605,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1605,Z1605⟩,⟨bk113.1.1.1.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 53 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1164,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1164,Z1164⟩,⟨Z1840,(zp false [27,57] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨Z2681,(zp false [17,30,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z615,(zp true [28,47] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R Z1305 u90 90),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u56 Z2057 56),(zp false [3,29,54] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 0 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z993,(zp true [7,31,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1494,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1494,Z1494⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 28 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1100,(zp true [11,35,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u64 Z1629 64),(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,(zp false [17,18,24] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z402 u70 70),(zb 61 2 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1185,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1185,Z1185⟩,⟨Z1876,(zp false [3,6,27] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2749 56),(zp false [18,23,29] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [37,38] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1322 26),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2090,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨bk43.2.2.2.2.1.2,(zp false [23,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 5 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1009,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1009,Z1009⟩,⟨Z1517,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1517,Z1517⟩,⟨bk109.2.1.2.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z308,(zb 35 3 (by decide)),Z308,Z308⟩,⟨Z1122,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1122,Z1122⟩,⟨(R (R Z1677 u80 80) u128 128),(zp false [17,30] [46] 0 1 (by decide)),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u56 Z1214 56),(zp true [19,28,47] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1959,(zp false [3,18,23] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2830,(zp false [18,51,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z784 16),(zp true [47,62] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1383,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨Z2178,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2178,Z2178⟩,⟨(R u64 Z3071 64),(zp false [27,29,54] [] 0 0 (by decide)),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 17 0 (by decide)),Z139,Z139⟩,⟨Z1032,(zp true [11,19,28] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1585,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z347,(zb 42 3 (by decide)),Z347,Z347⟩,⟨Z1148,(zp true [14,21,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1775,(zp false [20,53] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z559,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z559,Z559⟩,⟨(R Z1250 u120 120),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2017,(zp false [3,23,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [20,27,57] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,14,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1411,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3183,(zp false [29,51,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z967,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨Z1456,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1456,Z1456⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z185,(zb 25 0 (by decide)),Z185,Z185⟩,⟨Z1077,(zp true [11,26,37] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1610,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 56 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1168,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨Z1850,(zp false [53,57] [40] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1310 26),(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u56 Z2065 56),(zp false [3,33,51] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u26 Z2956 26),(zp false [23,29,33] [] 0 0 (by decide)),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z997,(zp true [7,35,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1500,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1500,Z1500⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 30 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1104,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨(R u16 Z1642 16),(zp false [6,20] [40] 1 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z429,(zb 62 2 (by decide)),Z429,Z429⟩,⟨Z1189,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨Z1881,(zp false [3,9,20] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [18,24,51] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [38,59] [32] 0 0 (by decide)) u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1326 26),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2099 u120 120),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk43.2.2.1.2.2.1,(zp false [24,27,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 6 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1019,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1019,Z1019⟩,⟨(R u26 Z1526 26),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨bk45.2.2.1.1.2.2,(zp false [6,27,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z320,(zb 38 0 (by decide)),Z320,Z320⟩,⟨Z1128,(zp true [14,19,26] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,57] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1222,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1222,Z1222⟩,⟨Z1969,(zp false [3,18,51] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2835 u120 120),(zp false [20,23,30] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1389,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1389,Z1389⟩,⟨Z2200,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨bk45.2.2.2.1.1,(zp false [27,33,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z159,(zb 17 5 (by decide)),Z159,Z159⟩,⟨Z1037,(zp true [11,19,47] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1589,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z351,(zb 44 2 (by decide)),Z351,Z351⟩,⟨Z1152,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨Z1780,(zp false [23,27] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨(R u56 Z2645 56),(zp false [17,27,30] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z579,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z579,Z579⟩,⟨Z1254,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨Z2032,(zp false [3,24,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [20,29,54] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z906,(zp true [7,14,62] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u26 Z1415 26),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3248,(zp false [29,53,57] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z984,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z984,Z984⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [28,37,47] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z189,(zb 25 5 (by decide)),Z189,Z189⟩,⟨Z1091,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1091,Z1091⟩,⟨Z1614,(zp false [3,39] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.2.1.1,(zp false [9,27,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z372,(m.conC 8 (by decide)),Z372,Z372⟩,⟨Z1177,(zp true [14,37,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1859,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z1859,Z1859⟩,⟨bk113.2.2.1.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1314 26),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2076,(zp false [3,39,57] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u26 Z2965 26),(zp false [23,29,54] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 9 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1001,(zp true [7,37,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1506,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1506,Z1506⟩,⟨bk109.2.1.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z251,(zb 33 0 (by decide)),Z251,Z251⟩,⟨Z1108,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1108,Z1108⟩,⟨Z1653,(zp false [9,20] [40] 1 0 (by decide)),Z1653,Z1653⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1193,(zp true [19,22,37] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1888,(zp false [3,17,18] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2785 u126 126),(zp false [18,27,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z764,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z764,Z764⟩,⟨(R u26 Z1331 26),(zp true [22,26,31] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.2.1,(zp false [24,30,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 11 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1023,(zp true [11,14,26] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1547,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1547,Z1547⟩,⟨bk109.2.2.1.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z331,(zb 38 5 (by decide)),Z331,Z331⟩,⟨Z1136,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1136,Z1136⟩,⟨Z1754,(zp false [20,23] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.2.1.1,(zp false [17,23,54] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1233,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1233,Z1233⟩,⟨Z1983,(zp false [3,20,30] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2839,(zp false [20,23,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1398,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1398,Z1398⟩,⟨Z2204,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨bk109.2.2.2.2.1,(zp false [27,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z164,(zb 18 3 (by decide)),Z164,Z164⟩,⟨Z1041,(zp true [11,21,22] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1593,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1593,Z1593⟩,⟨(R Z2483 u80 80),(zp false [9,18,51] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u16 Z355 16),(zb 48 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1156,(zp true [14,26,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk43.1.1.2.2.1.2,(zp false [23,53] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2652,(zp false [17,27,54] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z599,(zp true [26,28] [16] 1 0 (by decide)),Z599,Z599⟩,⟨(R u26 Z1261 26),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2044,(zp false [3,27,39] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2859 56),(zp false [20,51,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z930 u90 90),(zp true [7,19,31] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1422,(zp true [26,37,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3260 u128 128),(zp false [33,51,53] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z989,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z989,Z989⟩,⟨Z1477,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z193,(zb 26 4 (by decide)),Z193,Z193⟩,⟨Z1096,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1096,Z1096⟩,⟨Z1618,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1618,Z1618⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z389,(m.conC 0 (by decide)),Z389,Z389⟩,⟨Z1181,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z1869,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1869,Z1869⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u26 Z1318 26),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2082,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [23,33,51] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 3 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1005,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1513,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1513,Z1513⟩,⟨bk109.1.2.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z270,(zb 33 5 (by decide)),Z270,Z270⟩,⟨Z1112,(zp true [11,41,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R Z1673 u128 128),(zp false [17,23] [46] 0 1 (by decide)),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z475 26),(zp true [11,14] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1203,(zp true [19,26,28] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk109.1.1.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2796 56),(zp false [18,29,51] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1362,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨Z2155,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨(R u64 Z3063 64),(zp false [24,53,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 14 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1028,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,39,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z336,(zb 41 3 (by decide)),Z336,Z336⟩,⟨(R Z1144 u70 70),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1769,(zp false [20,30] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1241,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1241,Z1241⟩,⟨(R Z1992 u70 70),(zp false [3,23,29] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [20,24,57] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1403,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u64 Z3169 64),(zp false [29,33,53] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z172,(zb 20 2 (by decide)),Z172,Z172⟩,⟨Z1046,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1046,Z1046⟩,⟨Z1601,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z359,(zb 48 5 (by decide)),Z359,Z359⟩,⟨Z1160,(zp true [14,26,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.1.1.2.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2677 u120 120),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z611,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z611,Z611⟩,⟨Z1299,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1299,Z1299⟩,⟨Z2050,(zp false [3,27,57] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2916,(zp false [23,24,33] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u26 Z1426 26),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3265 64),(zp false [51,54,57] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z959,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z959,Z959⟩,⟨Z1444,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1444,Z1444⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z179,(zb 24 1 (by decide)),Z179,Z179⟩,⟨Z1068,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1068,Z1068⟩,⟨Z1606,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1606,Z1606⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z365,(zb 53 2 (by decide)),Z365,Z365⟩,⟨Z1165,(zp true [14,28,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1841,(zp false [30,53] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z616 u80 80),(zp true [28,47] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1306,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨(R u56 Z2059 56),(zp false [3,29,57] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,27,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z994,(zp true [7,35,37] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1497,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1497,Z1497⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 28 4 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1101,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨(R u16 Z1631 16),(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zb 61 4 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1186,(zp true [14,47,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1877,(zp false [3,6,29] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2750 56),(zp false [18,23,51] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1323 26),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2093,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2093,Z2093⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 5 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1016,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),Z1016,Z1016⟩,⟨Z1518,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2328 109),(zp false [6,24,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z309,(zb 37 0 (by decide)),Z309,Z309⟩,⟨Z1123,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1123,Z1123⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u56 Z1216 56),(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1962,(zp false [3,18,27] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2831,(zp false [20,23,24] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z785 16),(zp true [47,62] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1385,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨Z2179,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2179,Z2179⟩,⟨Z3076,(zp false [27,29,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z141,(zb 17 1 (by decide)),Z141,Z141⟩,⟨Z1033,(zp true [11,19,31] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1586,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z348,(zb 42 4 (by decide)),Z348,Z348⟩,⟨Z1149,(zp true [14,22,26] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1776,(zp false [20,54] [40] 1 0 (by decide)),Z1776,Z1776⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z565,(zp true [21,37] [16] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1251 u120 120),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2021,(zp false [3,23,54] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2850 56),(zp false [20,29,30] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z883,(zp true [7,14,47] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1412,(zp true [26,28,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3211,(zp false [29,51,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z971,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z971,Z971⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z186,(zb 25 1 (by decide)),Z186,Z186⟩,⟨Z1082,(zp true [11,26,41] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1611,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1611,Z1611⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z369,(m.conC 2 (by decide)),Z369,Z369⟩,⟨Z1172,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1172,Z1172⟩,⟨Z1853,(zp false [53,57] [46] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1311 26),(zp true [21,35,37] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u56 Z2066 56),(zp false [3,39,51] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2958,(zp false [23,29,39] [] 0 0 (by decide)),Z2958,Z2958⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z998,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z998,Z998⟩,⟨Z1501,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1501,Z1501⟩,⟨bk109.1.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 30 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1105,(zp true [11,37,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u64 Z1643 64),(zp false [6,23] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1190,(zp true [19,21,31] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1882,(zp false [3,9,29] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [18,24,57] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z724,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z724,Z724⟩,⟨(R u26 Z1327 26),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2100 u120 120),(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk107.2.2.2.1.1,(zp false [24,27,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 8 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1020,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1020,Z1020⟩,⟨(R u26 Z1532 26),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk45.2.1.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z321,(zb 38 1 (by decide)),Z321,Z321⟩,⟨Z1130,(zp true [14,19,28] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [18,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2574,(zp false [17,23,39] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1229,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1229,Z1229⟩,⟨Z1972,(zp false [3,20,23] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R Z2836 u120 120),(zp false [20,23,33] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1390,(zp true [22,41,47] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2201,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.2,(zp false [27,33,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z160,(zb 18 0 (by decide)),Z160,Z160⟩,⟨Z1038,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1038,Z1038⟩,⟨Z1590,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1590,Z1590⟩,⟨Z2435,(zp false [9,17,51] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z352,(zb 44 4 (by decide)),Z352,Z352⟩,⟨Z1153,(zp true [14,22,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1781,(zp false [23,29] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R u56 Z2646 56),(zp false [17,27,39] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1255 26),(zp true [21,22,31] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2038,(zp false [3,24,57] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [20,30,53] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z921,(zp true [7,19,22] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u26 Z1416 26),(zp true [26,37,47] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3252,(zp false [30,51,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 64),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z985,(zp true [7,28,41] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1466,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z190,(zb 26 0 (by decide)),Z190,Z190⟩,⟨Z1093,(zp true [11,28,41] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1615,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1615,Z1615⟩,⟨bk113.1.2.1.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 59 3 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1178,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1178,Z1178⟩,⟨Z1862,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1862,Z1862⟩,⟨bk113.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u26 Z1315 26),(zp true [21,37,47] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2077,(zp false [3,51,57] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u26 Z2966 26),(zp false [23,29,57] [] 0 0 (by decide)),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1002,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1507,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1507,Z1507⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,17,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(zb 33 1 (by decide)),Z263,Z263⟩,⟨Z1109,(zp true [11,41,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1656,(zp false [9,57] [46] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1199,(zp true [19,22,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1890,(zp false [3,17,20] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [18,27,53] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z767,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z767,Z767⟩,⟨(R u26 Z1333 26),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [24,39,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 11 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1024,(zp true [11,14,31] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨(R u78 Z1548 78),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z332,(zb 41 0 (by decide)),Z332,Z332⟩,⟨Z1139,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1139,Z1139⟩,⟨Z1755,(zp false [20,24] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1235,(zp true [19,37,41] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z1986,(zp false [3,20,39] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2841 56),(zp false [20,24,27] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1399,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1399,Z1399⟩,⟨Z2206,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨bk109.2.2.1.2.2.1,(zp false [27,53,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z165,(zb 18 4 (by decide)),Z165,Z165⟩,⟨Z1042,(zp true [11,21,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1594,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1594,Z1594⟩,⟨(R (R Z2484 u80 80) u128 128),(zp false [9,18,57] [] 0 0 (by decide)),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z356,(zb 48 1 (by decide)),Z356,Z356⟩,⟨Z1157,(zp true [14,26,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk43.1.1.2.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2670,(zp false [17,27,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z605,(zp true [26,47] [16] 1 0 (by decide)),Z605,Z605⟩,⟨Z1280,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1280,Z1280⟩,⟨Z2046,(zp false [3,27,51] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [20,53,57] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z931 u90 90),(zp true [7,19,35] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1423,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1423,Z1423⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3261 u128 128),(zp false [33,51,57] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z990,(zp true [7,31,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1489,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1489,Z1489⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z194,(zb 26 5 (by decide)),Z194,Z194⟩,⟨Z1097,(zp true [11,31,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1619,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1619,Z1619⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z398,(m.conC 1 (by decide)),Z398,Z398⟩,⟨Z1182,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1182,Z1182⟩,⟨Z1870,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1870,Z1870⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z703 78),(zp true [31,62] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1319 26),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2084,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [23,33,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 3 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1006,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1006,Z1006⟩,⟨Z1514,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1514,Z1514⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 35 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1113,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨(R (R Z1674 u80 80) u128 128),(zp false [17,24] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u26 Z479 26),(zp true [11,28] [32] 0 1 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1204,(zp true [19,26,47] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1939,(zp false [3,17,39] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2797 56),(zp false [18,29,53] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1365,(zp true [22,28,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2175,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2175,Z2175⟩,⟨(R u64 Z3065 64),(zp false [27,29,39] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 14 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1029,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1029,Z1029⟩,⟨Z1572,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,51,54] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z340,(zb 41 4 (by decide)),Z340,Z340⟩,⟨(R Z1145 u70 70),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1771,(zp false [20,33] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1244,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1244,Z1244⟩,⟨(R Z1993 u70 70),(zp false [3,23,30] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2846 56),(zp false [20,27,29] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1407,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1407,Z1407⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u64 Z3171 64),(zp false [29,39,51] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z173,(zb 20 4 (by decide)),Z173,Z173⟩,⟨Z1063,(zp true [11,21,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1602,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z1602,Z1602⟩,⟨bk49.1.1.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 51 0 (by decide)),Z360,Z360⟩,⟨Z1161,(zp true [14,28,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.1.2.1.1.1,(zp false [24,57] [46] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2678 u124 124),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1301 u90 90),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2052 56),(zp false [3,29,39] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.1.2.2,(zp false [23,24,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z936,(zp true [7,19,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u26 Z1427 26),(zp true [26,41,62] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R u56 Z3266 56) 64),(zp false [53,54,57] [] 0 0 (by decide)),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
