import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s28690 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208137) (lf 3589) (lf 3589)) (node (lf 8141329) (lf 25795003968) (lf 8141329) (lf 8141329)) (node (lf 8740170269) (lf 7471478959269928) (lf 8740170269) (lf 8740170269)) (node (lf 63051) (lf 9776968768524) (lf 63051) (lf 63051))) (node (node (lf 27015844487) (lf 220471) (lf 27015844487) (lf 27015844487)) (node (lf 14103628297) (lf 11976547785744) (lf 14103628297) (lf 14103628297)) (node (lf 30791801541) (lf 12806281786422) (lf 30791801541) (lf 30791801541)) (node (lf 62245573) (lf 7329778860313636) (lf 62245573) (lf 62245573))) (node (node (lf 23529857679) (lf 201071) (lf 23529857679) (lf 23529857679)) (node (lf 32123999887) (lf 7190826466705432) (lf 32123999887) (lf 32123999887)) (node (lf 28105348749) (lf 28485664852) (lf 28105348749) (lf 28105348749)) (node (lf 62248653) (lf 16380497262640) (lf 62248653) (lf 62248653))) (node (node (lf 28628560531) (lf 13423693290526) (lf 28628560531) (lf 28628560531)) (node (lf 49638053) (lf 16518473613340) (lf 49638053) (lf 49638053)) (node (lf 28105347729) (lf 14525355555882) (lf 28105347729) (lf 28105347729)) (lf 16271074869))) (node (node (node (lf 83595) (lf 220441) (lf 83595) (lf 83595)) (node (lf 25440785) (lf 32263430240) (lf 25440785) (lf 25440785)) (node (lf 8471211567) (lf 13216719601704) (lf 8471211567) (lf 8471211567)) (node (lf 24418845) (lf 11426504657934) (lf 24418845) (lf 24418845))) (node (node (lf 7048439728771718) (lf 206151) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 10488934797427722) (lf 7191375148781584) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 60657287) (lf 7261199774810170) (lf 60657287) (lf 60657287)) (node (lf 64872167) (lf 8175715625236516) (lf 64872167) (lf 64872167))) (node (node (lf 10876100109) (lf 213919) (lf 10876100109) (lf 10876100109)) (node (lf 8737018385) (lf 13215362726940) (lf 8737018385) (lf 8737018385)) (node (lf 8318657665534092) (lf 14523737072652) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32409245359) (lf 8387374836385852) (lf 32409245359) (lf 32409245359))) (node (node (lf 14429715) (lf 12392097146920) (lf 14429715) (lf 14429715)) (node (lf 48064167) (lf 16521157978140) (lf 48064167) (lf 48064167)) (node (lf 15725791765) (lf 15971287879740) (lf 15725791765) (lf 15725791765)) (lf 31247927))) (node (node (node (lf 39129733) (lf 204069) (lf 39129733) (lf 39129733)) (node (lf 10280713976038404) (lf 11976528377872) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50165423) (lf 12805208044590) (lf 50165423) (lf 50165423)) (node (lf 6381115388755739682) (lf 8386818906552334) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 72205) (lf 206161) (lf 72205) (lf 72205)) (node (lf 49629837) (lf 13214557419544) (lf 49629837) (lf 49629837)) (node (lf 31327621829) (lf 7262025213843520) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298764681256) (lf 6697972254930982) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 21258769) (lf 26212317208) (lf 21258769) (lf 21258769)) (node (lf 5516420680164066322) (lf 12392873352220) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16383207115918) (lf 14522128550932) (lf 16383207115918) (lf 16383207115918)) (lf 15195757105)) (node (node (lf 40184457) (lf 13426114986036) (lf 40184457) (lf 40184457)) (node (lf 50686617) (lf 12528176360478) (lf 50686617) (lf 50686617)) (node (lf 60951) (lf 8172550771186696) (lf 60951) (lf 60951)) (lf 64075964))) (node (node (node (lf 39654023) (lf 201009) (lf 39654023) (lf 39654023)) (node (lf 5299825683971458054) (lf 6766276462525456) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 35395) (lf 7261198969503796) (lf 35395) (lf 35395)) (node (lf 117349) (lf 16787446980628) (lf 117349) (lf 117349))) (node (node (lf 73231) (lf 197987) (lf 73231) (lf 73231)) (node (lf 14911036967) (lf 11565304664088) (lf 14911036967) (lf 14911036967)) (node (lf 54368971) (lf 8458294947518536) (lf 54368971) (lf 54368971)) (node (lf 29152811) (lf 8175716430542890) (lf 29152811) (lf 29152811))) (node (node (lf 47001235) (lf 26220194844) (lf 47001235) (lf 47001235)) (node (lf 7126927893) (lf 16516862994460) (lf 7126927893) (lf 7126927893)) (node (lf 15192072781) (lf 15971281588260) (lf 15192072781) (lf 15192072781)) (lf 32409246441)) (node (node (lf 7612941) (lf 13426116558906) (lf 7612941) (lf 7612941)) (node (lf 5660817894048293930) (lf 7473126884546590) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 23374361) (lf 12937530990600) (lf 23374361) (lf 23374361)) (lf 199555)))) (node (node (node (node (lf 9739) (lf 204045) (lf 9739) (lf 9739)) (node (lf 17055257) (lf 25812594752) (lf 17055257) (lf 17055257)) (node (lf 21723960600604) (lf 12529518537768) (lf 21723960600604) (lf 21723960600604)) (node (lf 113355) (lf 6626363069977612) (lf 113355) (lf 113355))) (node (node (lf 20573393541) (lf 198973) (lf 20573393541) (lf 20573393541)) (node (lf 31317118629) (lf 8456638163871760) (lf 31317118629) (lf 31317118629)) (node (lf 8036082504795268) (lf 7472305472045110) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60132005) (lf 12254091698212) (lf 60132005) (lf 60132005))) (node (node (lf 23529856647) (lf 199029) (lf 23529856647) (lf 23529856647)) (node (lf 32128196239) (lf 8457463871340568) (lf 32128196239) (lf 32128196239)) (node (lf 31864494789) (lf 14518904167432) (lf 31864494789) (lf 31864494789)) (node (lf 123629) (lf 16248963387440) (lf 123629) (lf 123629))) (node (node (lf 28635902613) (lf 13424767036446) (lf 28635902613) (lf 28635902613)) (node (lf 64318117) (lf 26868748316) (lf 64318117) (lf 64318117)) (node (lf 14390073069712) (lf 16246161070122) (lf 14390073069712) (lf 14390073069712)) (lf 16271059509))) (node (node (node (lf 6836920372497540) (lf 218397) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 18979) (lf 51179616) (lf 18979) (lf 18979)) (node (lf 25954186911) (lf 8458290652551208) (lf 25954186911) (lf 25954186911)) (node (lf 49759) (lf 6626363338413070) (lf 49759) (lf 49759))) (node (node (lf 11278859) (lf 214345) (lf 11278859) (lf 11278859)) (node (lf 49110699) (lf 8458287431325712) (lf 49110699) (lf 49110699)) (node (lf 9816541705) (lf 13219135520826) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 8177090014781476) (lf 60657319) (lf 60657319))) (node (node (lf 12853775) (lf 26210220048) (lf 12853775) (lf 12853775)) (node (lf 10703754299202600) (lf 14589757504540) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 6020121941324106766) (lf 14522126978062) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 63299247) (lf 8599305704218684) (lf 63299247) (lf 63299247))) (node (node (lf 41759383) (lf 26216546344) (lf 41759383) (lf 41759383)) (node (lf 48058007) (lf 32243769372) (lf 48058007) (lf 48058007)) (node (lf 6128982939130169364) (lf 16383605267518) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 126647))) (node (node (node (lf 43326085) (lf 200999) (lf 43326085) (lf 43326085)) (node (lf 44386949) (lf 13213483677712) (lf 44386949) (lf 44386949)) (node (lf 50159263) (lf 13217524908078) (lf 50159263) (lf 50159263)) (node (lf 117443) (lf 6625951826855956) (lf 117443) (lf 117443))) (node (node (lf 9431338016052228) (lf 217429) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 25277581452) (lf 20432566296) (lf 25277581452) (lf 25277581452)) (node (lf 31329723081) (lf 14044574554176) (lf 31329723081) (lf 31329723081)) (node (lf 32407669417) (lf 8316453383075878) (lf 32407669417) (lf 32407669417))) (node (node (lf 28089588361) (lf 13424497027096) (lf 28089588361) (lf 28089588361)) (node (lf 25146254995) (lf 14042147085340) (lf 25146254995) (lf 25146254995)) (node (lf 13040393805) (lf 14525081352212) (lf 13040393805) (lf 13040393805)) (lf 29679153)) (node (node (lf 79387) (lf 26219692084) (lf 79387) (lf 79387)) (node (lf 25817606296) (lf 7471889933956126) (lf 25817606296) (lf 25817606296)) (node (lf 126681) (lf 5851894024521736) (lf 126681) (lf 126681)) (lf 126190))) (node (node (node (lf 52240007) (lf 197939) (lf 52240007) (lf 52240007)) (node (lf 8104385361822854) (lf 6133644954980368) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 104131) (lf 13218330214452) (lf 104131) (lf 104131)) (node (lf 27576869) (lf 6909076073117716) (lf 27576869) (lf 27576869))) (node (node (lf 6316367371) (lf 209251) (lf 6316367371) (lf 6316367371)) (node (lf 6319525391) (lf 6415945641256984) (lf 6319525391) (lf 6319525391)) (node (lf 54367883) (lf 26875052104) (lf 54367883) (lf 54367883)) (node (lf 62772939) (lf 12943168136240) (lf 62772939) (lf 62772939))) (node (node (lf 7121152531) (lf 25787400220) (lf 7121152531) (lf 7121152531)) (node (lf 15719492133) (lf 24452819996) (lf 15719492133) (lf 15719492133)) (node (lf 13040390673) (lf 14522670142502) (lf 13040390673) (lf 13040390673)) (lf 32408983784)) (node (node (lf 5119330265992800268) (lf 26221264954) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25685227179) (lf 8458839066191902) (lf 25685227179) (lf 25685227179)) (node (lf 31765017) (lf 6697968228399112) (lf 31765017) (lf 31765017)) (lf 203659)))) (node (node (node (node (lf 75397) (lf 212243) (lf 75397) (lf 75397)) (node (lf 25461279) (lf 27423195212) (lf 25461279) (lf 25461279)) (node (lf 96955) (lf 8457053701960744) (lf 96955) (lf 96955)) (node (lf 104091) (lf 6909074999375884) (lf 104091) (lf 104091))) (node (node (lf 22722978441) (lf 207165) (lf 22722978441) (lf 22722978441)) (node (lf 44386953) (lf 12801175221264) (lf 44386953) (lf 44386953)) (node (lf 20746823) (lf 13768348176438) (lf 20746823) (lf 20746823)) (node (lf 31248999) (lf 16239836553252) (lf 31248999) (lf 31248999))) (node (node (lf 7259957204161670) (lf 203659) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16380782793870) (lf 14588961663000) (lf 16380782793870) (lf 16380782793870)) (node (lf 31867640517) (lf 14522662278152) (lf 31867640517) (lf 31867640517)) (node (lf 121549) (lf 6697973865543730) (lf 121549) (lf 121549))) (node (node (lf 14592728181394) (lf 14182426123294) (lf 14592728181394) (lf 14592728181394)) (node (lf 8597930391455892) (lf 14595931543580) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 108115) (lf 14525089216562) (lf 108115) (lf 108115)) (lf 64349909))) (node (node (node (lf 18092549) (lf 215327) (lf 18092549) (lf 18092549)) (node (lf 84643) (lf 5569595485728784) (lf 84643) (lf 84643)) (node (lf 50691767) (lf 16515254509608) (lf 50691767) (lf 50691767)) (node (lf 52837) (lf 6908388073038862) (lf 52837) (lf 52837))) (node (node (lf 44898955) (lf 215373) (lf 44898955) (lf 44898955)) (node (lf 61699755) (lf 19358859280) (lf 61699755) (lf 61699755)) (node (lf 14112033289) (lf 14181201910842) (lf 14112033289) (lf 14112033289)) (node (lf 16270021193) (lf 6626366559638566) (lf 16270021193) (lf 16270021193))) (node (node (lf 6581131785) (lf 13213483681296) (lf 6581131785) (lf 6581131785)) (node (lf 10703754299199504) (lf 11979749609500) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 32132931275) (lf 14525348215822) (lf 32132931275) (lf 32132931275)) (node (lf 62770895) (lf 7331843934292030) (lf 62770895) (lf 62770895))) (node (node (lf 41758343) (lf 12392877287470) (lf 41758343) (lf 41758343)) (node (lf 8668436843023510) (lf 11566109970462) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 7755433910044820) (lf 16799551514734) (lf 7755433910044820) (lf 7755433910044820)) (lf 32302651))) (node (node (node (lf 51726981) (lf 197931) (lf 51726981) (lf 51726981)) (node (lf 60123813) (lf 14587878455312) (lf 60123813) (lf 60123813)) (node (lf 17071665) (lf 23385391150) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 8174201649253396) (lf 118467) (lf 118467))) (node (node (lf 38083211) (lf 213335) (lf 38083211) (lf 38083211)) (node (lf 31724750988) (lf 6555171302161432) (lf 31724750988) (lf 31724750988)) (node (lf 8177645701663940) (lf 14182013508672) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524007557288) (lf 8177090283216934) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 27955371144) (lf 26212364312) (lf 27955371144) (lf 27955371144)) (node (lf 8527424343074466) (lf 23385365532) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 15187877449) (lf 16383594257428) (lf 15187877449) (lf 15187877449)) (lf 15195230769)) (node (node (lf 41760403) (lf 13218609922102) (lf 41760403) (lf 41760403)) (node (lf 95803) (lf 7050089782607902) (lf 95803) (lf 95803)) (node (lf 108183) (lf 8174062599686152) (lf 108183) (lf 108183)) (lf 64609470))) (node (node (node (lf 70153) (lf 212277) (lf 70153) (lf 70153)) (node (lf 6587436581) (lf 11564224630800) (lf 6587436581) (lf 6587436581)) (node (lf 11428727301) (lf 14042957649972) (lf 11428727301) (lf 11428727301)) (node (lf 30722629) (lf 7331425980283924) (lf 30722629) (lf 30722629))) (node (node (lf 10615537167) (lf 207209) (lf 10615537167) (lf 10615537167)) (node (lf 14914706983) (lf 7260370577680408) (lf 14914706983) (lf 14914706983)) (node (lf 10891856397) (lf 16520084242508) (lf 10891856397) (lf 10891856397)) (node (lf 121453) (lf 16241715602480) (lf 121453) (lf 121453))) (node (node (lf 11422413333) (lf 27700010012) (lf 11422413333) (lf 11422413333)) (node (lf 10844766129644580) (lf 24989692956) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 6056785156821258256) (lf 14526159816742) (lf 6056785156821258256) (lf 6056785156821258256)) (lf 32408457424)) (node (node (lf 5155429569463331854) (lf 14044996081728) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 13081982624938) (lf 16513912332318) (lf 13081982624938) (lf 13081982624938)) (node (lf 29180924056) (lf 8316449356544008) (lf 29180924056) (lf 29180924056)) (lf 207763)))) (node (node (node (node (lf 75399) (lf 205077) (lf 75399) (lf 75399)) (node (lf 17054225) (lf 28479367203) (lf 17054225) (lf 17054225)) (node (lf 8740697655) (lf 7261197358891048) (lf 8740697655) (lf 8740697655)) (node (lf 25475661) (lf 8386818638116876) (lf 25475661) (lf 25475661))) (node (node (lf 5921439234722948) (lf 202053) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15965644998792) (lf 7472300371771408) (lf 15965644998792) (lf 15965644998792)) (node (lf 54366919) (lf 16517131452470) (lf 54366919) (lf 54366919)) (node (lf 62771943) (lf 8597240898675748) (lf 62771943) (lf 62771943))) (node (node (lf 74257) (lf 215971) (lf 74257) (lf 74257)) (node (lf 15179472425) (lf 11978407427100) (lf 15179472425) (lf 15179472425)) (node (lf 8318658068976836) (lf 16383591111688) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6597218146260130862) (lf 8386962519522364) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 77335) (lf 16514593382430) (lf 77335) (lf 77335)) (node (lf 10915272581735462) (lf 27674057756) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 108227) (lf 16795918985266) (lf 108227) (lf 108227)) (lf 64334517))) (node (node (node (lf 9710085) (lf 205089) (lf 9710085) (lf 9710085)) (node (lf 84517) (lf 10464712994832) (lf 84517) (lf 84517)) (node (lf 25684700847) (lf 12530323844142) (lf 25684700847) (lf 25684700847)) (node (lf 54887) (lf 6909075267811342) (lf 54887) (lf 54887))) (node (node (lf 53288587) (lf 215375) (lf 53288587) (lf 53288587)) (node (lf 62215845) (lf 11977602119704) (lf 62215845) (lf 62215845)) (node (lf 28104298181) (lf 7472856570040384) (lf 28104298181) (lf 28104298181)) (node (lf 6489413298765219880) (lf 13491315433510) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 10884489741) (lf 21915287568) (lf 10884489741) (lf 10884489741)) (node (lf 15450532403) (lf 13766462820380) (lf 15450532403) (lf 15450532403)) (node (lf 32132402831) (lf 16246153730062) (lf 32132402831) (lf 32132402831)) (node (lf 123505) (lf 8601230923323460) (lf 123505) (lf 123505))) (node (node (lf 6564361) (lf 26218119214) (lf 6564361) (lf 6564361)) (node (lf 50687657) (lf 12390737405982) (lf 50687657) (lf 50687657)) (node (lf 61017) (lf 7327988395808776) (lf 61017) (lf 61017)) (lf 64338621))) (node (node (node (lf 10228231) (lf 207147) (lf 10228231) (lf 10228231)) (node (lf 7394315783) (lf 5921851526102032) (lf 7394315783) (lf 7394315783)) (node (lf 33341) (lf 12806007059508) (lf 33341) (lf 33341)) (node (lf 124611) (lf 13488899514388) (lf 124611) (lf 124611))) (node (node (lf 27552717445) (lf 210267) (lf 27552717445) (lf 27552717445)) (node (lf 6589011471) (lf 8455127409114136) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663880) (lf 16518473629760) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16524007018664) (lf 13491852304426) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 4938833749578622995) (lf 26218093596) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 92725) (lf 13768073439260) (lf 92725) (lf 92725)) (node (lf 15187877393) (lf 14523743364132) (lf 15187877393) (lf 15187877393)) (lf 29676113)) (node (node (lf 49100427) (lf 24452826678) (lf 49100427) (lf 49100427)) (node (lf 16524801587) (lf 13215371132958) (lf 16524801587) (lf 16524801587)) (node (lf 16934037458070) (lf 8174200038640648) (lf 16934037458070) (lf 16934037458070)) (lf 29672001))) (node (node (node (lf 4758337233298133510) (lf 210231) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14105727527) (lf 6767375974161424) (lf 14105727527) (lf 14105727527)) (node (lf 28642218693) (lf 24190697524) (lf 28642218693) (lf 28642218693)) (node (lf 64344805) (lf 8599300335509524) (lf 64344805) (lf 64344805))) (node (node (lf 27821153931) (lf 203117) (lf 27821153931) (lf 27821153931)) (node (lf 23533014671) (lf 12389938391064) (lf 23533014671) (lf 23533014671)) (node (lf 5984022775292528652) (lf 16520352677966) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 63298283) (lf 13494268229680) (lf 63298283) (lf 63298283))) (node (node (lf 4973805503337735172) (lf 31475228) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 47539877) (lf 14044563013660) (lf 47539877) (lf 47539877)) (node (lf 32401366729) (lf 16795915839526) (lf 32401366729) (lf 32401366729)) (lf 64349875)) (node (node (lf 25543128206) (lf 14594320926272) (lf 25543128206) (lf 25543128206)) (node (lf 96829) (lf 8456229068233768) (lf 96829) (lf 96829)) (node (lf 48715) (lf 8177086256685064) (lf 48715) (lf 48715)) (lf 198921))))) (node (node (node (node (node (lf 5639) (lf 198925) (lf 5639) (lf 5639)) (node (lf 17055261) (lf 26222837824) (lf 17055261) (lf 17055261)) (node (lf 11122667829094428) (lf 12392079583272) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 63003) (lf 6624438924614668) (lf 63003) (lf 63003))) (node (node (lf 22722974343) (lf 210235) (lf 22722974343) (lf 22722974343)) (node (lf 14105727497) (lf 6556682056919056) (lf 14105727497) (lf 14105727497)) (node (lf 28642216581) (lf 7050093003833398) (lf 28642216581) (lf 28642216581)) (node (lf 62245541) (lf 8174203796737060) (lf 62245541) (lf 62245541))) (node (node (lf 27824824975) (lf 205711) (lf 27824824975) (lf 27824824975)) (node (lf 25681546895) (lf 7261195211407384) (lf 25681546895) (lf 25681546895)) (node (lf 31863445189) (lf 16521160089684) (lf 31863445189) (lf 31863445189)) (node (lf 63298277) (lf 16792815695920) (lf 63298277) (lf 63298277))) (node (node (lf 28635900563) (lf 12391424747550) (lf 28635900563) (lf 28635900563)) (node (lf 49638037) (lf 25801293852) (lf 49638037) (lf 49638037)) (node (lf 32401365649) (lf 14526160865322) (lf 32401365649) (lf 32401365649)) (lf 15733664309))) (node (node (node (lf 99979) (lf 211229) (lf 99979) (lf 99979)) (node (lf 25461273) (lf 31506467) (lf 25461273) (lf 25461273)) (node (lf 8471211551) (lf 13766469128232) (lf 8471211551) (lf 8471211551)) (node (lf 58043085) (lf 6274244736994318) (lf 58043085) (lf 58043085))) (node (node (lf 7048439728771716) (lf 209223) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10492234943714850) (lf 7261743893483536) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8106588688450694) (lf 7472306008916026) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770887) (lf 8316453114640420) (lf 62770887) (lf 62770887))) (node (node (lf 4464137) (lf 211867) (lf 4464137) (lf 4464137)) (node (lf 15183667753) (lf 13765120637980) (lf 15183667753) (lf 15183667753)) (node (lf 8318658068973708) (lf 14525079255052) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 63299303) (lf 8177093236006972) (lf 63299303) (lf 63299303))) (node (node (lf 14433815) (lf 12804414010408) (lf 14433815) (lf 14433815)) (node (lf 50163367) (lf 28485658652) (lf 50163367) (lf 50163367)) (node (lf 6128983214411523140) (lf 16246165788732) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 126707))) (node (node (node (lf 43324037) (lf 207141) (lf 43324037) (lf 43324037)) (node (lf 5263726380768838660) (lf 12388846811152) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50165407) (lf 7472304398303278) (lf 50165407) (lf 50165407)) (node (lf 118501) (lf 5851895635134484) (lf 118501) (lf 118501))) (node (node (lf 10342373899) (lf 211285) (lf 10342373899) (lf 10342373899)) (node (lf 62225061) (lf 14588952197144) (lf 62225061) (lf 62225061)) (node (lf 28104297097) (lf 7473131447949376) (lf 28104297097) (lf 28104297097)) (node (lf 32407670441) (lf 6909078489036838) (lf 32407670441) (lf 32407670441))) (node (node (lf 19499129481) (lf 13421544225816) (lf 19499129481) (lf 19499129481)) (node (lf 5516420955041973266) (lf 12530312829980) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 16383071587470) (lf 14522665423892) (lf 16383071587470) (lf 16383071587470)) (lf 29679209)) (node (node (lf 56963733) (lf 24184383523) (lf 56963733) (lf 56963733)) (node (lf 47534745) (lf 8456777481874462) (lf 47534745) (lf 47534745)) (node (lf 6165082517612825622) (lf 6273006981097480) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 61978812))) (node (node (node (lf 43848327) (lf 203057) (lf 43848327) (lf 43848327)) (node (lf 23532490375) (lf 7469963909544976) (lf 23532490375) (lf 23532490375)) (node (lf 38467) (lf 7472305203609652) (lf 38467) (lf 38467)) (node (lf 28627557) (lf 6626913899537428) (lf 28627557) (lf 28627557))) (node (node (lf 6316368399) (lf 200035) (lf 6316368399) (lf 6316368399)) (node (lf 14914708015) (lf 6345164579691544) (lf 14914708015) (lf 14914708015)) (node (lf 61709003) (lf 8458432386473032) (lf 61709003) (lf 61709003)) (node (lf 62773995) (lf 8316453919946794) (lf 62773995) (lf 62773995))) (node (node (lf 47003283) (lf 26221245468) (lf 47003283) (lf 47003283)) (node (lf 15717393957) (lf 24190674972) (lf 15717393957) (lf 15717393957)) (node (lf 13040392721) (lf 16246159497252) (lf 13040392721) (lf 13040392721)) (lf 32409246417)) (node (node (lf 16005653) (lf 24989692963) (lf 16005653) (lf 16005653)) (node (lf 5660817894048293914) (lf 14040004859934) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31769177) (lf 14311925768200) (lf 31769177) (lf 31769177)) (lf 199939)))) (node (node (node (node (lf 4650039322884967428) (lf 206093) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25443865) (lf 26222850112) (lf 25443865) (lf 25443865)) (node (lf 50690747) (lf 12529524829224) (lf 50690747) (lf 50690747)) (node (lf 113307) (lf 12250870472716) (lf 113307) (lf 113307))) (node (node (lf 22720877189) (lf 199997) (lf 22720877189) (lf 22720877189)) (node (lf 44387977) (lf 6767925729979408) (lf 44387977) (lf 44387977)) (node (lf 8036632260609156) (lf 13218592358454) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8601235784829092) (lf 12941289087012) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27829026447) (lf 202101) (lf 27829026447) (lf 27829026447)) (node (lf 13080233331854) (lf 13214572118040) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105345677) (lf 14519709476872) (lf 28105345677) (lf 28105345677)) (node (lf 63298253) (lf 16386402865200) (lf 63298253) (lf 63298253))) (node (node (lf 28635900549) (lf 13425303909406) (lf 28635900549) (lf 28635900549)) (node (lf 64318101) (lf 16519547359260) (lf 64318101) (lf 64318101)) (node (lf 16520780028048) (lf 16383600024618) (lf 16520780028048) (lf 16520780028048)) (lf 15729994293))) (node (node (node (lf 68101) (lf 220445) (lf 68101) (lf 68101)) (node (lf 20003) (lf 32255045744) (lf 20003) (lf 20003)) (node (lf 50691771) (lf 14591102855208) (lf 50691771) (lf 50691771)) (node (lf 48719) (lf 12251138908174) (lf 48719) (lf 48719))) (node (node (lf 11279883) (lf 216393) (lf 11279883) (lf 11279883)) (node (lf 45962891) (lf 8458424870280208) (lf 45962891) (lf 45962891)) (node (lf 14112034313) (lf 13768885047354) (lf 14112034313) (lf 14112034313)) (node (lf 119401) (lf 8600951750447140) (lf 119401) (lf 119401))) (node (node (lf 21242383) (lf 13421542128656) (lf 21242383) (lf 21242383)) (node (lf 10703752285147152) (lf 21231582236) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 6020685853485732878) (lf 14522663851022) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409231023) (lf 8319479992864828) (lf 32409231023) (lf 32409231023))) (node (node (lf 40185479) (lf 16515265781800) (lf 40185479) (lf 40185479)) (node (lf 64843431) (lf 6766965536346142) (lf 64843431) (lf 64843431)) (node (lf 32940337813) (lf 16795922131006) (lf 32940337813) (lf 32940337813)) (lf 64868023))) (node (node (node (lf 51714693) (lf 202023) (lf 51714693) (lf 51714693)) (node (lf 60117669) (lf 13763241588752) (lf 60117669) (lf 60117669)) (node (lf 6768549873409182) (lf 14042152343598) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 117411) (lf 8174064210298900) (lf 117411) (lf 117411))) (node (node (lf 9434636550935556) (lf 218453) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 31724754084) (lf 5921852599843864) (lf 31724754084) (lf 31724754084)) (node (lf 29180138121) (lf 7473268886903872) (lf 29180138121) (lf 29180138121)) (node (lf 31332864681) (lf 8386822127777830) (lf 31332864681) (lf 31332864681))) (node (node (lf 19498866824) (lf 13216056901656) (lf 19498866824) (lf 19498866824)) (node (lf 32664021683) (lf 14179586563100) (lf 32664021683) (lf 32664021683)) (node (lf 15187877453) (lf 14525349788692) (lf 15187877453) (lf 15187877453)) (lf 15195742769)) (node (node (lf 8141339) (lf 16516876394548) (lf 8141339) (lf 8141339)) (node (lf 24474898584) (lf 12803054269470) (lf 24474898584) (lf 24474898584)) (node (lf 111255) (lf 11288260397064) (lf 111255) (lf 111255)) (lf 126142))) (node (node (node (lf 43855495) (lf 202035) (lf 43855495) (lf 43855495)) (node (lf 8104935117636742) (lf 6766963657297936) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 100933) (lf 13768079740980) (lf 100933) (lf 100933)) (node (lf 30726757) (lf 7331288541329428) (lf 30726757) (lf 30726757))) (node (node (lf 10611334667) (lf 199017) (lf 10611334667) (lf 10611334667)) (node (lf 14910510631) (lf 6556683130660888) (lf 14910510631) (lf 14910510631)) (node (lf 8247326714725514) (lf 16519549476936) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772907) (lf 13080607614000) (lf 62772907) (lf 62772907))) (node (node (lf 11422411283) (lf 26222821404) (lf 11422411283) (lf 11422411283)) (node (lf 15719492117) (lf 16517131430940) (lf 15719492117) (lf 15719492117)) (node (lf 15187874321) (lf 14523743888422) (lf 15187874321) (lf 15187874321)) (lf 16593399697616)) (node (node (lf 81439) (lf 16517681700922) (lf 81439) (lf 81439)) (node (lf 25416263323) (lf 14589766969374) (lf 25416263323) (lf 25416263323)) (node (lf 56994505) (lf 6909074462504968) (lf 56994505) (lf 56994505)) (lf 204035)))) (node (node (node (node (lf 83589) (lf 220435) (lf 83589) (lf 83589)) (node (lf 7614993) (lf 27431583820) (lf 7614993) (lf 7614993)) (node (lf 99005) (lf 12804402738216) (lf 99005) (lf 99005)) (node (lf 29583053978) (lf 7331287467587596) (lf 29583053978) (lf 29583053978))) (node (node (lf 27017945737) (lf 209815) (lf 27017945737) (lf 27017945737)) (node (lf 61166245) (lf 7050087903559696) (lf 61166245) (lf 61166245)) (node (lf 27038279) (lf 14043226085430) (lf 27038279) (lf 27038279)) (node (lf 27577927) (lf 16789594464292) (lf 27577927) (lf 27577927))) (node (node (lf 7259959083474570) (lf 211321) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16380782791822) (lf 16513104920600) (lf 16380782791822) (lf 16380782791822)) (node (lf 29715958413) (lf 14523736024072) (lf 29715958413) (lf 29715958413)) (node (lf 122479) (lf 8316454993688626) (lf 122479) (lf 122479))) (node (node (lf 7471476828873860) (lf 14594742986782) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 93751) (lf 27405621276) (lf 93751) (lf 93751)) (node (lf 43603) (lf 14525357653042) (lf 43603) (lf 43603)) (lf 64349877))) (node (node (node (lf 5511685) (lf 217375) (lf 5511685) (lf 5511685)) (node (lf 85667) (lf 5921439209238544) (lf 85667) (lf 85667)) (node (lf 25954180767) (lf 6556686083450926) (lf 25954180767) (lf 25954180767)) (node (lf 54885) (lf 7330600541250574) (lf 54885) (lf 54885))) (node (node (lf 53287563) (lf 216397) (lf 53287563) (lf 53287563)) (node (lf 8245948290253962) (lf 16512033284112) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14114132489) (lf 14593518774330) (lf 14114132489) (lf 14114132489)) (node (lf 16270021161) (lf 6907841538446374) (lf 16270021161) (lf 16270021161))) (node (node (lf 10876099081) (lf 13216054804496) (lf 10876099081) (lf 10876099081)) (node (lf 91699) (lf 12392068042780) (lf 91699) (lf 91699)) (node (lf 32132931271) (lf 14526153525262) (lf 32132931271) (lf 32132931271)) (node (lf 62770863) (lf 8177094309748804) (lf 62770863) (lf 62770863))) (node (node (lf 48053911) (lf 13424502794286) (lf 48053911) (lf 48053911)) (node (lf 50687669) (lf 11978420542494) (lf 50687669) (lf 50687669)) (node (lf 8600134121530516) (lf 5005819820644360) (lf 8600134121530516) (lf 8600134121530516)) (lf 32298555))) (node (node (node (lf 6907426824589445) (lf 199979) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 60115589) (lf 19352533008) (lf 60115589) (lf 60115589)) (node (lf 33343) (lf 16516059815982) (lf 33343) (lf 33343)) (node (lf 118435) (lf 6626364143719444) (lf 118435) (lf 118435))) (node (node (lf 27552717451) (lf 214359) (lf 27552717451) (lf 27552717451)) (node (lf 89647) (lf 6766277536267288) (lf 89647) (lf 89647)) (node (lf 7614145052117128) (lf 14594324080704) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8460291869348008) (lf 8600952018882598) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27955370120) (lf 21918923804) (lf 27955370120) (lf 27955370120)) (node (lf 8527149196461202) (lf 12531118139420) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 10892382737) (lf 16795911120916) (lf 10892382737) (lf 10892382737)) (lf 29678161)) (node (node (lf 41760395) (lf 13426115510326) (lf 41760395) (lf 41760395)) (node (lf 8471737907) (lf 7190827272011806) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 11425699351560) (lf 126663) (lf 126663)) (lf 31777377))) (node (node (node (lf 4757210232804084740) (lf 214325) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5513169417) (lf 8455813530144784) (lf 5513169417) (lf 5513169417)) (node (lf 5840188786643076100) (lf 14180396604468) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 8175850916707348) (lf 30722597) (lf 30722597))) (node (node (lf 4865508142411944966) (lf 209257) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14910508559) (lf 7471476811786264) (lf 14910508559) (lf 14910508559)) (node (lf 14651005453) (lf 27411923020) (lf 14651005453) (lf 14651005453)) (node (lf 25028950545508) (lf 16379155080240) (lf 25028950545508) (lf 25028950545508))) (node (node (lf 7121152517) (lf 42778652) (lf 7121152517) (lf 7121152517)) (node (lf 10844766129644564) (lf 16517668303900) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 28105874121) (lf 14527770435622) (lf 28105874121) (lf 28105874121)) (lf 124531)) (node (node (lf 25677346447) (lf 14182435036224) (lf 25677346447) (lf 25677346447)) (node (lf 13081982624922) (lf 6345166727175208) (lf 13081982624922) (lf 13081982624922)) (node (lf 48733) (lf 8386818101245960) (lf 48733) (lf 48733)) (lf 208131)))) (node (node (node (node (lf 83591) (lf 206101) (lf 83591) (lf 83591)) (node (lf 25442833) (lf 28479367235) (lf 25442833) (lf 25442833)) (node (lf 8740697647) (lf 7472303592996904) (lf 8740697647) (lf 8740697647)) (node (lf 25475613) (lf 8597924872222732) (lf 25475613) (lf 25475613))) (node (node (lf 7047339141565572) (lf 204101) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 87595) (lf 13213492084752) (lf 87595) (lf 87595)) (node (lf 60658375) (lf 24459132982) (lf 60658375) (lf 60658375)) (node (lf 64869095) (lf 6697971986495524) (lf 64869095) (lf 64869095))) (node (node (lf 2285640201) (lf 221561) (lf 2285640201) (lf 2285640201)) (node (lf 8737021457) (lf 12390725860380) (lf 8737021457) (lf 8737021457)) (node (lf 7754883078391948) (lf 14519710525452) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 12885191691901998) (lf 7331843665856572) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 8139287) (lf 16518888349726) (lf 8139287) (lf 8139287)) (node (lf 10915272581735446) (lf 16520352668700) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 124627) (lf 14525360274492) (lf 124627) (lf 124627)) (lf 16868812368052))) (node (node (node (lf 18098693) (lf 198949) (lf 18098693) (lf 18098693)) (node (lf 7124306437) (lf 8454714018508816) (lf 7124306437) (lf 7124306437)) (node (lf 25684700831) (lf 8456779629358126) (lf 25684700831) (lf 25684700831)) (node (lf 52803) (lf 7331287736023054) (lf 52803) (lf 52803))) (node (node (lf 44906123) (lf 216399) (lf 44906123) (lf 44906123)) (node (lf 49632909) (lf 12389920552984) (lf 49632909) (lf 49632909)) (node (lf 31327621831) (lf 13769690353728) (lf 31327621831) (lf 31327621831)) (node (lf 6489131342348980264) (lf 15965226033190) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 12853769) (lf 26210254864) (lf 12853769) (lf 12853769)) (node (lf 15450533427) (lf 22573764636) (lf 15450533427) (lf 15450533427)) (node (lf 16383207118022) (lf 16383592684558) (lf 16383207118022) (lf 16383207118022)) (node (lf 15195757161) (lf 8600957656027216) (lf 15195757161) (lf 15195757161))) (node (node (lf 9857674860046344) (lf 16516071088174) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50687641) (lf 8456640042919966) (lf 50687641) (lf 50687641)) (node (lf 45591) (lf 9776431897608) (lf 45591) (lf 45591)) (lf 62241469))) (node (node (node (lf 18616839) (lf 208171) (lf 18616839) (lf 18616839)) (node (lf 13838868007) (lf 6344063994313744) (lf 13838868007) (lf 13838868007)) (node (lf 33329) (lf 8457055312573492) (lf 33329) (lf 33329)) (node (lf 124579) (lf 14313536380948) (lf 124579) (lf 124579))) (node (node (lf 53813901) (lf 212315) (lf 53813901) (lf 53813901)) (node (lf 14911036971) (lf 10878109891608) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701662856) (lf 25801310272) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 120427) (lf 6697972791801898) (lf 120427) (lf 120427))) (node (node (lf 40708755) (lf 24201947164) (lf 40708755) (lf 40708755)) (node (lf 8201201189) (lf 14042952394780) (lf 8201201189) (lf 8201201189)) (node (lf 13040392777) (lf 14525085546532) (lf 13040392777) (lf 13040392777)) (lf 29676081)) (node (node (lf 12803069781130) (lf 26220216374) (lf 12803069781130) (lf 12803069781130)) (node (lf 8471209515) (lf 8457464676646942) (lf 8471209515) (lf 8471209515)) (node (lf 25473621) (lf 6626362533106696) (lf 25473621) (lf 25473621)) (lf 51571114048))) (node (node (node (lf 4758337233298133508) (lf 213303) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14103629321) (lf 7259957187075088) (lf 14103629321) (lf 14103629321)) (node (lf 27567426181) (lf 16516865122356) (lf 27567426181) (lf 27567426181)) (node (lf 61196997) (lf 11429457447972) (lf 61196997) (lf 61196997))) (node (node (lf 21378702983) (lf 207213) (lf 21378702983) (lf 21378702983)) (node (lf 32123999911) (lf 12527371054104) (lf 32123999911) (lf 32123999911)) (node (lf 5984585725245949964) (lf 27680358478) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 63298283) (lf 14318905096240) (lf 63298283) (lf 63298283))) (node (node (lf 4974933053048890372) (lf 42790940) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 64318131) (lf 14182002491420) (lf 64318131) (lf 64318131)) (node (lf 28105872017) (lf 28364529706) (lf 28105872017) (lf 28105872017)) (lf 64874163)) (node (node (lf 25543126158) (lf 14594751899712) (lf 25543126158) (lf 25543126158)) (node (lf 8740173365) (lf 11979769011240) (lf 8740173365) (lf 8740173365)) (node (lf 42571) (lf 8317823746088968) (lf 42571) (lf 42571)) (lf 200969))))) (node (node (node (node (node (lf 9735) (lf 199949) (lf 9735) (lf 9735)) (node (lf 25443869) (lf 16518487007296) (lf 25443869) (lf 25443869)) (node (lf 21723960603676) (lf 8456641385097256) (lf 21723960603676) (lf 21723960603676)) (node (lf 6237280849675981850) (lf 6273007517968396) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 27017941639) (lf 212283) (lf 27017941639) (lf 27017941639)) (node (lf 44388005) (lf 6767788291024912) (lf 44388005) (lf 44388005)) (node (lf 8036632798268098) (lf 7190830493237302) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342725) (lf 8596416264948772) (lf 64342725) (lf 64342725))) (node (node (lf 27829019279) (lf 209263) (lf 27829019279) (lf 27829019279)) (node (lf 32128196263) (lf 7472301445513240) (lf 32128196263) (lf 32128196263)) (node (lf 27567950477) (lf 32243769440) (lf 27567950477) (lf 27567950477)) (node (lf 63298277) (lf 15969252575280) (lf 63298277) (lf 63298277))) (node (node (lf 24333593221) (lf 13424498599966) (lf 24333593221) (lf 24333593221)) (node (lf 64322229) (lf 14045636759580) (lf 64322229) (lf 64322229)) (node (lf 32401363601) (lf 14527771484202) (lf 32401363601) (lf 32401363601)) (lf 16271067733))) (node (node (node (lf 83603) (lf 212253) (lf 83603) (lf 83603)) (node (lf 25461265) (lf 42791008) (lf 25461265) (lf 25461265)) (node (lf 8470158879) (lf 7473128226723880) (lf 8470158879) (lf 8470158879)) (node (lf 113365) (lf 6626088460504078) (lf 113365) (lf 113365))) (node (node (lf 71179) (lf 211273) (lf 71179) (lf 71179)) (node (lf 10492233332311050) (lf 8458012553416720) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 102985) (lf 13219129229370) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 8386821859342372) (lf 62770855) (lf 62770855))) (node (node (lf 6581132809) (lf 203137) (lf 6581132809) (lf 6581132809)) (node (lf 15183667729) (lf 14039999593500) (lf 15183667729) (lf 15183667729)) (node (lf 14919441935) (lf 14519711049742) (lf 14919441935) (lf 14919441935)) (node (lf 32409243311) (lf 8317830725410876) (lf 32409243311) (lf 32409243311))) (node (node (lf 14429703) (lf 13426111840296) (lf 14429703) (lf 14429703)) (node (lf 50163351) (lf 32241664028) (lf 50163351) (lf 50163351)) (node (lf 6128138514200037396) (lf 16383604743228) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64874167))) (node (node (node (lf 51712645) (lf 208165) (lf 51712645) (lf 51712645)) (node (lf 10280715586651140) (lf 12526286288912) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 50163375) (lf 13217518616622) (lf 50163375) (lf 50163375)) (node (lf 120549) (lf 11289871009812) (lf 120549) (lf 120549))) (node (node (lf 10342375949) (lf 212309) (lf 10342375949) (lf 10342375949)) (node (lf 62212749) (lf 20426274840) (lf 62212749) (lf 62212749)) (node (lf 31329718981) (lf 14044568262720) (lf 31329718981) (lf 31329718981)) (node (lf 31333388969) (lf 7331290957248550) (lf 31333388969) (lf 31333388969))) (node (node (lf 28089589389) (lf 13423691717656) (lf 28089589389) (lf 28089589389)) (node (lf 25146780339) (lf 12805191785500) (lf 25146780339) (lf 25146780339)) (node (lf 107089) (lf 28358762516) (lf 107089) (lf 107089)) (lf 15195755057)) (node (node (lf 56963721) (lf 24201969716) (lf 56963721) (lf 56963721)) (node (lf 50680473) (lf 12528182651934) (lf 50680473) (lf 50680473)) (node (lf 111315) (lf 6624850704607240) (lf 111315) (lf 111315)) (lf 32811104444))) (node (node (node (lf 39657095) (lf 204081) (lf 39657095) (lf 39657095)) (node (lf 6415535501558918) (lf 10877029858320) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 101059) (lf 13218323922996) (lf 101059) (lf 101059)) (node (lf 30724709) (lf 6697282644239380) (lf 30724709) (lf 30724709))) (node (node (lf 10611335695) (lf 202083) (lf 10611335695) (lf 10611335695)) (node (lf 14911036943) (lf 11977615236120) (lf 14911036943) (lf 14911036943)) (node (lf 53843595) (lf 14595397822536) (lf 53843595) (lf 53843595)) (node (lf 62248651) (lf 8386822664648746) (lf 62248651) (lf 62248651))) (node (node (lf 7400970914441363) (lf 25786598940) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393941) (lf 12806265531420) (lf 15717393941) (lf 15717393941)) (node (lf 15187876369) (lf 16383598451748) (lf 15187876369) (lf 15187876369)) (lf 32409244369)) (node (node (lf 16005645) (lf 25007276090) (lf 16005645) (lf 16005645)) (node (lf 5660817894048289818) (lf 14177443814430) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 25473561) (lf 15961199501320) (lf 25473561) (lf 25473561)) (lf 201607)))) (node (node (node (node (lf 69253) (lf 208141) (lf 69253) (lf 69253)) (node (lf 17055249) (lf 26886324296) (lf 17055249) (lf 17055249)) (node (lf 49641141) (lf 7049678807921704) (lf 49641141) (lf 49641141)) (node (lf 108235) (lf 12938067861516) (lf 108235) (lf 108235))) (node (node (lf 27015844485) (lf 203069) (lf 27015844485) (lf 27015844485)) (node (lf 61166247) (lf 12526297312272) (lf 61166247) (lf 61166247)) (node (lf 8036632797480068) (lf 8457467897872438) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118375) (lf 14315683864612) (lf 118375) (lf 118375))) (node (node (lf 6132957785691270) (lf 205173) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16380782793894) (lf 7473126079240216) (lf 16380782793894) (lf 16380782793894)) (node (lf 29717011085) (lf 14521856968712) (lf 29717011085) (lf 29717011085)) (node (lf 62245581) (lf 16798721298480) (lf 62245581) (lf 62245581))) (node (node (lf 12389946041476) (lf 13216058474526) (lf 12389946041476) (lf 12389946041476)) (node (lf 32932981413) (lf 26875039772) (lf 32932981413) (lf 32932981413)) (node (lf 16520780026000) (lf 16795916888106) (lf 16520780026000) (lf 16520780026000)) (lf 13096848487663668))) (node (node (node (lf 3412485) (lf 210207) (lf 3412485) (lf 3412485)) (node (lf 22051) (lf 32263434352) (lf 22051) (lf 22051)) (node (lf 25954184879) (lf 16515252404264) (lf 25954184879) (lf 25954184879)) (node (lf 48671) (lf 12938336296974) (lf 48671) (lf 48671))) (node (node (lf 37558923) (lf 211277) (lf 37558923) (lf 37558923)) (node (lf 61693611) (lf 14587881629712) (lf 61693611) (lf 61693611)) (node (lf 14114132549) (lf 8458018190561338) (lf 14114132549) (lf 14114132549)) (node (lf 16270021221) (lf 8390120394250276) (lf 16270021221) (lf 16270021221))) (node (node (lf 10884489743) (lf 13422884311056) (lf 10884489743) (lf 10884489743)) (node (lf 10703754299202576) (lf 16513910193180) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 6020685853485730830) (lf 14523737596942) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62772943) (lf 8389848737566780) (lf 62772943) (lf 62772943))) (node (node (lf 48050839) (lf 22591369256) (lf 48050839) (lf 48050839)) (node (lf 25683650215) (lf 11566103679006) (lf 25683650215) (lf 25683650215)) (node (lf 32939281045) (lf 15970863195728) (lf 32939281045) (lf 32939281045)) (lf 31779433))) (node (node (node (lf 43330181) (lf 207143) (lf 43330181) (lf 43330181)) (node (lf 24337795717) (lf 14038120544272) (lf 24337795717) (lf 24337795717)) (node (lf 98881) (lf 14591908161582) (lf 98881) (lf 98881)) (node (lf 120551) (lf 8596276678510612) (lf 120551) (lf 120551))) (node (node (lf 9434638161548292) (lf 221525) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 31720032396) (lf 6344065068055576) (lf 31720032396) (lf 31720032396)) (node (lf 31327621769) (lf 14182007217216) (lf 31327621769) (lf 31327621769)) (node (lf 32407655081) (lf 8597928361883686) (lf 32407655081) (lf 32407655081))) (node (node (lf 14313150027912) (lf 13426107645976) (lf 14313150027912) (lf 14313150027912)) (node (lf 32662972051) (lf 23379074076) (lf 32662972051) (lf 32662972051)) (node (lf 10892384785) (lf 13076589739028) (lf 10892384785) (lf 10892384785)) (lf 29678185)) (node (node (lf 15481371) (lf 16516863002164) (lf 15481371) (lf 15481371)) (node (lf 25817600152) (lf 8457052359783454) (lf 25817600152) (lf 25817600152)) (node (lf 108231) (lf 6625950216243208) (lf 108231) (lf 108231)) (lf 122046))) (node (node (node (lf 52252295) (lf 207155) (lf 52252295) (lf 52252295)) (node (lf 8104935922943110) (lf 7189176125509648) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 11428729413) (lf 8458017385254964) (lf 11428729413) (lf 11428729413)) (node (lf 28625477) (lf 8175713477752852) (lf 28625477) (lf 28625477))) (node (node (lf 6316367367) (lf 201065) (lf 6316367367) (lf 6316367367)) (node (lf 14914706987) (lf 7049264343574552) (lf 14914706987) (lf 14914706987)) (node (lf 105037) (lf 8458432923343948) (lf 105037) (lf 105037)) (node (lf 61707947) (lf 13492926047280) (lf 61707947) (lf 61707947))) (node (node (lf 7121154581) (lf 26894700572) (lf 7121154581) (lf 7121154581)) (node (lf 15717386773) (lf 24459111452) (lf 15717386773) (lf 15717386773)) (node (lf 6056784125626454032) (lf 14525086070822) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 32408983760)) (node (node (lf 8138255) (lf 26221277242) (lf 8138255) (lf 8138255)) (node (lf 25684698795) (lf 16513910226974) (lf 25684698795) (lf 25684698795)) (node (lf 56994457) (lf 7331286930716680) (lf 56994457) (lf 56994457)) (lf 205711)))) (node (node (node (node (lf 99973) (lf 198933) (lf 99973) (lf 99973)) (node (lf 17054233) (lf 27691630670) (lf 17054233) (lf 17054233)) (node (lf 96949) (lf 7050091124785192) (lf 96949) (lf 96949)) (node (lf 113245) (lf 8175712404011020) (lf 113245) (lf 113245))) (node (node (lf 27022140041) (lf 222127) (lf 27022140041) (lf 27022140041)) (node (lf 31317117577) (lf 7190825392963600) (lf 31317117577) (lf 31317117577)) (node (lf 19172871) (lf 14180665039926) (lf 19172871) (lf 19172871)) (node (lf 27577895) (lf 6626916047021092) (lf 27577895) (lf 27577895))) (node (node (lf 7259959083474566) (lf 213369) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8737021481) (lf 20432601112) (lf 8737021481) (lf 8737021481)) (node (lf 31863442061) (lf 14525078206472) (lf 31863442061) (lf 31863442061)) (node (lf 15195741743) (lf 8597929972496434) (lf 15195741743) (lf 15195741743))) (node (node (lf 14592727393412) (lf 21918957598) (lf 14592727393412) (lf 14592727393412)) (node (lf 8470160935) (lf 16520084232220) (lf 8470160935) (lf 8470160935)) (node (lf 42515) (lf 15971285258290) (lf 42515) (lf 42515)) (lf 64342741))) (node (node (node (lf 9705989) (lf 218399) (lf 9705989) (lf 9705989)) (node (lf 87715) (lf 6343651677450256) (lf 87715) (lf 87715)) (node (lf 50691759) (lf 12392884889646) (lf 50691759) (lf 50691759)) (node (lf 58981) (lf 8315762967077902) (lf 58981) (lf 58981))) (node (node (lf 40705675) (lf 210255) (lf 40705675) (lf 40705675)) (node (lf 49632933) (lf 10878086297624) (lf 49632933) (lf 49632933)) (node (lf 5912387943877872708) (lf 16517668323386) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 15194165801) (lf 12941557522470) (lf 15194165801) (lf 15194165801))) (node (node (lf 12853773) (lf 13213484482576) (lf 12853773) (lf 12853773)) (node (lf 7933291059) (lf 12804386476060) (lf 7933291059) (lf 7933291059)) (node (lf 32132931215) (lf 14527764144142) (lf 32132931215) (lf 32132931215)) (node (lf 62758575) (lf 8600956045414468) (lf 62758575) (lf 62758575))) (node (node (lf 6414433838244998) (lf 13426113413166) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 48065193) (lf 8456227726056478) (lf 48065193) (lf 48065193)) (node (lf 8600133718083732) (lf 9638992943112) (lf 8600133718083732) (lf 8600133718083732)) (lf 64346845))) (node (node (node (lf 69127) (lf 203051) (lf 69127) (lf 69127)) (node (lf 8034428933981316) (lf 16512031143952) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17070641) (lf 12531129150516) (lf 17070641) (lf 17070641)) (node (lf 124651) (lf 12251944214548) (lf 124651) (lf 124651))) (node (node (lf 53811851) (lf 217431) (lf 53811851) (lf 53811851)) (node (lf 6589011495) (lf 7469964983286808) (lf 6589011495) (lf 6589011495)) (node (lf 8177095005538440) (lf 8458843629594688) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16042568028328) (lf 12254897004586) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 75283) (lf 26213891100) (lf 75283) (lf 75283)) (node (lf 8527424074368146) (lf 12805997094940) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 15192072783) (lf 14522132745252) (lf 15192072783) (lf 15192072783)) (lf 29678129)) (node (node (lf 49102491) (lf 24452820003) (lf 49102491) (lf 49102491)) (node (lf 8471737899) (lf 7261196016713758) (lf 8471737899) (lf 8471737899)) (node (lf 102039) (lf 6626087655197704) (lf 102039) (lf 102039)) (lf 31777345))) (node (node (node (lf 4758337232222555140) (lf 219445) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14103629349) (lf 11564230922256) (lf 14103629349) (lf 14103629349)) (node (lf 5840189336398889988) (lf 14592713467956) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 7331838297147412) (lf 26511909) (lf 26511909))) (node (node (lf 21378702987) (lf 199021) (lf 21378702987) (lf 21378702987)) (node (lf 5444222897855681550) (lf 12389932099608) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14649952781) (lf 16520086347852) (lf 14649952781) (lf 14649952781)) (node (lf 12814822679300172) (lf 16791473513520) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 11422415381) (lf 51167260) (lf 11422415381) (lf 11422415381)) (node (lf 10844766129637396) (lf 24995984412) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 32401366733) (lf 15971282112550) (lf 32401366733) (lf 32401366733)) (lf 30729779)) (node (node (lf 21381065870) (lf 14594320924707) (lf 21381065870) (lf 21381065870)) (node (lf 13081982620826) (lf 7189591663598632) (lf 13081982620826) (lf 13081982620826)) (node (lf 47691) (lf 7331424369671176) (lf 47691) (lf 47691)) (lf 209815)))) (node (node (node (node (lf 99975) (lf 211225) (lf 99975) (lf 99975)) (node (lf 25461277) (lf 28505325652) (lf 25461277) (lf 25461277)) (node (lf 8740697631) (lf 13216713310248) (lf 8740697631) (lf 8740697631)) (node (lf 24422989) (lf 6273007786403854) (lf 24422989) (lf 24422989))) (node (node (lf 7048438653193348) (lf 206149) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 7931188747) (lf 8457462797598736) (lf 7931188747) (lf 7931188747)) (node (lf 52792967) (lf 7050093540704314) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 6909078220601380) (lf 61198023) (lf 61198023))) (node (node (lf 4464141) (lf 199555) (lf 4464141) (lf 4464141)) (node (lf 15183667759) (lf 12528165338140) (lf 15183667759) (lf 15183667759)) (node (lf 8317833031813260) (lf 14521858017292) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12885191690853422) (lf 8176268602279996) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 6565383) (lf 26213937182) (lf 6565383) (lf 6565383)) (node (lf 10915272581729302) (lf 27680349212) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 108179) (lf 14526165583932) (lf 108179) (lf 108179)) (lf 126583))) (node (node (node (lf 18106885) (lf 199973) (lf 18106885) (lf 18106885)) (node (lf 10277415441155076) (lf 10877012555792) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 50165431) (lf 12530330135598) (lf 50165431) (lf 50165431)) (node (lf 58987) (lf 8175712672446478) (lf 58987) (lf 58987))) (node (node (lf 53302923) (lf 221519) (lf 53302923) (lf 53302923)) (node (lf 62225067) (lf 12527360030744) (lf 62225067) (lf 62225067)) (node (lf 28104298121) (lf 8458018995867712) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 6626916315456550) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 21242377) (lf 20410284056) (lf 21242377) (lf 21242377)) (node (lf 5514450355327091730) (lf 16515252375580) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 14321487285390) (lf 16795909548046) (lf 14321487285390) (lf 14321487285390)) (node (lf 29679213) (lf 8390129521055848) (lf 29679213) (lf 29679213))) (node (node (lf 40185493) (lf 23396675630) (lf 40185493) (lf 40185493)) (node (lf 48059033) (lf 12390743697438) (lf 48059033) (lf 48059033)) (node (lf 60999) (lf 6624438387743752) (lf 60999) (lf 60999)) (lf 64084188))) (node (node (node (lf 10231303) (lf 210223) (lf 10231303) (lf 10231303)) (node (lf 5299825684777029154) (lf 6414432739015696) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50691773) (lf 7050092735397940) (lf 50691773) (lf 50691773)) (node (lf 100003) (lf 15962810114068) (lf 100003) (lf 100003))) (node (node (lf 53811845) (lf 207763) (lf 53811845) (lf 53811845)) (node (lf 8468586023) (lf 11565298372632) (lf 8468586023) (lf 8468586023)) (node (lf 20748875) (lf 16518475735104) (lf 20748875) (lf 20748875)) (node (lf 29153899) (lf 6909079025907754) (lf 29153899) (lf 29153899))) (node (node (lf 47000211) (lf 26219669532) (lf 47000211) (lf 47000211)) (node (lf 8201201173) (lf 14592710305820) (lf 8201201173) (lf 8201201173)) (node (lf 15187876425) (lf 14525353983012) (lf 15187876425) (lf 15187876425)) (lf 15194169905)) (node (node (lf 16005659) (lf 16518894641206) (lf 16005659) (lf 16005659)) (node (lf 16524273195) (lf 13215377424414) (lf 16524273195) (lf 16524273195)) (node (lf 23374409) (lf 7330049980126216) (lf 23374409) (lf 23374409)) (lf 51569016896))) (node (node (node (lf 20573393543) (lf 214327) (lf 20573393543) (lf 20573393543)) (node (lf 6587435529) (lf 11976541494288) (lf 6587435529) (lf 6587435529)) (node (lf 30791799493) (lf 6768205708162102) (lf 30791799493) (lf 30791799493)) (node (lf 61196965) (lf 6274247689784356) (lf 61196965) (lf 61196965))) (node (node (lf 23526186631) (lf 209261) (lf 23526186631) (lf 23526186631)) (node (lf 25681548943) (lf 12802248963096) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113484) (lf 16520354783310) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248653) (lf 15968178829360) (lf 62248653) (lf 62248653))) (node (node (lf 4974933053049678340) (lf 31491612) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 25414690453) (lf 14594320924700) (lf 25414690453) (lf 25414690453)) (node (lf 32401366673) (lf 14523744937002) (lf 32401366673) (lf 32401366673)) (lf 16937804211378)) (node (node (lf 13078081645710) (lf 25795002403) (lf 13078081645710) (lf 13078081645710)) (node (lf 8740173341) (lf 6556685278144552) (lf 8740173341) (lf 8740173341)) (node (lf 63059) (lf 8388192490790920) (lf 63059) (lf 63059)) (lf 201993))))) (node (node (node (node (node (lf 34311) (lf 203021) (lf 34311) (lf 34311)) (node (lf 8139281) (lf 16518897262656) (lf 8139281) (lf 8139281)) (node (lf 21723557160988) (lf 12392085874728) (lf 21723557160988) (lf 21723557160988)) (node (lf 113363) (lf 6626088192068620) (lf 113363) (lf 113363))) (node (node (lf 27022135943) (lf 215355) (lf 27022135943) (lf 27022135943)) (node (lf 22726658697) (lf 12388858357776) (lf 22726658697) (lf 22726658697)) (node (lf 7473132551373956) (lf 7261199237939254) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342693) (lf 6626366291203108) (lf 64342693) (lf 64342693))) (node (node (lf 23529856651) (lf 218023) (lf 23529856651) (lf 23529856651)) (node (lf 32123997839) (lf 13214565826584) (lf 32123997839) (lf 32123997839)) (node (lf 31863445133) (lf 28364553770) (lf 31863445133) (lf 31863445133)) (node (lf 63298253) (lf 16795500060720) (lf 63298253) (lf 63298253))) (node (node (lf 28628560517) (lf 12528863702046) (lf 28628560517) (lf 28628560517)) (node (lf 47532693) (lf 14183076237340) (lf 47532693) (lf 47532693)) (node (lf 16520780028104) (lf 15971283161130) (lf 16520780028104) (lf 16520780028104)) (lf 16271067701))) (node (node (node (lf 99987) (lf 215325) (lf 99987) (lf 99987)) (node (lf 10139704829163536) (lf 31506499) (lf 10139704829163536) (lf 10139704829163536)) (node (lf 25954186935) (lf 14041347037224) (lf 25954186935) (lf 25954186935)) (node (lf 113357) (lf 6274519614903310) (lf 113357) (lf 113357))) (node (node (lf 3938827) (lf 213321) (lf 3938827) (lf 3938827)) (node (lf 10492234942923786) (lf 7262018771392528) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14112034373) (lf 8457468434743354) (lf 14112034373) (lf 14112034373)) (node (lf 64868007) (lf 8597928093448228) (lf 64868007) (lf 64868007))) (node (node (lf 10876100105) (lf 205185) (lf 10876100105) (lf 10876100105)) (node (lf 10700453750263824) (lf 14177439071260) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 6020685853485732934) (lf 14521858541582) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63299279) (lf 8388199470112828) (lf 63299279) (lf 63299279))) (node (node (lf 40185491) (lf 22591356968) (lf 40185491) (lf 40185491)) (node (lf 64847543) (lf 31506460) (lf 64847543) (lf 64847543)) (node (lf 6128983214411523092) (lf 16795921606716) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 126695))) (node (node (node (lf 39131781) (lf 197927) (lf 39131781) (lf 39131781)) (node (lf 47534757) (lf 12801165244432) (lf 47534757) (lf 47534757)) (node (lf 50163359) (lf 8457466824130606) (lf 50163359) (lf 50163359)) (node (lf 124645) (lf 6274108103346196) (lf 124645) (lf 124645))) (node (node (lf 10342373893) (lf 214357) (lf 10342373893) (lf 10342373893)) (node (lf 62225037) (lf 16513104885784) (lf 62225037) (lf 62225037)) (node (lf 31325522569) (lf 8458293873776704) (lf 31325522569) (lf 31325522569)) (node (lf 32407669449) (lf 8175715893671974) (lf 32407669449) (lf 32407669449))) (node (node (lf 28089589385) (lf 12391423174680) (lf 28089589385) (lf 28089589385)) (node (lf 32662973107) (lf 13217510218780) (lf 32662973107) (lf 32662973107)) (node (lf 10892384841) (lf 14523739169812) (lf 10892384841) (lf 10892384841)) (lf 29679185)) (node (node (lf 14863981684872) (lf 24184391220) (lf 14863981684872) (lf 14863981684872)) (node (lf 25817606312) (lf 6768202486936606) (lf 25817606312) (lf 25817606312)) (node (lf 111303) (lf 7328538151626760) (lf 111303) (lf 111303)) (lf 64872127))) (node (node (node (lf 43851399) (lf 208177) (lf 43851399) (lf 43851399)) (node (lf 8104935923207842) (lf 10877036149776) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 102083) (lf 8457467629436980) (lf 102083) (lf 102083)) (node (lf 27576901) (lf 8597238751192084) (lf 27576901) (lf 27576901))) (node (node (lf 10615529999) (lf 207203) (lf 10615529999) (lf 10615529999)) (node (lf 8468059687) (lf 8456226920750104) (lf 8468059687) (lf 8468059687)) (node (lf 61710027) (lf 16519547371592) (lf 61710027) (lf 61710027)) (node (lf 62248619) (lf 8597928898754602) (lf 62248619) (lf 62248619))) (node (node (lf 76309) (lf 25812566044) (lf 76309) (lf 76309)) (node (lf 8201194005) (lf 13218583964700) (lf 8201194005) (lf 8201194005)) (node (lf 15192072777) (lf 16795915315236) (lf 15192072777) (lf 15192072777)) (lf 32408720081)) (node (node (lf 8194894349) (lf 24989697594) (lf 8194894349) (lf 8194894349)) (node (lf 25685227187) (lf 14589760677918) (lf 25685227187) (lf 25685227187)) (node (lf 31765065) (lf 7330599735944200) (lf 31765065) (lf 31765065)) (lf 201987)))) (node (node (node (node (lf 71301) (lf 197903) (lf 71301) (lf 71301)) (node (lf 25443857) (lf 26894712904) (lf 25443857) (lf 25443857)) (node (lf 49641141) (lf 12804396446760) (lf 49641141) (lf 49641141)) (node (lf 108187) (lf 14312462639116) (lf 108187) (lf 108187))) (node (node (lf 27022135941) (lf 205117) (lf 27022135941) (lf 27022135941)) (node (lf 31317118601) (lf 6768200607888400) (lf 31317118601) (lf 31317118601)) (node (lf 101959) (lf 13218598649910) (lf 101959) (lf 101959)) (node (lf 29151847) (lf 15964957597732) (lf 29151847) (lf 29151847))) (node (node (lf 7258857692533894) (lf 207221) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16378768215182) (lf 14588955371544) (lf 16378768215182) (lf 16378768215182)) (node (lf 31864494733) (lf 14522125405192) (lf 31864494733) (lf 31864494733)) (node (lf 121573) (lf 16386939738160) (lf 121573) (lf 121573))) (node (node (lf 14588969297028) (lf 13426109218846) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930876053) (lf 14183613110300) (lf 32930876053) (lf 32930876053)) (node (lf 16520779501712) (lf 28369254448) (lf 16520779501712) (lf 16520779501712)) (lf 13096641922902068))) (node (node (node (lf 9703941) (lf 213279) (lf 9703941) (lf 9703941)) (node (lf 26147) (lf 10464695169040) (lf 26147) (lf 26147)) (node (lf 25954184863) (lf 22580084776) (lf 25954184863) (lf 25954184863)) (node (lf 49745) (lf 15962004807694) (lf 49745) (lf 49745))) (node (node (lf 40704651) (lf 212301) (lf 40704651) (lf 40704651)) (node (lf 49108619) (lf 16512031178768) (lf 49108619) (lf 49108619)) (node (lf 10890807817) (lf 14043762956346) (lf 10890807817) (lf 10890807817)) (node (lf 16267921993) (lf 11704603792422) (lf 16267921993) (lf 16267921993))) (node (node (lf 4463113) (lf 13423689620496) (lf 4463113) (lf 4463113)) (node (lf 5480322201191731216) (lf 21237873692) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 6020685853350202382) (lf 14525079779342) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62772911) (lf 8390123615475772) (lf 62772911) (lf 62772911))) (node (node (lf 41758355) (lf 26216558632) (lf 41758355) (lf 41758355)) (node (lf 25683644055) (lf 8455815409192990) (lf 25683644055) (lf 25683644055)) (node (lf 8600134121530564) (lf 16798746208360) (lf 8600134121530564) (lf 8600134121530564)) (lf 13237654830239832))) (node (node (node (lf 51718789) (lf 208167) (lf 51718789) (lf 51718789)) (node (lf 47532677) (lf 14175560022032) (lf 47532677) (lf 47532677)) (node (lf 8740698673) (lf 16516057710638) (lf 8740698673) (lf 8740698673)) (node (lf 124647) (lf 6626089265810452) (lf 124647) (lf 124647))) (node (node (lf 9434638162336260) (lf 210263) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 31724754060) (lf 6414433812757528) (lf 31724754060) (lf 31724754060)) (node (lf 31329718921) (lf 8458431312731200) (lf 31329718921) (lf 31329718921)) (node (lf 16524007557320) (lf 8176265649489958) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 27955371148) (lf 26212352024) (lf 27955371148) (lf 27955371148)) (node (lf 6556824359486610) (lf 16516057685020) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 13040393801) (lf 15971277393940) (lf 13040393801) (lf 13040393801)) (lf 15195230801)) (node (node (lf 15482395) (lf 24201982004) (lf 15482395) (lf 15482395)) (node (lf 25817075864) (lf 12803060560926) (lf 25817075864) (lf 25817075864)) (node (lf 126675) (lf 7329637663262728) (lf 126675) (lf 126675)) (lf 64609470))) (node (node (node (lf 6977933276680327) (lf 211253) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 86569) (lf 7259544870211600) (lf 86569) (lf 86569)) (node (lf 13576213061) (lf 7473129837336628) (lf 13576213061) (lf 13576213061)) (node (lf 28625445) (lf 8597925945964564) (lf 28625445) (lf 28625445))) (node (node (lf 10611334663) (lf 202089) (lf 10611334663) (lf 10611334663)) (node (lf 14910510607) (lf 7190001832978456) (lf 14910510607) (lf 14910510607)) (node (lf 14651005509) (lf 14595934693452) (lf 14651005509) (lf 14651005509)) (node (lf 16386972554410) (lf 14317562913840) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 11416121877) (lf 27431573532) (lf 11416121877) (lf 11416121877)) (node (lf 10840916898629652) (lf 13219120837660) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 6056785156821782544) (lf 14525354507302) (lf 6056785156821782544) (lf 6056785156821782544)) (lf 32408981712)) (node (node (lf 16530959) (lf 13770118172736) (lf 16530959) (lf 16530959)) (node (lf 25684694683) (lf 21237907486) (lf 25684694683) (lf 25684694683)) (node (lf 56988313) (lf 8175711867140104) (lf 56988313) (lf 56988313)) (lf 206083)))) (node (node (node (node (lf 71303) (lf 202005) (lf 71303) (lf 71303)) (node (lf 25442841) (lf 27700019278) (lf 25442841) (lf 25442841)) (node (lf 97855) (lf 7190828614189096) (lf 97855) (lf 97855)) (node (lf 25475669) (lf 8316449893414924) (lf 25475669) (lf 25475669))) (node (node (lf 27022144137) (lf 198981) (lf 27022144137) (lf 27022144137)) (node (lf 61166217) (lf 7261194137665552) (lf 61166217) (lf 61166217)) (node (lf 5876288089845695494) (lf 14592981903414) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 29150759) (lf 8175028430464036) (lf 29150759) (lf 29150759))) (node (node (lf 7259959083209862) (lf 214393) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6589010449) (lf 11566088993820) (lf 6589010449) (lf 6589010449)) (node (lf 31867640461) (lf 14527762571272) (lf 31867640461) (lf 31867640461)) (node (lf 12885191691914286) (lf 8316593774820412) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 14592728181380) (lf 26213924894) (lf 14592728181380) (lf 14592728181380)) (node (lf 10911423350197270) (lf 27411912732) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 109267) (lf 16383602121778) (lf 109267) (lf 109267)) (lf 64342709))) (node (node (node (lf 18094597) (lf 220447) (lf 18094597) (lf 18094597)) (node (lf 91811) (lf 6765864145661968) (lf 91811) (lf 91811)) (node (lf 50691743) (lf 8456642190403630) (lf 50691743) (lf 50691743)) (node (lf 51779) (lf 6697969033705486) (lf 51779) (lf 51779))) (node (node (lf 44899979) (lf 213327) (lf 44899979) (lf 44899979)) (node (lf 44911245) (lf 11565283686424) (lf 44911245) (lf 44911245)) (node (lf 5912387943877871624) (lf 24996003898) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267907625) (lf 13078997000230) (lf 16267907625) (lf 16267907625))) (node (node (lf 21242381) (lf 13426105548816) (lf 21242381) (lf 21242381)) (node (lf 15449483827) (lf 13216704909340) (lf 15449483827) (lf 15449483827)) (node (lf 32132404879) (lf 15971275821070) (lf 32132404879) (lf 32132404879)) (node (lf 8460704723606702) (lf 8390124689217604) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 78361) (lf 23396663342) (lf 78361) (lf 78361)) (node (lf 48065177) (lf 6767790170073118) (lf 48065177) (lf 48065177)) (node (lf 48729) (lf 6624300948789256) (lf 48729) (lf 48729)) (lf 64346813))) (node (node (node (lf 3936775) (lf 204075) (lf 3936775) (lf 3936775)) (node (lf 7394316839) (lf 19358824464) (lf 7394316839) (lf 7394316839)) (node (lf 17070641) (lf 6768205439726644) (lf 17070641) (lf 17070641)) (node (lf 120515) (lf 12939141603348) (lf 120515) (lf 120515))) (node (node (lf 38083205) (lf 218455) (lf 38083205) (lf 38083205)) (node (lf 8468586027) (lf 10878103600152) (lf 8468586027) (lf 8468586027)) (node (lf 8177644761352328) (lf 14594330372160) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16524007542952) (lf 12942094393386) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 13380115) (lf 26216517660) (lf 13380115) (lf 13380115)) (node (lf 8527424342803602) (lf 13218315528220) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393745) (lf 14522669618212) (lf 13040393745) (lf 13040393745)) (lf 15195218481)) (node (node (lf 49100435) (lf 24470405174) (lf 49100435) (lf 49100435)) (node (lf 8202774059) (lf 7472302250819614) (lf 8202774059) (lf 8202774059)) (node (lf 126615) (lf 7329775102217224) (lf 126615) (lf 126615)) (lf 31769153))) (node (node (node (lf 4758337233296296964) (lf 220469) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6587436553) (lf 6345163505949712) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336935760900) (lf 16516863017012) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62247653) (lf 8177087867297812) (lf 62247653) (lf 62247653))) (node (node (lf 23526186635) (lf 200045) (lf 23526186635) (lf 23526186635)) (node (lf 25681548967) (lf 8456639237613592) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283113540) (lf 14596203128910) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 25028950542412) (lf 13081949796400) (lf 25028950542412) (lf 25028950542412))) (node (node (lf 11422411269) (lf 32263430172) (lf 11422411269) (lf 11422411269)) (node (lf 49638067) (lf 13769684058140) (lf 49638067) (lf 49638067)) (node (lf 28105874065) (lf 16246160021542) (lf 28105874065) (lf 28105874065)) (lf 64875251)) (node (node (lf 25543128214) (lf 14594341644352) (lf 25543128214) (lf 25543128214)) (node (lf 12944407090330) (lf 11979762719784) (lf 12944407090330) (lf 12944407090330)) (node (lf 63069) (lf 7331836686534664) (lf 63069) (lf 63069)) (lf 222127)))) (node (node (node (node (lf 75403) (lf 213273) (lf 75403) (lf 75403)) (node (lf 17052177) (lf 32255041632) (lf 17052177) (lf 17052177)) (node (lf 8740695599) (lf 8457466018824232) (lf 8740695599) (lf 8740695599)) (node (lf 24422941) (lf 6625951021549582) (lf 24422941) (lf 24422941))) (node (node (lf 7048439726935172) (lf 209221) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14376787499) (lf 13213498376208) (lf 14376787499) (lf 14376787499)) (node (lf 54365831) (lf 7190831030108218) (lf 54365831) (lf 54365831)) (node (lf 61197991) (lf 7331290688813092) (lf 61197991) (lf 61197991))) (node (node (lf 6581132813) (lf 201607) (lf 6581132813) (lf 6581132813)) (node (lf 15179472401) (lf 12803044293660) (lf 15179472401) (lf 15179472401)) (node (lf 8318658068976780) (lf 14522663326732) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 63299307) (lf 8317006091683900) (lf 63299307) (lf 63299307))) (node (node (lf 14430743) (lf 11979780283432) (lf 14430743) (lf 14430743)) (node (lf 50163379) (lf 28479367196) (lf 50163379) (lf 50163379)) (node (lf 109141) (lf 14527776202812) (lf 109141) (lf 109141)) (lf 31780407))) (node (node (node (lf 37032581) (lf 202021) (lf 37032581) (lf 37032581)) (node (lf 10280715587439138) (lf 11564209944592) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 25684696735) (lf 12805201753134) (lf 25684696735) (lf 25684696735)) (node (lf 54851) (lf 8316450161850382) (lf 54851) (lf 54851))) (node (node (lf 7118946179815563) (lf 203089) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62215821) (lf 12802238986264) (lf 62215821) (lf 62215821)) (node (lf 31325523593) (lf 13769696645184) (lf 31325523593) (lf 31325523593)) (node (lf 6489413298765205544) (lf 8175028698899494) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10884489737) (lf 20418672664) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310679586) (lf 22580056092) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16383207117966) (lf 14521860114452) (lf 16383207117966) (lf 16383207117966)) (lf 15195757137)) (node (node (lf 40185481) (lf 13218341486644) (lf 40185481) (lf 40185481)) (node (lf 50686633) (lf 6767927609027614) (lf 50686633) (lf 50686633)) (node (lf 36375) (lf 7328125834763272) (lf 36375) (lf 36375)) (lf 64084156))) (node (node (node (lf 37556871) (lf 198961) (lf 37556871) (lf 37556871)) (node (lf 5299825134215644166) (lf 6555170228419600) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 50691260) (lf 7190830224801844) (lf 50691260) (lf 50691260)) (node (lf 8530729332999330) (lf 16237689069588) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 14038137640068) (lf 220075) (lf 14038137640068) (lf 14038137640068)) (node (lf 6589009423) (lf 8455814603886616) (lf 6589009423) (lf 6589009423)) (node (lf 28088907) (lf 7262026287585352) (lf 28088907) (lf 28088907)) (node (lf 28628523) (lf 7331291494119466) (lf 28628523) (lf 28628523))) (node (node (lf 40709779) (lf 24470383644) (lf 40709779) (lf 40709779)) (node (lf 15719492147) (lf 24184383516) (lf 15719492147) (lf 15719492147)) (node (lf 10891858449) (lf 14526159292452) (lf 10891858449) (lf 10891858449)) (lf 29663793)) (node (node (lf 8194897421) (lf 13219146793018) (lf 8194897421) (lf 8194897421)) (node (lf 5658706694147429402) (lf 13765126950942) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 31765077) (lf 12250333601800) (lf 31765077) (lf 31765077)) (lf 197891))) (node (node (node (lf 22720877191) (lf 219447) (lf 22720877191) (lf 22720877191)) (node (lf 14105727525) (lf 8456225847008272) (lf 14105727525) (lf 14105727525)) (node (lf 28641168005) (lf 12806275494966) (lf 28641168005) (lf 28641168005)) (node (lf 64346853) (lf 6626091413294116) (lf 64346853) (lf 64346853))) (node (node (lf 27821153927) (lf 197999) (lf 27821153927) (lf 27821153927)) (node (lf 32128196267) (lf 7050088977301528) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283110412) (lf 16521157984340) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 121579) (lf 16243057784880) (lf 121579) (lf 121579))) (node (node (lf 24333593235) (lf 51179548) (lf 24333593235) (lf 24333593235)) (node (lf 32930883237) (lf 25795002396) (lf 32930883237) (lf 32930883237)) (node (lf 32401365705) (lf 14525087119402) (lf 32401365705) (lf 32401365705)) (lf 125557)) (node (node (lf 8141337) (lf 25812582464) (lf 8141337) (lf 8141337)) (node (lf 8202775069) (lf 7049266491058216) (lf 8202775069) (lf 8202775069)) (node (lf 42523) (lf 8599298724896776) (lf 42523) (lf 42523)) (lf 206089))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3facfea47e51d37ce855e1fd84de1e886b26f184627d882ba6e386d66ff8ef214285261a89bae6fc87261cf91d17d8df3a15787f613787a21ac9bc6118869e1c9850a149873e6eb9bf2474dbea34a8ea216e91d21945f5748e908d7cec4566eb850a1169bba15c97eb06697ea6ff455f1ac855e6f184627d58d0612a85861628572008809a6f69b726ee9b8e1b586ba0f39bfe6f38ef21a99f2a7ce9f2d7d5c6b21579f366fb88c21189bf60669bfe3359e8e5fa9bba7d584aa01580920269b726e3815227a954a7c3854d7d5c55e0669bfe5fa9bba7a39bf633586b27cd9bee6f184623238cfa6fc8ea27d59b721609bda1af86d66f39b8e7ae9e8647a9f2a3f090a27cb5f5705489ea550854d7cdc4620288d1212a5e8f0669bfe6fd8dbe6ee97eb6fd86b26f1846215a856e6f69b721af86d66f39b8e02682ba12a8c8e33e8d127a186aa6fc9bee28e87421cf855227a9bae5fa9be9066dbf61ac9bc61188d0e12a802200a805602480a20269b726fb8a3a6e389ea405819a36d8dba36f9bfa6ee856a6f686ba6f38ef27c086a632f87da154874234c9bea6eb9bf25fac4f216e97e9405dbf66f18e723a89e8e6fc8fe334c8da1066dbf633689ea2308d0e37a91f247d8fd23f8913240588ee2cf82ea06681526ee856a6f686ba2af9bcd157df561579bce1379bc614285266eb9bf234a84927cd856a15c856e6f69bf61ae86be3318ea26e39bfe7da9f6200388c231f84be6fb908e7b78fc27dbc9da47a8de97dacc7a19b84ba7d9d08e3f091ea3795f636f185266fc9bf63a89bda1429bae34a84de7d884ba4238fc27cc5f636f185266fc9bf63a88cc66f6850a6eb8d2a137872a6fa9f323f0908e4708c8236d9f5e12f80ba6df5f5f149846205b85fa43285657ccd0be7cc5f371499bf21429bae34a9f561579bce1379bba4459f2e19b90a63f2909212f800e7cd9bf633185457cdc50a6eb85266fc8d2a1379f566ee9f2e4298fca42484be00180024288fc26f185861629bda6dc90067cd826a0655f3744490be7cd8802062864d7d6ce727cc51d343184ba425cfd242545471518dbe42d8c823fa91d17d5c55e6f387d21428db17d4cdea7d2c9da27a9ede6fb47d31699bc61189f4a6fa850a1499bae17085be6fe9b7e375816e15987d2124856e6f686ba1af9b8e6ff8572432db726f69bf26f19bf62158ea222a9bf63b88f863139ede66389ea6fb5073432920641c5f4f23380d229c8d462515f4b6f185ba1429bad151cdbe151480b1cf9be9157c80a6e384de1ac9bc6118855e6ee850a14991166eb8db26fc87267cb8d2a7a190a242990aa3b98ef23f08fca3f49bfe42f90924728cca12f800e3208dbe6fd85866f68eb67ccc8aa1944dcb3728c257cadbba6f18db216b875a6fa51176ee84de7cc455f2029b8e0ae809a1ac846215791161a7455f15c9bf615a9bda0ae809a1379bc611887da1579bea2279f2a32c805202a850a1499bae6fc85ba34a8ea212f9f471949f43423923a42f5f2b0ae809a1ac84627a191171de8319202c4de1ac9bc67ca9bba15a857215b9bda6fd9b720f386d66ff850a1499bae6fc8ea27d087da6fa85ba22786524308fca44588097d0cef26f69bc611886a21cf87726fa889e5b75f2b14d9bc6142852636c9bf27ca9bf636f8cc63a885467cfd0a23f091ea7ae5f2b6f185861629bda6dc83ce7ca9f3b4288fc24449f3722b88097ccc50a1499bae36c9bf234a84ba4248fca4299f2f7ca85466dc8dbe1629bf57cac1521505f274249f2348f90a57c7c2ae19e5f1b0f3815220185427c391117c5c8ca0288d122445f1323280a2344891540dcfe240d5f0f48e90a1291c45e00280aa1a087261354a3b2918c1228e5f0b46e90157c1d22244c5f033bc86a97bfd1f2554d22241f554f3378072122554b401912e06682ea23b55473f491ca320554337a90a248e91e9416c45a02e85d212f4ad749190592b2cd023de422b2e1906248c91a5089c22600b82292afcef21bf8f352accab22af95422ae8a8e5554ab32ac95425528a965514ab32ac99c22a699c52accaca2ac99bd2afcad62af8aa6676554355395522a895417bec0b234a84bd7bdc17a3095ef337188d22838cbe39889d57bbc16e3738565455d20e4554db36eb9bc616a9bb936bcdb23218dad6e8c4f21389ba17bac5f67b9cdd639b5d6775985d216f9db1759dd7216c9d657b8c3a601449b724d893a13649ab26d8b8e26a5edf2328b5a342891935eccca3d68d797b6cdd23095ed74909189360d99a20098e535fcd823188d7d7b4c9ba27c5ecf24c8a817b2c78a5d85ec737585657b0c39a1ff87c57afcdda3095ebb36f8de57adc60e1365eb333c8d9d7abcdfa3868cbd7aacdfe3878cbd7a9c3aa0fb5ea320c9e9f19a87357a6cba62e4812e26b5e9719a87f61b94be70e381221e34b6f2c98b6e2f98b4d7a4cc5231599f57a3dbfa6fd8e826f15e8b05781663095e870ae86a57a0c4521205e7f02381bd756ccda33a9d59) (ReplayFast.packedGroup 6 0x123867a36c9bba11684de0669bc616085866dc9bf636f8ea2331854a4288fc242f91ea1958dea0629681432cd2a1499bf13efcfbe005504308f864d405c5c6194467b00484de6f1846214285266eb9bf21158d2a19e87a24059042375856a15b9bda6dc90ca15985fe1809bea6df889e02e823e12f908e48e90be19350cb15b90ca004850a6eb855605b9f1d410c0121239041432c48e004504300485266fc9bc66fe8e8a1429bae19e87a2405819a15a857215b9bda6fd9f323b59b724109bce1e99bea17e9b7e0a6823e544504306680121499bf26f18e8a4e68dba33187a21429bae1158462410889e63d9bea3b9873e1a8504300485266fc8cc613797e66f1467b19e9bce1bc904243285727cc50cb004867a6f386f241085266fc9bc66fe8e8a06685721548ed662d504319e9bce1bc80121429bae41090ca6df819a6f1856e1549b720a6823e54150cb15b9f1d410c6f2004850a6eb819a6f1846205b86027b1856e1f69b726fa85ba40ac2a609a94ed19ed0d24328012137850a6eb85266fc8d2a40a8fc2423904215c9f32375856e19e9f1d7ccdbc600485266fc9bf63a8850a6eb819a6fe8ed6170986d7c7db720669bc66df829a08f85be53b467b004852615c8ee219e5213488911919edbc600485266fc850a6eb90d243285726fd8ea215a856e124867a1ca9bea115819a4849f5e6ff8eea1a182aa3e28c4a0ca52136dc9bda6e383ce5b050cb004850a6eb845606687121c39bfe6e38eea0ab868540ad212004850a6eb867a1ca9bea1c990d21499bf211584de0669bc6124856a15c856e1239bda6fd9b723a88cc640a9b8e7cc90164329bfe3ba86863c782aa2cf832919ed0d200485266fc850a6eb8d2a11584de0669bc619f9f1e19e8c6a31e8eea6e3800a6ff809a130908e15c856e3f09bf66dc91ea3a89f51434c012137850a6eb85266fc8d2a4348fc247a91d66f1857215b9bf66dc8ea23318d762528dee27689ea7c59bed40ad11240a82ae0f380660bc88060db98db2268791410c45616984ba12f872a02e9bea17e9b7d288d22247c465f7d0865d281c8ca28a89191c6c8c23388b4223b455f2f58b65129ca222818c25004c71a6f684a66ff855e00880560249b720289bee02680126e34fdb48e90d1004cb4233883ce0669bc61188012204880e22787a26fa8fda48782ae6f386f21cf869d3f6c4623b98eea6f386f21cf86a5004cb42446911e3f48fda40b90120bd80127a34fef3fb9041157c71a129855e3df521f3c782f640d921d157d8da6e3871a6f684a66ff819a1188d0612a85721bc9bba1579bce11687ae3ba82ae1a19f2e7cad0d648890a963dcdba3478de632091ea48e91c1636c4621c39f3612a8cfa3419bf226a8ee26fd9bc63a8870e06698da6028d6e63d5f270f288057c0cd3e3685e8f09a81915fec8ca24657eb0368bb144dc8c223b8f1e44d921b48192195f9cde6194912f55091ed1c6c7021299bfe6f19f366fb8ce21c68cfa3419bf26fd8ea21609b7215a9bba15787d336f845a05489ea1f4471b1299bfe7cd9bee33888c211884aa15a858216180560269bba1579b726fd9b8e116815236f89ea2d0854a23b90a248e912d129c4a61c6856a6f656b703384d1552d00a550d23e43050171699bc611885c216f9bfa6df816e7b1487313284ce00b8c9a159471b129856e343857211888726dc9bf606680a2127809a6fb8a3a6e389ea0f396b5129cd0e11884a61c6859e02488731c484a91c6dbba1299bf636f8d0e405855e116871a1609f366dc9bee05489ea33687d35508549129dbba34384621619bda12987a21eb9bce1bf9f0200884a9129c712129455f6ee9bc636c85b215780ce6df44a71629b721619bda6ee845a343819a6f1846212a801a0269b8e1579f1a129889a22797fa5f99bea21c878d157dbba6f184621698db216d84d23529bf9129c58a6dc85866f6809a6e383ce0158152116819a6f19f2e7c690a21908fc24018191066c4621ac9f3a15787a21f484a612a80225529bfe0669f0215c85866f39bba1eb9bd9552c6b21f4846212984aa0269b8e0249b7201580227cd9bee2309f3a15787a233886ca1b59bce6f6869e15a85867ca9bba6fd9e8e05489ea1529f0e55244a71f49f3a157846234197ea6ee84a66dc85826f687ae7d29bcd129c7d234197ea6ee9bc633e9bf26fd8ea23439bfe7a384a63308c861ac9f366fb88c27ce846201b815227a8dea47a91f23f08fd2428913215288ee1698db22cf8b421349b8e00c83291f4df3a1579bc611887d26ee9f266f3850a1498db26fc9f4a6f685821619b726fd815236f8cc63a89f3e1525f4b1e886b21ea9bea1cf86a21a78ef20ae9bfe1b59b8d7c9c7d26ee9f3a157866a1eb9bda16085866dc9bf60548dbe474dbba137850a1499bae36c9bf234a84ba7c985491f4c4921379f3a1579bc615c856a15b9bf66f69b724749bce1ae87d21af866a6e39bfe14285267d29bae6fc8d2a12e8cc63a8909e47ecdee)) (q (ReplayFast.packedGroup 6 0x37ccdf27c05fc334d8da944cc9322ec4a2337a8a2244c5543550915d7efd18a25a5fbb7cf8f5d7edc1ea07d80517eccb0a049838e2ea89b17ebc4ae75a515348c91517eace067ea505744a90557eacdf232f5fa70d481260e35fa32249f71435d2224355f9f0d482026fac2a20fa80fa04483a27b8420b3938f923e68ba63d488960829be96dcc9322bd9b710c4cbda0c45f9b22393657e5ce4e0818f922e99be97e4c1b20144b4b2c98b497e3c8da25a4fdf00591ba3f743133cc83112d9cb2e3128b657e2c1262c282a17e1c8827dc5f830e3835a1e35f7f24c9b8d7decbaa0e3519746f919545ad24645a5f772c98bbe0ba8f1230f8b4d4e6cb2e4e65f733948f997dacc4e3838f792d7cc4e3de48fb23e8b5d157cb2e3128f3215754ef22194ed0c4cb2e31283117d8c4ae1ce43170c583060145f5f2708c257d6cf2232f47e730587e521ec87a4d95f531c1879d7d2ca6a0895f3f7b592297cec11203e80511f1c7c643d910b49091097cccb262368b4543cd24643c5f2f3979f017c7c922467d2464678b857c0cf463d38cbd2d9cbda2d9517748391757b7cf323128f817b0cf3e7a75e872159bff20588bd6fec66a7b05bf72219ea50c4c3122d95bef7a280516facafa2a05bcf37c8f796eec8527a9506f44a906d43ed23243e5baf49190f21cd521748892156e3ce4e29d4efb2cd8ef96dfc5de7805b730818a7968bcb2e2d958f72cb8b5d62dc2ba1a7414724e8bb1050c142006814561bce5e3998cbd619ce3e3918cbd0e9c3a607a83e9440d12a44056833138e0e3e1556f25b918b4629543490914d463d232463503f462924240f550734c8f9141ad1be41a504b490904953bc3527a9448301e84814e6cc4623c8b61354cd523538bb14d9cf523e553633328f5a35c43b31198d520ec52133f69075480ccf236851df19690c248f91ee37951d75509079429c176309491b11b891941fd21241f508f37085de055854911fc0ba174845242384be3188c7211f90ca44e508f114908e424923a48f9076429847e3199139447d20644751d310d9581472d5ba10d956d44ec1561748549445c8c227a88ed434c89a1e350cb7c39075428d1ba44e502b7d5907528bca0e28b8c25402c4ea6eb4fcb39d88093f1ce7663d4fc324e805123ac8c22d088e936cc51a7c04c7f11b8c9a32a84da00c86ad246c02e00f84da32786ad202cdba37947d3053823e06447ab2f58bb119eccee36845470278b5a0ca43b303684d5004c09e7b7400f004850a00343af48891dd066c3b20eb8051003dbc61ea9bda22a87aa6f68012137867a6ee9bae36c85266fc8d2a066900a3f090be6f1864e1948e8a3a89bfa6fd858a6dc854608f800e6df86126fa47ab00484de19e9bba6eb8db21499bf234a819a4028fc247a91d66f185861609bf66dc8ea233187d235d8dea6fb894a2769f1512ec45a1ea889e7c6419b19e9bba3709bfa36f9bf631f84ba6eb80121499bf234a8db211684de161858a6f69b7205485460039bea1849b7e02e905a424880a3f282aa0ae8fc6246400f004849212e86f26eb85266fc8d2a003867a36c9bba11684de0669bc611887aa2279f2e4459f1a42987266e38fca0ae9e864248cb212f80aa01445476dc84ba1bc867a36c819a40a9bc512edbae6f38012137867a6ee845a36c85266fc8d2a15190a63f2909212e872a6fa905a6df90a23f090be6f190d21849bfa3a2865219588aa09a90c9434c012123849219e8db26ee845a6eb84de1499bf234a9bce15190a63f2909212f80aa001800e066846243493666f680521eb98660eb87ed151c67a36c867a6ee845a7cb85461eb8152432dbda1609b71402c45a42390a212f80061524fd348f9009246c0160199b8d003dbae00490ca19e8db2052800e6f385464298fca48090924d89bae6ee845a00484de6f184ba416872a6df9bea14986126fc9bfa3a28dc238b454719e9bba1169f2e15287ae36f9bda1619bf5003c14a19e8db26eb9bba11680121378546474800e6fd859e36f815a1529b7e129d0aa4259059003d1d21519bda004848e1259362052804600f801e19e8db26eb9bba11684de1189a2e20284ba12f905a1c9800e6df869e1a9817205a87a21fa8ee63bc8c2615086126ff90aa6fe8fd237091ca3208ce26fb84a63128919202c012123867a6ee845a11890923f290a620251d36eb90ca0044547004814a00f867a36c9bba11685866fd8dbe15290a63f29092151872647445471619bf6004848e19e8db26eb9bba13784621a786a61e88ee63bc9bfe33590ca11684be00385454d8c14a00f867a36c9bae6ee845a004819a118848e4d885266fc8d2a4e694ee6f685866fd8dbe331854a47490aa1c98fd21a991ca3b98c8153bd39a004848e00f867a36c9bba116846253b880b7cb87a21ea880a1a754ef00485266fc867a36c819a12384de6f190a23f090be7d68eb661b539b004848e052867a36c9bba0669bce4349bda1eb98660ec87ed434c0121499bf2) (ReplayFast.packedGroup 6 0x41ac8460d1a0aa0e790fe41a83e1567c772840a1061e2959e7a1a109843ce123b8610b0ff961e57d95fa440df76440a0a9841c40a5676103567840a1e2959e83cc3fe58a559f209a0f2567a0fe10b97dd83fc86e22f60fb313a0f73888f8583cc78a56795b683bc86e838559f1e28772838959e21b885683b82da3c49f7646690ee83c87fe1b9842e19a978183cc42e5e560ef10b97cd567c86e21595aa56795a283acf127dd82ea1ff866a46560e735d80ea3ff91e1838c82622f523f1988cde48f90c5837ca6a2c560db058a0d701f81bd834ca92295c9ba29560cf3848f85818c4967c05bff3e58f463e0a0623e1562358897460b89591588c2da0ba9621214c8526ff47c719a88461f1a0a9832c85222f43370cf833658e60c721982020fd60c3305886e801a0bf21b8f957c7cc567c760bb3948ed182dcbbe7ee8b4d82ccf8222e8f9582ac34682a60af2489141819e0660f8603730e88da80d60ab2119ec1829cb4e465d1961b960a3554900d48dcd9a2c289a940ece121684d973278f35255cbc682849532c98952461919a7b5919e3fb922a0dd89563d74b6f38485952d4c09e5fe49ef30e89ba7be8e9a27b49532c98b6e2d489520dd903a3fb919e48d8d95254c952258919e4898f5d828cbbe2f4961d264cc3a2d3497726489762ec609f34e8d362ec609b30b8b4d825cc3a27e9f1a2d3606f33ca06d41fc66a546481341f8811824dec2440d102466608f2368b49822c78a1df8321821cafa0a9608305585b2150519746590e97cfcd567cf5f237c890c181fc9322bc89b181ecf963e68f4637c986681dcf2e3df432f3138e0e28c43230cb80220c860732ee89ed7cfdf3e810606f33b8f7d81ac2162a160677fe8a59408c8d23094d972538f5d362cd8a3658cbd005d022005606333f8f35817ccfe816cdc632f60571838e6d814d13e422604f3988e5a32f604b68b98f63de830e811cd0224460433cf8f5d80fc2ea7be603b2518bb180dcb467c689fd80ccc3a7b49f1a2d1602f3128bda68b9fc63e48bae37c838e14b8ed180ac93229d602704183560e360231809ee537cce0637c601f2e48bae0e3601b3838b063b86017025890d483cd0a2454213248920d083c20e084805144ac0ce44a601308182a1344cd125fe600f2a4920d55bc8da30e956e2d2600b0258911801cbae0fb413702f8135800c8863e55fff00c83197fed176419414703281453d2c18227f468f3d2868e3be50272c989b226a891e23590267b58b457fdc03e0c6496f25b918b4628b457fccfbe41d5fef7c08f917fadeda29b89d57efc93229e49cb2728a357ecc92229451a735c91a64765f7f022890d27bc8da2d289ee7c6d1664645efb30e88da7ef8b497bcc96a55089ed7adcc222a1417f05f80516e8cd0a244554f7a091d6198524f26e8a51491ccd27a052430d782c948fd5527a0523b3f791a948cccf6244522f3938f91488dfc63e4520f26e8a4d3f3c1963f3900d482c0820228b61481c9ee29391ff45a9159082df9608251373389135059c1667bc4a471198a4547bc45a7c645af2f79fb112ec5ae12e51e72bc9f7d120ccea120487311a88713f2ccc63f2513b1159139445ccda44551cf13b9ba1471c4f67be51bf114954d44ac4667ad4683117868119fc45e19f4687117868512fc45612f454b1168549150c45a150454f116854d239c8c223948ef23088ed2d4cb262d4448b1148489294cc562944b4f2c98b4d2d1cb262d143e331683e1297cc562974a5b3158a59293cc562934a573158a55121c452121447b11484790acd12a0ac50ef44a90ed450d1be450505346f90513f3d2223f3502f488902d3fed2223fe51a748f91a541ed23e41e51c348f91ed459d20e459514748c9145468d23248b50e748c90e5457d2424684fe74908fe5449d24245750e349090e1302d2463025107491910542ed24642e5023449902146ed12648251b744991e544fd12644f492f46e892d460d1ba4604fff46e8ffd46cd20649350334819031320d23a3204fbf48e8fbd46bd23a47f501f48e901d320d1c232051ab4738c81469d1c63204c0b46c8c09468d1b63024b8746a8b85451d1a62e1514346b8b85409d1a22e1492f450892d408d14624b42b340982b13f9d0220ac40173f980153f5cfd60054fcf3f380157f9cd2a130c4561305fe30d483ed23ecc4a23e5fa72f79fa562dc46e62d471b01d8719423c45a42356b711996b57bbc46a7bb4abf3438abd26dc46626d5eeb3529ee97b1c46a7b144ab11884a9242c8ca242491723289150b2cb3a0b244d711984d5136c46613644d311984d1133c46613344cb11984c92dacb2e2da4b632cb8b61275c8d2275490f232890d7f7c15e79f49132328911251c8ce251456711a85656e7c00e6e746ab11b86a91abc46e1ab46a711b86a51a7c46e1a746a311b86a14d9c8624d95fdb3d18ef97f5c34e0e35fd324c8af626c5fcf0e980517f2c33e1ce48fb2cb8f2a23e55073d395057f1cf2a3c89865))) (q (q (ReplayFast.packedGroup 6 0x82d528f023832944ac02600a9f012f2cd4a44a494f268852e26943af571877e1e28bca57c894e005877e1e28bca0eb959a4a4928e21b8cab72c95e12f2c3ae57180161df8bca5de930a4c18fa65dd8c4a72c95e92f2c0161e2877e32a8bca013802a232886e3e58c4a2e4831a2d84cab1df92b65714bcb32a95c61df8bc932ac86e5718fa61df8caa10b96c170ddc363d69c2972ccc4a3818f2a3de4cab32a8e0672c4cab32a9cb33e68e3e7c0a0bd32ac0163ca8ca970ec86e55c4bf72fd91456ffc0966a6c15a06f56bb05881bd5accb125a9cee229a8ed158ec09a0288b61588cca232b8e6d57bcc8a39b52b710b92b54aecaea4ae52237f192223b655eb57888ba579cf864888f81578cf963e68e3e7c043af571878a1df84160eb45531548595577cb0a36689b1576c01a06f55d735484d94e6cbd64e655d3312a0b22e49a2d571c77e1e295ea20996be0ffa0fe5dc559f02380962d855730d79571488cdf24884b8745d8b8555ec86a61a557733b853155cdfb607e43f33128b6107ec35e0fd83f20d89ee107bc1ee07e805103fc11603f805151ac15a08852bb39389c229d927b2e98f91492cf967cb8f9924bcaf23938edd02dcbf626e89be46791aa02d892d48dcc8e1a851632158f95454c12a0a8495735d83ef46d90890ebc40a55d40171df878a00583ae57c95ea0fb894f3e995ed0fbc77e1e280160eb957657a83ee10d94690fbc77e1e280160eb957657a83ee5758816832840a56643ef1df878a00583ae55d95f225595e657a87a2102959a0fb95de253915248d95da23691622ad914e04595e22438afa7998ee23d68de280d5163458914e5788afa80452372c2a10d458ca8a2a482a208195e1454c1822098e1240e8ed216791521488295454c20207a9ec5453c8da2488c2e80c9ed24588fbb4548f5a25a494f1e280160eb877e57c95ea5798772574895655d840a56683ee5778c2e8228d5614b8d9236695da2428ab6236894e2be95e23d2c9227be896a4539126254c3c27b4494f0a89cea08083c65719e3621088ba79843ef005878a1df83ae4a4928e3138e0e8068b0614b82a60a88f8606981b207d88ba0d780510ebc0161df894e5af80161df894e0ff97720fb80161df894e63a98f21e289563d289527e883ad254c2de30f91862d38b4a1098efe54381d263588da7da98e10ebc77e253801661a90f20fb8e72005877e25398ea0b7877262a833e63c8f3e1e289564e4938a822889a1379e8621ba0be3e698b23d18df2210986632a9a9a1ce8cc23648efe12d8fba739895249283ae35d4f4b4e4938a21ba0be3e68f4a3d38f4638f8d0a32f43ef005877e25392360fb83fe5dc886e4e4938a3d251430ea83f13d2ccaa82f8f9a3718d027c043ef005877e2539142638923663b98ea0b78c3e63c877262a8f3e1e2895682284260ff950e5dc927a4ae83ee63588da2ae956e2d29cb273a80e24648b0e45982060a58eaa3d243ef55c88660fb557304a877e005877262aa08a61a9572149957a55fcbae82f557b63b9bba62c884255e82a208198e62a5886e738557b0e993924e2886e0d783f607d828a029805155cd86a49f9bba62c884221b9ce54aec77e0058f5a63c527f2e58baa26b527b82d8eb673052371df894e00598ee63a82de30f877262a98f23cfa08a3bfa0b60ff8eb63a6977221ba0c272f8f6e6ff51431df894e00598ee63a82de30f877262a98f23cf91423bfa0b61098d56358950e635812a2c089a9450d3924e28c4e82c8f7a3d38f467ab494f1df80162538bcb10b96c5253c77e253801610b96b9253c94e3bf80161df8fa62f24fef3fc80e932ae0c23de4bcb10b84164ad92ba58d96c2830a0be37c8f79253c82622f894e0b780161df886e1059635253c0161df8772253842e5a9494f2f28c2e2d3919a3fb84163148f3e0cf895282d83763e98d5610b844203896c258d96b2521886e3e58b0a2e49025005c016838444f107945d005c8561dc959e11396221e2895670e963a30b8c5221b886a00541db32a8f35074c12a48d40173c48b2655f956a49e927e55e957282a906a0d18f3e43d90fe43c81da07881d27b591424898b4e2d1a0420bb82d62538d26005563b20b8c2e3c482e21058b4e46190f221b833658e9ec258f5c3b1e2844e56795878389586105886e5945623113959e822878a1df877258895927a196da5ba8416597866a11094ae21b835e1a79cca21096a20fbe0c62eb8f950d7c3a20d783ed702c66a5e7444f567974e567973e7a18772567878a255a10211382e23c496e25b496560cd8f3e316a0aa41a840e25490f607094a65c49ed604a89920a88b025c95b8781488e5490cb0a0a9485321588bd113d59e1dc96d2567844e21496e1113e1020b8959e822877e1dc84de209a0c24b992ea19a87a28429caa113826a09482767029c3a6e1815a01f80be01490730e89241113c3d6226844e41ca105842c6a23bc8f81841c66a2269caa193884221b9cc9840c78a5679589) (ReplayFast.packedGroup 6 0x30ea08d88fc43e11194a5879e1e6106842251c61e756b844a518618b119a189847c4f27d047c70e787c505ccc1205c556f2ee956d7becbba7be5cf72f4a04166fc4068794acf2b399bd2cacb8e84742b32ca82b13f9cb2a3f94ec334c8ec11d7cd4a73d4483035875d114c452120511701b91156eec3526ee48fb2f588f91a5c6967f647ab2cb87a9293ca9e2488a4d7facc2605cc1727fa520726e9205741c9ba6715bcb0a59b9304a8b0d571cca23248daa6ec8da14abd5c632488d232c8b3201380460f5878220988be21583b63098c4a3cd8f7e38495c620987764ab837e2cc838a2338bb222f8f8e6e4840a514a23e4ed5b9332c8c9232b8cba328a1064bb52af571878a89b95c600a8ca2324803a4ab9b921e084aa6ec8daa47387761355bb32c2a2556e4d2ae571802a3288c9200e8da21dd84d61e084aa473db926f291ce74184fa6ec52af4d4840a4ab627323288ce2f789ad89be26e102840249d626f4ba841e49455c7571841610292810cbcb060cb47df1f78c2589ad0560f4626783c8595891cf52891626377c9c7216c9db9897caea0cb625b23282ce0b68b622f692990cbc8ca234832d895c8ca23381262f789a5894cafa893c8d22339b8d892ce1220a8f7d6f2db926f29d1e1399d75890c40a4bf61078418fb232f93ba8909415891c35a2ec62434bfa0e221b840a4ce623b4a6a21b10b92d5841ccbe4ee9451759d29e10a92e9588e21a4ba55c74a783fe4ba53bb0118faa3e99406838886e21a88564cb85664dc95c688e93b9571cfa63ea9406838886a4dc803a4d984da21b932e39c88d223396224ee81c20718a7a49d8aee2bd9426507a0e2215886a4dc886e23288d22cc804e0119d66236943a3129ead4eecfa63ea9406838886e4cb8e724d993ba0d188564f4839e20b83e241890fa41a8f3e21a9372571873a12ba10588fe0e221593d221a937221b932e88e906a1e0939188ec8d223381c20788a8650b62374f888da4fd49d307c89d229e62333898c073558ed11f0c8823e547bf1f08c061ef4a070258d022814e4b107946d390ce4a3908cbd88bd7b6102970188ac01a007822d889d46210d9569113c40a105844d888c46e11a87ed887cefa32f621b101932d6a6c0ba6a651c711591c5484d2121a1621710a843a56b50cb4328731884c746883cd3e133620b3ba8685453cbce45361cb147a1c9881cffe42161bb339a1b9555ca4a555620310796fd87fc5ee22f61fb4a092aa10592e987dc0c635284d587cc99a04e61db87697b187bd31e10292d587ad6fe1059581879c3fe102960d878cd3e13561df03180be18761db10b95a5875d7ae23697a1874c3c21f461cf4328489872cd3e03184d5871cdbe15261c3105958d86fc5723e261bb01a848986dcd4a13361b37c2912186bc0ce132576b627841e5da61ab36e8de9861c0660f3a185869c0c613461a303184c9867cd3e134619b40aa159865c43a10c94c9864d6561129479863c41a1018422529618b134803a32f61877c281915d5c40a5d561835eea17f10299b585ec0b2853617711c818214d859985ccd4a134616f10d97b185ac2922c561673708549858ce8a857cd1e35d615b02e85e6853615702ea14d854c76a136614f34b84bd852d4c20ff94913f2d0c24708fc9851c16e7b1614335da13f46d909d537d4de2a494d9565e13e5d6959611094b184fe13e105841e519613f56e840e538613b35296b51ccc06a11e472f1cc8b821cb61370179e8184cdefe37a4957347895584ac15284a4957334895684b60573718d4a3b18a6a815612f01a9e8184acdc216d86567c885497d0c0ba7d0554b55281957d0cd2a6a6c5be1959f4212f4c633188c7237a59db44f9001671c9222a78a511d7cbae3e48f96352860a1d784d9670c07e0a19a9966fd9c66708a9e6764acf2b08aaa2b399bd671ca922ad99c5849ca762a1828e2c761232638cf60228915847cbaa25f838d80dcbba80d611b0ad816a0144fc73318fc5845cf3e35b8f5d044cbda044830e0e360f3159816216858470228cf6263891156dcd66358984556cc42e56c559356497de83c974d564d592597842e56d6113359a10f18ca10b12b9d75841d35e3e99351702cc4a31397f96e9cd023428f7d59cd7163599671453cab64535b9759e8d6259c5b936e584fe13c85066e45b976e5850213a9ba56e5dc0a6e5610334387123cd60ff00881bd832ce4e2c48ee1830c08204f608b2e98b922bd89a1804cc4a0055fb73599d757cbc4ea13c9d153b0cec219e5eaf0ed8c25798c03600e9f0156fd67a5d783fe56f5793102979173dc5f613346eb3c486e973ae06e368587700587952b2cc4a3ca8aca63d53bb4ed8fa64ee50ef61c8fa661d46eb7dd82ea46690ee1ba5ce754384025dc563f523841e58f5ce3102843652f5ccb54884025e55c0b13d9cf55e2d6c65ba866a5b65593102841656455f35de9c0a5e255eb63c996e19a9935566c40a5b5530700f83294adc04a0139f014a4cf12)) (q (ReplayFast.packedGroup 6 0xe34bab0498bde2ea927e8f28da107bd2c64d381ed4c3d30e10291894d3c46a11888262db52c704981ee1e292c611884663298c964d38da247352c707b84621198ca632581261e28da2473935a3e9935507bc1ee1e295c54b0d2c64b088464aa5337881845123ec40a4cd41ef0499fd68e481ee06b81a28a78fc22a8878a23e8c4a92480122098f8107fcaf607f6497925967d928c16e159649f0e79ff9926d6be41a96e107bc1260a59fd623e8c4a23f81ee0c488261e284aa16885927a19eed925c40a61762ff8bf91cd924c1262f789a626b8b0a0a28da234fa28d676ccce25880f267688e5923e2f2167648b2ef8bc663a6487021a48333e84a991fc092919647b2ce8b2e0ca64773dd8c2591cca1216762af2f6830e8ab646f3bc86a16fac3526fa43e30e7834621183e17d6cc4a72c9f5a3de630b1c7a3098c0e46e168a302164646f026a2f212a859e322816e17e85658aec01e08843ab22183aa8ae646b01983ce06464671c4a2d9918c9ea917c14e065645b02e85be12f64572d086da6376453354a039913cc4a3de431b0ad83197d8cf3e7d84bff2ff83e1912c3520fd64475ab98ca102976d8cfc05a33189ea8bdc96223947db1f69ec58b7c0ca0348bb20e187918aac036010821961dd8761e462832a5a2a988fc42a88f61172f3a11505ccc2205c627f20596817dcc86a7dc609b2eda0992d1cbb62d1608f2c2a33d376cbc68b74c7f2eea08d2fcc2868a04aa32f7a27d246cdda8bd475b1d685ee1f6891a31f856502dcbf202d49ef2a889ed812cc4a812603f2eea03d25bcbba25b53bb32893b9910c9c6377643f54f8fb255959fb6688fb267e643b167a2f21646437336923990cc03a01188ce0868a798adcbc68ad49d32bd89d1408cb32408642f3518e6d90acf923938e462cb8bda7f18bb200d8945909c31254c49c32708a7d8adcc2e8ad4b4730b8b45131c4c68a34a0f2878a0e29d602b2df8a592b9c9c22b9a029908c882492641f3c4a3793e7cf522188f9d6e3c9c22ba9b8d768cafa6e35bf36fc9d521399da16fbcba20d59bed906dcb27f1a4177f6986568bc12a8e44b6b68b8b6a2f59f15904cd025fe49072f6a0262d88906014640f0268329902d5068d39eb23de64078a78295427d1ba4275ba32d89ba268b63af31381b6388a3ad900c2960a98af608b48ff2f7830e23f476311b84661d863ff394a3fb3838b063b6476b1da8bc985ec4ee85e47e311b846a1f863f71d18f958e4cb028e463f3669840a5be63ef38585a18faccf636863e77f580517d8c3462129f618cfcba62e48d9a8cf63e32c289b18f7c40a5bb63db0d183e18f5c1220a963d32ad99718f3c0be01463cb2c289a58f1cb060a963c3285a0158efc0fa8a7829d8eecb0628e63b73d4888a3e563b32c1829d8ebc9c22bb8a3d8eaccd212263a71a18c6a12263a303382198cec8da8ce82118e7d59e06f48ff23f920a567963a02942132a382118e6c4228df6397104842210195898e4c1b60a9638f05682a58e2d0e641363872c28ee18e0d66219094818dfc412562633b8cea3758dec8da8dd595b6068d6665663772ef8c3a2d163730d58be98aee2ba309636f34089098dad3122258f958d9c9322bda2858d8cf2e3c98cbd7e3caba7e362bb8ae87ea8d7cdda275635b78d89ea7094fc32338fc18d5cf522228fa18d4cf523e4634f33b8d9d191e34e62786465fb634f18a863a61662c38b093118d2cf2e3c9986d8d1c88a7dc63432a581e28aa5ffb2a581e20f89ffa8aa633f04a89b18ced1764646337024a2d98cccd52135632f8278d9d8cac1c641a63273258ca63686323056a31f02f8219490c1264904d130288d118c6cdce15963176e989098c4d50673a630f1c3a30b02684a98c1c99a36b630317e9eed8bfe09e19e62fb13284ce0358d518bdc17a1594beb24e87a927fc46211a859127dc9f62fa89fd48cc98248c62f334184a98bbc0be04c62eb1d686ad8b9cd0a02597f98b8cf523e762df2ef8bce67241ff07f82a18b6cd0e12a492f393892d8b5c9321ea62d321888bd8b3d12627c492f479892e2738d8e7fb62cb2158f99832e0ca3b462c73938f928b0cdf23e162bf3408b51274c93227462bb7bd87e9076cc8a07662b73c48b4d8acc86a83862af482838d8aace2a295629b006801e0865b972338b322ec570f8a68a925c35253494844a4ba567359c8d6e6e562a72cb8c4a7a262a34aa84224ba629f06881ae0145fd72f683027f5629b2a38ab65cc52a74b984224a96193863a19124fc93e2c362972e48bae3d48be58a4cc8a3268da98a3c356037628b2f781267e0627377c9e062d09cad7decb8e7de55c704995c689c628726c89a633d97f98a0c0be01f81394c4ce523e452bf2f7838e04b878d462d2c24af805103dd18a25a40f303c800203d530f4c39312014627f0d5810a0e3487f21f9ea57efc8923e5514b2bd9fbd0f6cc5a26e892225a914a45a919e0f68a5189ecf964928b922b262773d48f461a9608f) (ReplayFast.packedGroup 6 0x1d921f0ab8eea1b2921d74cce12609591b81484512a9d91a31f4a5b2488aa629659333138e22609591b461916a084578700b81bd5b5cc4a309559b56696d683b99195b5d6d610e993141fc3520e9907e7ce559b64c959a5e1410b04289ad23dcdd227541b33088c162c088f606c8a356ffca166ff5d2b343a30944eccce8bd454b34b8dc21758549416df567c3905a31c9139740dd2a74084f66fc5d2b11c85026fc5cdf12fa13e35c48f331188f228c4fa32248fa1734c20e17e835d733c0ce17c84c9731df024c45c9b2cd86a9724c3520fa5c8f54f99ba18f989170ed8a618d9565700c24608e9b696dddb760979c016fbcbb27b6a42d6fac35a0d48895556c34e6fb55332c19231531d7660ff95c925bc8da25b4e07381a07503ec0fa049837e80e54a3146a1e145ec0820ca506f41b94c66faa0ee54c506f528840a5564bff316917245e914641b8bfd6fad55a10e94a1672cb362ec58272088f85482d20a6e8581706a81ba01444a71299139484cc6631e9212122580f17c8d3e5ad51bf33d89152e5c9de25788e52b6ce7e2928ad91d4cb961d491bd570d0aa55490d68e955a73858a3946fc3b213580d62ec4fb71b691bd263c98e3ed4487138a19a12154f70968a4a53d557b55ea18e569a20252455a7100840a54d557b55ea19685b94c155ee19259046d300b801e04e46b7570957a56986d21ad9ccd5d8d4865af841e58d55c3570976275386ca74a57631ae86d674c55c37239c921af9c99569d57a73186c6737557b1b686ce1b09e2953ace8286a539b31795354d7d35e01c807a734535f724807674e535b0e2899e05053573ba86814cdc0624cd80e9152c4be0018549440dbfe67089a543bce4e7fb4fb733d8da9392d85e39295c210b967d392d85e3eda4965d890ee392984143bd0ee209910146cc2062be9be9440c78260387264d7935a59f835283197f66ee9826440869e0089c39440c66a1ff884221b9e2143bc77660550e702f946941fc28e3f5c3a20fa4fb753a985e10d967d392c43a59f43570d589cb07d83e923fc1262f78c4623c939a2c088fe26983023f081a62724bab2ea947210c960d2eac43610e946d2d4d97210e99c92b5dfea3e44aa31cf869d0bcc2ae0bc4937548907e543447787995a6392960d0ccc93626b42ab342a00908ad07a11441ef00c803e08841df0079355075de861e0833207581de83b9771077c7820758332049a39207b8b5206b98b25af839a638877662a98f23cfa48a2f7a3666398346211822a077a0e108ad8aa0d198ea2c981262f7a3666398c562c29f8a8a181c2247822a8bf41df63b9ffa55e41d71e28baa5718b5206b9c3a1dd833207b81268e481d667999265c997c6657910267741d72d481ae1e081ee2ea878a5718aa20ca82aa0b381268e48332060a26a2f7a3661dd889a43b97de64d944667d944e65b95ea680974e0e78c3a1ff83d2411904e2b590e60f88fb61b781de07591b211d8fd543bc2ce06090ee5f3992e5cf99660e7a0aa31087fe0f4905243f50ef049a39206b82ce06890ee8384aa30498bde2a8838e0d3a29d43bcf122ef89927b5922a461916a43c81262f7a3660ca803221a822e7e2a302359a0425e0992a8d090ed8c0d7da65aa0aa64c626b1e0878a615984e6179676601981e30e82ea7dd87fe0e6a09389a91992d4c78a57187761e083322ea81260a581c2209a0922d481261e0878a1dd92420a588262f7a0e28c4886a8c0a1ae7dea3198f2c69e62d82c20e3631b26b9f36473609304982967e98352831a0918bfd8aa0f898b12d4d75a2d4985d824c1ea8c0957202685928c685a157cc2b60ed4b53604980641a981d0ccc1ee0058baa07b81268e495c62d483320d4834e0d5a29e49082a62bda092209a2fe10297d60d6834e0d487825de837a7a182ea5e795f21a787fe73162ff59797525cb973a7a1a0e221a96ea20ba49e5a860930498baa5718b520d5834e8a7829607092420d683520cc81ee3e9878220988be20ba09259696d65b0906a7a196e5824c40a5f497865dd9e867dda0925e64c3330b8c3230d97212d4c1262f7838e2d481ae026a2fe20985a18bfcbde0498b52006838e06b8296026801e2098dfe8bf8592049a4026ee85658bfc59217e88bd7b2c3b21358d3e26b535705ba4392d4cb523228e1e49fa4662099e86838859621aa0f149fc8263df4b531e081262f7838e07ba3922d4927e24d89ae0ca8b3a827527f20987761e081262f7838e07b832a00c84d60ae82b62ce803e12aa3922d4927e7b285963848da28bf93557b2c782049a3922f7838e07b8b520ca803e2ce82b60ae927e1dd803213584aa15f9eca2c29f8a3b688be37586127a185657b2c1268e48bde0e381ee2d48da2473935726a828a0fa92c64d38fa61029ec94d3c40a5d752c759f8fa659e527f12a81268e48bde07ba3665718baa49085a290e8da237389ae2758cbe2e98efa3da8c252eac1ee049a3922f78c963298026012878a5fe87822ea832a)))) (q (q (q (ReplayFast.packedGroup 6 0x7749ef24889ed472c07a4ab4b9709e91c90f8de860f844c73389d4d03dcc3a03d410704184c507fccda2e5410304081fd23bccea23b541f182a1e54fdc6ca78a53e71cfa0c54f6c28a6ff53bb0a1a3214d6c52e4d648eb33888e94e9c51a88447db17f87d94b8c8d24b8417330681714cec08692a417b05ea35d4c9e24e00a53238948029231e25e00a40b723180b5241cc4624143db2a383d927bcbba27b531f2f6a0494c5cc3a81c530b06da3ed4b8e43200a52db04a95dd23bc07a23b40d713680d65fa52c30d4811255c501722890154abccea6e184514aac60e84e52a33379e81055c5b2055a1c54a2c06a27982420655253494955e58984265d25253494947610d958d494c442494528746294654a0ccde84d52577789d221b09cbd494d55e10b94a9472c2760979c1d462d1ca109844259d5063180a145408c3c27a34fa33e899be8e6a1e93e8cfa2590956a11196553e8e2168764bf72248e6a3e6421739a835222482163e883fa2e99eb523ecbbe2c98c56248a37900acbf600a92ae23e94052fdc02a0f584068a8404f2c28da900ac04e00a929e4ba902283b8bf5408c42a501402b2fd94ee013802a4f4471f63d871e2d8404f2fd804e00a8fae83b93c22ffe0022eb9bf52fdc04e00a93164cb8fae7a1931d2a7c12626b48fb10284224b5432f10b9289013c02a4f6804e4ce92fe514843a10b94166ee92a1013e242514402b0cb92ae0cb802a83b933900ac32e00a804e32b8cb232e8ca2324a1064bba0ee23e404f00a8cae4ee944100ac32e00a804e4ba929e0ffa0ee4cb404f00a832e013840a10ba0ee4a143e383b9021013c02a0cba0ee87e402b0cb92e249492562a79bb24b68bc600a804e011803a1dd918a3cfa0ee00a804e011803a46287a232892aa4b083e207081e24ac8e5221a86261e284d50f8c3462488c560f88bfe4188bf66714a9f495832e1dda0ee1e887822a7840a4c2a0ea4c98c4a40852570cba0ee4fd5253495832e011803a21b9f72088957d254c43641b432f0cb89524e992826ec92524ba9bb24c8925310e92514f7cbde89153b748a90e27a5528375984464a053a74e489510cbccb232e8c9232b8ca2254832e84193a54e4d3924e9d45a3eb94414e4ccae32c8cba3288c9284153830809c914d4cb0606d95a54c3cb322338bda891432f25487a24b88cae32c8cba0118ca2324803a4d493824c38fae5079fa27e692ea159937213693b61fe839a10a84324a7927604883520cb9426294916e41290e24499ed64e983c231f943a2f69bce3cc8efe7a593914e9cc422a383d27b482ce236838e2f694390fccbda0fc4a532a389ba24882127578a514e0c9524e989523eb96214d4d38225493524e9d45210893394d4d3823248ca236a89523eb941e4d48d6e4e98e1282e53a7254932e4d492e2011803a4dc822e18a81e271753833248ca236a895200e930e3eb941e4d49fa27e68d6e4dc84d24ed862a842530f514843a4bf4953254930e49b495350194162548cae886a1ee4e093de571a2394e0cc92328894a36a934a5058d6e232803a0cb9f9a7e893a6135936a12b9d9e88d879a0c4878d254d2e22328cb232e8ca2324930e49b93e64a6940689b81d24f79d06437a1ee7e693a64b589521e18bda3129bce4e08efe19a87fe89686e5741c32e4f888ca07493de24887a245aa00e7418e268d4a4ba7e8a1ed92eccae0118ca200e936a15984da757c5e617285de757626f5058cae886d3ba503542f18382214fdd2ae4cb53e78869405495e26e4cb925610d92a94c3d40610d92d52a7c02a013804600e930d254d4062a793f630b8cae32c8cba3288c924569186841940e0cb93f64f8a2362548c7d4c8c43249d528310e92814b8d42e4c893e610e92e14c8d2ae83b9321921c52a92164b704682a592ccdba3378de67bfa13538ecc163e14e3738d8c7238e47e71f98f856f3cc4a6f398f62328cbd92bccca25888e992ac522919645331589ba302a451929dbc2576c2526de546b05695da51a62bb0ca801a8ae649f82d8efe892523748d84a9925db9a13b9cfd75dc63275d5f5f3139f5d924c3ea3089b711a3cf261a3648b34485317a7c33e7a7644b2248202912645345689f921fc35221f642f40aa1358ded19e461a379900d7ea91440f72ee88da2a3892203d51973c491958e9d10e4638c7d8e4c99a2c7631b43886e543dd0e243d630b43c9ea18c0c15a79f51977dd87fe0ba91958bfdefe1144fbb3ee917144ec06244e62f738f8ddd89add6a71685d276b620b3518a7239b6203182a1b5879c74686d409f027890d86ac38200489ad866c3860de8bb1865cfa65666193133a1b63d38f9155fd57e0fd616f44390fa1cb5023011804e0ed902184fcf3e40fc2ea30f92910ddd03e0dd55e731295e5831c7ce1bb86a181dcfae629605328592317fbccf680247572ec87568cc5feb2f698f523ac07623a40c3030837e04c5e2b0aba209737cd2a7375e23022a045586c9ea2d09619753cb42) (ReplayFast.packedGroup 6 0xa4942668f417f0ce8c1e3068b322ce808a0bd9ad211980c68a7817d002c0720209b0e33486da122908a46d800a6c183fa0959ad20bdc0826c38d2a13a833a022908a46d90767d584722cb9af69169a560be891625289860bd8eba6c242fb3258d025698599095c33a022846614580c604e89866c282fa09585c50becb322ce833a0228466031805205285160209b0e334848a4219f0a2cb819668f95a606a97fa32182f90fec33a02280826c38b2e2769f7e5fea41225289863218c966c49b0a3a789e668f95a669582560bd9ad214582fb0ce80c63078ba2135874604c87760fe876e52da18e54242f733484ea34a8d75002c0720209b0e33486da1229086428908240c90767d5833a11c8b362cb8b3a2d0871a23a906e252848613785166bd9ad234aa45a69582fa04d807e68f818a0bd800a0ab9fe66be87261a986cf1bb85910becb2e00580720209b0e334848a42090320db87860be843263144872768b2e2b8906d020c33a2cb852e8489b0601e8cea12180826a186ce2559b1a2d0906e1b6848a42190a240d871a23a89da2528ae305086d20db82fa062a0d668f49571c29459020c4860ce852e3078ba20e0808204ca2ee0319ad26bd83ea13895951b3dafe121833a2cba1226c18cea01e852e1b3848a42090322559b0a26681420db83c60bc82fa6be8b426c686f651649576bf84860ce852e11c8c1a2e68a8a6bd859216589566958a7a0968ec26c58e123a59555255c33a01f8b2e8489b0601e8cea1b3848a4209032121852e569a2ee11b836e6be83c60bc448711c8baa16484720ce8d226a18b2e8489b0633a807a14b8b226c2899a0a389562b89af66958f6e34f8d326c69ad26c586da1214b230ce8baa3489a8668f8b2e8489b060f08c1a3038a8a2788a362c897221c297e9348cb2e2ce8382020831d2eac33a2cb8b3a01f81b60a49af66c28baa1639afe22a8d226a183820c74d230ce8b2e8489b0633a807a1b383c62044bd32d0871a23a8ab65cf4bab0ce8b2e8489b0633a807a11c9b1216589de1c19a862c886b21c2848a6c6908642887192c8c33a2cba1226c1945a9159b19255c29216645c769595a609b9a3d0cedaf6688805e13e9c5e41d908a41e9f5646d90c22559b0a09f833a6c58e962b786566b485a61719b024e99b0e3348966858433b68889566c2827e01784fa717907a430908a46d90864608ffe6838b222ea9b0e3ae89660ce866211180f12eada222559b0a09f805e13e9c5e4218ffe2cb8d322ea9b8611980266b480b203a894a25791be6c14bab68889566c2827e01784fa717907a43090863ff90a211c8b2e2ce8b9a2e29b1216681fe3ab9b061988cf602595de22689168a1836e06d831e2ea4957688805e13e9c5e41e90c2255894a72f9b0e2f48eca3499a560928da63489ad1369c5be1958da63aa9b11369db0e34ca34d349da222559cbe6c38bd23b28d32252805e13e9c5e4218ffe7c284722cb8a6a3698b1a2c39ad208c828a27680b268f859a06780e610a842e2b89b8600593fd2f4da222559cbe6c3894a01784fa71790767d59b162b78bd26b4824a1468d3e6958ae23498e826c44957688805e13e9c5e4218ffe11c9622695914668f859a09880ea02c9ad22559b0e33b8ece36c514768884fa0179c5e4218ffe5889a560a2942e6c391467418d263b2a0dd349db0e6888d266c55d0739ca0de3a49b1550bc4fa0179c5e4218ffe5889a5642291b641d9f56334a1626c5942e6b480b234a91c603a863e35d49576bd847268f859a8159b163a2895572fc47245e9cbe16651472768a164729b05369c51a4aa4d7f4aa9b15349c05e13e9c5e41e90c241d9f562b790166b49b0218193a5348ceca1468dad2f4c05e13e9c5e41e90c241d9f562b79ad21468d3e2b89b123a0865616985ca5ad9a552b8ccee3b38da52b7c5c285e433b09f84fa0178cd23ae89665888d7635f8ade03a80f22b88d1e3498d222f489ba0ce914645c8a5d72fcb2e25289626c18a128db5c5f7a0847a3398cd21ac9b1a5169b0d676cd326e1517b2cb99d91c1cb2e2ce870645e55c71c195c5707cb362cb8f352eada226a18ba22e2838e0dc8baa4ac9581516cb362cb94596ffcb426a15b872cd8b3233ba059676c94a25889666c1a3c26c257eb2d09b19588c0ae09280e9577cb2e02591be814894a6c2827e03c55c7023a479569c07e2cc8b3a056a3cd2b6c24e2778ad955fcd2e856909e38c556b7c59d2a63d54f712b8d6e767421b00e804608654672ee9f31517e352225545b33c8f354dcc05e11ea20603b536b3d4889545fc4524a89e3d2b6c1fe2579f0645f8ad90aec2ba0c753034ac960e54d84265bf52b388f8baa562844a517525f4979e163a69e1d497ce7a3a19e110cbd3720cb936a10e92b10cbc32e4c0937210292b10cbd25e4dc802a081886e0fd92b20d4832d497d37249784364ac4813204848950bc15a0a28a6a033942d1d4cbae1d4543b17294f5509c06687452af01899d9077c15a)) (q (ReplayFast.packedGroup 6 0x3f795463468a45131c14a1ed87021429b365079b490fec17e05287b605481826ad9aba1c287466b383fa13185b616c9aca2f29a4d131d3a66b0846614d8b362cc84866b28d4a3d68eb61669faa629448737080823a28d1e42d91ba38b43fb6ae860a0c9cb9e3e4417f05f882a6ad42f313c9ac105fc7026a487026b68066054817e067c19e020417f16a846214d81822cd8b326d2848e128859e6769b4213c986e6198eb65fc414b054814a05f82f21c087126a49ada6d385aa4fd9f2a15042f36aa9ab669f85aa1c285426b390aa43593f505fc1521ac847201a82f20ab817d052c14a05486b205f80660ab82f20c99ab642a870a43593f66b34327150a0821699a4e0be80826b242fb352876a5ad42f348495c2153417f05486b26a49a7e1c2806a6a98ce612290767c3817e0209aa1052c14a1c09a91052c152019814a0ab806605486b21a18c7a153819f04d90b105fdf0e3f6854e150a08231e85aa19f86861c982ae6928bca6a0414b43681377c29021020c5b6859400b0029aae020814a04d870292141370029aae05280860209af63068b362cb8b3a3039b0e05f9b0604d9a3e4ce9b1a1c187021489a868bc8b426c48a4227a984a63784f21b29ad26be87421a9417f0029aae02085822cb800a6ab9f12052898634480823068c0e1618a3d052c0826bd800a6ab8c1a2cd8b2e3039a221c0814a0db817e6c3850604d858668f9b120988ea20679b063449f1228f8afe2c0a102559951241b8f126c6419f27a92ad05fc00a6ab80821c09a226bd8c1a2cb8c0e33e8956149833a6c685827cda30e0069a3e1619b062909a866c489ea2d0984a63784ee1b29ad26be8742528414b0029aae02087026889af63068b2e303814a33e8956149833a6c685827cda30e0159a3e1619b062909a860989b1227a8b42586871a637913e0b6901a067414b0029aae02087026889af66c3850604d9a3e09885866c48cc63a8814a6c189628cf89ea42891f64788c6235d414b0029aae3068b2e2ce8c0e3449f120288a3e0c98afe2c09a8651d95120b8906d04dc00a6ab8582020c136020800a6ab8c0e1c4858a3e24137020800a6ab849e2cb8b3a04d831e6bf9a3e6a183ce30380820029aae3068b2e1bc87126be9b1a1319b063449f1205289863888a3d052cb2e0029aae6bf9a8668f83ce02086f26be87126c684c66c18d1227680666bd86b26888262067900e40b83720bc41376bd9afe68f80821ac800a6ab8ba22e2836e04d9a8601983ce1bc9afa0bc903240487d2695838e0199af60029aae1188b322ce80be014814a4084137020800a1c39aad020cc1e2cd8b3a02087ea1fb873e1a940836bf9af62cd8b3a1aa9afa0209b0222787a604d817e688800a6ab80926bd8b2e0ce9b0e0be850645e981a005993904dcb3a0029aae2cba40e68f9afe2cd8b3a1aa9afa0209b021e99a860f386ba5aa40832cd8b3a1aa9afa6bf9af60029aae02087260fe9a3e1d19ad204d80860269a226a184ee0f386ba124966504dda3e6bd800a6aba48e0ce85226c39a22098805a04d43fb05f9a220029aae1629b1202487266bd833a1d19b0e6b485063a88cc645e80b234aa1427f940832cd808268f800a6ab858a2cb8c0e8408f890cec52692042fb2cb8b9a2e289ae26c8a16344417f0029aae162800a6ab8c0e4ce8f89020c00a6ab81820209a22021852292340830608b362ce86aa6be9afe0029aae05f9ad2020850a0be809a90e42fb0029aae1429af66bf81826a183ce599a43a141801a8789b0d020c00a6ab850a020417f6bf81822cd8b3a1aa9afa0029aae2cb817e1afa1026c6417f6bd84ee0389afe0029aae2cb8b9a2e2817e0be80160ce8d127c4a47226c433b6c39af60388b9a2e29b0626b896222a98b90bedb0e038800a6ab8b9a2e29f366c189ae25897fd05fc00a6ab8b2e33e817e149945a8c39b066009bfe6c6417f0029aae1188b362cc8b2e3449f127cd8d8a380859d04ddaf613b80b20029aae2cb9fe64268ffe03a894a2589f126c140830029aae1ae86be6a19d2a6c6400b0029a863488339002c0826c38cd20ce84723078b322ce8ba201c800a6c6813669583ea6bd817e13f825201f9c5e41d908a7d591b60959ad2119851603180528a786d252c894a0f7a1626c0941e6c542f74a992cd095cd2a916413704d800a6c6833a11c8b362cb82561c28f6e1668f3632595a5095c5921658a1e67041370bd9b060029b1a0209b0e0ce8c1a2e68c0e2e29b0a268895a04d807e68f8a360f089e25c241370209b0e25684720ce825602f8b362cb813a04d84de1e191ca3cd89de33f9b110bdc33a0029b1a01c8b2e022920e25280826c38cd20ce9af613f9c5e42282f646d9ad2858851635f42570a1817f1648f6e166400b01c80826c38cd20ce84722cb86da12290867c290a2002823205f82860a39a3e1669b0a0f08bd20679b06276808a904417f00280720209b0e33486da12290864289f0a0ce9a566bd817e6c188ea2569b0a) (ReplayFast.packedGroup 6 0x4ddab613f9b41022cc1a2cb8c0e3449f122608a3d020c082002848a0229a7e04d84de13884fa6a09a1635285f68694137020800a122814a0229a7e04d9a4a1ac847a41d9082421907a407911e7c290c20659a8215087a2206817e6a44137122808a69f814a020800a1ac90620be87a22069a826a484e2079408b1228082002808a0be813622d846a060906220685a2676860205b83c26b682ae2cc8b3a0bc966e14c80fe09a94910bccb2e005966216e88566cd413702283ce1228082002846a060906220685a2676814a1e882fa04d82ae1ac8b2e40e880e44695521cc9ac222b8eb659e80165c042af13882f104dc6b204d9aaa079c47a116908104dc4de4aa8455022c48a020800a02287f20f381e60ab84de04d9a4e69484fa35285f68699a1104dc48a052808200281821f4900e55485a2137846a67681361318d4a115daaa13f9ae904dc6b21c881366aa87421d742af07987f2122814a020800a375846a06086b22cd8b320ab87d24039012554911e1cc9aaa352854232f85a21e88cfe2018722227875a6ae42af1fc8dd611a86b22cd8b326939a5211e8d4a150908232f85a21e8911e33f88061c8889e1d69a61079c7f21228082002846a06081e6122814a020800a11a82ae13886b211e907a43090867c29076407819669b8cd21ac88aa20442af0609a4e1f4900e42582ae6b084f209542af1fc81e767685a1022c48a05280820028b2e02284560799a4e6ad86ee6ac814e08f80ba15e82ae6b184ba13b84f26869ac28489abe23089ea3f344bb05384ba401942512ec0ba1159f563ef8c7691641e71ac84e211e90764209086422907a4078fda4869f0a3fa90c20659a5e15e881a1bb870a69c9a5a69e8cde0ab8eea4d5872a69885fe7b1801e3aa8f1e37b8f1a2d089da2798f5a6999a6a48c9a6d065c14e08f85be02e87d20798406410408b122814a020800a06084ba15e881a37586ee1c285426aa9af26b59a526bb814e08f8fb641d908641e901e3f69f0a3ff90c24fd81964a289da27a9ae66b8854e007808a1599a1e16985fe13e80ae4109ade20e81e5153cb2e48c890e6ba894a26184fe5889a1d150cd4a17d9ec600ba15213444bb375846a1ac8b362cc9ab66b685a235285f66768cbe1319b4204d8d021c89b4e4219b3a1d090a292b84ce1459a29122c08200287021c48c0e86f43fb142941d067c02e7b141378ea848a3399b5d020c0821bb8135052c06a0199a7d04dc67e020c14a1ac9a8e02081366c884ba6c983ce019815214d818209aa46a403859e14d819e6ca99da1188591067d09655486b2067a3aa6ac419f3718b362cc8462341848e32f8d4a6b585aa13c825659886126964137019815204d8541020c14a05480826cb819e6a340831bc8081067c066067408306085360fe86b205286ce0549b2e6b59ab202084e243243fb15383fa05281521ac806617186f21bd86ee6d29ab66d38082339a1cd171c1526cb9b2202090aa55485431ac87021c29ab21509b310fec8aa0fe454f05281521ac9a8e6a880821bc86f642a9a7e6a9955286e454333984890fec14a05483fa34f85426a39aa26a785b60208e8a7c390be19484fe1bc9a7d150c1521ac806612e83ce15087a215385b602085c642c9f0e6c99b2a7c290be3a287d21949a5a1378746181a1ad153cb362ce8685150c3ce01987f205485361ac8c1e201854247b911a44491221fb868a16985b616c95527c39f0a69d854e91aa1ae31982621229a321439ac90fecc1e1fc814a14d86b21a083fa1e887ee1a291ee16985b616c84da0339a751a1db2e8ba9b510fec3ce1ac84ba01987f2054853606085c66cb9b2602090b27c2a46a1f482626969a2618183fa16446831fc814a6a3867f14d81821bc8591171cb362ce87421ab414b05287ae30787f214d86661fb854205486b219f9a821a085c50bec60e0be468316985b616c9aa20be9a49150c7f2054853606086b20f38592123966a150862e18aa46a86c8805150c15215091ee42c8642861467f1ac814a1eb815216a85c715090ae116d11e05fc8aa7c9414b05486b205287a21ed817e01a845a6a49a961c288ba6a98ce6122907641e9f0e40790c20209aa21719a8213885aa09a88b619345c7054941e1828d4a1d185160be84da2259a1669280aa0f5826216c81e5116c17e01a815211686b20ab85c602090aa42c9552435847a12284de13f84e231a8c6e33986823f7872602a86861c2867d1a1dada8789b4119fdb5e5289af1171c17e19f806a05486b21aa806a05484fe1389aea6b689561719af119fc17e01a814a1ed81521ac867e6cd870a1719b5519fc17e01a81521ac867e1a186ab04d87311a1c4de507467f01a81521ac9b4a1c29b62171cce6122813704d9085135cd4a18284d9131cb362cca05d0fec50e869417f054817e0fe84c6370808242a90b27c2815214d845a06086b22cb87021c4850a6a49b4e01982ae1359b3a34489da167819628482726cf44d73ba90d62308ce2))) (q (q (ReplayFast.packedGroup 6 0x3f9cfe648e4fb7390843a63c4e43403876e1da46971a5882a150a0ce3848e063048fb66198e423e4500f40382f11a5cf261a5500f1da843210e94ee558993665ba44a1fe98a2403882a1e18e4a8649fad1bdc82a1bd87121c590722db903a11aa29d2fdcbf670e501330f83d231f818249099d1403d8a218a878661750072488a8e7be435f0d7990220f98812fdc63a19295010d7c83620c987907ec8922fd835e00a81f93f8cd3257b8fe13f7cf9237f9f013f6dc5a6df9dad1dac43a1da4fcf0f09cad3efc43a10193293edce3a88848077b190622014f8b7b1801e8b64f1b00c834e80e4ed7165a3361674ebb26da4893a8d9566588aa66574e9f63998d62a998e1150c8d21504e973a99df53a2ce6a00a986d307cc1e0fa4b7319a9e9682990de2dd8b728c24b5f3888b5d395ce2a2934e437c085628bd4e0f12d92392eacbaa2398e0366a843a67f4bab2398baa339d9ae10e9a012eacfaa2ea4bef1fe839a20f866a7a89bfa1b79e961cb87be0d0834a2fb8f623d98ce612d853a0f4806a48e4db307d80dd2eac8e62ea99a5363c8864504b6b1389d3d239c8e62daa0ee5944b6b239973e36386fe2da49cf2738ddd363c8e65d097463e9973d348cbde049a365239de862394c775ae85952f4e38e0a848e783b88e61bf8d21239e0ee3638d222f488e631d97cd239e2b210288e636c9366680992e20980161e0985686498ea12b87fe0758dae56d9d8d36cc40a6264da70639239348d06e10d8d21363d7926594bd32f499fd35fce0a3638ee1349c01a5e14a133048f81239c8e6561973d239c8e6587a0ee2844d2310097cd325cb0606d82a60e08c95254cd222548ba9348cd2223b4c973858b064d49fa63254d2310d8c6641b4ce30078565325cc960a9829e84890623b5495325488ed325df121664c7b2c18e164d4a1223b84953254a0ee1028c775f48fa65f54c672c1935206da01a84882a52eacc662ea48e783b88e531bcc4e209a0f531ac82a5a04a4322e8599254ca422544c673eb8fb268140d3034822d306ca8600a4bd310297d1069c1a67e44bab66a8fa666b4b6b107906d23bc8ee5f099de102972123bd9de83b88ee661443f049843d23bc43a5c8471f23b9f161c748ef58e956a8b68b69203d91a23b42e3024a4810b6c2da0b895811bfce121bf47672f6838248246ff1bf88261e288be1e08f7e1d98ee23b48afa2ea8bd23038c4a076880e3e380fa0a58612215a0ee928a22a90e480f2098f7e1bf87822f48c4a07688be1d98ed21e2a3362db85fe7a1880d2f4c8263e140fb0e280f92eace463b447672098f7e1bf878a1d9878281b8daa3658b9b3128f85290c6fe1e287662c1a01a38389ae2904b8b1b69de9290cdaa33c9f691d9c1d61bfc7662908826384859e06b8f7e38e8b6e60987ee31280161bf47672098a422db84621d94b3386ba1a20a5425716f865e0954b2302c8d2a8394b0370f9d1616c9d0d2b8ddca1729c5122ac8d222a4a9f2b79d6129ed05a42f4a7723388d229d8029291c56e0a548172058f85290de86290441710b841658b4a4311a876528fcc3a5194a130ff97cd203e266928856e4ce82951d9c8263848f7e1d9a2b24c895e661d80163818f261c49866203a26526bceda34c8ee1255cc4a3c88f8122ac8ce22a8029245ce5600a8e41243c4f213b9b8122ec29a4188ed91d9e0e222e876624387723848f7e4cea46606b8295217c5be758485b59d95ba0ff97591d9e0e2216885e2438e122098f7e1d98772077933a919801a06ba08608b490f838884e2168e122098e3a3df85961d9a266076891a23acb2e5b548e710b840a56a48af531969922acafa29e44bb12e9795227c032006832920ec2ea30fa0927dd481b10b95a1083dce273241fb08381f9204caba23689f5203ceda3b48b0a8a4480705d83e91fac01e4c147db616841e5d747d300fa0fd11dc7d252c84765d647d31f4840210294e11f4d47e10796751edd676108966d11dc41e10d962d10fcbde7f441ef07ba2b9104c3520e3440f11d841210f844210397b11ebd57a1eb8fa110fc47610f84111ebcba62e48a9d1e9cfaa5d2476b58a842a5d344473868a41104c476852844610494c91bfc6fe8b6475b336806e239422305b82211ccccd21409e811cad98e678843a5ca47238f797a11c6d9ce23699fd1c0c702622989e3ea98a11c2c2be0da470711a87da88747031c0a07662347033e98fb262446ef3e18c4e06f46d300a924a39b46cf09285b20559f2219546bf5f683fe589468b1a295ad1abc01a7ff46ab0ff868b102840251c442710994c91a1c2ea829468338581b628f42db0ba82da582467f0079ff5171c40a5ee457b0d483567f3454f19a9915150c8ce00a93220868e4e2a144bb0ff95f9122c41e522447b10394a50b8c2e25be445b33d8cf263d445758d843a5dc40d735480d50bcc4060bc42fb7ce838d0bcc43a5f742af3419575079dbc213d9df9065cb3a726417f1e18fa1052c5ca19540830208325) (ReplayFast.packedGroup 6 0x8d29eaa128a06e6e98d1525cc0f27e8959a63b996a50f904283a8ba924dc9722ec467337080b234b85d612f909e38b44b3044a3e50d7d5e641b409f0d89f9a02740df7e983023f0409f53b809e1e1835e037809e12c843a03c87fa20a8faa864a31261690127638d6e3d699ce19c9d9912cc35e027932212c46731c59fa512cc82a38484b119bcbbe35b88da2a38f4912cce3a3c5a2490d7c0de027878603c843210e835e3ea955d0d7c43210e94fa54694e212b92721fe835220a8e1231a8e3a892a19238183ea3c9911a1c58f92727a01e0f099c270340df0278786027843a61f98fe60784ae18a88b220aa19275a409f10e80f2226866e24d90d2048809e61c87024db986a384a0ea40380de626409f24d866e03c8faa22d90d204888a60d483a60e6843a0d7889a027959a4e498ee50fa0ea19a8baa2f681127f58be68f280520b381f60a5908206081b641199e231083d1027c93619b88b6434812210e889a7e5873a12c938a63998e23848c4226e900e03798d663a8a8e2368e9e63898e66358a8e24898ea26e98aa4e1938e2f98ea202744b324d866e22d90d2048873a7e588a610e835e27c93aa4ec93ae64a992638489ba40380de648992e2488a8e12c82ea4c58aa680f86723f149f3048873a7e580f210e835e2268f3e83a866a29499ee50d943236988ee38489ba4038b522a3809e2e48f92389821245b917241290e2442912643e9bfa1ef8bee0d2872e3d98f6214e83c20b982d212d89f290d89f9027c3522f9a3ca0279de27779dda27a9c164a3828a3f54a53048873a7e58bda2f982ce384900e037a44e119846a506942a5088efe40b8a51234c8ce234802a6e582062a18f8e0fd493f2cb8bea24f8bb13a7cb923e48e263a782120f0a2ce45b4ea30b386763a791427be40df4c880dd24dc66e03c843a10c889a546950e49d927224da0ea41b8bda1e384de3ea88b62b2955e5788e12579a02e91386fa7f19de23b49de60e085266efa4b2744466f03c843a0d7843222693c64f393d24f298fe54898b23cf8faa65a91b238499621e38122403873a655995e2a389ba037996612c82ea40f8ea219b91433f1931512ccc3e03c8bbe12c513f482838d3eee33a3ee8211037c3520e992c2044a44e7f5a42a7f180522e98ed207d93a603747cb12b872d1a1cf6614f87c912ccf121a1434b12c83490d8c0f23ea836125dc97636749cb02c93710d8c89a66f843a226929e58995ae3849f9a4c098da20aa24a38e86f60d889c91cec1b68f1434b0d287393efcd568e14da730f8c4223b433337f9eaa3628331357cd5e3694c7b8ef82a1290ce1631e81b62904bf72fd9c8d1f3c7ce7e74d973218d95111cc4e1114adb0188ad92e8c89a4ac47532e88751082c6fe0824e433ef92a51f3c8ce39046fb1be87cd1ccc05e1cc475b27a875907fc06207f512323996f9447c096814511b3918e3e393802a32f51130e1a1a9436d32648850d70389d01432c46a73450b773683c270a504f7a2a39d37dd63a164494729285e655f49033d1a3691dac892492474f168859237d856517ac1c217a46931a490710bcc94600b83b503cc43a10c876a41380f2680956242d90ca0bc835a2f68b2e51294524b081121de83a661787461d38bb23128e1224090d67e99ba1435cc4a2f683020e080523f089421c79f5a8a491cd432c2f21da80f26808bda5129452413889a0d492c204483a60c495e62f987ce0c08382384a41a0148f923b481f62e993a68a349032c188fe4d481b638589ae3b889028f58da942dd5621daa44a0bc50b3567963a16650af3938afa3e48df23b6503326e90310bec3520e982f9390cc9232c8e4142acf523e48e46426ce3e3849f59413c0f22268baa10c843a1da82f255894525129a0a2f683520e981124b0882e41398a218e88b27e694ee0c48c4a64d996e63c8be657a82ce0c098b601481f642090de1b98efe9138f821639019420d0f2441872e1ef85d2715504f1da82f210e84329129561306c8ce2348c19410c89289e4be70d48be51f3c7ce62d503700a8afa29d46832c1868140cca8e7ec502f8c6916d408dfda3a2501f2d7931d404d59a62784ae6164fb7625992612b984d3aec1224b681d23668eb93d0cde238e4f170d586f5390c916234a06a00a4b7327a9d850d7c7fa20098b103cc2f210e80f210c956103ccfb63909f9a64d944a51488020ba876a30f889a91294ee628835e65b839a2dc8efe3c18f1622d8b5e67980f20f48f420609a0a490901a404820a67481c246199f63f9c9222a3916a49340f357a996e08c9936511944e0ba836e411904e43c9106463872e6fe8c7e12d84ae3d999d246a8bde0498ffe8f280f26ef4f43390876a53b8c3e3ed88027e699360ba996e2dc8efe2d799e63c58f060e695ea912835e628944a51494465138b260f48182063818640681c20819e9267da28226e916e45c915e438910a43e8f662fb872e2e08f4212c8fe5406c3520e983ea0e89f3a0a5500f366a385)) (q (ReplayFast.packedGroup 4 0x27c43a101836202780f21fe9796200977229484337e186950d8c406207843202780f253283628d18a510d8c3621de83621db809e5d9975a03c9772294862a03c809e4cb932a0d8887a42a820a5e58c668d497ce5f2839a20d91965f18da63898b260ba9f7631589ba2a9918630297be42e87ba17a9f89207c4060d889f21e1809e0d889f20c497ce30f80f210c94ca207932e4ca975a21f8faa5f68e524c4a3fe0828df25f197ca3b68b0a19b97bd27cc09e10c94ca20797820d880f25dc90d221f979683a97ce2f68a5231297965dc932e4ca93128ff9cb23d38f468239f0237c9bce5ef855a82e8efe2f390b23559ba281082ce4ed487f0278432532881e03c8faa21f481f0d889f21e1809e27c97825d9883e226975a18a84ae864881e2259d6d207c81e75a49f322d809e5dc978203c932e4ca889a43489f2225979683a97ce32a8a533ea97d927cc362048809e5dc976620f80f23cf932e4ca8faa5f689f25f382ea1ba903e11c8d5614c84822088e1242b9b1e77b9cae4038ed20e18f8e90049f33129d3125cc1268f8487f7e197d9085cd567a6409f10e809e0d8887e0858f527ef421703c8faa085889200a89727e89fbe20a943e3e68f4e3d1924a) (ReplayFast.packedGroup 0 0xf31238531)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,55399466),(3,14315832778760),(4,32936921749),(5,55673513),(10,105667),(19,4349683835618021521),(32,14524141822477),(34,8319551822711436),(39,17054232),(45,261916201989457224854777549564937),(48,11565176787588),(52,7261679221546634),(53,4439156313267195542),(55,1007721549206760875955332),(60,15967256398984),(61,4088545417140809),(62,4439648897692148361),(63,3500750621911618697),(64,27835835015),(65,6978554304994439),(66,4186954117812400775),(68,14657823253125),(77,4186777297999651369),(80,13766483845257),(81,8670227179314823),(82,5480325431005552655),(85,20493046666767),(89,4367909821394797709),(92,32131618447),(94,27702433451),(95,25817338526),(101,28368791731),(102,6838640511356036),(103,16448965138055),(105,3699788614818142854),(108,14114511200901),(116,16588423123601),(117,27028435601),(118,32945055924),(119,12943464930955),(121,4185964470067024423),(123,3826312857559310479),(126,23530651268),(127,22279761463817),(130,32400831633),(131,12803066852381),(132,22967089928777),(133,8704378871820905),(134,13423693340815),(136,7259960828305030),(137,14179607584911),(138,52765675557),(149,1034911435143677485071),(170,16863704746637),(171,16317296233608),(172,15238272583739411),(174,14592593963652),(178,12252775786643),(182,7472301440264725),(184,16035841395341),(188,2125093585144151357074),(189,25812614172),(190,1995748864086720455825),(196,55929497),(197,3843905110712587398),(198,12390349482628),(200,28501422229),(201,122067),(203,51207214),(204,1145002526222820661609608),(205,12528158519831),(206,31320001156),(210,10915272581733895),(213,10947106513543),(215,4348308750013081616),(221,12003921557465096),(233,21380014731),(234,3970570573866694303),(235,50680372),(236,26757124263),(246,558200063828077570197535),(248,57771713),(251,185125),(252,28639834772),(254,32128192165),(259,25811300496),(260,14864787777672),(261,11566103941145),(265,5569039287466521),(268,32395586206),(271,15970754441873),(273,15764327860364),(275,20438893087),(276,39209685029),(277,12390729279518),(278,16042431721685),(285,22590070824),(286,9908497692697),(287,1832547665070607),(288,85655),(289,3912687435666954),(290,6413464358108700),(297,3736558609911311),(298,15692244011652),(300,1007656318752479142023302),(302,6555171312137245),(303,10351220965264902),(304,10351222039006726),(305,8636626986706594),(306,12530342776454),(307,15829952975015),(308,15828877659782),(309,16449638321798),(310,15829952974470),(336,32397679774),(337,16862759955090),(338,10505161318092839),(339,3465174675215903283),(340,16243078553252),(343,28641159828),(345,16105367754378),(350,1792258112626897789572),(363,8495403609958545),(369,6766273249968157),(401,8456229064049201),(407,5318192614606393360),(411,1117688337233120350749),(412,3948283317734921),(414,16524545215656),(415,24199113355),(416,16590975636625),(417,5660290128466959898),(418,5569595503032856),(419,63794869),(420,12874877315219),(421,16586540145822),(423,12806297577106),(424,16655125670067),(425,16654588274322),(426,20438859293),(427,24199113351),(429,8597929985124405),(431,8455127409147933),(435,2021451102655880713),(436,2217922979068116565154),(442,4263158245247005),(443,8316450438976644),(445,4422020424410145414),(446,13150835009173),(447,63275665),(448,32262675502),(449,595945969281611906607306378),(450,6414434241162886),(454,4330928488111446597),(455,3970782161138700453),(456,7050089789165632),(458,16520105222220),(459,21311373730854),(460,39219120649),(462,32400286344),(467,4348097507957479562),(468,30914203287),(469,3898512425235590278),(470,22279759104525),(471,16448427479207),(472,16930540701334),(473,7755226541011593),(474,15694124893343),(489,16508939960860),(490,16933632445590),(491,8706509853786270),(493,13216698613276),(495,11052161512006698),(496,64583343),(497,2202018058281445919),(498,10911423350201897),(499,4348800437873095313),(500,27419025549),(502,8455815409192977),(503,7755020111804075),(504,25550747299),(505,16243347257010),(506,28501420683),(513,8421870150696598),(514,25028951071332),(515,5782654701605),(516,5984763572326273548),(517,31733154491),(518,3356247711948487709),(526,2182737021564630028),(532,50690235),(534,11566118387752),(535,1737062235410834150415),(540,6556823552086183),(542,95927),(551,28501420679),(554,32397664910),(555,11978435248174),(558,2227091390084445182088),(561,63281859),(564,14869621189777),(569,55673428),(570,55940250),(571,28507678796),(572,8318177032639689),(573,16451657373322),(574,1118157802722487996950),(575,7508385767961233),(576,8566389630135454),(577,1007758352869412511491210),(578,15696548434117),(579,4184345987472707086),(580,15695473642116),(581,8531211577286306),(582,27295046827),(587,16589229753506),(589,4439156316898167446),(591,2273280591198275316871),(593,2021525393510518287),(595,7614145052117161),(596,14581570246685),(597,63810236),(603,1071787896534285455880),(604,4349647685546488465),(605,2273281190503383671446),(611,16042559885449),(612,11970669802986004),(618,15970888681608),(619,32408456912),(621,13839371951271),(624,16383207119502),(626,1298869034054594569),(627,16386972556970),(628,27835835019),(629,16108059989642),(635,3981685824983572),(637,11688643994617868),(639,49366668),(641,31865277069),(643,8390194910039181),(644,64067260),(648,11442632167835724),(651,16314755527821),(654,16245767637132),(655,23380213668425),(656,4348943448882628753),(657,11773214530696),(659,11759152459977801),(661,11759150178277902),(662,11759150042456590),(663,11759150042745870),(669,62496963),(670,20965222272527),(679,1390112808202592697209865),(680,13150431831698),(681,3876132708717076),(684,8458432946446417),(687,32939009701),(690,60141781),(691,8458432946422353),(693,8670502058013839),(694,3912966614556169),(695,20218437193225),(696,2198555242800705986090),(697,31998188233),(704,3392699552106569252),(712,529875304121149771747844),(714,16038668087956),(716,6415535501550220),(721,23380216818244),(722,11969020535539732),(723,11970670340647444),(727,125133),(728,15147331848340),(729,32805040788),(730,1921853866328222618151),(731,32395842724),(732,1811173474249858894861),(737,6038981728046451734),(738,4401779703401171477),(741,27953996297),(742,61975228),(744,39919681),(746,32267872285),(754,32125832847),(756,27955369608),(761,1995713540421058898065),(764,13766481484425),(765,8457466832547889),(767,95903),(769,32408983657),(774,62490254),(775,28361698446),(780,28507685469),(792,25028950543948),(793,32402152081),(794,63281845),(795,105153),(797,4258588601455024772),(798,3753831811286377102),(799,23376050819604),(800,7011619336587609122),(805,4348943240166978193),(810,16590033222818),(824,16105367754373),(825,14594330372125),(836,28507736741),(840,3826349694823768708),(841,27418237575),(852,15903245291158),(855,20141635867076414609563442333044970502),(862,12674428250394664),(863,32406610121),(864,3717733874805537309),(866,4367733621030212258),(867,49102478),(869,32944007348),(875,32273436840),(876,3572702457211719815),(882,16318114931866),(886,28506649177),(892,17006119453858),(893,3970782158983338117),(896,8458843629594653),(897,32406599861),(899,72387547954521570502969265753092),(909,25166390008878),(910,61962395),(912,42810433),(914,44101672),(917,6020791612624900655),(930,16662251265698),(933,7331283851311152),(942,583724235251444803854217873),(944,32140284584),(949,8636414238479528),(958,33081648818),(966,2273100447006618366611),(976,49362541),(994,2264038146959299399845),(999,62489271),(1000,50412696),(1005,3681352831417227303),(1006,293080321850639226738347076),(1007,16593122042473),(1008,7085755747341444),(1010,40965560937),(1011,6624840500918797),(1012,201485),(1014,4294053208595128367),(1015,16387104933026),(1016,8460704583081128),(1017,28391767314958),(1018,208749),(1019,6992122647398321156),(1022,203529),(1023,207625),(1025,3665026476184084),(1026,1921456566119264700936),(1027,16593122054801),(1029,10703760611107368),(1030,3500504126088092812),(1031,32805064857),(1032,8601441393008290),(1033,147315368538553383839426681022998),(1034,151333),(1036,22962928652814),(1037,32408962705),(1038,32395839628),(1039,4265431901956637),(1040,14663332742303),(1042,213789),(1043,3970782161945043085),(1044,219933),(1045,221981),(1046,26737658318351),(1048,32126883471),(1050,4261370867760654),(1051,28491950096),(1052,23932512403),(1054,201509),(1055,3771846210603000457),(1059,40026002959),(1061,203559),(1062,8495888554362018),(1064,207685),(1065,15146523645579),(1067,16589227902097),(1069,4185965305452853277),(1074,6837817086647940),(1077,4186670233060135433),(1078,16868674216098),(1080,213813),(1081,7259957204163209),(1083,8495544686970018),(1084,211767),(1085,159541),(1086,215863),(1088,1996002546301737705101),(1089,211771),(1090,213819),(1092,4421704454950695573),(1093,22279762250253),(1094,16662522611874),(1095,31327619725),(1096,28476211228),(1097,213837),(1098,33213237381),(1099,187185),(1100,8670227180917398),(1101,2111701426682226692),(1102,22279223282185),(1103,2033040466503010692244),(1106,14252096430734),(1107,2183160955518882316),(1108,14320673301134),(1109,217929),(1112,64586427),(1113,217933),(1114,211791),(1117,217935),(1119,2697482941874086889988),(1122,22588444689),(1127,7444104811786046486),(1128,215929),(1129,290681581417453893118873634),(1131,199535),(1132,4348766559171064465),(1133,208745),(1134,208751),(1136,201581),(1137,20217631100425),(1138,5232362016805),(1139,15965241806889),(1140,6765857837428753),(1141,156453),(1143,1034984973989260319760),(1145,32400839881),(1150,27983888042060),(1151,171853),(1152,16868545252520),(1153,1016519721563463126084),(1157,203637),(1159,2111208842106776068),(1163,64611023),(1165,3357094072058727044),(1166,276136600307031751799606276),(1167,1034983492737714888708),(1169,20080190573060),(1170,15694128832162),(1172,32252174448),(1173,4257672156356307504),(1175,16386971722288),(1182,122055),(1183,64084161),(1184,20080727443977),(1185,11565310955544),(1187,14592727393421),(1188,2183901134749723156),(1192,20080727443972),(1197,33213237395),(1198,63282893),(1199,3627662030991076500),(1200,3843905729190507153),(1201,16515248443420),(1206,8494304110138001),(1208,14319869312144),(1216,25809723488),(1218,16588957894801),(1219,28639587993),(1220,64610991),(1221,1948551218563944980),(1223,16796194279577),(1224,63276689),(1225,63283395),(1229,1299467168106156550),(1230,64309897),(1235,4329377489521758237),(1236,32400312465),(1238,31329689737),(1239,6909078241572869),(1240,12674429190720552),(1241,98999),(1242,8703759729908894),(1244,1298869033782743558),(1248,12047289496209),(1252,63014465),(1254,13213488152592),(1257,31322889383),(1262,11978432912009),(1270,28103220877),(1271,14458119876249),(1273,32530856627),(1287,32128192679),(1294,3717098084220822031),(1303,8387100381109406),(1306,7262022815260301),(1335,1903695497771174088720),(1338,12814753958238257),(1339,49102489),(1341,1097399799597468485443113),(1345,119527),(1356,8495473414709892),(1360,170825),(1362,10736458318222340),(1363,1034821363151129550852),(1364,203557),(1366,3970004593401469572),(1371,1876493624525727752),(1372,6838846670840452),(1374,50412688),(1380,41496696),(1382,32260022326),(1385,14521590422153),(1388,4329025233484004381),(1389,7048435559879264),(1391,8455815419715624),(1393,28369562253),(1396,32805061268),(1397,3898511326529268870),(1398,3391712454533980680),(1400,16592046488738),(1401,16590033221794),(1402,6556824343986227),(1404,12803069782666),(1423,6555170238657564),(1436,8458015777018396),(1440,63281852),(1449,16593130200719),(1452,2227092236094366883983),(1475,7261737586039324),(1493,3464686359044706333),(1496,12390749988892),(1498,8456227726056465),(1506,6556824343963164),(1529,1034984973989260319784),(1534,15696548432516),(1539,16034633436815),(1541,7226149638314630),(1553,31326309001),(1581,12806297577109),(1612,105147),(1622,2217218724401391112250),(1648,27417975433),(1649,11758256689549838),(1650,16937662909590),(1654,16455825729186),(1662,8458431314838094),(1675,27567411857),(1702,2021204811648344079),(1756,14252096437905),(1757,5005819829559822),(1763,32400841414),(1764,4330823359679242889),(1767,14311925762056),(1768,3970782161138690180),(1769,60132028),(1771,14539262906885142),(1772,16588422853265),(1774,25953123993),(1778,2217381560155772361868),(1786,6768549871301271),(1787,595927079562985032340026518),(1788,2143575159334322085929),(1789,49102486),(1790,5660817893913029149),(1792,9638992945679),(1794,30659676804),(1799,32943220404),(1805,4403688948722071564),(1828,21381067406),(1836,63294165),(1841,8495544683552418),(1843,12529940123279),(1847,1108825958292836601350),(1848,6555170238657565),(1849,6344064005859357),(1850,16524007536808),(1853,13237654558633497),(1866,32927468181),(1868,63289531),(1878,8390120394246725),(1885,4185188839238423078),(1896,16589230017681),(1928,16313948932745),(1944,33213237383),(1951,14038809516682),(1952,20079519484420),(1953,99003),(1954,29583022731),(1959,5588619562386745881),(1961,25550470806),(1962,16661983364258),(1963,3970570296564982922),(1964,16868545252552),(1966,25028950542379),(1967,16178660071066),(1968,5588725115503012374),(1969,16448965138058),(1970,1995876162727504056454),(1971,16383207117454),(1972,5984022775561750540),(1973,213845),(1974,16455553885338),(1975,55933109),(1976,3500504126356786308),(1977,8460704180427947),(1978,16524806543015),(1979,16311526184591),(1980,261619953289292855430646852),(1981,15146515510411),(1982,1876493624525753364),(1983,187173),(1984,17005177570466),(1985,203589),(1987,199467),(1988,28506688165),(1989,27432946341),(1990,174925),(1991,7444104398663094806),(1995,6625946055496231),(1997,26488164517),(1999,12013898791170103),(2000,2021310364764610575),(2001,10387094950403112),(2002,8423450695245967),(2003,32130567823),(2004,13219550802069),(2005,199463),(2006,4349789663881692322),(2007,28240091802),(2008,10915477798539807),(2009,20287306650724),(2010,64086733),(2011,13665638924211300),(2013,23380884744733),(2014,26749511816),(2016,3897877869583739016),(2017,63272623),(2018,16588411839118),(2019,3027305320353377849926),(2021,32400817809),(2022,93855),(2024,63266463),(2025,13833995626641),(2029,4185189390202458662),(2030,12006201807130712),(2032,17005043355816),(2033,8636764689630370),(2034,10915272581729305),(2037,28628559496),(2038,64087730),(2039,14039616135309),(2040,25543128217),(2042,16797136160921),(2043,16039071025805),(2044,5280543270716836868),(2046,1043666891110413513750),(2048,64583327),(2049,33201667738),(2050,15695473642125),(2052,58032809),(2053,14595962014349),(2054,32407394961),(2055,33191962760),(2056,8460704180426383),(2057,14866129954951),(2058,11759150178250254),(2059,4348977666343907988),(2060,1071499419523797518348),(2061,2093475991198667276),(2064,13237654558650423),(2065,16313948932740),(2067,8531072656442530),(2072,8706646346123938),(2073,520199608483262426000398),(2075,61196988),(2078,8492790802639522),(2079,8495405637407368),(2082,8706510660405393),(2085,548792224456107534854156),(2086,23380216818196),(2087,16042699105430),(2088,150285),(2089,1071571583011992658964),(2090,10915478337514015),(2091,3958955616224134599190),(2092,33081637057),(2093,2183901960995908116),(2094,32408457391),(2095,64586399),(2096,7048439730082438),(2098,8495682662011024),(2099,63289532),(2100,11759152459979278),(2101,14038137640073),(2102,14041762306697),(2103,8460701361315983),(2104,99006),(2106,4263158111562269),(2107,98975),(2108,4259644135578359460),(2110,105148),(2112,32946890917),(2113,8530729332982897),(2115,4185188839240523305),(2116,4185189390204296745),(2117,13237654550507049),(2118,3500503850672786564),(2119,3947871805906959),(2121,2217904012901363059849),(2122,2021521471400058893),(2123,20079519484429),(2124,10316732260993100),(2125,20079519484425),(2127,4264467271281181),(2131,10351839440555526),(2133,10351839440555535),(2134,20218434833935),(2135,6489131755068493864),(2136,6489096157701104168),(2138,8458639374359177),(2139,21654971114534),(2140,16447352950406),(2141,31686674957),(2143,13210262453789),(2144,13215377424413),(2146,4367733418490417319),(2147,37782047),(2148,24473325735),(2149,16517133812278),(2150,16933228982933),(2151,16035036089990),(2153,15828877659785),(2155,12530342776463),(2157,16448428265639),(2160,8454709719612956),(2161,20493045880330),(2162,31320526473),(2165,1958964517782580133918),(2167,16378768200327),(2168,16036109831814),(2171,13426109235776),(2172,4204719950711295108),(2173,16448426692233),(2175,13288137905831),(2176,16449638322343),(2178,8460704715463823),(2179,16036111405223),(2185,5569595503295512),(2186,14179607584389),(2187,8457464676663872),(2188,32408395369),(2193,14871644696217),(2194,64086709),(2197,14320680120977),(2200,3537448471198988335),(2201,8319617452301476),(2202,3392699689545523247),(2204,4402422312391178288),(2205,33199056530),(2207,32400310971),(2209,1996074744839839223940),(2210,3627661891941509265),(2211,6977933679333511),(2212,31602348200),(2213,8703758244849809),(2214,11978433175173),(2215,6836920374336134),(2217,55909003),(2218,11979107934351),(2219,15146913442949),(2220,98991),(2221,11971014608316948),(2223,16315023723157),(2224,8494578045902498),(2225,8494579792312482),(2226,62489275),(2228,50690231),(2229,16933634019990),(2230,16860475116164),(2231,2272739312683850210951),(2232,62487735),(2233,16864779537037),(2235,5921439236297348),(2237,16593130984618),(2238,7614279934628007),(2239,49007579173),(2240,14038809517709),(2241,16524002021513),(2243,30645766805),(2244,32273430696),(2245,14595962014396),(2247,6132957785691273),(2249,32273420451),(2250,2181821884297657873),(2251,4331669298059251862),(2252,3898511325723962502),(2253,16860475116173),(2254,2183831177381321289),(2255,11407241090701833),(2256,11759356201950751),(2257,63270575),(2258,8636621202480802),(2259,16524545215688),(2260,122039),(2261,62484143),(2262,1921998830070982023740),(2264,8636282440346274),(2265,1996074709655453241476),(2266,8671942746401950),(2268,16933632422535),(2269,11971017158466116),(2271,10458262421020),(2272,3140426219502459932),(2273,16593130197649),(2274,158493),(2276,8460289044455561),(2277,39879199),(2280,6133578140294794),(2281,21658063901204),(2283,54368913),(2284,16588946611340),(2285,93871),(2286,8495679036007052),(2292,1958964513591634729536),(2294,10066998415078414),(2298,16524007541416),(2300,14594320924703),(2301,64581287),(2302,32408967825),(2305,3500503231660363910),(2306,32273447112),(2309,4404009124594541730),(2310,8495886267671714),(2311,11971012995617333),(2312,15694128045730),(2313,3465143418597965840),(2315,20285677914633),(2318,6627054319638660),(2319,8457462799712784),(2320,16386972555946),(2321,13218340175924),(2322,23529861777),(2323,64084181),(2324,577126495305366597022732),(2327,9434636551461380),(2328,4831698640894171652),(2329,32927468164),(2331,16861284100275),(2333,16314754759322),(2335,32927468173),(2336,16035841395332),(2337,31320001161),(2339,3393051811661551748),(2340,7296999017226894),(2341,1736990112672209195556),(2342,1718794054500177688590),(2343,2226097532444121016852),(2344,16105367754383),(2345,6624438387745288),(2348,3948292176103945),(2349,14320667007109)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28690,get4 s28690 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28690 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34b865643190be42591ae02e9d928559c7d02ed18236e80ba2a38e3102eccde4609d8a71d80ba39f84524a89e3601c984646a51cb168a0da16551bb67085a146ade467629cd673780123d69e5140ac7324348cc26f68eda3a7495b2568e2d330d0d21688cc22768a1640a9e5e7529e42337845247e908940ac5a23308a1a2808a1627690d21cc859605881b640a9ab67519b9a74e8dba3368dea47a8fea7d590ce4059d361f7868a70f85ca856865273f889a3f185ee3b490b11a2c5fa1a2a31d40accc21688a1627690d21cc859646a90a659e91be14591ba71f902a76451bf59e851646e9d9278f85c2114969e41e85fa430901678b51bb25991ea47c9f5655484524a89d86000913b170a14d429c9da1688a1646a90d23b48afe3f191ba429913a337896639f91ea1149f568569c7146ec52e2fc51ab6f89bd68bf8965330c73216585a20588cc26f9919701f829206f4cc343487321688cc20a282926de9b9a6f885ca22d8dba33797e5330d0d21cc8596168816206f805601f80966e69be245f8dba3378cc1463d1ba433518317085ca7124d2f3478d2e763513b71f902b78fa15a40a8451429dd867128452172907a43088b6194509f17b93a5424cf9235384d93f2d5a668a4e7f36e8cc34228fea37947333308eda1cc9df677f9e0239f8e9d2fbcbee7164e9f31797491ccccc23b6873216890d23a79e4e09f81b652a4e9f4348cc23b6873216889da06d94aa09f9d3e7928dba3a04cc3330873278089da7459dfe36e8e7a3a0ccde84c928133adb4a02c84be3a085a678c87de1594cc31cc89da1688a162808a1a06d814a4349139052d0d216585a20588cea6ad9d4674e8dba3368dea47a8fea7d590ce2b7814a4059cfe70f8cc274d4ceb43485961688162017917e41d908a41e9f563fa90c22b7814a4058cea2599b467649e2e330d08217c87de1a2c3e61a2496733794e91ccccc23f290d23a787327979e4e7969d4a337928209f89660179086422907a5538b223ff91b643088a276580ea35d865678c80aa34685a61d184d91ccd0d21cc9d467509d3e331827e259a16246d90ce427473343490a67929e562598cd21cc83ee858508317ca3a13a7ccc23a78fcb7459dfe780925e92c4e9f33090d23a78fca7979e5a7528cc64244fcb4348fca7519c7e795814a47587313f2d0d24209d4270f8fca0525083434928241e90c2052908144ede5e4299d49424c05e44e4e9f168828a4348cc23b4827652a4cc31688cc24248e9d44bde4a751827e01780ea252895e7fb9e3d424c5a24249df67459dfe7808e7e92c509302c90d24249e5e7939d4a09f805e4a090864288ffe07f80ea790894a7fb50932b785c24249f5641e90be195827e74f92827924e9f1688cc2165912e7459dfe75a805e77d928242190a23ff81fe77c9fee2528e9e71680ae09380e9451c27e0929c7544bd0d21688cc23b6967a1469cfe7649d8a0178cde09f912d330d146330517b4479141451d11e45191434578eaa450915f7979d462b7805e40a917d450d0a674e9d4a3368dba7d98add3a0c8a216e8651330ccc23a09142451dd1677f9e0239ea4b1450d0d259e50ab165980e42a9d6a3aa9d913a0ce821469cfd3a0c05e1469d6a7649d963a08cde44ec27644bc8b655350d33aa8e9279750b352a969e18d9701330ce7242c90aa330904d33adc727169c8271f8cea53a504f75a9cfe7649d9671292824758149330ce72447859633085a617b904e7459d4674e9d4a74d8dba33688a25f9504f169805e413917e41e90c2434824a19550d377f90bb92c9e01413dc727169c8271b84524759015330ccc27459d4a70f85ca5984cc339c859601793a642e8cc284d9082422907a3fa90c2413880942ecd3e134801a0588daa2c286ed202ddfe2029e0142ac59660390a942cce7214690ab75a9cfe76490a74a0907a4308276427c8b61985083720a4b271f504f052824a78c88a2553504708fa11d345c0be345502f0a094a9404cd4a37585f6899887a1364eaf3ab825a16f9a9a195912e3184bef2708bed3f5c3828304fc7031851e39d4f6718286d13d2d06221e8bc93c5ca2244e4ecf10896593a8c9827c54e9f146980d2cacece8e4497b2ca89a51d5c0c204e897a265875539dc07e0a4a1f138bc9de4724df70a296b22c7414b0928149370ce768574da741690761144d170a38139340cd028024c0b33e8da92fbca4a5cd4beb5a4971e07896492d4c9ea5264a87645988a12b9839294ca6a8084647191983a66c863262249f366299a623699751c6c71a678487f305889221f483f5a3949220dc1ce5bd483320f88365a288325a1483f5b7968e21096cd20dc83620f96c9192c9f25a3864a52049f318f863a524487f8018f95153c54e65241c707181ca5a5481f21a88bd200cdce24690a6159468b165891a309442710986891fee1d65e944270ff84251eed97a236998d17ac402546443b06da3b110acdf690e44072cb904d0d8ced63df409f10a809d) (ReplayFast.packedGroup 6 0x7c08c123128dde344856e260ddf2259c9ea706480b27a89e677c8ea277d4047011903606f40771578075071d632071948101dced23b6808a77f80022028ea277c807670689ea4b78462256cf925798f7e21dcf4684044fb13e972d01dd11e01d9df1202c0021498ed116dd72e5bc84fb3eb972501dccfa8c39cae01d8cda02482e291986f278184fa774408b022855f3138f85022c0020c5808a3b490d2000855e1728f7e74a87123e78f928078795157c55e16d859e8b2a2b238e891a23a801503ac05a03a475770c85c2703455f0228ed2259408b000808a0c5d33a3df408b25690d200085b633e880a1d5972a4bb967a167846236b8da22528d3e34d88763449f36260898a022829a05b81460c5855d21dc87613b9c0e2dc9d91259d0d2172495b20286fe25640830209a45256c0022028eda2c29f161d5800233e8daa3278f7e0fcdd2a0fc45cb1729701251d18276585be720480b0008cfa1d5895a8c3880a344855e7cd480b1d5895a252880a16d859e434887609d88be427894651f495b0008cfa1d59fc23e4494713b9c0e7648b5276148a77669d862d09c9d202c7568c4875600085b64348eda2028b12252898221d8276228d4ae5248fae52948776db9be26f99bd61d68dba27a8cda288480b33ea30e2bc9f1636a8c9e3df83f31c4a1020fc879d1d5c52600047536db9be227a9bd5003db6e09c800d190c24a6db823e6de424b092826270146270989be516dc00202485b61528ed243485ca5c085f32e68015172d7523eb974916dc0020248526152e4663df450714184ee76344fb2d0921d0f7db4e6ce8b426a443676ed9be66ea85aa19490c642f90967c38549072c27657641576ed9be20559b7904dcae216d85b272041337709bde79586ce71e40031688002137813677f9e0239e83660f781ca04c9d6a7cb9dfa13e8eda77d94aa5d28ad22ab97162b9973513edb1e4d6807e030a09e266a06e36a41cb0d9813677f9e0239e85a20a484f904cc36603183de168807e04d9b1e00084de165816211a813204e8bde2b9802a014834e354a1a617c85ee07243df04d9dfe7808e7a0f784fb3b68e9e77d43df0d985961688162465436704d9bc204d859674580021399d6a1409dfa42784de34f875260381cb7169dee0fd88be22983dd04dd0d200085a2165813606d81ba0d984fa172868a16585a200090d204d81b606e836617284fa3b689c252a973618b86425a79702189886e59681ca0a09c751a2c5a227690d228587327519d4a70f9d3a4608cda1a294e91ccd0d21389d967649c4a46089661a2cfea09488b64338659172c4de03181321728ed252a862e190969e87f9701172cfc68728eda52a86421dd970113ec366168813606e81b600084de165816202f8bf22b9802a08890ca0874137434800216585a2058836604d9d4613e9cfe7cb9d426119d3a4658eda1cc9d3d13ec36604d9d4a7518dba6ad85a2434800213784fa7508d1e1a29d3e6709c3e1728a4a0968e3246b90be22d865904dd0d20008596168816213f84e204d9d8e764984676191963b69d8a1ccc9de5ca4137168800243499c213f807e13780c613e8ed27969c7a04d9e561a29e46292972a5cd89de2a08a7e7b39e3a2e38c128058fd66e8468b031807e0a4875513ec00213785968728d3e86985ee8b84367000836675284fa6f9436700080ba1478d3e137859660390d20d98eda1a29d4674f9b9a70f8ada8fa9d391a2c4de60384fa6de9bda172825a292909e6f488a238d918e196451f1479b9a1419d41147c4fe13e9bdd0d9c00202e90d216885960d9868a7519b9a70f8dba141824a1729d42447909e74e9d36336851d1a2c00202e859613f84fa6f7909e3e6451f22891dd0f7c3de590436700080ba137859616881620a285f24209cce03384d20d98c9a15988767a940bb92584fa1389ba9000c00277f9e0239e9d163378dba1cc9bc216880ba29d8eda77d851e2768dea47c955211492a277c80722828a2672b8bee168807e6c7859611a80be8468c25147ddfe7808e7a36e9d1616899c2716894675a868a77e98461479df227798511a2ddfe7808e7a3378d1e2569df21a291da4d88dc2781894a0aa468b77f9e0239e8cde470880902ec5a21cc80026f0807e77f9e0239e8dba7458596058829206f8cde2768a1637aa2fe77c40031688cc23b680ba43481b652a80020a09d3d000ccc23b690d202e85a206d94aa000828279340033308eda43480ba16881b652a967a1cc8d2e276868a3f28cde53a91ea47c9f5655492a2000913a1459c4a0969d893f2de4a0969c7d1a2c5a206d94aa59e89da165816211a8fca46f85162828a261a290160a09e49405ccde53a91ea47c8fea7d5955243392a2405800244e9d811a2c7de1a24d2f4349bda06d902d02eccc23b690d21cc85a216580ba7519d4a74f9b9a36ea0da0a19c3e59e89461459cfd02eccc23b690d202e8e9e79340bb330902a46e8eda43491ca08c972a59e812a5c5851614b9182)) (q (ReplayFast.packedGroup 6 0x33ea30e338445b6f09c1a13d9dfa33ea30e3f3427b09e9df501dc07675a8596168816238d80b901dc5a21658162139807e06f87327cb80767459d421a285a2165816201f81be1cc81431658eda3758d1501dc5a2165816201f81be0309f2e1389b1e77e935a827898e77c8ea62bf814236a838233c845a72b80767814ea71658eda37585a2058807e06f8d1722f85fe89fa0f11ccc5a21658162000809e3a99d6a73f80ba2e3807e06f89da3a89d8a2bf8d163b287313a9ce8a139468b2bf8d163b286893a8cc5e0a095353a2c5a2165816238dc07e37ad68206f44e702e84e674540eb02c80e908ec23a70182466db4dbb83b934d368df363cc8d1135dc09e5634d7310d9839338c3c26e24cd30f09c9d09ec27a4e64c8366c809e5d24beb2249579279cdea027983e60e8fa6610498b622809e5a64983027983a259c43653549173e4a06e7f0475f352875e134802e21e9ec5230c8c27958e7a79648c33a18e9a79748735408fa653e45e37629dbe1759e4d173dbb61739be5158d08e70f425f1049e3e104856108ec23a0979b79158c9e270b44cf21c84ca13385623e48c8679843ef34a8cd235c83ee84b45cf1759ba9129c5e21299d961739dc9178ddb678c85d676045db2e4a2f9129c5e21769d61104e35a27989de708422b024856e06f9dae0568dbe1299c59071c5fe49240772d088e5000c22a3df800210481c677f8f867a193663128abe774881603b9dfa3a68075205d59a5b68fa65b4422b00084120719dfe1728e9a77e80ef149a311000c00216580ee262885103bcf7e0008596375841274585a20719dfe3a785ca3a68ea677e9df634ca31281b9eb24478a52137a106252899a77c9c5a3c98f4608a9bc201e8f963fd80ae17f80ee34784fb0db887a1e444e71399bc1117ce9a77e41c70008e5213e81c61178e9e0008e3e3938e4600a8f7e7a1a36220f45b791f8f7d13ec002394845e2148001071c45e000891613e845e1049dfe3a78002393802a5a086fe83b95e60898d127169df20718bea25985263b885b61428ce116dc56e16d850a89a45b7393802a7d2886e12595e113ec45e000859613e80163df8f2a38d44fb0008816117c41277f8e9e0008e3e3948e4e3918f7e5a0802a7f1a36216d845e13ea336344898113ecd1e21e878d117d68216d8e9e393802a7f18efe39c9dfe1378b123438d122af911a77c9dd23b988c2336845e13e9dfa27a9c1a15b9dae36f9eba47a8c8234a850a75a44fb5a08e4e3898eca3669df636889de13e4b1339c9dfe1689d168b98cde77c84524228fea46d8dee37989de31c9df63b29dfa35d894a2588b120a49bc1338c56e0a2a269302c27a6f0424f0939c592e6c6c272b463b08e9c59104c63a2b484123df80021729e863e1a2b23478c4a00587129198362228c1da338462b168829214c441318e8f7e3bf8e9e0008e2638f96823948e4e3918f8600a8c4a8d8841218a9e86347883f8b68ce23b5462b2e68c0a37aa38618a8da1104ce9e0008e4638f8f7e393802a8d88f863128e525a0863a3bf8e2600584124038db9104cc0a3b88a8a83288a218d96fe5bc96ae5c1912220f96f6295916e7b5a2b60b382da55e812e2f78411245cf7e3a789163ca801518ecea218ea06e0008d323df8e9e8ac8e6a3978e8a172802a1b48f263bc8eaa908888a789978a3e98faa5bf4ea318e8e520004e9f118846a1654e3711a8917245864b255801518ec64a0008d323df92023e18c4a0058639274cdd67b989d2159463b1728c0a18e8e335bf8dc33e99705192c64a0008dc23b286fe81b8d323df8c0a38f968239393223e18c0e37a862a4b396fe5bc96f65789f028d88a921e793a603e9d8a13b9bd937ad67e59b8fae59d4dc319286fe3df8efe0008e2640396823938f863128dbb22d8da35bb97065bc91228ce96f5302d6a25a38fae5a6464b0008d323689cea368864a3e18c4e0009e86347851214a8d1e2fb8dba1678c0a5a796a23e9969936ed06215b86412fbcbee52a4da30008d323df8eca3688e3e83b9e864d98e4e4c98d1e08984628d8a48602294ae520949e521947a523948a0789069205cd1e8048815368c0023b28b9a38f8e4e4c988a23688596167852a024808a05686ed368e06e11a9f02217808a14a85a234bc16201f86ed347c596375a265192c64a42c4cc300b801e04f4b9b2e6a38218d862a51f4c0b024856e06f815a16c4bef52b8fa652943df0f788e5003ca0a003445b31184592e6d68e59b862e5244b8f2e384e213c9d412e3dcfe13f9d8d2dce33a60a440f04b840d2d4dd8a2779d852b8ddbe16a9d89214c59637588528994adb3aa8ebe7924ad33aa8eb67954a7f78e9c728479d85292c98a1654a2700a8462818885f089a00241845b316c9c5216a9c4916cc5b22174a236de85b26ed4a0b09f826270949c334c8c09262c5fe22f408b4519bda0969b79000c55e00040775b9866a1c496c1000c0760229dfe7808e7a4bb972a00084623df8f923e18d0e) (ReplayFast.packedGroup 6 0x9e9dfe13d827e3b29e4909ec00e17085ca13b8eca000809e09d827913bc00e13b85c1093c24e77d44ef165816239c84de1bb84ee42e9d15196ddd22e69d15172c5960588d9a060800202784de549953654f8f861bb9682312809654a906e45388da54b9df239384ed170c00e000809e1379bc26f89b9a0918ea26f642473378e723b2911e6f99bd639f8451072c1ca0919c5916cc5b209245bb172809e66e45b311284365c045a74749301157c4526f543635a7809e623424b52a809e54e400f003a312117824901dcada3a59dfd019c5b289a400f00380763b480023a780660d88e5238f8e46393802a3a78f7e7a1a36234780868b643633b48e4e00a8e26027984260c8f7e5a095e63bf898260b98368e18b710b8c5a234b8595050e3620d8407700380660b880763b28e3e4c9814234c8e9e3df9e868d8a48634741433b2932638f8e4e34c8e9e0008f7e5a090da8d8898292181422c442e339480770038eda2668915003c06600382e201d845f2b4845e77f445b77f9bc277e9df20c5ccc625880622c842e30038ee20b88e260198e9e000809e3df8efe0c5a3861bf8b062be982a4d2984260b9832579a33a60d43170008e9e01982e23df8982003831600080660b88982003a0ba21444137d191c50c5e0ba38f9e8683b8e46150a3623e283610b8c00e3b488c2092c06601dd85a000809e36e983d003e312019800e6ea9d9275a80763b29d8a09f8249097dd6a764865a73f424b34c8eca3a78f7e81b8daa09786fe11685a68cd8249097d4e2496968224b94dd01dc0660039baa1d69d9275a8eaa42a904d003c00e8c44057434807677f400f015800e0978eca16d82a5097c05600380663a7800202786fe0c5424b000809e1ab8f7e5a08da2104982d003c25e0158cfa0198e9e000809e0b8859e0928eca375800e535925a7c0a0be11d424b0b8805609780020278e9e01983163dfa466157a0e221b886a8a682490b8c5b6015424b092894621a94d1097c05601980020279dfe097854a02880928ee82e1169cf7e0dccf2644642e3706880a1bf982d097dbc201580660b88eca77d854a02880920978a3a706826653642e333ea30e72b8e9e000809e0c583c20dc9c1a4a187820b843174d28959015c0660c580561bf8141052c5a245e8ed9050c45a1ab40570198316168868a015814213d8eca792814a09f9e2e16e8e5253444f73b6911e457414305084ee22f814b1658dd617f885683c4143168859605881be0528eca050414b27685a2165816239c8eda4478afe2808a1a8a4814a7529e427568e8284d8c7241d907a7d590c233a405701983161a285a2165816239c80020279be26e68cde13d81be015954e7a0907a430865216985be1709b7a6f9a29a4189bba46244f701983166f8868a16589da13d8eca6f68eae6dea27e418468b116868a6f843176f085a20c586fe1cc484f77f8cde7808eda0a29c5a90ba1591ccdd1616585a20179dfe0588e721bb809645fa4b277c908678090a23b281fe77d46af3a78002027983a4d2a06e5a0982e5418daa24b8b0a60c8a92792468b1688596058800202794d65a0827e06f9e4a3b284ed196c05e48f44f76e68eda4299be513bc5a20259141116c5a216581620608e9e000809e60e934a6108f7e81b96825798bc63bf982e60d950636a892e60c8a9280c8cda238845a13b81ae53544ef0278d71116ce7206f82322c2954e74f431777f8e9e000809e60e934a3dfa06e5a095e660ba2e65419df236a89de77d8b0a259406711684ee75a80660c544ef116806613b83170c58b8d13bddfa0c59f2d019c0668c4445b000845a75a9baa02e850633ea30e72785b61cc41e707984f213b9bdd053c4f672b407739e9e01019c00201d868a75a8cd60198ee22e3a3860a49c0e0f086ae7274067335868a75a9d9201d8e72000809e338808633ea4861ac933a213a30e1bc9d9a7039c9e75e814e0198eea26b898e292414f08c8e720a38eca54c9c4a2519d86053865a01b89ea5524ce3764800202785a20a4828610e9d8a6118c5e2d486fe6624cd71a29d6a01d9baa02e850633ea30e727800239c9d922138731292dd9a76188a627a9135213ccfa8c380920b8856e06da4661ac86f27589d9a75e8dbe3358eea37991f24858f1e2cf97fa229468b1a28316116468b01d845a1a284e21688b8e0a19c3e16f85a20a49d3e3178eda26b9d46000809e2639d3a2778ce2292930a625468b000868a77e8ee28e19f2e0a49c1a0f09cae1abc70e3f583821ab468b0c5859616882923b68dd677d89ae1a29dfe000809e2639df22778ce222f85fe83c930a2138fb5338c1b6662468b0a48c5e77d44f70f09c19116c00213985b613d845a13940771a2807633883166ea4ce31a29d6a01d85061d6ccfa152a30e727800202487330f09c0d157ccfa6db9be239c8f7e15787123689bd61d48cda37b91f27c1875a445894a2cf8d9636a445b16d845a000468b01d831600085b611684f713c84ee6db9bde))) (q (q (ReplayFast.packedGroup 6 0x2cd81ca270404f022824e6f040470018ed2011859e168851233e804d011c0063b4851a01180063b4a06e013d80e3068466578a35217ba20d011c0063b48eda34f85961448cfa0138ed20018596144809233e822a233802a6e3804508ac466055a352349a1e1072d3de3e840ff91980a20fc40773d4a191003df9a55e400700381ca1688522001800e01d81ca03f9d8e7649d6a7038eaa000809e1379baa098801619890c67c1a33e7618f7e2d68cd1072c00e0978522001822a0728f7e7649d8e331825e01d9d6a3aa8002027800e137859673f835e058a0d608c812a55382aa09141cb072825f08a80760019d9275a8eaa000809e00384de0978532763878a331827e08c856e1989d620c590c109fceaa494422b01d8006003841201f81ca3b8829214884de1659cfe058801606f8b3e2768a162039d8501dc00e01d822a14885a108ac0760019d9275a8eaa000809e003822a3df8f863138c4a6638baa8b99d862d487ba0a4812e494422b01d800e08a8ee20a4852209f422b01d807e0019d9275a8eaa000809e00384de14a8d923669cfe337822a08c81b65538912091c07a761422b003807614a8e8901dc0067649d6a3aa80020278e9e00384de6ea825e14c9d8e11c824670380760988ee219890c61239f068cf9d86232822a2c1900e7c54247003825e14c80067649d6a3aa8246104c00e097853202480067649d8e3319baa75a8eaa1378ee215b9d6236f86ce712815a0a293da06f9d862768f15097c0066ea9d9275a8eaa000809e00384de1498276097435f117800e1e281b649443174709eb9072c52e003400700385f2001413330987de05d9ec5001c00604c8077168800e14880023e18c121688f7e343859e0278e9e072805611780763758d322948d9e8418eee3e585fe7b9914a0c5823a54d43173e9843690f41cb1688f8631280022ea8f7e11c809e0c585b9052c1ca929406f01b800104cc0060008e3a04c814a0a1829201d82e2320414b00180023e18c4a2ea8f7e027800e052845e14c85ba11c83171c486ea633414b04c823200180023e18c4a3138f7e8b98e3a027800e137950681b9eb2252814a15b824601d828a01983163aa864e7718a7a71f43176f09dae77c9c5a02c80624168fed091ce3a3e1856e3128f7e2af87ee0008baa060809e16e994e0e6883a12398cd052ce9e00085960528056375a1063bb8f9617f9ee62bd8ada091414b320814a0a282e3027840a10b97b67249611052c94a08c8c5e6f69d3e78d80b24cd41333e18c4e00381328358162148859504cc006000806e117800e0018f863138c4a3df950681b9eb22528132024856e12381be3cd815a3bb80663e58bea1c0413300380020018f863138c4a2ea806e3dfa2e6137859605881be02381322c5814a4348eaa8378e6a71f85be1c0414b7459bc272b80b20ba82de4dc4133000800e13782462b6806f3208436092400700185a20038522003814a403823200185a211c859e39c800202784de04c8ee23b48b067c5845a0b8806e418848e19890c67c18ffa0c580b201684fa03943170279be21d49bd644599921ba98bd01bc2e20278a7e198806e43190c23fe8fd20c580ea2589e569189c790c5dbde4119b790b8dc2a70b9b6e0c59c2108dc7561979b6e2b79c31052c006168800e148800604c800e0528ee22ba802a1678ed216884723a7800208d848e08a82e219042373b88aea00a859e3b485a211c8e9e0009bc2706848e08a823671682e364c906107fc42e51b414b003800604c814a16880021238ee211c8e9e07fa0ca2bc802a09d822b027950a54f86ea0d741ff39c859e3b48dd61689b6e6f790466de96a61808a25052c5a21239c1a6f0805a77e9dfe3318ee211c8e72000809e3a784de832894a2bc8b2200a818a66498be57986ea23b4133001800e03fc526168400739c8002027800e137800608c900e06d80fe15b9f160528ee237d8292019845a04c82e28479b79052c00e14980ff001800e08a800606d800e403823239c800202784de7fb80fe0a1828a091866243195527c18ffa09e80b244b928274f81fe74e40ff00181b600385960688e9e22a814a04880fe0a48eda3758d863648cbe3df9f5a8d88ef20c890723e8414b4039fee08c8e72000809e137814a3b2824619890c65548ffa09e80b244b928270f9d3e74e89de3ab427b1579b99091ddfe7459bc277d9df22578e2d052ceda09e814a6f882466e6427b745884e6f0422b18a8ee1001c00e137827a09f856e14880923b88e72000809e001822a05693da06f89da2bf841212f85aa7709dba09d896254944bf02c865243190c242591c247184be3189e55104ddfe76b9dfa77c8cc636f8f1508ac09200180660b89dfe7169dae77e822a331905a36f9f6d0b8c41204c422b77f822a34a9df909fc00e0b8853109ec00e1498279055cf929109f01001dbc26f89bb616a865243190be43090967c391c2055a1c6056800606f84be2768c6109ece8a00384de17085ca) (ReplayFast.packedGroup 6 0x3ac9df9116cefa7aa425b77d8eb6791425714882a5090c23e1988a7e43195521149cfe750825670f42370968236090441301b80ba0fcc08612a42477069c0e0919c290d7dc227619d3a0fb9e39022c08a706428302793fd096c25a701405f000805e0d7a2ca0a0a2b27bb436730680310d7c0020178dce11a80563e48f463d3803238782190a0c0020178c1a11a8031090dc5a0909df509cc1223e8425b706825a7094267008869d098c26a18e42470959c0508fdd160229c5a77c806a114a0a2917423709c823e71d41e72b18c8104fc13e0799df62829bd9079c26609c9bc104fdc1a2829b6d03bc4424c040bb079828275a408b77c89e277d405f01780ba148800201780ba022823616280ee021a48e1e0808634184623e48dfe00c9e62232802a822813d022c236017808a00042370178056000821f3e48f4e3d18d061188dfe00c821b841939250340830209b1d02ec21a08c80ee0d98236015805e118800216280ba4e48031086c05e000821e022c08a118a0ee086832e00c421f03b836608d8282015805e000858a092821e0d782621739bb60919bdd0d9dd6a76b9e026f09dfa0798e8619c42373a48eb679640bb0a0823602e4283079828103bc05603b805d086c21a019435f1899c310a0c5066ea4247054848508dc6620d990c642582367659dca79685aa471423784a8a9d087dc327039c1219c9b6d058cc5e0fc40bb7068236703405f087859206d805e164821e0d7828614c828a29d81c210481620eb877e00588be21b8f9e8b280023e489563128b922e986a23e0a40a269801219680320a0824602e435f104816202280020198c1a0d78031104c1621bf821d058c21e164805e0008056058828a0a183263e485320aba3522e48bae2e9a32e2698a0628a80967029ede3e0879200492bd0fcd9762a3999909fce22000421f087808a000a0ee09f83f1086c21a00c43f33e48f4e3d1821e022805600080663069eaa0d7d3764de8fa64db431721c94fd087c0560c9859200081620568f9a3e48ba60c58dfa3868a2e2839e620f9821d0c5c0561648162017831667085310c5c00233b80563e48592058815a37f912a06f42ab8d38ba62e491010a0d59a4e594564f5906a4cc424f0a08c09091ce8e3af9e0102ece92793405f01785920918056093807e01980ba0a285e23af8c5e616424701782460008056093807e01984a621b827f086a2aa00c425f37c8f91093c246022c86a186407f5fb97f23e997f5017c056164805e01f82920a1808a019861e0978c5e7808ebe627407f164805e01f806e015824600080c2093806e017a32619ea30609f8d3a02295a66979b1e6d28a8250e424f8778e76093427f19e8dae267a09d09ed5ce10b969d097ce8e317989d093c61e1868866877815a2fc821e267897e2b99101091c05608ac9e6015a31201b4163019861e1c04143019870102edd6a76b85d6780408b77d8b6a762406f2e39d6a7cb9df9017c4e602e9d69015ce1200040333878fdd001c2e25c0400300c800614280060158f7e00c8002919801a00784d21328c9a1d187421f98565000c006000a1fe015c0323df8006167850a91f40331658002001805600587720178852165805e16881628b28f923e6891a353886e1368032018c3b623a405f17d886a3e640572078229011cd3e73a40030118006000845e01585128c440570018002015845e0228595000c002001850a0008f7e3e18c0e001a47e16781ca3e68f928d485ee176400f10297b5000c06213785a216581620118002027800e08c80063df8e3a3e18c123138c4a8b9806e35285f64049eea3d29ec602a80c64528d8e7ac805d01bc09e12099b23e68f928d485ee35384da033840a0fa97b5018c00616581ca000809e011983e8c48f9a3e4809217b8d4e869400f001800e16785a201b8062050850a08ac1ca08a4143001800e16785a201ba1fe018406f015845e14481c9018c04601b400f001800e14280620018596404a0fa349413704d8fd9018c06217c800f001814200382468b4a1b5003c0060508246003a1b5091c00605085f6091414316d80061658062050822b3e784cd050c062165a1fe00140931479d166f0850277e4063011805601b404701180620018142142859617d8851022c51a0724063001804605080920938f4a022850e291405f067866243195523fe827a3e8836e03980620179d39067dd166f09df208a9335022c04639480063528d1e21e84da02a8032050808a3b8809216882920938f4a36381ae2c1a38608c8e4e00a84de39c800202784663df95e61a582aa1e48b120ca836e198935e43195523fe80e609e40930118e520018d4a0248f4a55e9f9a363819e13640930118e520018d4a165859e024957a7e684da00b8de9093c006050850a1654143001804635284663938e5238f802a1d781423df42471658092152859508addf22589df9022c08a1468005072c5f61d7408b00180461198e52867a20e1d780da7e6859633e911a)) (q (ReplayFast.packedGroup 6 0x6b69ab6697800a1ac847d00dc04a11b80363038f6a25d836a1e1837a1ad939e4df8faa4e5405b39a802a06b99da25d805a3daa34a5568791016c45a05f82c1001c07e0178256001805a01a85920328d323988d42096885e02040cb01a859211a805e095805a00180ca418816e01f80020178dc609f824604f8f46800a31d032c05a001807e08d827d020c236092406b0008e22000805a001825601f85721c0827e02c813e14a825a0798729016c006095807e000805e371805a1648e2211a8b168378b1e3988a6209f823a2ca811e043806a3e084c62008c260918cb2066406b09f8f6a0989c1a70d8bf5016c006095807e000805e38885728378141001c256137807e000805e3718232001805a388808239b8d32096853204a9e220309df67629e4674f9c2678d8cce01a83ee5538fae32040830178e62016859211a80023718256388800601f870238782462cd8cb23d189563e5808207c8a6e1c18f6a04c408308c84de0a6812a788852e02082420968a7e0af8fae1c6405b001825601f8702000805e371805a39b8d32351825a388857202c80c204a89aa26c8bd634440c32b399ce6788a8e67c40b32b89df5016c002095807e1c08006016820609c82a5016c572019400709580020178dc60018e6e34c805a3889b9214c405b017800237182560018e6e34c807e1c08d423e58572019828e3518d1a3298c9e321802a08c84de38884921238b0e05c805a05180b284088ea1ea83e605a80ca08b40b33e08c4a70283322f783220308baa5d0405b2529d6a7069dae6f09dfa054805a02c80ea3fc8ff64009f563f491b6130819235e87260539e064448791001c25601f870213780020178e622bb8a6229a8af6019a34e15c8532048811678880063e58bae0fd8fa1091ce1e0869ea9001c07e1c0806611a80020178dc6387800632c8219001c0020178f8e01f8702019857211aa34e7aa8b3625581323058f6a11682ba0918c820af8fae00142bf67a9a060d799d5091c2463ea8fa665d96fe35890b5091c2463ec961610b9705095c07e017800239a8e66095827e3888b1612f823618484a509fc24a09f8fa690f427f54d8faa55842570178e6a00a8e66000825609f8f961298f46164846a7aa427f184829d095c05e3998e6a0008dc6095859211a85fe1b48e1a6e482ad095c05e39a8e6600084a61848e226f2424766d823f027974d040c0860a9407f09f807d020c23e706407f020800201782463b0825a01fa0ee040806e1f694e5040c05e8388f8e020881e01fa0ee4b880020918dc61188d06162857204082268a68e6214084a9091c07e020881e000a0ee7a18256091825a14c80162cb8c4a20085924ee80665da8315091c05e8388f8e020881e01fa0ee4b893660008dc634ca34e39b878a00589568b58d8a00d8245095c05e020881e01fa0ee4b880021188d0615c858a0408226192a04d040c06608d831501fc082207805e00081023b0825a095806e838807e618886e21588625d79822566827a070906a602878256f427b019857e0a742570008d06162857283b82a68c3933a0218f8257484aa70288e61e080c209e88ad090c06615f8241040c102207808209682560058b2e1e28532000a0ee7a18c4a20085924ee806609e989d095c0021628255040c08220780020178dc634ca34e39b81d683ba0e24d98f8e0058b2e8b58c4a45481020da82be2b5417b3af8ae1030e27222985aa76e9ca62d09dcd020c002388817a0208002017881e13b80c201ba0e221b8475030c05e0308f8e83840c301780822c58a66398a0de2c7817a2078002118858a15c80660c5832e08e9eaa02180c226599c905ec0023888082000805e20784ee2c58b1e8378a620058bd605e85322618b2e8388c4a23a81322d89fde164417b14884e5020c0023888081051ceb676385aa7704083000805e2078dc60df8e6e35091620e284ce207800201784ee0df8b0e0758dc639b8d4635081460e2806e01f936683b9162019857e05e9ec600b801e00f81760da88ea1e58296265831e0208bb10e2c002017881e13b837e2c381d63718e6e3518d42051a0ee15c838a019828e02e885a3928fa656f438b207837e2c381d683b959222b8fa609e41474d9a0ee04a853216280162cb8bd631287aa0a58ad605187090dfc002017881e13b8e6229a8a662bd84fa141806e83884ca01f8f8e215806615f9ec600b801e81182963308fd60df838a2ec8b2e13183dd141c002017881e13b84fa29a8e6237184623418572019a0e20cb8f8e01f8412140e3621bc845913eca6a39884fa14c829200588be1648b2e2158c4a20044fb1188572019832e13dc64a7aa44ef3718d3219ea34e39b899a29a8af67a1814a00583162cb8c4a2008065139c572162806608e8315133c28a4188591132c46a019933d12fc5921808235129cdc61188d061b44487180828616442c30b0869d03bcba203b85a5117c58a14c42470128369090c25a09082450d7c8da0d7425b0968ebe) (ReplayFast.packedGroup 6 0x2098001095c7fe000424b0d48249094e1ae307a2f9093c3520e890720fa86a20818c9e3bd81a1092c3ea8a39ee103de0ee031809e83b80e610b80f5091e19664740f783b882a02792964a681467e5960683e8e1289281f257996023bf8f26446960a3b68ed22c28d5603d95fd090c82a32284a208ece0a899423730e896d02fca8e02f406f394806d08cc4ea0fb422b2ee9f8d087c82a81e40b32a380b107fcbde25c407f239807d07cc82a38141e720a9edd072c77a3ae41c702787a5068cb3a3c6419f2eb9bea3e5419b5028fa650441936648fa6663417f3e98aaa668417b3008e5505cd45e3e6416b10297b6054cfa65ee414f3e99951052cdc25c041475858fa604740cb0329629050d2ea027940504fd91602796d104dc1ae04d413b2ab998104dcb0a92d412b5ec809e595411f35d9611045c40a206410f043a1c2596410f10295b103cc43649940c38f48951024c092030802903be226110842e51e40eb2f5812a4b68d9a26d80f1039c0ee07f9491036d7065d3842259740cb0ff97dd031df9a1e440c339aa35502fc8da2ee89223ee40b32368c3a02c40bb23d9ead02cc92248140af0e796dd024c88a492408b2e08f5d021d99265f8a3e66b408328c858e28d407f5eb809e5944077530809e51e406b5e8809e5914067549809e52540630e5978d015c0567009b75015c276094826a6d9404f3cf9fc9011c74a1e4401b2e59bc609b9b69001d6f65248a9a5bc4003006800600080ce00e8bca424403b3d4a3f5006c00600086061838f99000c006000804e006a1a63528075006c00614580030008e12000801a013803a0018046018807e015a1b64d989e5018c27e4d9a19100ec01a01f803a052827d00ec0020018466352936683884d600e84f5013c0028ac804e384800600080823418dfe01b821d013c0061458002384801a0018466000a2b209f804e08e8a1e2c58e6a0d9405708e858a024401b0158062001808601d80860008062006858a0018d4a869806a02489e6019a0e1021c002018801a1628083001a2b212080820c9a3563e489e68c48b9202480c68cc40838ac80060008dc6182806e3e5a06e2798f5287d809101acd4a19e401b0008e120068062001806a01dc0763e4406b01a801a00180023e685ee087859101ac01a01880068ac8f9e2cc401b0008e12001806200081ca1648d06371806e352a1b6134a18a1a3801a90e4067218a201018c06a01980061468ede2c28b06145850a39c84de08c8002018857e340813602090c642f95527c380861149e4271c908e76e40877528562743406701a80060008ec601940831959c5a6f080ae067406b01a807f30680061198032000407b16e8c823eba22d01bcd4a1198e6a3d9406b0018002145806a15f829501ac006145850a14680023718d4a01a806e13784661c0807a3e58f46091407b001848208c8f8e1d184d602a80da2c085920018d4a0008dc611982462cd89562ec8a06898819e01e845228890864cd8ffe25280e60db8be101bc0063528002371846639a860a38786d101ac006352800237184668aca0e24d98e6e3e384d600e80162558c4a8138cfe82c406714582a1018c0061458295016ca9a2b19999001c056001807e000805a1628229017c2824b9405b001807e000805e37180628c489e601b80ba34180861049ede38885723448066016a0de02fa2ee04e8bde88289a1019c27e08d80662c58e6a1c04063001807e0178002018a312279825a01b8d061049ede3888572344806a016870202c8c5e191808a678406b0a78063001807e000805e8c489e601b80ba0a38e2215c80661c08e6a18588922c381263e8405b39a8e6618486021298591002cb3604c8f95001c07e000805e001800a34c8e62399857e1c080661178286439400b0008e22002403739a802a11a81c5002c062001805a01f800a00d870209f99c2000857e09380b100dc06201f800600d8001018c05a0008006162806214c99c2000800615f807e2fa8615018c05e39a805a000807e001858a002857e01886120aa8f95018c4de1858892018827e103804d018dfee2ac9d8a78d9d3e71d8da676f405b000807e001858a002805a018825a14c828609e8361018c0020178dc60168e6e001857e01f858a00284de33b81ae1c080660a1820629ca34e2528fa20db8786895877a2f7894e8d99c0a2559fd63e09eaa01a86a6004817a018406b32094563eb9409018dd6a6f09d1619689c9016c232000805e001858a00284de39a805a0968532121812a0309df67629e467d09c75016c05e39a800237180060028cee06b81a223da34e14b915218482023e586d22e48ba64ad87e2018a285012c09e3ea8fb25d3400b00180020178a1e162800a34c8e6285a8531002c0020018a1e01f805e0028b168378e6a00dc57e050400b000800601f828a15f80661c080060008a1e017858a0a4853215f81a20ab828a137807e39a861623d88822248f8e222805a0128cb60ed88ea00d8f823098f36)))) (q (q (q (ReplayFast.packedGroup 6 0x7849e06b874d010e0ee010878a03b404383b8476010878283b80ed03cc4de03c404383b88261379e8605f8042053810a02180021ff9ce5053cc6e8ac88262cb8c4a2f684063e1880210a410b7a184de0108c6e8ac936683b88260428e1249f8ed6228814d042cbee04296565978fa6596410b1079762042974e8ca9699010e0ee083963e5b840270108026118846a27f81be385859505fd3661e5411b04682960a98af688a414f919826d043cbc22d340ef03b844e1aa847a562410b04285ea5b4410b102848903bc0ee109965503dc0f65d6a11222b40f7105842e359a10e58c40f335b9959021c4367a180f2021840a01986fe52f4087102808603c88e601986fe52d94ce83a842e52e8776518408710280f21e086fe02140f301980f2102979a3e9979d03cc0f24d988e601980f6566840a5dda0ea5f840f703c840a3e98066096977903cc78201980c30438fa65644087019842e518406710d80f653b80f603c8bda0308e72019a0ee02793be4f08086547a44a4b09f9a0c495e609386fa384a41a49e819103cc43603c94ee03d40f303c80c2019a0ee03d809e654994662b951e2f19f760ba8f123258e127e59f9a7b5993e65098fa48a817a8108fbe64e40f303d94ee20a8002030806683b80f602793be4f09952651951e91282767e58c6a64e994264f83ca45340c303d83526fd806683b809e653806683b809e05340874ef994e037951d019e0ee03d8c36027839a019846211a94120669f9a38493a22db87f220a937e19aa0ea4fb8bda9138efe03c8be616682ce06086e68e283d1019c43683b80c20219f9a03d8bda2b28c4a027810a7e88e12833a44e1fc8efe3c8911a3e68f9220b8ba63ce817e064950a54f951653c8bc619a806608182ce00486e643790e243c922a1f28f5e08594d5081c3524af406783b80c203d80862f68aca0428e129138f224468f920279f9a7e88f9a2e9819249b9f0236d953e2f194f2545926249a950a312a0ce3bf817e0818f3a20b87f20d48c3601982220b3913d088c66a0e686e643790ea43890f2441905248a87361cb834a6fe87be0f48f5e0d084b63d8853a35741932f683520e9932206442072f683524f8952a0e981930448be63b483020e093a609c417f3e6882e1fc8e12231a3fa055950a54f951614d8bc619a87be3b4910e35591a2810410b83b80c20219f9a03d8bda2b28352027820609f87fe0e988d204495722f980020c0838201481f60d58c7a0a58c2206d858e15d893e7c08f8e37740c3021831203d408710da0ee021810a3849f9a05f80c2403878d05fc09e54f906e542a0ea54540c383b87a27e89f9a38480f630d809e3259f9605f93f24fa80c265c99ae631991225498866658f3e1ff866a21089ba064822229399c617785e685b87bd088c84219a87fe3cf839a45b917241290e244290fa0f486e61a19ec21cb834a06381863c38f020d08e0d064c84219a87fe03da0ee0e68c360b382e60b4a2963e48e26084916e45c83c2442912643e86861ef9bfa7b4872e0d2853a3d888de383417f027817e0ba8192088a0ea65f817a6684223641817a6434193027999283a990905fd8d262e98be63080be05e8e260b3a2963e4417b2a9a232401410b83b87a202180f60d48c36027810a2f79f9a09f8baa0918be6912812609888d22ed98b61c0878e2109a2e064820683a866a16e99fa05f8e2a09582ce0e687f205ea0a63bf8f7a30583ea0708a5645b904a438910a0f486de85d87bd081d8ce3e998d105ecf6e8af9fda0cc410b021a0ee0279f9a0428fa62ea824683a98cd042c08683b809e094810a00087fe634410b1fc80867e6a0ee0e680f630d809e912941666b98d216e997e64798920ba810a66489ee31f99fa466820641583d20609019042c8420ba85ba8eb8b5e67e8efe8269186441916a05e9bf9021c4360218bc683b882a00080f630d809e09a8e1207ca24a38e8efe3c98c6a0a09fa2833911a09e8c123e4a42649b952a4798ba63ce9f0254ba2f62a48bde0d483c60f283ea82da0320888d5623581090a0c0f683b882a021826a31aa24a3c98e1238e81f2027890a7e69fa24468f9209ea426019952a54594f21e188da535a1927f094f509ec3564c886f509acfa620a800283b80f6027826a54e8baa83e997a06487ba2ada0ee02783c60f28c7e4539192667916608189f63d082e1021c43683b882a03d809e021826a384941654f8e3a4e0827509ac27e00ac3527e982620c2802a55c889209d408702780f683b826a20a835209e8e12892941654f999265f8e3a3bf83ea02191b207091863f999a109ec82a83b809e54f99ae664997e03da0ee16e80020d483c60f289ee31f99fa464820645983ea3d0881109ac82a83e425383b809e54f40df7e983020498b0a6ec83520448bda0e992c21f380de09a92da1d1825109dc1267e98bde0d483a61e1830a0bf876e0948269093c24e0be427336c805109bcc76168426b0148fc236c4263081a491096c7fe) (ReplayFast.packedGroup 6 0x2442c720a87d60b1869d080c20218843630058fa1065c82a1e3409308180923db8e1e4088031024c82a081882206580921a7803e0b18f760d840930818e1e024436300c8e6a0d8437f5b3866a5b743077548eb6746423f5bd8102593420f04096fd071d75a040983906fdd0a72186ca73e410310881be22681028ed813d040c23e071889a04087a206f83d6027820604f8172391820e8df889a027841a529973e0c18c660544307050823e3c481021e8889a06f813e027841a52983d608181720828e263918e3e5cca33a5c481262c28d7e0998b364f7893a7e28bd208b42031d1861d040c20221e8101080c1be226842204f4103108810107dc30201441bf02784225d3a18e8e584220d18c5a027814220a87f23cf81c620896e2926820a82a87c6070973243f8bfa7e297122f3a0ad050c82a050801607d83d606f41f707d80660808fae027882a5b141bf20a81bd080c82a00596ad07dc01620a84565db41eb09b8f95069d94a040c09e5b840a310e810231193527c49a2e07a81f6118935202880520df9f35040c2020e4810238586824d481b62719f3620a859e92886920c18c65040cb0611881f606981ea04080510e4c1ea07d84620e48e162c18ee292187390e4c49a014837f1c386f241c425b0df82590e2c25a054837f10284225bc411f005811d0dbce025d0436b0ff97010d9c01632043633098dca275435f7839cb61b69d190d6d6e219a96d10d5d78a01995e9085cdd609940870218215083c086083434b02185790d0c086605424b021824909dc08609d43370218459097c086097415702181550ccc08612c432f02187690c9c086901431f02190ad0c5c08641040330218031069c086069430b021a4150bfc08657842fb02192c1087c08608742f702195e50bcc0868d842e7021907d0b8c08673142d3021a4210afc0867d642bb02190ed0abc0868d242ab02189050a6c0869064293021a2c10a3c0868b14287021a29d0a0c08655c427b021a02d09cc086813426f0219f0109ac0867aa42670218cbd014c08601442633bfa0b5096d7a60279649039cba20399301095c09e5d542531ed962d08ed9760279711081c016091823a081824f01992cd081c016081424708e8fae02792f508ec016017421b02798ca019a44506fc1be027a44506fc1be58d41430508016632414302796bd021c086050821a31283e1021c086050c246050824e0278239093d2fe3eb92d5091e0ee8ac8541021cc923288cba32c8cae841944232b8cb232e8ca2324a10608680864bb423b019a1ed08ddd1274986ca722422322c8001086ccae32c8cba3288c92086421715e83e655c408b3d4835a4d9808a1d8888e081c2f6027931a10293fd054d98a0279725022d30e064820e3128b2e2f6a2463d48aca21e9f9a3e480920859eda396808a06882f1022d366081808a0128e31022cc4a3d48f924c38b2e2f6a24606493660838aca02482163718f7a3bf9eda0e48e5a3748e263e5882e7e68206247877a05489e61c0840a02799b66668d660788222489808a8199ffa2a288f2662408b2dd8089088c09e45a84028d0953623f9989054c09e05497b1085ce6e24c8215081d30e064820e4d9820602782224d9806632042235ed840a66c42172f68aca32f8f22407420f4d99f9a21ea3464268171081d3664c3820e08192ce5c08caa7e6887a8d1821605c420f4d9930e3d4887a0839f9a8d181723e592e6085c73e906420f4d98c81081c87a3d4835a08187622238e41081d3664c382061cf888e2228ece9068171081ccaa3b392c216c41d7654809e5ba41bf10896ad06bd8ca1ff9949066d7ba85f9705064c35a2cb8bda3d58bb23518f9105fce923aa9e79059d0d66fc900a6e7411739888f5042c3968f640f709494ad032cd6a08d40c320fa265010cc8a1258239005c0421bf80ca1e283ae7a18826005a0ee030825612e40c30958115005e0ee0328016312882631b878a1dc9e86030958a5d296e24ba92e65b496565c983360e788468ac8f8622b895638780327fea04e5cc40c3032878a03040f330f866d032c10a7a1a0ee4d981662398086032981e604885a1e0980683a985d032c10a0598086239a2b24d9a19283b80421bf88268c480f21af80ca359817e0ff80f65e0417f57da10e57240f37a1878207580f205f825663c417f05f98ee83a959905fd5b600087fe61aa10e62a40f362c98fe65b80f284f41678ac93668648c6e83b810a01086fe2099e862cb8c4a07989560f88f86200817e8c481d62f687661c79fd60008592473a2a60ed88ea05993461ff9341059ce1e0598031042c0421bf88264d9a2b2864810a59d974a5b4969a18c84ae5d3a3127ed410b83b80421bf92c60428782030410b4d9810a1e5414f0999235042de8601086fe83b93668aca1920428826075a31220581920538001064d6a25c6975212b8d6a75d414f2f196723e996c2596969e19aa0aa12b90f275f922662da0421b59ca1042d6e63e996e903bc82a)) (q (ReplayFast.packedGroup 6 0x17d9ec600b84da015a17100dc82201e8dd600d81ea7b1802e00fa17201584d500fc3ae005882201e80360678dd607a803e03e880622540fb7e68056033403f03e882a208807a00d9ec6246817623a87ea00f800a15a8142127811503ec82201e80367b1856a006882a3dc9c1e0c540cf00580cd015c77a0eb400b0158216006800a3de8c0e01e8d320eb882215d801620a878e3d4a3b655e824a3938eca03e88b9092cd322748dad015c216208807a4188576005852e0154217002801a06f83ae208807a4189c91002c07a37588220818f7233c826e00240a701e8dd6006820601da44d01ec3ae208801620a82068d48f923e68bae2e98f3a01e891a51780a635593a61e3852e0b282160ed82c60c080ad085c3ae20880163e6807a51780a620aa3521e3852e4e98f923d18ba62eb82063648d9a0d58f720858f360e883e68ab82490d5c2ca0b388220058f9a01e945e0298d5620b8f923cea3520068536050882a1fc8f7a2d7a44e30a848602784564a481d60d5836e1efa3a65cb448700581420b1929212142cb20880163e6807a51780a60eb882a8d484a21e340a700680163b4817e0ed8366019970101ec82a8d488223e48f461a88ba62eb8f9a0068016081855a22485fa09b84a60298ed205f8079029c5560eb856a0068576005882a0818cf233d878e06f810614b82ca02944a73e685fa22483ae15d80160e080550c0cc4a23aa2ae0c083e609244a33e4852e807449f20aa2762a88f95126da3668e86c2690447f6929a5a1b09a4d07ac20607a417f4978eb605f446f5bc97069079121083d57a0488531052c14a5bf4163058809e5c341bf3058f7901dcf223ca8265015c2960158075051c20e04a4117051811606f84f211b411704584fe138847d125c1025f3409b0268599124c54e050448b0d786ea2ea4487448806666940932b08091120c07e040a3f111fdca275f86ca769447b01a81025bb44774738532033446f7559c961b29d2d112c44a5b7446720a87910e6d582019960d07bd28e0ad9e7e7d781ed05bc36a2a1806605b40af050830e40f8ba9018c0ae0e6806102bc0ae590445f0408fae04a4453115a3f201f430f5c08fa65bf42173dc8cf2081800a2e79ebe09b400b3e48452085891a00241f70c381f5115c09e1158fae5cf445b583810256b43177a28316166407701d810210644573399745095c44e59b836a095416f5b384ae5a3415b05b815a166445300d8f910c5c1767bd42035d380f711280f5064c202027882205087f21c582063bf82ce8aca3b61e381920b881a666d991619aa0ea1b98baa437831643ca0aa04a42e3027816b0198169003cfa600342031c5a2b28ed878e08081920ed8149064e2b23db82064c4a0ba34d8f4633c8526099855a0648599080d6fe04083b67e88129064c7160818f6e3948ed23b682e2080828a11481927d44203080861e146878d064c206114878e08081928c0a4420af44533b48d8614682be187a4428c042e33db8e523b48cf21c5820607682e1113d83a027967508ac812550822910ac0be39e9ef1094c25210a400700182ea019805b0168151110cb922e989a67f0443b30484378bd842f09b8f9110ac9428a3436b0da9839109ccce3328cc679c411f5ed83fe047442300580e5106c2ea55e44170fb96ad086c0160fb8219104ce4e097440f01998c9086c21a5ab440331f9f1a20440b337880b10fbc09e5af809e3eb96c503fc01603f43e3005a2950edc89a0ed406f397806d0f7c066738421711a82150f5c2060a69cb23bc911904cc5fe04c400b3d180090f4c0162f941cb2f781c90e4c8365a3436f65f809e5c6436b019966d0d7d7060cdd9b60b185c5085cd32085430764580665b342eb54d806652442c766d80665c142c3019800d006ce1200642530de838635442371e387920e08531029c0a601441c70059579051c236045c11672a86c673041171b08b89033c1c60958251031c0ce57540932ae9975006c09220a82060058f6e3dd88223888e1e37f803209b8f960068d3267683361cf88960b182c22b583e9006cf6e051801600681160ba811e03183b60da97b50bacb660db836605083b616e97023c482ea3179cf1045c0160068366051858e04583820a985b1006cf6e0518092161858e05080160c181160e082a609f870218f8019045c82a0818e1e37f826e3e5803238888223db80160c8867e2cb8792031873e57c8336045a4750c1c3060d78eb272e9e1a1b69d1d0c1cebe3ad83920c1414705184de20a80161e7882a0818e1e37f826e3e584de00c941e3888f6e16180161e38ec21cf91ce0cd83823988b0e8a28b15051c01605183b701283663eb85b9051cdfe38788223dd8f6e3888092005814660e83b60eb40c720a80c50edd6fe0698206050877a66d813e09b819e83a8baa2cb9fea2f689364c743af20a80160e7c0c63e8414737f8e1e2088092005814a10b806608189e609b8f96225877a051439700587910e4de761b69ced024ce22) (ReplayFast.packedGroup 6 0xaf807d002c016081801e3b88ed23898e4638f8e4e0af800a044819a00896fe590823e448841e5248b0a8068051008c0160078ed2393800a044819a38f820639182be00b847205087f200886ea66940230058ed23898ee2050957a120840a2c2a01a3c4806a5e9a33a5ea400b0078ed238f820639182be2088e4e82e8e263b88a8a0059f9a002806202784560088202005809e20c802e11c81421fc8fae3c4969a5cc835a04f94a61b881ce015406300b847205087f20b1830610681320e488325bd91225b78f1219a86e2015d0de43c916a80a9ec1002c0167e6801e3b48e3e0818e460af8822393a0ba3898ee200b858239c80a22c282960708bca00282c60c181325bd9122014d6f202f96ed002c02e3448472002814220a87f2027845600880525e292fa5a8974e5ce96da0db972e4bca0d2236916e22d90e27769e0a75c9db21b88abe10984ae12d853e3c191a5014c09e3eb973205480be5c440230758fae069401f00b8cfa160801620a82060149c1e01581da3cd88223dc8eee0ae8f923b285260ce9f36065801e0088a3a7e680b9015c05200b85263c880fe00b405300b8cfa08180520bf801600288223de843a394911a0c288961a6849d014c82200b8cfa002882a0819f9a3de843a0c28526053404b12599a500ec00a08180ca09c842d00bc04a005803a002801a166808e0b3820605087f2208805206481fa3dea44e04480620668c2a114802e3c48bbe0dfa0a5014c82a012803a20898b600587920e0800a006859a02382060158c1630882b605781be026854601495f23ca8f220218076349911a09c80820ed814a1c082e209f8b1a0c181a612483668dc884218f8f8e7754057208804a005882a00e87920e1837a002801a16695c60158f3a01c8f9a4da9c9205680c608d8d5601d81ee0a28eda0ed80ae0b14077005882a1e483860e0801a00282060218aca0559e7d01cc0563d3804a005882a00e8792002801a16695c60818f8e7f881120668072312a44e7b6807501ccf463ce804a005882a00e87920e1837a065800a006859a571820622795d608d8d5603380ad015c822012801620a803a1e483860de8196002801a16695c60818f923e5a19a035889608d9c92056a2de7d381f636683b6052830604c82c500ec82a002801a166804a571808e0818f528eda3523e5874a1cf803a0c8831a312a44e3c8829a2d58f2a029403b0059f9a55e800a006859a012882a022889e1fa928e8d495c63d4a19a351877a0e183820059f9a00ea3b602381b611d805608b81a27e28fe1015d22e3488dad012c1060058056044804a3eb80f5012c10600580560448822002801a1669f9a048849e06584de02783b67e8804a05094a626296e20d686367449daa72a925601c8cde14f8de67bf92a1015c82a041800a006859a005820605087f2045957a10683522ff9f9a0c182c6015812206592be3cf866a13781622d781aa06e82aa0d08efe07e813237680aa80988325a3814a5bf92d24b291225bb8b924ae8c2e8298f925bd83920bb82d63898a5a45b9172438910a46886e21ef8f5e491853a7fc41630588c4a2f68405058c2c67e683060508132376814a44896ee8328f127cf846d048c82a41c87d291b8b5d045c422041c01620a839e20a801a002859a06d8182005820605083e23e48e260458196041809e0ed922e403827a11581223eb8f125cc97128ce9725048d72e5d3973a5c688da30e81627b491fe0844107005835e005811606581227de882a0f88f96208810602183067e9813205296fe44896f25bb922e45396f504cc14201981a683a99a5041c1223e48016081a36a22580620528612041802e0c99fd62ea411720a83e20059f9a022877a8a28112045813205296fe44896f25bb922e453823d04cc8220058112018802e12041170668113027845e03640fb66999962a488ed033cd9244640cb39689cd029c2726fb40470d48045026c00a20a928e0268329021c01620a87920d483a6006800a0818b2e91382fa2f69fd604483320f4834a021825230882960a8807637781b638f8f8e24f407b00582067e0a0260a182a5015c1a60f7844900fc3d6913403714883f100bc01a00281421fc86ea20e84720608599002c3ae208807a002835241883f617f8805002c02e00d8c860298c8e002882201e90620eb856a15d8016050882a00f80ce473878e03883823d4a3b63e5891a4f981163bf8f723428132111849a55e838a12081260a78a8a03e83b603280560c340cb16e80ca0db40fb050856a208807a41883ae002802e00d803e03391ce0e08c8e20a80161e38f523e593e68ed891a0458f7204c847e39c8e4e05d814603e8fae040965d05dc01600d8c8602983ae002856a00b803e03391ce0e0882201e882a1e38f523e5a3b6246814232393e60458f7204c848215d849a0f0805669f9a8208c9a9d03ec016590823e078968d015c1421fc83c21ba9a8a13f9a9d00fc02e00283ae15a8016083402f00d8c86208807a))) (q (q (ReplayFast.packedGroup 6 0xbc01600b800e0b1402f00b804b08180c900bc016021806601e805a012802e1159121012c08602a8fae007402f3eb80160198bce7e89f9a1e8804a02a83063cf802e014846e3c48e124619ed603390f245a922a7a7a0420e68d5672496a60709032018402f00580664b3802e3898e4638f8e4e0bc806202c803900bc01601992ce7e68306236825e3e4803a0338bae3bf8b464619ed645a922a0faa116070836a40c96f6082802d021c0160168bce7e6807a02a805e04f81520328f3e02196fe669a0ea02298c9021c0163cf805e03280aa0548bce027973e02183ee022c1f2384a24a3bf8f2628f911a7b5922a3018f5d021c7f6000407b00380162ff8079018c01601896f501ed6de01981a501dc78601b405b003801601d805a1c84077005823901bc01601b809e1138fae59f406f005825501ac01662280665a3405b0058069013c0ba0344033005805a2b18139008ca92059401f00596f20198151004c0161e64007036800e005835e005830e0018fa60084007005830e6628c424fe83664ff80063bf809225280020f183ca0049f9a0c18bfe3cf81a61ff98ca0798f2e2ea832e2ef988a0128b4e4619ed643c922a007960e0cf804e73d810e1cd84b63568eb23a6867602da095007c0167e683661e189e6026a1922a186467ed401300580020c383ba662836600180925ec8fa255e8bde049806e645834600c801e622884a7fe999a24c8af610f89a602680121e1838e0d3807900cc0160c38fa201b99165ec80020f1998a31083664ff80063bf81a61ff98ca0c48baa2ef8b4e46190f201d82ae3e4803205f8f4e1e1808901dc01662287867d889e501bc01601d8001001c0160c380020088fa60018fa201b807721e876e06b406f00580063e8809255e81262f7830e0088fa65ec998a00083ba01d8c4a645834601b801e622884a7fe999a24c8af634889a60258119007c01600787c202180821eb406f00593fe00e830e00081a600c8e1e37f87fe09b98ca3e588961e1806e18489e6026829616291cd001c0160c380223e9998a4ff80020f283ba01d8c4a2ea8b2630a8c0e00e8de203d80927e68bfe21f81a601287fe63280e62f7835209d80d6001811266640e700583063cf960e039833e6dc999a2a589ba91489fa1ec9bae456411300589ba4ff807630a803a378830e09f818a27e915a45a80323878e260cb8a560739889035d1323d18f4e09a4093005800e024816a05240c7005835d024c01600393fe03180920358c4a01c80323988269024c0160d9800e66d99763588bce662809266989f20448de200e8efe28f91927b5915648a896a2de8f5d044c016045800e27c99a602880c6662814a310836666d997635880924ff80020448b7e2de892a249811e0f383be06381864c589be048803279b412300599b665d8bce2d2919a0d98d6250093fa4ff8e62098803a8d3826a79a8ee67f68f0a48e86660ac411f005997666283c61004117005800e66980c60528366662809265d8e2639e8f922e9811680d84023bf82ce0b780f6583a1268074117005800e05283ca00041137be83ce08a40c7005800e662814a310836666d99763588bce024999a26e892203199a627c8429031c016003997666689223158b0e052836666d8d622f3998a02493fe0008b2e0798c4a632807290287fe6d681a600c887a0318e2664597b20848f3e0d18b85043c376043400b0028d1d041c00a40e4103002930903fc00a2db40270028025030c00a0304043002804103dc00a28440db002a0f9035c00a25540cf0028e39032c00a0bd40c700283a902ec00a07740af002855102ac00a5a040a70028291028c00a8c5409b002a311023c00a0a3408b0029ce9021c00a6e94083002a06d01dc00a3e040730028f8501ad97601996ed018c09e0199999015d78e1ff9641014c4160fb840d012c83202780660c1898a21081a500fc00a347a35100ec00a3df402f1e180e5008c09e0b08365007c00a22087e20b440030028001006c09e019840a5e387fe5db400f088800b005800a0ed814a0cd801a002802e008a44e3438f2200e8efe0ed814a208847208181421fc800e0cb9f9a019801e1c08366124994a6668f3e2108e2a1b890de43c910645a872e1cd9bfa1ef8b7e30085d2297400f002801a008a44e3bf83b6052882200b847205087f200f804a003849265297b21b890f682a400f002800d012c00a5668fa604f403f008800a0ed814a022803e3e9811d00fd7b20ff8459008c00a0ed814a00b847205087f2122401f00283b67e68305002c01a007882a00b800a9218ee20059f9a00f9f6a008a0ca119812e065403f00b933a002402320a9f9a08182e61e4401f005801e04a810266d8022012882a00b800a921803e3b44023051802e11c81421fc86e9007c82a00b800a9218ed23938e3e39183623898ee2005820655e81262c1838a00780da08f847a0af80be120401f002801620a802e9218ed238f8e46044847208181421fc840a86086ea) (ReplayFast.packedGroup 5 0x2c006019807a009804a02a8e1200e804e00f8106002a2e63e480da3b68b9200b802a01a80622668d9a010946a34981ce7b2806e043862e7104067118846a03f4027384807248b820a39391e63d48f9a00b80660098079014c8fa016404f82e800a3b44013004848e0e5404307180f60278116529401f00780237e680060d8877a1dba3b621ea3520138e3e38480c1007cbc6314800600a836202a804a008801e30c840a02491223cf8346010805a2c28bde049804e3bf90263559fba2f7a37626488d60b38979013ce1200e404301291222c980ba23680424618a3e3bf8f5a00e83da10480b1010c04a4488b2602e919e7c7891e02c9da2304808d00ac02a014401739380aa01280167dd8432086402b01080de031804e00a8011037c00607480de224888603e821a03b824212380ea04097f903ec6b202a804a0728395010c0de2248886001804203e824600a41173eb808103ec01209080ee2c281d212380ea29097f9010c0de00180c604d88922219a2e074804201297f9037c00e001804e037804e0878395037dfe29128282037802a06c81ca031401700580f9011c01601141130058901006c01600640570058055043c01605b40f700582e903cc0160e440e70058151038c01626240db0058171035c01606740d300582d9033c0168da40cb00592bd031c0161e340bb00592cd02dc0164ff40b300596f502bc01666640a700599a5028c0165b7409b0059949025c0165bf409300596cd022c0165bc407f005968d01dc0165ec40670058895017c016645404f005824e0174023005801e3e8957a590804e00880163e880760058fa20c48016016808235b84de007964201f80f25ea80161fe807e007812a0168ab6590957a00180022be83c655b80a207c922e03884427994023005812a3e8831201f964230d957a007876e5df878601b80823cf800600080220f18d5692740230058b0a2f781261db84de16b81fe81f870e0ec80225ea401f005998a0078259013c01608680021ff806606994ee005821a00087fe01981a60f189da081804e01680063849d3231299a605e831e360404f005821a1ff804e0694067005821a00087fe0f189da0818066102978e022804f00181262f78b0a3849d3204d8ee20a8900e3128d228a1a48202b804d022c01601680063849d32312807e05e831e5ea40870dca24901ccc1201c408300380c501ec0163848e528d18f927e880a682e89023d38c1202082661568435014c006)) (q (ReplayFast.packedGroup 3 0x1280aa020807200e80020028d0e004a2f609b8f923898086086801a1ff80b24488096022807e02f805a00b80f20788042015802200a402f0198e1200e8d0e01ca2f609b8f92021821a38982fe02a804a3448abe01e8026020a0d245d91928ad82ce034802e00780d60899f9a032401b000809a00680a100bc21a39c86ba7199c4e7189c6a00d83fa3b28dbe3369c46715890e16a97e5004c0060198e1200e800a34382fe00f8f8e00480220334013001806601e8e12002803e7b1804a00e8d0e02187ea38f80c20bf802e7e6801201185222f7838d00fc006012803a21d8f91) (ReplayFast.packedGroup 2 0x7e180aa02580e601d805e0388f3e0d1884a0048e2639380ae078810a41790667b591760058a55004c00601280a602d825e3b6803a2be8b0a3bf805202b400b2ff81c5000c0022a28006384803a02a8026019800e00c8042008802a3b88eda0448cf244640030038006019807a0098e12))))) (ReplayFast.packedGroup 0 0x2020800a003801e001887a002802a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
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
  have Z362:=zu 7 0 [6,15,39] (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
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
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  intro h16 h64 h78 h86 h88 h92 h112 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28690 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 3 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z779 16),(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1531,(zp true [19,25,41] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z174,(zb 26 5 (by decide)),Z174,Z174⟩,⟨Z1005,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1774,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1774,Z1774⟩,⟨bk113.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z334,(zb 54 1 (by decide)),Z334,Z334⟩,⟨Z1190,(zp true [11,31,37] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1973,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1973,Z1973⟩,⟨(R u86 Z2770 86),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z489,(zp true [14,22] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u92 Z1344 92),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2088,(zp false [20,30] [40] 1 0 (by decide)),Z2088,Z2088⟩,(zu 57 0 [56,59,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u16 Z795 16),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1583,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨bk45.2.1.2.1.1,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z192,(zb 34 4 (by decide)),Z192,Z192⟩,⟨(R Z1063 u22 22),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk107.1.2.1.1.1,(zp true [28,31,38] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z357,(m.conC 7 (by decide)),Z357,Z357⟩,⟨Z1218,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z1994,(zp false [5,24] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨Z2817,(zp false [29,33,54] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [19,25] [16] 1 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 Z1388 92),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2175,(zp false [29,51] [40] 1 0 (by decide)),Z2175,Z2175⟩,bk43.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z906 u22 22),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u127 Z1613 127),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2505 49),(zp false [6,29,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(zb 39 4 (by decide)),Z247,Z247⟩,⟨(R u86 Z1138 86),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1875,(zp true [31,37,38] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2654,(zp false [18,29,30] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R Z2047 u111 111),(zp false [9,18] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨(R u92 Z605 92),(zp true [25,31] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1451 92),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,6,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z960,(zp true [7,14,31] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,31,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z300,(zb 48 0 (by decide)),Z300,Z300⟩,⟨Z1155,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1155,Z1155⟩,⟨bk109.1.1.2.1.1,(zp true [35,37,55] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1315,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2063,(zp false [17,51] [40] 1 0 (by decide)),Z2063,Z2063⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u16 Z682 16),(zp true [28,31] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1488,(zp true [14,37,41] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 3 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u16 Z783 16),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1545 u22 22) u62 62),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨bk109.1.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z178,(zb 29 0 (by decide)),Z178,Z178⟩,⟨Z1019,(zp true [7,25,55] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1780,(zp true [26,31,41] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z343,(zb 57 0 (by decide)),Z343,Z343⟩,⟨Z1194,(zp true [11,31,55] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1981,(zp false [3,6] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R u126 (R u86 Z2775 86) 126),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z501,(zp true [14,26] [32] 0 1 (by decide)),Z501,Z501⟩,⟨(R u92 Z1348 92),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2097 u112 112),(zp false [20,53] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 57 0 [59,41,25] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 13 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1601,(zp true [19,37,55] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,20,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 35 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u86 Z1070 86),(zp true [7,37,55] [] 0 0 (by decide)),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1841,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1223 u22 22),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2018,(zp false [6,18] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u127 Z2822 127),(zp false [29,39,57] [] 0 0 (by decide)),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1394 92),(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2179,(zp false [30,54] [40] 1 0 (by decide)),Z2179,Z2179⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 18 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u86 Z921 86),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u127 Z1618 127),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z268 u22 22),(zb 41 3 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1142 86) u88 88),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1880,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1880,Z1880⟩,⟨Z2667,(zp false [18,29,53] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z392,(zp true [11,25] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1286,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨Z2051,(zp false [9,29] [40] 1 0 (by decide)),Z2051,Z2051⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨Z618,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z618,Z618⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [14,28,41] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z985,(zp true [7,19,22] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z314,(zb 48 5 (by decide)),Z314,Z314⟩,⟨Z1160,(zp true [11,25,26] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z465,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),Z465,Z465⟩,⟨Z1325,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1325,Z1325⟩,⟨Z2067,(zp false [18,20] [40] 1 0 (by decide)),Z2067,Z2067⟩,(R (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) u128 128)⟩,⟨⟨Z696,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),Z696,Z696⟩,⟨Z1494,(zp true [14,41,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.2.2.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 8 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u16 Z787 16),(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),(zp true [19,28,55] [] 0 0 (by decide)),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨bk109.1.2.1.1.2,(zp false [5,29,33] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z184,(zb 29 4 (by decide)),Z184,Z184⟩,⟨(R u92 Z1029 92),(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z349,(m.conC 2 (by decide)),Z349,Z349⟩,⟨(R Z1198 u88 88),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1986,(zp false [3,20] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R u126 (R u86 Z2780 86) 126),(zp false [24,29,30] [] 0 0 (by decide)),(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [14,38] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1358,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1358,Z1358⟩,⟨Z2102,(zp false [24,29] [40] 1 0 (by decide)),Z2102,Z2102⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,11,14] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u127 Z1605 127),(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,24,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 37 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u86 Z1077 86),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1853,(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨Z2645,(zp false [18,20,29] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z365,(zp true [7,31] [16] 0 0 (by decide)),Z365,Z365⟩,⟨(R Z1227 u22 22),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2025,(zp false [6,30] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u127 Z2830 127),(zp false [30,33,39] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,25] [32] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1412,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨Z2203,(zp false [54,57] [40] 1 0 (by decide)),Z2203,Z2203⟩,bk45.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u86 Z927 86),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u86 Z276 86),(zb 42 1 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 Z1147 86) u88 88),(zp true [11,14,28] [] 0 0 (by decide)),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z1884,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨(R Z2676 u124 124),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1302,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1302,Z1302⟩,⟨Z2055,(zp false [9,54] [40] 1 0 (by decide)),Z2055,Z2055⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1466,(zp true [14,31,35] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z141,(zb 25 1 (by decide)),Z141,Z141⟩,⟨Z990,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z990,Z990⟩,⟨Z1749,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1749,Z1749⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,30,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z320,(zb 51 4 (by decide)),Z320,Z320⟩,⟨Z1166,(zp true [11,25,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1956,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨Z2734,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z475,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨(R Z1329 u28 28),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2075,(zp false [18,33] [40] 1 0 (by decide)),Z2075,Z2075⟩,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨Z750,(zp true [31,37] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R Z1514 u125 125),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),(zp false [3,29,53] [] 0 0 (by decide)),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u16 Z791 16),(R (zp true [41,47] [16] 0 0 (by decide)) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1573,(zp true [19,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.2.1.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z188,(zb 33 2 (by decide)),Z188,Z188⟩,⟨(R Z1038 u88 88),(zp true [7,31,41] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z353,(m.conC 8 (by decide)),Z353,Z353⟩,⟨Z1208,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1208,Z1208⟩,⟨Z1990,(zp false [3,54] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2810,(zp false [29,30,54] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z512,(zp true [14,55] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R Z1382 u28 28),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [24,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u126 (zu 57 1 [61,41,25] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 15 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z883,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1609,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1609,Z1609⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u86 Z1128 86),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1864,(zp true [31,35,41] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2650,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z369,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),Z369,Z369⟩,⟨Z1261,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1261,Z1261⟩,⟨Z2041,(zp false [6,53] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2840,(zp false [33,53,57] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1444 92),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.2.1.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z953,(zp true [7,14,19] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R u64 (R u16 Z1641 16) 64),(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z286,(zb 44 0 (by decide)),Z286,Z286⟩,⟨Z1151,(zp true [11,14,55] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1888,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z1888,Z1888⟩,⟨(R Z2680 u124 124),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z429,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z429,Z429⟩,⟨Z1307,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2059,(zp false [17,24] [40] 1 0 (by decide)),Z2059,Z2059⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [26,47] [32] 0 0 (by decide)) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1473,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1473,Z1473⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,18,51] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z166,(zb 26 0 (by decide)),Z166,Z166⟩,⟨Z996,(zp true [7,22,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1768,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z330,(zb 53 2 (by decide)),Z330,Z330⟩,⟨Z1186,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z1186,Z1186⟩,⟨Z1965,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨(R u126 Z2762 126),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z480,(R (R (zp true [13,59] [16] 0 0 (by decide)) u78 78) u124 124),Z480,Z480⟩,⟨(R u92 Z1335 92),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2081,(zp false [18,57] [40] 1 0 (by decide)),Z2081,Z2081⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [31,41] [32] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1519,(zp true [19,22,55] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,(zb 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 5 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z780 16),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1540 u22 22),(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z175,(zb 28 0 (by decide)),Z175,Z175⟩,⟨Z1008,(zp true [7,25,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1775,(zp true [26,31,35] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z335,(m.conC 3 (by decide)),Z335,Z335⟩,⟨Z1191,(zp true [11,31,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1975,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z1975,Z1975⟩,⟨(R u126 Z2771 126),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z495,(zp true [14,25] [16] 1 0 (by decide)),Z495,Z495⟩,⟨(R u92 Z1345 92),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2091,(zp false [20,33] [40] 1 0 (by decide)),Z2091,Z2091⟩,(zu 57 0 [56,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u16 Z796 16),(R (R (zp true [47,59] [16] 0 0 (by decide)) u112 112) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1584,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨bk109.2.1.2.2.1,(zp false [6,18,24] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z193,(zb 34 5 (by decide)),Z193,Z193⟩,⟨(R Z1064 u22 22),(zp true [7,35,38] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1833,(zp true [28,31,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(m.conC 6 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1219,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1219,Z1219⟩,⟨Z1995,(zp false [5,29] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u127 Z2818 127),(zp false [29,39,51] [] 0 0 (by decide)),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [19,28] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1391 92),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2176,(zp false [29,53] [40] 1 0 (by decide)),Z2176,Z2176⟩,(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 17 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z907,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R u127 Z1614 127),(zp true [22,31,41] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.1.1.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z256,(zb 41 0 (by decide)),Z256,Z256⟩,⟨(R u86 Z1139 86),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1876,(zp true [31,37,41] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2661,(zp false [18,29,33] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z380,(zp true [11,14] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1279,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨(R Z2048 u111 111),(zp false [9,20] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64)⟩,⟨⟨(R u92 Z607 92),(R (zp true [25,47] [16] 0 0 (by decide)) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1453 92),(zp true [14,26,55] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2225 43),(zp false [3,9,24] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z968,(zp true [7,14,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [25,31,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z308,(zb 48 1 (by decide)),Z308,Z308⟩,⟨Z1157,(zp true [11,22,25] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk109.1.1.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1316,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1316,Z1316⟩,⟨Z2064,(zp false [17,53] [40] 1 0 (by decide)),Z2064,Z2064⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [28,47] [16] 0 0 (by decide)) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1489,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z784 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u126 Z1549 126),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z179,(zb 29 1 (by decide)),Z179,Z179⟩,⟨(R u92 Z1023 92),(zp true [7,26,31] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1781,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨Z2574,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z346,(zb 57 2 (by decide)),Z346,Z346⟩,⟨(R Z1195 u88 88),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1982,(zp false [3,9] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨(R u86 Z2776 86),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z505,(zp true [14,28] [32] 0 1 (by decide)),Z505,Z505⟩,⟨(R u92 Z1349 92),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2099 u112 112),(zp false [20,54] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 57 0 [49,41,25] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 13 5 (by decide)),Z35,Z35⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [55,59] [16] 1 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u127 Z1602 127),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,23,24] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 35 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u86 Z1071 86),(zp true [7,38,55] [] 0 0 (by decide)),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1847,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1847,Z1847⟩,⟨Z2628,(zp false [17,51,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z362 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1224 u22 22),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2020,(zp false [6,20] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2823,(zp false [29,51,53] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,55] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1395 92),(zp true [14,19,31] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2197,(zp false [30,57] [40] 1 0 (by decide)),Z2197,Z2197⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u86 Z922 86),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1619,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1619,Z1619⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z270 u22 22),(zb 41 4 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1143 86) u88 88),(zp true [11,14,19] [] 0 0 (by decide)),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z1881,(zp true [31,38,41] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2670,(zp false [18,29,54] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [11,31] [16] 1 0 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1287,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z2052,(zp false [9,30] [40] 1 0 (by decide)),Z2052,Z2052⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [25,55] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 24 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z986,(zp true [7,19,31] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1731,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.2.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z315,(zb 51 0 (by decide)),Z315,Z315⟩,⟨Z1161,(zp true [11,25,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1939,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z469,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z469,Z469⟩,⟨Z1326,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2068,(zp false [18,24] [40] 1 0 (by decide)),Z2068,Z2068⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨Z724,(zp true [28,55] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1498,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1498,Z1498⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 8 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u16 Z788 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(zp false [5,29,39] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z185,(m.conC 5 (by decide)),Z185,Z185⟩,⟨(R u92 Z1030 92),(zp true [7,31,35] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z350,(zb 59 0 (by decide)),Z350,Z350⟩,⟨(R Z1199 u88 88),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,(zp false [3,24] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨Z2787,(zp false [24,29,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z509,(zp true [14,41] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1360,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,30] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u126 (zu 57 1 [56,61,25] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 14 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,19] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1606,(zp true [22,25,28] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk49.1.1.1.2.1,(zp false [6,24,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 37 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1094,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1094,Z1094⟩,⟨Z1856,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨Z2646,(zp false [18,20,33] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z366,(zp true [7,31] [16] 1 0 (by decide)),Z366,Z366⟩,⟨Z1254,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2028,(zp false [6,33] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u127 Z2831 127),(zp false [33,39,51] [] 0 0 (by decide)),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,25] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1440 92),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2204,(zp false [3,5,6] [] 0 0 (by decide)),Z2204,Z2204⟩,bk45.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z87,(zb 20 1 (by decide)),Z87,Z87⟩,⟨(R u86 Z928 86),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u64 (R u16 Z1635 16) 64),(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨bk113.1.1.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z277,(zb 42 2 (by decide)),Z277,Z277⟩,⟨Z1148,(zp true [11,14,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1885,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1885,Z1885⟩,⟨Z2677,(zp false [18,51,57] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2056,(zp false [9,57] [40] 1 0 (by decide)),Z2056,Z2056⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,31] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1467,(zp true [14,31,37] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨Z162,(zb 25 2 (by decide)),Z162,Z162⟩,⟨Z992,(zp true [7,19,55] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1754,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,30,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z321,(zb 51 5 (by decide)),Z321,Z321⟩,⟨Z1167,(zp true [11,25,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1959,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1959,Z1959⟩,⟨(R (R Z2756 u22 22) u62 62),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z476,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),Z476,Z476⟩,⟨(R Z1330 u28 28),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2076,(zp false [18,39] [40] 1 0 (by decide)),Z2076,Z2076⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z764,(zp true [31,38] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R Z1515 u125 125),(zp true [19,22,25] [] 0 0 (by decide)),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u16 Z792 16),(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1574,(zp true [19,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 33 3 (by decide)),Z189,Z189⟩,⟨Z1042,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z354,(zb 59 5 (by decide)),Z354,Z354⟩,⟨Z1209,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z1991,(zp false [5,9] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R Z2811 u63 63),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1383 u28 28),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z897,(zp true [7,11,55] [] 0 0 (by decide)),Z897,Z897⟩,⟨Z1610,(zp true [22,26,55] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u86 Z1129 86),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1869,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1869,Z1869⟩,⟨Z2651,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1267,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1267,Z1267⟩,⟨(R Z2043 u111 111),(zp false [6,54] [40] 1 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2841,(zp false [39,51,57] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z589 u28 28),(zp true [22,55] [16] 1 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1445 92),(zp true [14,25,55] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 20 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z954,(zp true [7,14,25] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R u64 (R u16 Z1645 16) 64),(zp true [25,28,55] [] 0 0 (by decide)),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u86 Z289 86),(zb 44 1 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1152,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨Z1889,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1889,Z1889⟩,⟨Z2681,(zp false [20,29,30] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1312,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2060,(zp false [17,29] [40] 1 0 (by decide)),Z2060,Z2060⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩,⟨⟨(R Z665 u78 78),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,(zp true [14,31,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R (R (zl 63 0 [62,61,59,47,31] (by decide)) u62 62) u63 63) 64)⟩⟩,⟨⟨⟨Z167,(zb 26 1 (by decide)),Z167,Z167⟩,⟨Z999,(zp true [7,22,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1770,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1770,Z1770⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z331,(zb 53 4 (by decide)),Z331,Z331⟩,⟨Z1187,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z1966,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1966,Z1966⟩,⟨(R u86 Z2764 86),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨Z484,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z484,Z484⟩,⟨(R u92 Z1337 92),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2082,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2082,Z2082⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1520,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1520,Z1520⟩,⟨bk45.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 5 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u16 Z781 16),(zp true [31,55] [16] 1 0 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1543 u22 22) u62 62),(zp true [19,25,55] [] 0 0 (by decide)),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u45 Z2312 45),(zp false [5,9,24] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z176,(zb 28 1 (by decide)),Z176,Z176⟩,⟨(R u92 Z1017 92),(zp true [7,25,31] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1778,(zp true [26,31,37] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.1.1,(zp false [17,18,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z336,(zb 54 5 (by decide)),Z336,Z336⟩,⟨Z1192,(zp true [11,31,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1976,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z1976,Z1976⟩,⟨(R u86 Z2773 86),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z499,(zp true [14,25] [32] 0 1 (by decide)),Z499,Z499⟩,⟨(R u92 Z1346 92),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2094,(zp false [20,39] [40] 1 0 (by decide)),Z2094,Z2094⟩,(zu 57 0 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u16 Z797 16),(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1589,(zp true [19,37,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [6,18,29] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨Z194,(zb 35 0 (by decide)),Z194,Z194⟩,⟨(R Z1065 u22 22),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1837,(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z359,(zb 63 2 (by decide)),Z359,Z359⟩,⟨Z1221,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1221,Z1221⟩,⟨Z2006,(zp false [6,9] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2820,(zp false [29,39,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [19,31] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1392 92),(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2177,(zp false [29,54] [40] 1 0 (by decide)),Z2177,Z2177⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 17 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z908 u22 22),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u127 Z1616 127),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z262,(zb 41 1 (by decide)),Z262,Z262⟩,⟨(R u86 Z1140 86),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1877,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1877,Z1877⟩,⟨Z2664,(zp false [18,29,39] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z383,(zp true [11,22] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1281,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨Z2049,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2049,Z2049⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨(R u92 Z611 92),(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1456 92),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u126 (R (zl 61 1 [60,57,53,45,29] (by decide)) u125 125) 126)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 23 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z983,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z983,Z983⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z309,(zb 48 2 (by decide)),Z309,Z309⟩,⟨Z1158,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1158,Z1158⟩,⟨bk109.1.1.2.1.2,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z455,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1317,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2065,(zp false [17,54] [40] 1 0 (by decide)),Z2065,Z2065⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u16 Z685 16),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1490,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u16 Z785 16),(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u86 Z1550 86),(zp true [19,28,35] [] 0 0 (by decide)),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z180,(zb 29 2 (by decide)),Z180,Z180⟩,⟨(R u92 Z1024 92),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1782,(zp true [26,31,55] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2575,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z347,(zb 57 3 (by decide)),Z347,Z347⟩,⟨(R Z1196 u88 88),(zp true [11,37,41] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,(zp false [3,17] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨(R u126 Z2777 126),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [14,31] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1351,Z1351⟩,⟨(R Z2100 u112 112),(zp false [20,57] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1603,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 37 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u86 Z1072 86),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1849,(zp true [28,35,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2639,(zp false [17,53,54] [] 0 0 (by decide)),Z2639,Z2639⟩⟩,⟨⟨Z363,(zp true [7,19] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R Z1225 u22 22),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z2021,(zp false [6,24] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u127 Z2827 127),(zp false [29,51,54] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1397,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1397,Z1397⟩,⟨Z2201,(zp false [39,51] [40] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 18 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z923,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1625,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z272 u22 22),(zb 41 5 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 Z1144 86) u88 88),(zp true [11,14,25] [] 0 0 (by decide)),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1882,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1882,Z1882⟩,⟨Z2673,(zp false [18,29,57] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R Z402 u88 88),(zp true [11,31] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1296,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1296,Z1296⟩,⟨Z2053,(zp false [9,30] [46] 0 0 (by decide)),Z2053,Z2053⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [25,55] [32] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [14,28,55] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 24 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z988,(zp true [7,19,37] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1742,(zp true [25,35,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z317,(zb 51 1 (by decide)),Z317,Z317⟩,⟨Z1163,(zp true [11,25,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1943,(zp true [37,38,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z471,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z471,Z471⟩,⟨Z1327,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1327,Z1327⟩,⟨Z2072,(zp false [18,29] [40] 1 0 (by decide)),Z2072,Z2072⟩,(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨(R u16 Z729 16),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1503,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1503,Z1503⟩,⟨bk107.2.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u16 Z789 16),(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u126 (R u86 Z1563 86) 126),(zp true [19,31,35] [] 0 0 (by decide)),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨Z2329,(zp false [5,29,51] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z186,(m.conC 11 (by decide)),Z186,Z186⟩,⟨Z1031,(zp true [7,31,37] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z351,(zb 59 1 (by decide)),Z351,Z351⟩,⟨Z1206,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1206,Z1206⟩,⟨Z1988,(zp false [3,29] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2797,(zp false [24,29,57] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1371,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [24,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 14 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,11,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u127 Z1607 127),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,24,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 38 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u86 Z1126 86),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1858,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨Z2647,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,31] [32] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1255,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2032,(zp false [6,39] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u127 Z2833 127),(zp false [33,51,57] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z559,(zp true [22,31] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u92 Z1441 92),(zp true [14,22,55] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2206,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2206,Z2206⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩⟩,⟨⟨⟨Z88,(zb 20 2 (by decide)),Z88,Z88⟩,⟨Z933,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨(R u16 Z1639 16),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u86 Z283 86),(zb 42 3 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1149,(zp true [11,14,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1886,(zp true [31,41,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2678 u124 124),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z406,Z406⟩,⟨Z1305,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z2057,(zp false [17,18] [40] 1 0 (by decide)),Z2057,Z2057⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [26,47] [16] 0 0 (by decide)) u112 112),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1468,(zp true [14,31,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z164,(zb 25 4 (by decide)),Z164,Z164⟩,⟨Z993,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z993,Z993⟩,⟨Z1755,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,33,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z328,(zb 53 0 (by decide)),Z328,Z328⟩,⟨Z1172,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1172,Z1172⟩,⟨Z1962,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),Z1962,Z1962⟩,⟨(R Z2757 u22 22),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z478,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z478,Z478⟩,⟨(R Z1333 u28 28),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2078,(zp false [18,51] [40] 1 0 (by decide)),Z2078,Z2078⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [31,41] [16] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1516 u125 125),(zp true [19,22,37] [] 0 0 (by decide)),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨bk45.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u16 Z793 16),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1575,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨bk45.2.1.2.2.1,(zp false [6,9,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z190,(zb 33 4 (by decide)),Z190,Z190⟩,⟨Z1056,(zp true [7,31,55] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,31,35] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(m.conC 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1210,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1210,Z1210⟩,⟨Z1992,(zp false [5,17] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R Z2812 u63 63),(zp false [29,33,51] [] 0 0 (by decide)),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1385 u28 28),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z904 u22 22),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u127 Z1611 127),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u86 Z1130 86),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1870,(zp true [31,35,55] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2652,(zp false [18,24,29] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1275,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨(R Z2044 u111 111),(zp false [6,57] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 Z2842 64),(zp false [51,53,54] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1447 92),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 22 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z958,(zp true [7,14,26] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u92 Z1652 92),(zp true [25,31,35] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u86 Z292 86),(m.conC 4 (by decide)),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1153,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1153,Z1153⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1313,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2061,(zp false [17,30] [40] 1 0 (by decide)),Z2061,Z2061⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨(R u16 Z674 16),(zp true [26,55] [32] 0 1 (by decide)),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1484,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1484,Z1484⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R (R (zl 63 0 [62,61,55,47,31] (by decide)) u62 62) u63 63) 64)⟩⟩,⟨⟨⟨Z172,(zb 26 2 (by decide)),Z172,Z172⟩,⟨Z1001,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1771,(zp true [26,28,31] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z332,(zb 53 5 (by decide)),Z332,Z332⟩,⟨Z1188,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨Z1967,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z1967,Z1967⟩,⟨(R u126 Z2768 126),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z485,(R (R (zp true [13,59] [32] 0 0 (by decide)) u78 78) u124 124),Z485,Z485⟩,⟨Z1339,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1339,Z1339⟩,⟨Z2085,(zp false [20,24] [40] 1 0 (by decide)),Z2085,Z2085⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u125 125)⟩,⟨⟨(R Z776 u111 111),(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1522,(zp true [19,25,28] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 5 2 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u16 Z782 16),(zp true [31,55] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1544 u22 22) u62 62),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z177,(zb 28 2 (by decide)),Z177,Z177⟩,⟨Z1018,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨Z1779,(zp true [26,31,38] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z340,(m.conC 9 (by decide)),Z340,Z340⟩,⟨Z1193,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z1979,(zp false [20] [40,46] 1 0 (by decide)),Z1979,Z1979⟩,⟨(R u126 Z2774 126),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z500,(zp true [14,26] [16] 1 0 (by decide)),Z500,Z500⟩,⟨(R u92 Z1347 92),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2096 u112 112),(zp false [20,51] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 57 0 [59,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 13 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u16 Z801 16),(R (R (zp true [47,59] [32] 0 0 (by decide)) u112 112) u124 124),(R u16 Z801 16),(R u16 Z801 16)⟩,⟨Z1599,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1599,Z1599⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [6,20,24] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 35 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1067 u22 22),(zp true [7,37,38] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1840,(zp true [28,31,55] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z360,(zb 63 3 (by decide)),Z360,Z360⟩,⟨(R Z1222 u22 22),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2017,(zp false [6,17] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u127 Z2821 127),(zp false [29,39,54] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1393 92),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2178,(zp false [29,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u86 Z920 86),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u127 Z1617 127),(zp true [22,31,55] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z265,(zb 41 2 (by decide)),Z265,Z265⟩,⟨(R u86 Z1141 86),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1879,(zp true [31,37,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2666,(zp false [18,29,51] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z386,(zp true [11,25] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1284,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2050,(zp false [9,24] [40] 1 0 (by decide)),Z2050,Z2050⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64)⟩,⟨⟨(R Z613 u80 80),(R (zp true [25,47] [32] 0 0 (by decide)) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u92 Z1461 92) u124 124),(zp true [14,28,31] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 23 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z984,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z984,Z984⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [25,31,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z310,(zb 48 4 (by decide)),Z310,Z310⟩,⟨Z1159,(zp true [11,22,55] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z459,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1324,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2066,(zp false [17,57] [40] 1 0 (by decide)),Z2066,Z2066⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z688,(R (zp true [28,47] [32] 0 0 (by decide)) u112 112),Z688,Z688⟩,⟨Z1493,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1493,Z1493⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 6 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u16 Z786 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u126 Z1552 126),(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z183,(zb 29 3 (by decide)),Z183,Z183⟩,⟨Z1025,(zp true [7,28,31] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1784,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z348,(zb 57 4 (by decide)),Z348,Z348⟩,⟨(R Z1197 u88 88),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1985,(zp false [3,18] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨(R u126 (R u86 Z2778 86) 126),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [14,31] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨(R Z2101 u112 112),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1604,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1604,Z1604⟩,⟨(R u64 (R u16 Z2455 16) 64),(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 37 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u86 Z1076 86),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1850,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨Z2642,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2642,Z2642⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,22] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1226,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z1226,Z1226⟩,⟨Z2022,(zp false [6,29] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u127 Z2828 127),(zp false [29,53,54] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1403,(zp true [14,19,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2202,(zp false [51,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 18 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u86 Z926 86),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1627,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1627,Z1627⟩,⟨bk113.1.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z273 u22 22),(zb 42 0 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u86 Z1145 86) u88 88),(zp true [11,14,26] [] 0 0 (by decide)),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1883,(zp true [31,38,55] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2675 u124 124),(zp false [18,33,51] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1301,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2054,(zp false [9,51] [40] 1 0 (by decide)),Z2054,Z2054⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R u92 Z1465 92) u124 124),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z139,(zb 25 0 (by decide)),Z139,Z139⟩,⟨Z989,(zp true [7,19,38] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1743,(zp true [25,37,41] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z318,(zb 51 2 (by decide)),Z318,Z318⟩,⟨Z1164,(zp true [11,25,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1955,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨(R Z2731 u125 125),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z472,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z472,Z472⟩,⟨(R Z1328 u28 28),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2074,(zp false [18,30] [40] 1 0 (by decide)),Z2074,Z2074⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨(R u16 Z732 16),(zp true [31,35] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1506,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1506,Z1506⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u16 Z790 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1572,(zp true [19,31,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z187,(zb 33 0 (by decide)),Z187,Z187⟩,⟨(R u92 Z1035 92),(zp true [7,31,38] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1807,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1807,Z1807⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z352,(zb 59 2 (by decide)),Z352,Z352⟩,⟨Z1207,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z1989,(zp false [3,39] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R Z2809 u63 63),(zp false [29,30,53] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1381 u28 28),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [24,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u126 (zu 57 1 [61,49,25] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 14 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,11,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u127 Z1608 127),(zp true [22,25,55] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk49.1.1.1.1.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u86 Z1127 86),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1863,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1863,Z1863⟩,⟨Z2648,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,31] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1258,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1258,Z1258⟩,⟨Z2038,(zp false [6,51] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2836,(zp false [33,53,54] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z565,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),Z565,Z565⟩,⟨(R u92 Z1442 92),(zp true [14,25,31] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z941,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z941,Z941⟩,⟨(R u64 Z1640 64),(zp true [25,28,31] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u86 Z285 86),(zb 42 4 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1150,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1150,Z1150⟩,⟨Z1887,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨(R Z2679 u124 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1306,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2058,(zp false [17,20] [40] 1 0 (by decide)),Z2058,Z2058⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1471,(zp true [14,31,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z165,(zb 25 5 (by decide)),Z165,Z165⟩,⟨Z995,(zp true [7,22,25] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1756,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.2.1.1,(zp false [9,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z329,(zb 53 1 (by decide)),Z329,Z329⟩,⟨Z1185,(zp true [11,25,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1964,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨(R (R Z2760 u22 22) u62 62),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z479,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z479,Z479⟩,⟨(R u92 Z1334 92),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2079,(zp false [18,53] [40] 1 0 (by decide)),Z2079,Z2079⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [31,41] [16] 1 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1517 u125 125),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk45.2.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u16 Z794 16),(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1577,(zp true [19,31,55] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 33 5 (by decide)),Z191,Z191⟩,⟨Z1057,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1057,Z1057⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,31,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z356,(m.conC 1 (by decide)),Z356,Z356⟩,⟨Z1211,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1211,Z1211⟩,⟨Z1993,(zp false [5,20] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R u127 Z2815 127),(zp false [29,33,53] [] 0 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,22] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1387 92),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2155,(zp false [29,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z905 u22 22),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1612,(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),Z1612,Z1612⟩,⟨bk49.1.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z244,(zb 39 2 (by decide)),Z244,Z244⟩,⟨(R u86 Z1131 86),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1873,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1873,Z1873⟩,⟨Z2653,(zp false [18,24,51] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z372,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),Z372,Z372⟩,⟨Z1276,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1276,Z1276⟩,⟨(R Z2046 u111 111),(zp false [9,17] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R u92 Z599 92),(zp true [25,31] [16] 1 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1450 92),(zp true [14,26,31] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,29] (by decide)) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z959,(zp true [7,14,28] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp true [25,31,37] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 10 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1154,(zp true [11,19,55] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk45.1.1.2.2.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,29,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1314,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1314,Z1314⟩,⟨Z2062,(zp false [17,33] [40] 1 0 (by decide)),Z2062,Z2062⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩,⟨⟨Z679,(zp true [28,31] [16] 1 0 (by decide)),Z679,Z679⟩,⟨Z1487,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1487,Z1487⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 26 4 (by decide)),Z173,Z173⟩,⟨Z1002,(zp true [7,22,55] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1772,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z333,(zb 54 0 (by decide)),Z333,Z333⟩,⟨Z1189,(zp true [11,31,35] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1969,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨(R u126 (R u86 Z2769 86) 126),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨Z488,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),Z488,Z488⟩,⟨Z1342,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),Z1342,Z1342⟩,⟨Z2087,(zp false [20,29] [40] 1 0 (by decide)),Z2087,Z2087⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1525,(zp true [19,25,35] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
