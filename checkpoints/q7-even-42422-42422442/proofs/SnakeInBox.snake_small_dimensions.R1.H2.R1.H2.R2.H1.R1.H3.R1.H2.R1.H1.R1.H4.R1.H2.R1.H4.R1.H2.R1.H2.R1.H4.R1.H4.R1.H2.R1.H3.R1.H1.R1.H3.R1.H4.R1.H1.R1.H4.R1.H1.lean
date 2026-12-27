import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s31777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887615) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 1080971125033140276) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 122606552809508) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1153049058962374692) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940896786378424328) (lf 1008900884732313624) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 100344827939109294114947140) (lf 738678308946083848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911047)) (node (node (lf 10671480971) (lf 3490135) (lf 10671480971) (lf 10671480971)) (node (lf 16174620817) (lf 131954281152576) (lf 16174620817) (lf 16174620817)) (node (lf 123709085573321) (lf 7674593209172499939340) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735787)) (node (node (lf 2080579607) (lf 1135014318145765392) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 74772361183240) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288981) (lf 140748495519780) (lf 6510288981) (lf 6510288981)) (lf 134705544077493))) (node (node (node (lf 1204363) (lf 17249050817) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 1071972721200316458) (lf 13893165191) (lf 13893165191)) (node (lf 843877) (lf 8707908129171172032550) (lf 843877) (lf 843877))) (node (node (lf 7379454317793767399556) (lf 3309867) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772000427) (lf 139648580960286) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 8781388844198808289288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175145161)) (node (node (lf 1225023080250834952) (lf 3342697) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8929043885775664726162) (lf 123159127523406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8855446076609906966728) (lf 1044923084010487822) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1974385)) (node (node (lf 10330573011789929414664) (lf 1409091) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173731159212084) (lf 950352989259120652) (lf 173731159212084) (lf 173731159212084)) (node (lf 761931) (lf 17181179960) (lf 761931) (lf 761931)) (lf 17248985321))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 109960827043856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 1044951125180874820) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1062963868517138488) (lf 1925283) (lf 1925283))) (node (node (lf 42332338626571) (lf 3440961) (lf 42332338626571) (lf 42332338626571)) (node (lf 1564843) (lf 13423181896) (lf 1564843) (lf 1564843)) (node (lf 131405666967695) (lf 1044909887320424456) (lf 131405666967695) (lf 131405666967695)) (lf 9224444023324234301610)) (node (node (lf 10805715081) (lf 3195253) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 8855256897381701435422) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 801728704534691860) (lf 134704738771141) (lf 134704738771141)) (lf 16175177961)) (node (node (lf 972865490711117960) (lf 13826023502) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564855) (lf 950349691261059092) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 1062977066146562152) (lf 1827019) (lf 1827019)) (lf 16980599019))) (node (node (node (lf 10134560903) (lf 3522833) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 100065759117336) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 140753864646772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 1153052359242137662) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 3375437) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583335) (lf 138550545711156) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412305) (lf 8707908112678497615880) (lf 53331750412305) (lf 53331750412305)) (lf 132507057627309)) (node (node (lf 10182981059645083369476) (lf 3473791) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 1135023665873649748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 1098959680723943444) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724936101522781798452)) (node (node (lf 88521357615247) (lf 954870333990141982) (lf 88521357615247) (lf 88521357615247)) (node (lf 140750441922720) (lf 116011631378500) (lf 140750441922720) (lf 140750441922720)) (node (lf 15101305045) (lf 855774093315080228) (lf 15101305045) (lf 15101305045)) (lf 141304224653533)))) (node (node (node (node (lf 155655) (lf 9445881518900173848766) (lf 155655) (lf 155655)) (node (lf 1008894837821472912) (lf 918841538581725238) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167502018) (lf 140751649669156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 855775192826708006) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3309861) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 9371900836136794882072) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 855771899257929736) (lf 114912724082885) (lf 114912724082885)) (lf 9076870068535266164902)) (node (node (lf 113810124955783) (lf 3408225) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920813158069854242) (lf 113263120072776) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 123709085573265) (lf 1062926485121597452) (lf 123709085573265) (lf 123709085573265)) (lf 16175194343)) (node (node (lf 10671562903) (lf 878294296514854936) (lf 10671562903) (lf 10671562903)) (node (lf 12819259547) (lf 1004407179635572744) (lf 12819259547) (lf 12819259547)) (node (lf 6510288921) (lf 1071947981517602854) (lf 6510288921) (lf 6510288921)) (lf 2023667))) (node (node (node (lf 1597587) (lf 17248952513) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 1080980471888609364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 127558314950712) (lf 57729796874309) (lf 57729796874309)) (node (lf 942183) (lf 1153035865225297962) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3227955) (lf 2885804043) (lf 2885804043)) (node (lf 1925291) (lf 105564391079976) (lf 1925291) (lf 1925291)) (node (lf 8707854109071898083468) (lf 8560036922513145774088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855486620552901755048)) (node (node (lf 114908697059469) (lf 3309933) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187621) (lf 123159530176596) (lf 3557187621) (lf 3557187621)) (node (lf 8855446076609906933904) (lf 140748226936846) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129722695761)) (node (node (lf 10330573028832560971784) (lf 12215148598) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956063) (lf 950373879980359692) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 1071961175657136190) (lf 1007699) (lf 1007699)) (lf 1153056760913527000))) (node (node (node (lf 10000375941) (lf 3293449) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 140751649931332) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 140753058463800) (lf 1876069) (lf 1876069))) (node (node (lf 1207006482650996746) (lf 3547567) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1368207) (lf 15033794656) (lf 1368207) (lf 1368207)) (node (lf 8781650092566125297806) (lf 140746615619592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 99517749035156) (lf 7084369471799921393704) (lf 99517749035156) (lf 99517749035156)) (node (lf 9003002018649834406084) (lf 1062937482922655764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248952553)) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 2089151) (lf 1098994317488193556) (lf 2089151) (lf 2089151)) (node (lf 2056403) (lf 1099008062188847212) (lf 2056403) (lf 2056403)) (lf 2089211))) (node (node (node (lf 11208417415) (lf 3277077) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 113259898847256) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893214411) (lf 1152998479547695112) (lf 13893214411) (lf 13893214411)) (node (lf 15906676933) (lf 1153052359644790852) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3359055) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417385) (lf 112162400469046) (lf 1417385) (lf 1417385)) (node (lf 44535388905489) (lf 1153052355618258952) (lf 44535388905489) (lf 44535388905489)) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 878285499884830736) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 9298077846437966217268) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023641) (lf 1153035863748902932) (lf 2023641) (lf 2023641)) (lf 16443662549)) (node (node (lf 105014166282383) (lf 1144021518340046878) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 127557510103144) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 1071946878650089508) (lf 16980353237) (lf 16980353237)) (lf 1153060609606910172)))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 1138821) (lf 1138821)) (node (lf 1008911880453030032) (lf 1008913531800387648) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172895966150788) (lf 1044957720237375526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345441489) (lf 140748628885542) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187435657) (lf 3227943) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749897) (lf 100066161770526) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323589) (lf 1062937482117349384) (lf 130306155323589) (lf 130306155323589)) (lf 13282160193960349040680)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 100617462112403) (lf 138551887888456) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724066449) (lf 1153049057351761932) (lf 114912724066449) (lf 114912724066449)) (lf 140203773485263)) (node (node (lf 12282159251) (lf 1080971123154092056) (lf 12282159251) (lf 12282159251)) (node (lf 137451705614490) (lf 1004417075240370184) (lf 137451705614490) (lf 137451705614490)) (node (lf 1777877) (lf 140748898172970) (lf 1777877) (lf 1777877)) (lf 17114783987))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 17181597752) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 1153049059901898802) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3506487) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 116559507521576) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 765686707202113544) (lf 43435743043599) (lf 43435743043599)) (lf 7449960491)) (node (node (lf 10805715087) (lf 3375473) (lf 10805715087) (lf 10805715087)) (node (lf 3825639461) (lf 131956428636256) (lf 3825639461) (lf 3825639461)) (node (lf 1728707) (lf 936826793187803150) (lf 1728707) (lf 1728707)) (lf 1657386792527921232)) (node (node (lf 88520954912905) (lf 12886237248) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 116009215311886) (lf 12953575583) (lf 12953575583)) (node (lf 1007643) (lf 1062957274937262148) (lf 1007643) (lf 1007643)) (lf 140753999036632))) (node (node (node (lf 13221666949) (lf 3260685) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 6715371526736136437776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 140751447679056) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 140753863868472) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 3260741) (lf 112709673787531) (lf 112709673787531)) (node (lf 1958031) (lf 100067638165556) (lf 1958031) (lf 1958031)) (node (lf 44535523156041) (lf 7674728314962298044424) (lf 44535523156041) (lf 44535523156041)) (lf 132507057873069)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1135006073687605300) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 738671706507608084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8255348851)) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 140200551833759) (lf 116009618112550) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 747687701855387684) (lf 2056347) (lf 2056347)) (lf 8389615733))) (node (node (node (lf 22541129293829) (lf 3473689) (lf 22541129293829) (lf 22541129293829)) (node (lf 57728185999399) (lf 138548666662936) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 7674485120582419595272) (lf 13893197963) (lf 13893197963)) (node (lf 15369543845) (lf 8781713142954398154832) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3539279) (lf 87420906365067) (lf 87420906365067)) (node (lf 1581225) (lf 131953610063926) (lf 1581225) (lf 1581225)) (node (lf 62128917192777) (lf 8781289767206029213708) (lf 62128917192777) (lf 62128917192777)) (lf 9298240007368015970476)) (node (node (lf 117110136283269) (lf 878294295977984016) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 8265060189303468556360) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728663) (lf 747687708834709540) (lf 1728663) (lf 1728663)) (lf 16980549845)) (node (node (lf 8191210140627843072142) (lf 107214598930486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042054213) (lf 130856044986478) (lf 55531042054213) (lf 55531042054213)) (node (lf 778319) (lf 8560226089090658467876) (lf 778319) (lf 778319)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1138823) (lf 17249067201) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 116009885696042) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191888) (lf 8707800042780114944038) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1342130965958639626) (lf 113260301500446) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306960629957) (lf 6125057697579801018376) (lf 130306960629957) (lf 130306960629957)) (lf 15638257833)) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602810945683) (lf 123158993305676) (lf 133602810945683) (lf 133602810945683)) (node (lf 132506252353737) (lf 87970460139534) (lf 132506252353737) (lf 132506252353737)) (lf 17114718439)) (node (node (lf 6715326495144419672198) (lf 11275624488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389140533) (lf 140752454746120) (lf 8389140533) (lf 8389140533)) (node (lf 15101272217) (lf 114359947362360) (lf 15101272217) (lf 15101272217)) (lf 16577781943))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 11543904272) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877768) (lf 1044957721847988286) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 140750239547448) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3277117) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 139649252048936) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465358) (lf 801715504221143048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15906726059)) (node (node (lf 9731940489) (lf 3506545) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 139654083887216) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8781587005880947834894) (lf 64327135043605) (lf 64327135043605)) (lf 16175194345)) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117047) (lf 122605076414478) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810635) (lf 1062963872007028816) (lf 1810635) (lf 1810635)) (lf 8523833459))) (node (node (node (lf 1006706695) (lf 3375377) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 86871619387416) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769540) (lf 140753327775852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 8781587032269226901566) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3408201) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819193999) (lf 113261777895476) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412361) (lf 8707800026287440527368) (lf 53331750412361) (lf 53331750412361)) (lf 139104396091621)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 1144024268058640456) (lf 34638441930791) (lf 34638441930791)) (node (lf 778263) (lf 1153011674492731412) (lf 778263) (lf 778263)) (lf 16577880243)) (node (node (lf 10551960982613777399822) (lf 17047249022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 14161281080) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389402717) (lf 1153012775078117412) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347548))) (node (node (node (lf 40134926016521) (lf 3440927) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 7822176175558769311768) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 666607515399782408) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 1153051262549065832) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3473749) (lf 113809185431687) (lf 113809185431687)) (node (lf 1974465) (lf 112163071557696) (lf 1974465) (lf 1974465)) (node (lf 114912858317001) (lf 1044923083876270092) (lf 114912858317001) (lf 114912858317001)) (lf 69826572574823)) (node (node (lf 7822230218758660702340) (lf 900827137522073616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 122606285029384) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 1044925284241702948) (lf 2023623) (lf 2023623)) (lf 16443416757)) (node (node (lf 123705863954585) (lf 123158389948512) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 17181597856) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 1153035864822644772) (lf 1827023) (lf 1827023)) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 90117) (lf 9445881521099734106334) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 1144021519816441908) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 1004407181514620964) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517712) (lf 8781713118765142343716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3195173) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342766245) (lf 7084369463003828371480) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 747685508200841224) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040911015)) (node (node (lf 113810124955787) (lf 3473755) (lf 113810124955787) (lf 113810124955787)) (node (lf 1080969475229286544) (lf 138551351017536) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 132505178595529) (lf 7674611223571009454092) (lf 132505178595529) (lf 132505178595529)) (lf 16175194347)) (node (node (lf 3691192343) (lf 1144021517400522768) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 116007603994632) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385289) (lf 91270202982438) (lf 5973385289) (lf 5973385289)) (lf 9298262528114529304756))) (node (node (node (lf 1335435) (lf 141304224686305) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1098994318964588586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 8781695105466144456742) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3326251) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 11544100904) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1153011673687425032) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175145129)) (node (node (lf 79724190736521) (lf 3178861) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 131955220676686) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1062937482520002574) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856946281)) (node (node (lf 10330573028832560988180) (lf 1597612) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 122604942196748) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 936853186835775550) (lf 1007709) (lf 1007709)) (lf 17248985305))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 112159850332176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035271) (lf 1062965523690389572) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 1071971067906097208) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626565) (lf 3473729) (lf 42332338626565) (lf 42332338626565)) (node (lf 1400975) (lf 13691617356) (lf 1400975) (lf 1400975)) (node (lf 131405532717199) (lf 1062924286098341896) (lf 131405532717199) (lf 131405532717199)) (lf 1941613)) (node (node (lf 114909770817673) (lf 3277173) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702322573477) (lf 9371765731446508404766) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 87970862792724) (lf 119311307415701) (lf 119311307415701)) (lf 141303419347153)) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 950352989795991572) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 1071984265401319528) (lf 2056415) (lf 2056415)) (lf 2072827))) (node (node (node (lf 11208302727) (lf 3178773) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 105563317338136) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 630578718380752904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 8707800059272789360708) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3391821) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 139650057355316) (lf 16040386703) (lf 16040386703)) (node (lf 62127843434513) (lf 8781695088973470040072) (lf 62127843434513) (lf 62127843434513)) (lf 139104127590605)) (node (node (lf 10182981059645284720644) (lf 3506559) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 7527136372163099492404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 140747420925972) (lf 1777875) (lf 1777875)) (lf 13724904574675183108148)) (node (node (lf 105014166282395) (lf 1080971123556745246) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 122608701145156) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 936838887815708708) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345131228)))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 155659) (lf 155659)) (node (lf 1008911880453079192) (lf 1135014320695902262) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 140752454975524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474257) (lf 936839987327336486) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92919001325701) (lf 3326245) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342749833) (lf 92369580261406) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082829) (lf 882793497022201864) (lf 114912724082829) (lf 114912724082829)) (lf 1908841)) (node (node (lf 13892706439) (lf 3440993) (lf 13892706439) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 116561655005256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595473) (lf 7674701295563557027852) (lf 132505178595473) (lf 132505178595473)) (lf 140203907735759)) (node (node (lf 10268893319) (lf 878301993096364056) (lf 10268893319) (lf 10268893319)) (node (lf 12013887643) (lf 936823494854443016) (lf 12013887643) (lf 12013887643)) (node (lf 5973286937) (lf 140748629737510) (lf 5973286937) (lf 5973286937)) (lf 2089207))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1144030866671910996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 129756532932664) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 1153051258388316202) (lf 942187) (lf 942187))) (node (node (lf 2885902347) (lf 3277107) (lf 2885902347) (lf 2885902347)) (node (lf 11611234469) (lf 109962437656616) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 8707610875103090622472) (lf 1695823) (lf 1695823)) (lf 1925227)) (node (node (lf 88520417992841) (lf 3342701) (lf 88520417992841) (lf 88520417992841)) (node (lf 3557187605) (lf 131955623329876) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609772716176) (lf 7674584203072756809742) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13577312605488510992464)) (node (node (lf 88520954929301) (lf 12214362166) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672799) (lf 1062965519932293132) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 140750240350270) (lf 679963) (lf 679963)) (lf 140753999134952))) (node (node (node (lf 11074117765) (lf 3178765) (lf 11074117765) (lf 11074117765)) (node (lf 10846928731713944436742) (lf 131951059927056) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107132035269) (lf 1044951125986181200) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 1099008059235991608) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006482449645572) (lf 3178821) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1958055) (lf 16107536496) (lf 1958055) (lf 1958055)) (node (lf 8781650092566125265038) (lf 7674701293364533772296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13429734148749317144652)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 134152566751396) (lf 7600878305864728363048) (lf 134152566751396) (lf 134152566751396)) (node (lf 8117540287063797563540) (lf 1071944682177413140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175145169)) (node (node (lf 10671579275) (lf 16107462768) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 140751649538068) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 140753327358060) (lf 1728667) (lf 1728667)) (lf 2056435))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 720654014831771656) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 8707908152260916215888) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794823) (lf 3408207) (lf 43432789794823) (lf 43432789794823)) (node (lf 1581229) (lf 113261912113206) (lf 1581229) (lf 1581229)) (node (lf 62128917192781) (lf 1153055654153191432) (lf 62128917192781) (lf 62128917192781)) (lf 9298240007368016167116)) (node (node (lf 99516071190661) (lf 10939924496) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 9298077847537477845046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777815) (lf 9003056024455457079316) (lf 1777815) (lf 1777815)) (lf 16443662517)) (node (node (lf 8191075032088930599054) (lf 900827139132686376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 127558315409512) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 1098968476816965668) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 140751649685542) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 8707718977986822127654) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110512261177481) (lf 3260711) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 105563719991326) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1071944681372106760) (lf 114912724033677) (lf 114912724033677)) (lf 13282128667113555558440)) (node (node (lf 9346855575561) (lf 3539297) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945179827) (lf 139651399532616) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353741) (lf 720657313769357326) (lf 132506252353741) (lf 132506252353741)) (lf 17114718443)) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 137451705548954) (lf 1044957718224109576) (lf 137451705548954) (lf 137451705548954)) (node (lf 14564368537) (lf 97867272749106) (lf 14564368537) (lf 14564368537)) (lf 16577880247))) (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 83572547584016) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877828) (lf 17181696056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876163) (lf 1153055656971763762) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3178813) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 123156577386536) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 7231889363602151653384) (lf 61028197523471) (lf 61028197523471)) (lf 16040960235)) (node (node (lf 114909770817679) (lf 3441009) (lf 114909770817679) (lf 114909770817679)) (node (lf 3825639445) (lf 138553498501216) (lf 3825639445) (lf 3825639445)) (node (lf 1990867) (lf 7674701296663068655630) (lf 1990867) (lf 1990867)) (lf 132507192107241)) (node (node (lf 119307280490633) (lf 12885450816) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 122606285078542) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 1071964474192019524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140753864818904))) (node (node (node (lf 13221798021) (lf 3293453) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1144008873016803344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 140751650029648) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 1153029269497610302) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3293509) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819194023) (lf 105565196386356) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 8707745983091911983112) (lf 53331750412365) (lf 53331750412365)) (lf 139104127639757)) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 864791195556511798) (lf 34638441930803) (lf 34638441930803)) (node (lf 729159) (lf 7674584206371291693076) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 122606687879206) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956932425629850) (lf 7674593222366639472676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8389615725))) (node (node (node (lf 40134925950981) (lf 3490073) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727112241161) (lf 139648178307096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 8781289765007005958152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892455) (lf 1153051260938453072) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3375445) (lf 9731956875) (lf 9731956875)) (node (lf 1384593) (lf 138550679928886) (lf 1384593) (lf 1384593)) (node (lf 53331750363153) (lf 7674512144379207122956) (lf 53331750363153) (lf 53331750363153)) (lf 9298240007367613317292)) (node (node (lf 810731505810817156) (lf 107213927612432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 8855355999663247949896) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827015) (lf 801730904363253796) (lf 1827015) (lf 1827015)) (lf 16980549813)) (node (node (lf 8191210140077751713934) (lf 109964250415176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 130856850292846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 8707800041680603316260) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 954873085252239432) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 950367284923760682) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 8781587019075087368230) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342130965958639626) (lf 123155906297886) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 121509793800333) (lf 738665109437841416) (lf 121509793800333) (lf 121509793800333)) (lf 15638241481)) (node (node (lf 1224988445433233416) (lf 3178857) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 855771899660582926) (lf 123709085524113) (lf 123709085524113)) (lf 16040911055)) (node (node (lf 1253401) (lf 13087604776) (lf 1253401) (lf 1253401)) (node (lf 21206925364) (lf 950340894631034892) (lf 21206925364) (lf 21206925364)) (node (lf 1777865) (lf 127554087092280) (lf 1777865) (lf 1777865)) (lf 17249001717))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 98965710602256) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485861384) (lf 1099000917376532542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 936856480001851448) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3326269) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 12081004596) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 7674647250169005228040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846282987)) (node (node (lf 10805715085) (lf 3539313) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 139654889193596) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 1153035863346249742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363537)) (node (node (lf 972865490711134356) (lf 13691543628) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953575583) (lf 1004407180038225934) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 1071971071261786192) (lf 2056413) (lf 2056413)) (lf 8523833451))) (node (node (node (lf 2617319431) (lf 3440913) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 92369177608216) (lf 127005875314855) (lf 127005875314855)) (node (lf 7969930299079227113608) (lf 140753461166163) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 1153035866567475262) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 3424585) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583339) (lf 116560312827956) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434569) (lf 8781587002582412951560) (lf 62127843434569) (lf 62127843434569)) (lf 132507057823949)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772698647) (lf 1144026467081896012) (lf 31339772698647) (lf 31339772698647)) (node (lf 974919) (lf 801722101290909716) (lf 974919) (lf 974919)) (lf 9224480056519836713138)) (node (node (lf 10551960982613777367054) (lf 107213927727134) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575585) (lf 14966587448) (lf 12953575585) (lf 12953575585)) (node (lf 6241820749) (lf 801730897383931940) (lf 6241820749) (lf 6241820749)) (lf 141304224768245))) (node (node (node (lf 40134926082057) (lf 3473695) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 9297915701458217795608) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 7674512142180183867400) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 1153055660595642472) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 3490133) (lf 10671497359) (lf 10671497359)) (node (lf 1974417) (lf 113262583201856) (lf 1974417) (lf 1974417)) (node (lf 123709085573325) (lf 1071944681640542220) (lf 123709085573325) (lf 123709085573325)) (lf 69826572574799)) (node (node (lf 954862087049461892) (lf 918841536031588368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 1004392885984198664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 1062939682751217700) (lf 1630359) (lf 1630359)) (lf 139104664461525)) (node (node (lf 106113677910161) (lf 131954482970736) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840344261) (lf 17181696160) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 8707908128071660404772) (lf 2089183) (lf 2089183)) (lf 141304358985975))))) (node (node (node (node (node (lf 155653) (lf 9445881521099733975230) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 878307492667850806) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 1044957720103157796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 9003074047650059616292) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325703) (lf 3227941) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 7822347312344609701912) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114947084) (lf 765699906710355976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781927)) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 139650862661696) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 882782497342423052) (lf 114912858284177) (lf 114912858284177)) (lf 140203907735783)) (node (node (lf 3691241495) (lf 10939990040) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 74773166489608) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 936839992696242214) (lf 5973385241) (lf 5973385241)) (lf 2023543))) (node (node (node (lf 1597579) (lf 141304224555201) (lf 1597579) (lf 1597579)) (node (lf 10773132748219717271556) (lf 1135019269370642508) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 122608297689144) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 1153051258119880742) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3162419) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 98967321215016) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 747672308692598792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132506789159081)) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825639475) (lf 138552290541646) (lf 3825639475) (lf 3825639475)) (node (lf 8855378520966094717072) (lf 1071944681774759950) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 62129856946257)) (node (node (lf 84628054252196339615170568) (lf 12080930868) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356211743) (lf 1004407179904008204) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 1044939577892864062) (lf 761883) (lf 761883)) (lf 16443580633))) (node (node (node (lf 11074084997) (lf 3211529) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 113259361976336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614601) (lf 1071972722945146948) (lf 114912455614601) (lf 114912455614601)) (node (lf 1597603) (lf 1098992666072973368) (lf 1597603) (lf 1597603))) (node (node (lf 1206973497100812292) (lf 3506497) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1958059) (lf 13825835086) (lf 1958059) (lf 1958059)) (node (lf 8781650092566125297862) (lf 1071931485487300616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727060930667)) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573461) (lf 864785697729937448) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 882793497827508244) (lf 134704738771093) (lf 134704738771093)) (lf 17248952557)) (node (node (lf 2080595987) (lf 14228676692) (lf 2080595987) (lf 2080595987)) (node (lf 17114325175) (lf 116008409301012) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 140753058922600) (lf 1826971) (lf 1826971)) (lf 17114816755))) (node (node (node (lf 13355786375) (lf 3195157) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 109961363914776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 7010393326728413020168) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 1153035866970128452) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 3457357) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583311) (lf 105565330604086) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395977) (lf 1153049057083326472) (lf 53331750395977) (lf 53331750395977)) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 7822284277342989189172) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 1153025968144105492) (lf 1827033) (lf 1827033)) (lf 13724936101521842143284)) (node (node (lf 88521357582479) (lf 1134996726899245086) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 116012436684880) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 1044925280483213348) (lf 16980386013) (lf 16980386013)) (lf 1153060609606975724)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067261) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 1144021519950659638) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 950352991003951142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 1044926379994841126) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110511187370117) (lf 3162407) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637749925) (lf 11544018974) (lf 15637749925) (lf 15637749925)) (node (lf 130305886871749) (lf 936836692550746120) (lf 130305886871749) (lf 130305886871749)) (lf 62129454227497)) (node (node (lf 13892837519) (lf 3473761) (lf 13892837519) (lf 13892837519)) (node (lf 11289920812058490978322) (lf 123158724870216) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085556937) (lf 8781587004781436207116) (lf 123709085556937) (lf 123709085556937)) (lf 17114734831)) (node (node (lf 12282175639) (lf 900827138058944536) (lf 12282175639) (lf 12282175639)) (node (lf 104465551409306) (lf 950373879711924232) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101272277) (lf 936842191719497770) (lf 15101272277) (lf 15101272277)) (lf 2023655))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1135039060579942512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 134154579509304) (lf 57730333745221) (lf 57730333745221)) (node (lf 106994141370981130044981282) (lf 1098976173398360114) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033517067) (lf 3359031) (lf 5033517067) (lf 5033517067)) (node (lf 11611234445) (lf 112161460944936) (lf 11611234445) (lf 11611234445)) (node (lf 44535523106831) (lf 8781397851398063046664) (lf 44535523106831) (lf 44535523106831)) (lf 7449976939)) (node (node (lf 9731956873) (lf 3162479) (lf 9731956873) (lf 9731956873)) (node (lf 7852171315) (lf 138552693194836) (lf 7852171315) (lf 7852171315)) (node (lf 696403) (lf 7674593210272011567118) (lf 696403) (lf 696403)) (lf 1657386792662171728)) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 1098994316951322636) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 936856485370658884) (lf 1007691) (lf 1007691)) (lf 140753999134936))) (node (node (node (lf 13221601413) (lf 3195149) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192706764834) (lf 138548129792016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912455598217) (lf 1044957723055947856) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 140753326932024) (lf 7852597349) (lf 7852597349))) (node (node (lf 1207006482650996740) (lf 3195205) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1564815) (lf 16912842876) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 8707718961494147710984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13429788191944845590604)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 864790096044884020) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002018649834406036) (lf 140748226986004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248952529)) (node (node (lf 1302683) (lf 16107724912) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 116009483894820) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 140753461575790) (lf 2056395) (lf 2056395)) (lf 2056427))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 123155503644696) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 639585917635510280) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 9003056057440805912656) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 3440975) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1417361) (lf 116560447045686) (lf 1417361) (lf 1417361)) (node (lf 53331750395921) (lf 6272532573176966791180) (lf 53331750395921) (lf 53331750395921)) (lf 9298240007368016167084)) (node (node (lf 117108257235077) (lf 13087408144) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 9371873831031705026614) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728711) (lf 1153049057888632852) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 8191210140627843104918) (lf 1080971124227833896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 129756533358700) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471756) (lf 140748494667812) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1153060609204256988)))) (node (node (node (node (lf 1335429) (lf 17249067249) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 140752454991910) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441441) (lf 1153029267886997542) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 110512261243017) (lf 3309863) (lf 110512261243017) (lf 110512261243017)) (node (lf 163830118498314) (lf 109961766567966) (lf 163830118498314) (lf 163830118498314)) (node (lf 121510062301325) (lf 1098966279136378888) (lf 121510062301325) (lf 121510062301325)) (lf 16175145191)) (node (node (lf 44531361898509) (lf 3162467) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 113263388508236) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 7674512145478718750734) (lf 123709085556881) (lf 123709085556881)) (lf 16040943823)) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 137450900242586) (lf 1071972718918615048) (lf 137450900242586) (lf 137450900242586)) (node (lf 15101272265) (lf 1098976176351641650) (lf 15101272265) (lf 15101272265)) (lf 17114783975))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 86871082516496) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135164195684672269221896) (lf 950373883335802942) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876131) (lf 936853181466918968) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3195197) (lf 13624254603) (lf 13624254603)) (node (lf 11611185293) (lf 131952670539816) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 7674611221371986198536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846266603)) (node (node (lf 14026940559) (lf 3457393) (lf 14026940559) (lf 14026940559)) (node (lf 7852204085) (lf 139653010145376) (lf 7852204085) (lf 7852204085)) (node (lf 1728659) (lf 1153025967741452302) (lf 1728659) (lf 1728659)) (lf 141303419363565)) (node (node (lf 119307817394313) (lf 13087801408) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575607) (lf 1004392886386851854) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 140750643003460) (lf 1827037) (lf 1827037)) (lf 2056315))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282306727) (lf 8855256889685120040976) (lf 12282306727) (lf 12282306727)) (node (lf 128107668971721) (lf 140753059438696) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 8560226103384309628990) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3342661) (lf 112709673787525) (lf 112709673787525)) (node (lf 11476983951) (lf 109963242962996) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434573) (lf 1153029265873731592) (lf 62127843434573) (lf 62127843434573)) (lf 139104127639725)) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 918834391085056054) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 8560027921910960783380) (lf 974937) (lf 974937)) (lf 111830139851395719213236274)) (node (node (lf 10551960965571011592206) (lf 16913031292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 116009886548010) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749)) (lf 8389566573))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 6715371531134182948888) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1152999579059339272) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1153052360450097232) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3391829) (lf 113809185431691) (lf 113809185431691)) (node (lf 1974441) (lf 139650191573046) (lf 1974441) (lf 1974441)) (node (lf 62127843385361) (lf 855771899526365196) (lf 62127843385361) (lf 62127843385361)) (lf 1957999)) (node (node (lf 954846693886673028) (lf 878300893047848976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813353) (lf 1004380791356112904) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023647) (lf 90170691354660) (lf 2023647) (lf 2023647)) (lf 16443547861)) (node (node (lf 88521357598865) (lf 112161730093132) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115941660810297348) (lf 134154579869812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 8781587017975575740452) (lf 778271) (lf 778271)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335431) (lf 17249050865) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 1080973874818842696) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 1044951123436044330) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191840) (lf 9002947947960004640806) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130965958639626) (lf 131951999451166) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886822541) (lf 7674584199774221926408) (lf 130305886822541) (lf 130305886822541)) (lf 15638241449)) (node (node (lf 10035389073414974177288) (lf 3211625) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 138552156323916) (lf 16308953267) (lf 16308953267)) (node (lf 132505178546321) (lf 882793497424855054) (lf 132505178546321) (lf 132505178546321)) (lf 17114718415)) (node (node (lf 31337759285257) (lf 1409059) (lf 31337759285257) (lf 31337759285257)) (node (lf 173731159212084) (lf 116009215295500) (lf 173731159212084) (lf 173731159212084)) (node (lf 14564270233) (lf 129753110380600) (lf 14564270233) (lf 14564270233)) (lf 16577896681))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 100065222246416) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 140752455188542) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 1062957271447273528) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 12215222326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 882780298319167496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040943819)) (node (node (lf 114909770817677) (lf 3391859) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852171301) (lf 810742501530304542) (lf 7852171301) (lf 7852171301)) (node (lf 102762089264516544363790356) (lf 1153051256509267982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248952559)) (node (node (lf 972861642219094152) (lf 13691805772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 140752454795278) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 1098992669026058320) (lf 1810587) (lf 1810587)) (lf 17114833147))) (node (node (node (lf 2617368583) (lf 3457297) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 11543969816) (lf 12282290311) (lf 12282290311)) (node (lf 8560226109437932765320) (lf 140753461993582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 1153049060707205182) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 3457353) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419471) (lf 123157382692916) (lf 16040419471) (lf 16040419471)) (node (lf 44535523123217) (lf 9002947931467330224136) (lf 44535523123217) (lf 44535523123217)) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 1144027566593523790) (lf 65424767508519) (lf 65424767508519)) (node (lf 581655) (lf 1153019371074240532) (lf 581655) (lf 581655)) (lf 2007157)) (node (node (lf 86441664369572064459407374) (lf 900827138461597726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559295) (lf 116011228725310) (lf 17248559295) (lf 17248559295)) (node (lf 8389369941) (lf 9002812838871671652388) (lf 8389369941) (lf 8389369941)) (lf 141304224719085))) (node (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 864785696656195608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59929625468997) (lf 8559955857719852957704) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 1153052362329145452) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 3359063) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174653609) (lf 116561118134336) (lf 16174653609) (lf 16174653609)) (node (lf 132505178595533) (lf 140748226920460) (lf 132505178595533) (lf 132505178595533)) (lf 69826438291535)) (node (node (lf 954862087250813060) (lf 1008913528579162128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 1004393985495842824) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 1071946882005975076) (lf 2023575) (lf 2023575)) (lf 139104664461493)) (node (node (lf 123705863954577) (lf 138551552737404) (lf 123705863954577) (lf 123705863954577)) (node (lf 112713432342661) (lf 1004393987374891044) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 8781695104366632828964) (lf 1826975) (lf 1826975)) (lf 141304358985967))))) (node (node (node (node (node (lf 90119) (lf 9445881521099197104318) (lf 90119) (lf 90119)) (node (lf 864779649745617040) (lf 900827140072210486) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 1071972720797663268) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 1153055656032239652) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370119) (lf 3260709) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637749927) (lf 8855392002071987912728) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 87970057486344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15503777959)) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 11289650596080848748562) (lf 112163608428616) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 132506252353743) (lf 936825693676175372) (lf 132506252353743) (lf 132506252353743)) (lf 132507192058063)) (node (node (lf 10268893331) (lf 13087473688) (lf 10268893331) (lf 10268893331)) (node (lf 12819259563) (lf 122604673761288) (lf 12819259563) (lf 12819259563)) (node (lf 6510288969) (lf 1044926383753330726) (lf 6510288969) (lf 6510288969)) (lf 8523800631))) (node (node (node (lf 1335443) (lf 17248952545) (lf 1335443) (lf 1335443)) (node (lf 10773348927599102173218) (lf 1144026468625399884) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57729259987013) (lf 116012436029496) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 1153029268155433002) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 3195187) (lf 2885787659) (lf 2885787659)) (node (lf 1400971) (lf 100066832859176) (lf 1400971) (lf 1400971)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15638012073)) (node (node (lf 9731956877) (lf 3244397) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 139651802185806) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966672) (lf 1098966279539032078) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856913489)) (node (node (lf 10330573028832560988168) (lf 13087703092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956087) (lf 950367282910494732) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 1062953976402378814) (lf 680011) (lf 680011)) (lf 17248887001))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 116557896908816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 1098994320709419076) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 140751447654456) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797105876965343236) (lf 3522881) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564839) (lf 14228488276) (lf 1564839) (lf 1564839)) (node (lf 8191291231262545068174) (lf 1098953083654176776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727060930661)) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 918828893258481704) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 936836693356052500) (lf 134704470204565) (lf 134704470204565)) (lf 16175177937)) (node (node (lf 2080595979) (lf 15033720928) (lf 2080595979) (lf 2080595979)) (node (lf 1564831) (lf 1062965520469164052) (lf 1564831) (lf 1564831)) (node (lf 1728715) (lf 1071986464424575084) (lf 1728715) (lf 1728715)) (lf 17114816747))) (node (node (node (lf 11208351879) (lf 3227925) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 112160387203096) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 7674476113383164837896) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 1153051260133146692) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 3539277) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176328683662) (lf 109963377180726) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 1153051256106614792) (lf 62127843418185) (lf 62127843418185)) (lf 130307497500845)) (node (node (lf 117108257235091) (lf 138551552344099) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 9298023803242437673012) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 8560226080294565445652) (lf 1777863) (lf 1777863)) (lf 16980549875)) (node (node (lf 105014166282391) (lf 1135014319085289502) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 122609506451536) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 1062939679261130788) (lf 14832804045) (lf 14832804045)) (lf 1153060609606975708)))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 918841539252813888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670170696942895236) (lf 122606687027238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474209) (lf 1071947978161717286) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 92919001391241) (lf 3211559) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 98966650126366) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 1044923083607834632) (lf 112713566560397) (lf 112713566560397)) (lf 62129453998121)) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282405043) (lf 131954818023496) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 1153035863212032012) (lf 132505178579145) (lf 132505178579145)) (lf 16175194319)) (node (node (lf 10671546515) (lf 918841536568459288) (lf 10671546515) (lf 10671546515)) (node (lf 137451705614506) (lf 936823495659749384) (lf 137451705614506) (lf 137451705614506)) (node (lf 14564368585) (lf 1044928582776586282) (lf 14564368585) (lf 14564368585)) (lf 2023607))) (node (node (node (lf 872488965) (lf 9482770506746634698944) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 1144046259834699888) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 134155384815672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1153035865762168882) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 15906218155) (lf 113260972589096) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 1153012773199069192) (lf 61028331806735) (lf 61028331806735)) (lf 7315742763)) (node (node (lf 114908697059465) (lf 3285391) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 139652204838996) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 7674611224670521081870) (lf 1745107) (lf 1745107)) (lf 1657386792662138960)) (node (node (lf 88520954929289) (lf 12885426211) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581247) (lf 140751649472524) (lf 1581247) (lf 1581247)) (node (lf 614427) (lf 1044942876427747396) (lf 614427) (lf 614427)) (lf 135256306680024))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 139647641436176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 1062965524495695952) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 140753461166136) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 1958079) (lf 17047060606) (lf 1958079) (lf 1958079)) (node (lf 1712209) (lf 1153025967338799112) (lf 1712209) (lf 1712209)) (lf 139104396091627)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 918833291573428276) (lf 134152566636692) (lf 134152566636692)) (node (lf 9002984002601856041108) (lf 6567779561946705330196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445818464107210014928)) (node (node (lf 1269907) (lf 16912449571) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 122606553661476) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 140753864228980) (lf 1663131) (lf 1663131)) (lf 2072701))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 131951596797976) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772278987) (lf 7010402333927667777544) (lf 15772278987) (lf 15772278987)) (node (lf 16443547813) (lf 1153049061915164752) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593089371192508422) (lf 3457359) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1974445) (lf 123157516910646) (lf 1974445) (lf 1974445)) (node (lf 62127843418129) (lf 7010402336126691033100) (lf 62127843418129) (lf 62127843418129)) (lf 8855504637150434525356)) (node (node (lf 117110136316053) (lf 878288798419763216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 7600977402648716738632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023635) (lf 1153055654958497812) (lf 2023635) (lf 2023635)) (lf 16980549861)) (node (node (lf 8191210140627843104910) (lf 1135014319756378152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 129757338665068) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 8707718976887310499876) (lf 794719) (lf 794719)) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 1144021520621748288) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 950357389318963242) (lf 5302181895) (lf 5302181895)) (node (lf 141302345375905) (lf 8560226090190170095654) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 6198790635083801870468) (lf 3424553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 163834346430498) (lf 112160789856286) (lf 163834346430498) (lf 163834346430498)) (node (lf 130306155323533) (lf 140748226887688) (lf 130306155323533) (lf 130306155323533)) (lf 15638257865)) (node (node (lf 44531361898505) (lf 3195235) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 116561923440716) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579089) (lf 747685508603494414) (lf 132505178579089) (lf 132505178579089)) (lf 140203773452495)) (node (node (lf 12282159239) (lf 13087522846) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372394033306) (lf 140751649439752) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843417) (lf 104464342564920) (lf 1843417) (lf 1843417)) (lf 17114783927))) (node (node (node (lf 2483134469) (lf 3227907) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 92368640737296) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754491495030974873608) (lf 1004417078864248894) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925351) (lf 1044939574134423608) (lf 1925351) (lf 1925351))) (node (node (lf 10403045515) (lf 3244349) (lf 10403045515) (lf 10403045515)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 1153014972222357512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906726091)) (node (node (lf 88520417976457) (lf 3482023) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 8707800029585975410702) (lf 1744981) (lf 1744981)) (lf 132507192074449)) (node (node (lf 720660063086346376) (lf 13423108168) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691372703) (lf 950352989393338382) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810643) (lf 1044949473497514064) (lf 1810643) (lf 1810643)) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 9371765723749927010320) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 1099008065611399276) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693605) (lf 8707800055974254477374) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 3375433) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419495) (lf 112162266251316) (lf 16040419495) (lf 16040419495)) (node (lf 44535523155985) (lf 8560226073697495678984) (lf 44535523155985) (lf 44535523155985)) (lf 130307900154029)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 918844286689706056) (lf 65424767508531) (lf 65424767508531)) (node (lf 729111) (lf 9002749779680795328532) (lf 729111) (lf 729111)) (lf 16443662515)) (node (node (lf 10551960982613777399830) (lf 17046986878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 122606956314666) (lf 4362592313) (lf 4362592313)) (node (lf 6510321741) (lf 8781397866791225835556) (lf 6510321741) (lf 6510321741)) (lf 8389501021))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 7084306412609045069848) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 720657313366704136) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 1153055658985029712) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3424597) (lf 9731956871) (lf 9731956871)) (node (lf 1581201) (lf 109964048269376) (lf 1581201) (lf 1581201)) (node (lf 62128917192721) (lf 936836692819181580) (lf 62128917192721) (lf 62128917192721)) (lf 69826572574827)) (node (node (lf 954862087250813074) (lf 878307490117713936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772813337) (lf 116009215262728) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826967) (lf 936838893184614436) (lf 1826967) (lf 1826967)) (lf 16443547829)) (node (node (lf 106113677910169) (lf 112163273670732) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 134155385176180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 9002947946860493013028) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550)))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 1062965521945559082) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397715736690848) (lf 1153035864956862502) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7379454317793767399558) (lf 3260715) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417387) (lf 138549069316126) (lf 1417387) (lf 1417387)) (node (lf 8707854109071898132676) (lf 8560027915313891016712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 128108474212521)) (node (node (lf 1225023080250851336) (lf 3309929) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308920467) (lf 139651667968076) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353681) (lf 936836692953399310) (lf 132506252353681) (lf 132506252353681)) (lf 9372026984762366017742)) (node (node (lf 10330428896601853558792) (lf 1409187) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 21207416884) (lf 122606285062156) (lf 21207416884) (lf 21207416884)) (node (lf 1777817) (lf 134151156957240) (lf 1777817) (lf 1777817)) (lf 17249001705))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 105562780467216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 950373883738456132) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 1044949469739221048) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 1400999) (lf 12886310976) (lf 1400999) (lf 1400999)) (node (lf 131405666967755) (lf 936823494652919816) (lf 131405666967755) (lf 131405666967755)) (lf 15772246187)) (node (node (lf 14026940557) (lf 3178869) (lf 14026940557) (lf 14026940557)) (node (lf 7852171285) (lf 7600878300367170224158) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 738678309751390228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 972865490711134344) (lf 13825761358) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200686117023) (lf 116009215361044) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827027) (lf 140751448309840) (lf 1827027) (lf 1827027)) (lf 16980599027))) (node (node (node (lf 9597689991) (lf 3490065) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 98966247473176) (lf 15503646887) (lf 15503646887)) (node (lf 8560262138234951729288) (lf 140753462091886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 1153051259730493502) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891648401546) (lf 3490121) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819161231) (lf 131953475846196) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 1153035862943596552) (lf 62128917192783) (lf 62128917192783)) (lf 139104396091565)) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307680295) (lf 1008922876307046484) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 936830091722686484) (lf 974871) (lf 974871)) (lf 68727329169461)) (node (node (lf 88521357615255) (lf 918841536971112478) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559265) (lf 122608298491966) (lf 17248559265) (lf 17248559265)) (node (lf 8389369933) (lf 1153019372147982372) (lf 8389369933) (lf 8389369933)) (lf 141304224719069))) (node (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 954857689203769368) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928551661581) (lf 1153002877594271752) (lf 59928551661581) (lf 59928551661581)) (lf 15638257831)) (node (node (lf 13892722831) (lf 3424599) (lf 13892722831) (lf 13892722831)) (node (lf 16174817453) (lf 123158187999296) (lf 16174817453) (lf 16174817453)) (node (lf 114912858316945) (lf 7674584201973245181964) (lf 114912858316945) (lf 114912858316945)) (lf 13503584176538450182222)) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 950352988990685192) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002143725928598) (lf 1098968479770247204) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664330421)) (node (node (lf 123708011454623) (lf 139651064365182) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 950352990869733412) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 9003056033251550101540) (lf 1843297) (lf 1843297)) (lf 141304358953199))))))
set_option maxRecDepth 524288 in
private def p31777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10941d08765127e20c44468cbf0c9a02d463d82710cea0024349842507421d944a1883b11a21a441ae835b06b21d74231842d084e3342216c3e700a619c42064427816a31ec21283a110c632fc138864d0eba2e3c5c58b8d07ca0fb401e842d084e0fdc2b088fd11fe210c41f890711da257c3b186f319b211f43008b6119be207c5af46f3925a245439086750c9a08545c7866b0dde1aac35986b90c5a336c65a87511dc21fcc37f8467096d15461668c7088c702d463d847508c633441f2803d07ed118e05a8b8d07ce014c3388463081d0e8629b853919a208fe1f380530ce2103a004c64d016a31ec48d891d106220d44468865116a24944a087650ec214dc29c862b19a20f9c0298671082211d400486cd19b1002624e8c67074200d465f82710cea08541bd815f0012093a0b0cca7042a02d463d823f04ce0a3466b864d0cea058429b853919a20f9c0298671081e1094349855112350586653823f051a335c33a864d04ce1d7405a8c7b171a1bcc66883e700a619c40b08693084a103c20684638bce16442a64161842a246c48e8831106a2234432846300020582379c23f051a335c33a864d04ce085405a8c7b007a1bcc3908691123624744188835111a2194231816180120582379c0b518f600f411f828d19ae19d44318267042a154437947638b22153a379c3e50c9a232c48d893f07ee1a443b284750d921f3c5a8423f816a31ec4318cbf1dd633441f28659007a14e411f8cd70cea09c437987650f9e1d8c44688311196246c1fb869108ea1c843648b518de233623b1ccbf04e219d410a824c8de709c433a8215127e1546418888d049908fe05a8c7b10c63bac66885390cb208fc65d875d04362e3433282430482012c633876319be0c2c2a88b51196a1f3c05386f308ea3be2185cc67061633425a8c8631dd6334405a8c7b0a72199411f8cbb04360904121804b18ce1d8c66f86590eba08545c68551196a029c77c84750dde1aac3b28299127e1f864a488988aa31ae437687e1061e15445764b478d721bba3b1cc6719a21d04185ccd9094611fc561423f842a02d463d8863197e052c3a9835506162294418893f047e3bac66886590a721d8a11fccbf06aa08543a980b518f6052c18588a7106a223c133828d19ae19d412640b590c632fc10d804f016a33643358243048e099c141828d06460d041a38ca719ae32ec66e82150cea0d543a9824d061208de447894b114d02d60278863197e086c05a832306820d1c65d8cdd0faa08643a98653046e090c3328cd70ec224fc418888d114a08fc653830906a612a61638cca847f08641388355168d08de3a9821916aa32fa05ac23718ce013c431821b048e08fc33886c305e6036c0708021016a05ec2f3849e846f12a45a88cb5009e218c65f832306820d1c65d8cdd0faa08643a98653046e3bac5aac26705060a346538cd706aa1d8449f8831111a22945a3c46300120c2a11bccbb017e1b0c4318cbf04363344251847f046e090c141828d194e0d545aa878f06de15ac3d7423790c632fc332823719ae2d1c13882bf194d2d460538efb095302fc0278863197e086c12386710cde334466e847f16a1128e25485b909452d4636187d5066a2d445a785eb0951218e10d82b7056a0aac66c8c67196a3bcc7788cd10ce2218c174824490c73bc46688671056e336415a8c67055632d477980a70d5e0c8c77d8c7b053632ec1a18cdd0ca633743ea8c7b014e1abc10b8eed10c53bfe36680cb1dfb24a4429c90510a5218e01a83e7109624fc0658475082214dc3b2429b806a0f9c053821702960a6c44c88311096218c065816108ea14dc2084efb86461abc10b8341068e32ec66e86530faa1d4c14d8899106224fc3b04ef1856a319c1558cb5014e0adc66c86af042e11fc01c8ef09df300e41f28341068631ec66e853901960fdc77bc84f119f25144674ef59dda248a779c0a70d5e085c016805319a211fc778c0cb1ddf212c776c83111320a6a775c21b00a619c41214ee9924e3b9e4a288849dcb195c01d822c923320e448c862c9dc717842c6861a8de31bc431886f29dc3085c02e824e9dbf256c43b4edd8ac221e44a388fe9db7327476cc33b18f53b5e72383d71cb5355619e833f1aa9237649b88dc9dab17dc2ca851b0c353b4e2fb852f0b1a15fa768c5f70b2e209c30e4ecf8bee13ec23484c69d5717e4755444f889e10fc2bf4ecd8d7a1c7a765c3951d931f343e586469d8f1b8c0f98ec5839600aa231c67504a11176231856708b93b0e1f385470cda104235ec6bd0d76174a760c59d03793afe2ce81be9d7b242475dc95111e93ae623884cc8ff717ec2bf87fb0ba53ade1018a929d6b05bc0de45598abe15643f94eb38bf2106423484f9098d3ac63e18eaf853e0e4a756c5f70a023aae20c84ca9d5310642fb8501098d3a9e3e488069d4b17dc28685e30c313a8e3e187ea9d4311a424f4e9f8bf61e5c3e4880b1d3b0b741c94e9b90ee256c4354e998b3e06fa1c7c7f3038321f44888962836f07042b581b6871b0e3c2e8838c8dc7063c0e481f28da71b4c37186469d2f1b5437286469d2b07340f64e93812a117a748c3a51d193a3e2f785810baa1812746c18503ad3a2e2f784f70b121822744c5890c013a1e05880b50ba53a1610b82969d0705441904e81842608a273fc04901b9) (ReplayFast.packedGroup 6 0xc3c19b83d716990cde65f80090662327216ecccb000e32fc0048c9d0426099c16e8cb5066e329c1ac83f71292220419c830f0662002464e8213044e089432d883519b90ce665f83d716a50cde13382dd196a32fc1108009193a084c1438cd70ca209541658cdb0d620a5c44e8945110a089c1918337067231ec3d98cdc85bb32fc0048c9d06620b74446894911021e92131cc8d07be337a003ccbf001232741098331000e32d415782ad19b23bb46334007997e002464e833104c6329c1348007052b18842a84263997e002464e83310426246c13b8cd705920b1c6388ccb01520f5c14a8899129222cc131839d18ce0ae466c87d519be1e8466e491b997e002464e83310f4a22044a488990596246a77ac6b105311e960048c9d04261e92310c05d04263bd412786210c4e089c76182989deb084c446888f1292252c440889b044e188c14c400780123274134821319960d641988007129222043d2c2270f4a089432b8cdd0822336245cc92f11710a6605482989de717842a64ef18f1e3bbe2cd86a70f5d3bb632b8037045a22044a4888d05b93b6e1b3857e849b084c134824c85bb002464e82bf0582329c665826905b9001e4468899000d2e3e0048c9d04262e3a76cc62704a53b0e3f08880971f20e45c7829491a724144694cd19102252444c8009193a084c1678843052d2e3e0548cdb05a231c25c5c151009205ca5b0c6750d25250e02e8252800f0a5c14a8627000e094a4a0c6af0d9924fe20e802a925b029c065491b99b620e63588e84906b002464e802d007e00ec6688c7b0a8e05440bd44118cce002464e802d007e00ec01b8cd118f6319c1f3854708211e96109865b067a089a1fbc899111a0a5c14a8627000e093a131c0a70012327410982951102002464e80370426227441c88a907ee329c13187510449098e44e883911520fdc653889b106a223c4408009193a00dc665832300123274109826319ba1e947408621049a0d441af8cbb04421d5c7418eda8f4b002464e875184d232fa23ec58f0afd0fde46588810526002464e8037017e332c10e891b19ae19fc23e8cbb125a0c8c4a08e81127e33441fb8cd91286334413387570e82197c1f286a90f4a109422d83f507d214dc74b878287ef0f940048c9d110200dc74082671246232c357875108fe0fdc39083f319ba10945aac6610d5124fe004893f05792d46028854702f52d3e22786a8927f19fc10e8009193a24fc4a1c33d19b924fe33183e70646002464e8757127d25061918009193a192432b865b0cba336466e8cd10eae0f9c49fce970f06151c76c492d8cfe08740048c9d04262e345c8822d044a192432b865b0cba099c66c8cdd19a21d5c1f386470da21aa43ce844f06ca01a4132447d9102002464e8037042611f4116862512570c24492c353197d246e4408009193a00dc3288e81122b09dc65f48d180d6099245ac0511d851ece3ab8e828f571eac2b487b2914b07440e7802a90eb001c14c484d92962132432c2170529218e44e84631dc1210e3588cda9083073c1c848339066003216cc215049a093c1af805d19960b6463842dd842a0d64126824b0cee017466d82dd18e120fe1f38411893a104241ec949114920ee0d38831908221d23f6c5cd09491f963f285bb0fd91d961f384108ec701ac2bf47618cf21aa23a8c6af042e029c23f8ef50d951bfe41e892a8de7252444644a98436014c338824487ef194c1f2803908fe0fdc3af86cc88fb0c9465f446390722242213c6af052d0e86375835d8d6a1adc2e9430b99ae1e8466f4263866a32fa0b0c6470056098c323802b0f32065c1b840b5814e0a52004ccbf016a31ec19980088147223c4a5889a8013002425480090146085c0b040a3816a31ec431800905063bac668830b19ba14e432c821b06ba004405182430cd6336415f8cb50d5e0a7444c8831127e1f543b2435d816a218c00482831dd633441858cdd04360d7402582430cd6336463d85390cb200f41f287d50eca250c41d88d107ee323423a813b01b90d760048cbf18ce0f5c15f835d19690c2e0048283016a31ec4318cbf043619bc12083431976052c1a983d7060e0c2c4524161857e32d2004cca702c2332c0048cb5197e0f5c1ac8215058a0b0c66d8c710cee0174129888d061720c4459839a8013218c65f816119960f5c6538359001233743378215016a31ec10d835d18ce012c121824704ce0a341a18cd7197619d40a5830a86bb029c1cd82950fc222ca0b0cca7042a02d463d8863197e058466c82c1196a0d74016804b00a6319c66884a3014e195423f8b4f1df2032c65d884b02960d5441888a5060d0d760048cdd0cde329c10a80b518f6218c65f821b0486091c133828d0686335c65d867502960d54185c307114e20d4447824c82c3329c0048cdd19be19bc10a8863197e086c3a287dd0dda1aac35986b919b632d433b82cd18e202a402e8299113620d44478ee104a6099c1aa8241068632ea004cca7042a218c65f821b02c20d64665800919ae0a343328eeb048600b40258c6706161d0466f83dd0606044416082cf196a336c35880a71dde03121adc7e1109500264318cbf06b2332c10a867504e200243e787d519b2337c33587450dda1aac35c8cb5059a31c40548ee1111e20d444d8298801332fc13886750c9a02d463d80090d26)) (q (ReplayFast.packedGroup 6 0x5a40154f698bfa06540e681f29ecf17a43f54f6588d2174a7b1c5cf094d3d860c6836906da15a4044825d037a05ac01549158bde17643db891486d70e3415f836986d215f41b5438f871e075a409c79710253d362c981ba902717ec4098f4c9ebf16ec2de839085430f141504f5d83ae0d7e1af83d89eb7024475f4089811202040154f598a5a0fbc29d48ad92b622b27abc7130f2923f64ad88fd0ac11e563c887950c8d24ae49583d89eab16c444c4f538bee14642ca86189ea30ca46ba48c79192231a7a7c96111df24dc4774f4d8f7a20127a5c077034d3d262f487e69e1f17d41d58f0e922b1fcc48a86049d3b3a747764f45904a3d127a3c5fd07963a527a2c5e50c3915360b7854c91273b2444946018b0e13c43004f4381fa3aca7a0c5330ba5224e1e0839107260c744494f3f8cfe1aa279ec4f31e7701dc0704f399d0e00aa79bc50b09953cd63c787ac9e671edc44c4f318bc6144c30c4f2f8b920e4a796c55d03413cae16183929e5301dc0d04f278d9e1f043f142418cca0902791c5fd1e453c3e3db8f0f1d193c962c384f30c053c8e1d88e949e4317a42a64ca781fe3aca487c0fb042121de45f88c512b6244443b890f194e075a78fc5bd0ba21faa779c52f1de5223644681811226075c43fc8c910fd3c761878f1b8f1e3c661e0836c912317f44484f178bc6145430d4ee38bfa06540e683c31dc53c5619e8dde915f251c4574f13921621be4a3886e9e231e343c486469e1f070444c4f0d8bca3c2e3e187e69e1322fc462895b122221dc48781d70b4a181219cc33912b13c1e2fe83c71d293c162fe8f03878e0c9a780c5fb077e07b42e888049293252443b4efb8f8e1f143234ef98a661f143ad4eed8bf61f241e5880a9db314bc76c4ee381f607ca76cc5e70a993a6e297854c99bf0fe42a44cdd8a5e152266cc911121d1c3674d81a2814317ec1e9870d1011027e04f800f014133462fd83d3100932d62f287e6994f155c3024c718d161ec2633c7690eea2e4638987190c8d2e3e3b587770c8d2e3616b838c96a71c344014a7d902a1e2c2fd87670ede1ef453e4b4d861e0e325a2c30f072129f640187010e0a191a4a7c59f03751d4e2f987529293256c48347538c0a241c4ad887712b21d4a2a8c59f0aa121f62fb887c9287072c07881ea8f67161429687b29257243c48888c4924b166c35087b092371edc7478899122b241c47bc95b12b123d62f586dd0fd123463c7819511570c3c1b648a78be61e1c1d387f29137241c74748998be61e1c1d587f291270aa432348918786065474a488d8b12181243ec5910bc221f21cec5f70739221620c8460910725444a7487d9056187243ac43b10e723d4421c95111b120f64a388f6906b14b42c0853f1d7a3a3a3d9c53f03461e9647a895110d91d4e0eb855f0fe51d461e488048c531f243c585fb10320ecc402439d8b2e0e722a8c18d037510463b3876f0c8d0fde488887c873b179440f861c86bf21dc19cc95b117d0cbe0c6879706d90c9e0c48e94861717dc77143098ef20b7e2c887ac845300fc11442db8bce0fe42a542d988e23aa2169c6870d0a15fa150c7c90f2e201214bc21d0d0e234214ac2a10c8d098e4888872846f20f444040e1800e32ec1318cdd0ea6002464e832f01c2332c1098237196a0a5465382c9052e31c4054829d113a2514454892a852b08dc65a80071976098c66e87530012327419780e11996084c1af8309115624bc449889f05a631c41688cdb0d6219dc14a42d38152017476c829c846f001c65d826319ba1d4c0048c9d065e0384665821305860afc1628c71194e336c1af805d0cee0c2411b825284c7002464e82d304c6194418542d381c2332c0038cbb001232741098627052e329c1af82d319b60b141688cb518e20174129888f1296226c5c742d3801232741098297194e189c0038cbb01c2332c1af86b1196a0b0c638805d04a6223c4a588a70c560ca41844297857e0b2c4218cb484c7038466580071976098c4928009193a084c14b8cdb058a0b2c1688cb5194e31c402e80a9053a22744a288910ea2092a14bc629000e32ec0048c9d042619dc65382bf059232d463880a9053a22744a288a906120c9c65f426384c63364169829719b50b4e0708ccb000e32ec0048c9d04260b1416582d1196a329c63882d306be017444e846304a50a5e1318cd90012327414b894b1106226c45382d3196a001c65d80e119960afc653835f00123274194800584260c1c002822c85a7084c213429799be0a5c3d08cd6852f24741318cd90e46002464e89150d21098e20880071976002464e832901c2332c109822d110225244468899052e098c65a8ca705860d7c4a18c70852b21d412940e181c2001c65d8009193a084c14a8ca705a60b8416f8cb519b631c477a889d128a221419c4295800e32ec0048c9d06520b6465a8009052a327216cc00719760b6c66d867705b222344a48881000e32ec0048c9d06730ca43d2424d86b219dc12640078672001c65f8009193a0e1c65a833119a21e9219cc00701c332fc0048c9d04d20b1c65340df81be00440704263857e2e3c65a400784c6001a16ec59b0afd001e6658007197e08840048c9d171a2e4416e833907ae2d4c5a2837d06b209dc53e8ca719ae167c33f826500d601a42bf879f19bd0ce66658007197e) (ReplayFast.packedGroup 6 0x14f475d89090c05210e2198843090140c60c7802aa05f1edc3f9502d8d921cb2815c589061935161f78d44a0531e14813c68b0f5d409623484c4a04716bc25b50218ca23a0275ec6031d7a14fa80fc18f02ad4076216834e800f001c004834aa037198c20650198f4a068280bc25506e14056364872aa027241c18650118f7a200a807c46709693ff618783689e6f337474d817108193c96028840c9e1315e43d74ee58df612d2763c6a708b93ade33184089d3f1e3c3d7415b8062056c03e883310893a2620c845892a30df4744494b8086011c2a54947832e2516032857e927b101466e49378d161cc2497c5e10c3124860c8802a922f13543648911890212d447488e085370cac14d49058be23ff22a4c52f0a91240e2f78f0890ef17bc43b49018bfa3b1a41ac5d5106923fe1e08e9e8c1317e479b42998bde3c92114c65d0451085e10a8298816b085c05a4427842e109a2fac2131dc90fce0fc8eb683b317d40ec424b842a092a186c5ef0c11086610c830c860f0864183424f842a093a129c21504a50a7610b829c87cb0f941f943f587ca0fd2113c213044d08b6109822c896f17c425b453f8a5a14fa29dc52d0a75181e2f786068fe717cc3f941dd8bea07720eac5f503a9076e2fa81da8feb17cc3fa47f18be61fc23fcc5f30ff112f62f884bc897717c425d44b58be212d225cc5f1097108ae109822a844b084c1124837922220da42fc91110bd237e48888de801b25140064867928a219a423c945108d18b64a5862c9067252c41948cd92962332472c93711c9217649b885c8ac3251c2b04897928e225a3aac9510ea9238e4a888e2917b22f449048d5917a2352424c905109121a649788688eab24f43aa462d922e18b22d9c9030b65158647f8560906f24042b0400d906e0032128c675042a0942300c5ef0c0140360c281d78bea075a805c5890c0717bc3014cdf8b1e179c66f5009831207b23fbc5f30fed3a462fa8e909ef717a47bd4f178bee3c5a7e1c59f1f850c9e2fe83269e8b17dc7a24ef5842e3bd2753c5fb1d4d3ae62fc8eb8848f086c123424584360912204c3e70811103e1f3840e8eb714cc3ad41578a6a055a121c21b0485099610e82648c3b17dc30e461b8bee186a30cc5f70c31152e297854a8a9f14bc2a7447387d611ca205c3e7081510361f3840c898f17e4263461f8bee187a211c3e9084513262fc84c8898b17e426244cb8bf2132a266c5f90999202e2fd880a900717ec40148078bf6201a64ec009193932ee0038cba864308841904e8384423a0a7f3c18d1d3107c62fe81f083d717f40f541ed8bfa07b20f7c5fd03dd20162fd8804901317ec4044f798b2a3f9a7b4c3c31ed13be63de8f7890270ee440947918f223be2752c5951d491b8e2fe86e2a00f03fc7675005808e025a801c195079a07ce2fe81f2a0030fbc21a4fff89d61b247394ffd83aa16bc25b4ffb883214142304ff988ce1202744c1830b1217bc0d38f131d113fde2c4883b1d1d3fd623484a4907720ec4894ff38b3620747f8c6a10f513fbe02080969fdb050c04f4f7b8a5e1dec7bd46cf8d9e1e527f5c5f9083215fa3a8c5fb0f161d424a1c5fd12853fa6223857e9fcf17dc2f1850d0c353f962fb859b104e146430f4faf878622aa46dc72f1f5e236a7f1c8c912a93cc62fb8f309087210c4714fe18cca1aa27efc78b102a3f527eec0e3023d3f6e0c68f1c9fb317f40c481cd01c60f1c0f94fd7831a06f27eac5fb0ea31f243a84f5f861e3d7a7e9c1891e8d18162f786049fa311a47e7c5e309f6127a7e6c1f911213f2e2fa818103ad090610d82409e931dc47a44fc986720f627e3c7c10f7e191a7c3c94711b52d4e2f28f8692b7203c3de8b5292b3256c2f989590fe52d4e2fd8b52915325144544fc58f1e1dcc3d647538ea6155c2aa838e9f871e3c3d84fc18ee61eaa7dfc5350afd15362c9854c9f7b23a446b4fbb81aa00aa29ec52d0a793ee62fe85e50b3207e430e45498a92337c1ff86ee9f6f17dc30e86190a3e081a7aec5f51eb93ed637a8eaa9f6724c43974fb1882a10e27d7c94712653eb60ac8f218b223c827d5c59f0f593ea610d834a9f4f0afc1c94fa58f6219f42bf4fa3901a3e863c587ac9f3f013c0ba42a18bf620341504f9d861e3e461a58f9106990cbe1e2832e911b17d44464f61861e0f040d481cf03a23d822a6c77f0a993e6e0c081a29f33074423685d29f2f0cf46f14e8d8bea0eac7464f9584f6328a7c9c52d02b214fa7c8c04f048523ee07f8ea89193244447d4861919221827c7c86f10b53e362f2881f0b2e17dc30c87470fd13e2e6718ca104da32b2474c95b11d13e263e187730fcd06a63e18b44833f06a42ab819e9f0f208c7a94f038bee07e47814f8590de2302790c52f1e41337e2978cde85b714bc16d4935926e24d27c1c56b0afa1eb27c0c5eb0dba1f8a34ac78d0d2a1ea2197c30f065d3dfe3e183c91ef13df63e183cb1ef13dee1ff85489ef317ec406878b10090dae187836a9e431dc47904e9586f20f62487c5fd1d2a243c0f94f75917e0f622a6c52f0bd21532078c1890bfa07d40f581bf037603c47ba4f77808a0d3a16ac78f1ed2065416a837091eb207447a4f7582ca02227b9c8c707b13dc62818eaa9edf14bc2a64f6d878a073474f8f68871f17cc1c742d7871a0b5c1b44f6b82e2))) (q (q (ReplayFast.packedGroup 6 0x3e7c2b583ad21f20db455d8147063605740bb8d688bdf29fc52e8821158e2b0455e85d51d1e13c40c18907121624647c3886f00ee25440d0904d1546056455d87730f560d3c345828f1e5a33aa1f8c69d0f550d4e564893706a615ac2b48a7f157e29745638acd15823a3c4848ebb21162aec87c8e8f1226218448384f10a5a29742f78abd1232060c088820907e22b3c3c388fd0762073420a81f3021a2b121f8c07710320efc40285d11fba07ca1a9cacd158e29fc52e8e8f12123aec8458abb126e2b0455f83530f1e268c4cf83ad061e0e341b4836d054e0aa412f825d032200ac5c7834d009e0d2a1a9ca5d1d1e242475d908b1576242c4378f87120e23dc27885d5134226744d1899f157e2af40c18919022201dc4a882091fee2a8c5408acf0f6e1e1c3f987f1076207341a986f90dee1bec1f88ac5021a44047d0c57d03e52a0640c878b1f420efc3d888050eee1a6477d49198c522a023aac80510123e843d887c70f8a19e4330864687e314b475d853b0eaa0fc448c839aa2031d748138f2c926f166c49b50f98ad615a41d688aa926f24dc56450a787062a8a3d9c18102ba0ddc0d187b310d6169476f8e8c916322c445783f71eab257c7aa4937957e24dc87c8a7f14ba2b1c2ea8e8f120e242475d8f9f09ee3a3c486893512123aec2ea91010a7e057485387731575440648689350eba429a7cfcac714ba2a041d691010a7e057455d87731f3d44063ae88211e693e7e18781a9069a0d2c0a78f9ea1fb1bd434450a790421eac85387e4a1f329fc5648a5d21f22b1c2ea8e8f12123aec29f815d15761dcc7d050f98eba3e8a540c8f71dbe2a0455e8f55159d41be3598646926f24dc5634fa190323e8249bc93715990dae1d6836a926f29fc49b8a5d159243e4747493794ba24dc5644b5f88d20b442624937a0de2d7c2ee8a7f1d1e13dc4848913121a3aec430893521fa440c29d853f007a10943c787b10d4e24dc55186c90d8e440477b83e4a2071d7479a510180ea047c09080a50195428e07490a3097141be8378ac8a1ff1a9c3d8506fa1fa0c8c5af85dd14fe109474784f71212242c4868ebb10de24d455e818321fe14ec88083ed159e41bc3c5837d0f621a9c551506f834e25440378aa30d4e41ba87fc75d0f561f5449b495180ea254455e50fd87be2afa7cec2a907252d7e53f8ac91d1e242475d8a5d16be422c55d4b5f95922d7c1918abf1d1e242421290fd157a1e3c7ce87ad0eba440456783b9100a1ed487f51018f6e43fa7cec323157e109440c8acf0f6e43fc3ae8ef11f3943fe4418ebb0bba14ec29f87d9007a0e6c36486c7116e233c1f24f9d8f1e1ebc34d899f1f3943f6540837d12362a8c3538acf0f1620643d84b5f95922afc39083df16be1bc472690fb8d922b0a5afca390a2204c47238eb309be2b12540ca3903f62a3253fca8114fe16245af4a818b0a160454050f992122aec75d908aa03301d480c50f780ea254246ac22d11aa222a87ac7170e22191a879c669081943c6211857e8d2303a434850358a7640d42434f33830a3ccc3c3856112bd43be2f28f889233246445b50ed8cda1022875c8171f4143a60c5809aa1cf03a468f50e58f92202a871c18d037d438620c84c4a1bf3f1c3f150dd810a062c85946cf8db21b3a86dc7890eb543662be81baa1af173c25250d58d463f02869c415201d43465e68bd104da2fa2867c6a30f6140ce2ea858109ca0fbc81950cd8d461eaa865c40f0cd21292083c1f302030404083802aa107105484150c9a10e1faa863d0b30afa1ec2750c4fd1d41431604781b6a18720343de90c18f16200a85fc31d0eb542f62b3857b037942ee3c3902ea1731a2c39750b78d3a191a85ac469099942ce2cf81bca16319c43b250af8afa06fa856c8ef121942ae0c481bea153134c80750a78d8624da852c6fb097612e42ae90a38b5e0752850c4190a4d1c4e38c87130821427e32f86b30ddd427640e86a30ee21eaa84dc579099942662e687eaa12f23bc4b087f690eb0fbc2ed88750a79425637a87f09fc73f8c3ec48378be6060c3c3883712c61fc24abc70f098920c64188956a12715f40f650918a06413a847c195079a07b2829c41501d2423c8295019a03214fa847cf8708713cb621d84390a723cb2846c3c703d9422e2ee815d0ebe14fa844c77119b9421e2e684a684b7096c3cc8688a10b163c3ba83ff19b933463de8cd0a10703a44825081803605ca83fc95f0306158283ec78b20f70f4c83cc7c9100941de477887aa0eb1edc81f50738f86174a7c9c75d1f2541c63db87f0a0df117c836c5790f6141ae0238041094541a624f804d081d3dde0218f76a0cf11ac3235065879a405a831d0610da71b4c3f550618f260c4c3ad505f8b5a1fc282ec5b10fe5416e1538392a0b33b7c47b8f559eaa3a3282bc8110f7a1e5c1e78804925f16344975055839a07ca7d7c78f032a3eba439c43b10e614ea829c87911da2412828c4131d9d40fe1d5903f1131130e35e84c308e5413e20c84c68d2b1a547e387e6a09b060c1bb81a6a09711b42504691882a12da316c6910c5a2472824c0470815411e23585d2a08b165c413861ea087179481d4921832e2482820c5971e2d40fe4b183f703b540f62cb88270c3140ee2cb881f0c3140e607f84c8a06f024c2cd86a71ff540d647288f8a067) (ReplayFast.packedGroup 6 0xafc5e9826d17f61d245f54bf7979e00dc1ea8b7b06463bd444e8ee7044a08b413386510cae2fac5f7874106052dee17682eb236247941668bb305da0bac8d891e5059e0b045eb8bf31dea0bb417582ef238a46cc15c91b1056e17dc2fd882f0ee60c8c44e8ee7173e2fdc5e7865b16f5479e1eb8c32a3cb17142e18eaea38b2fec17591c4a3c7119c3db9190a393472411651e18c76098401551df8cfe09928eec0e91765476e23182529d873bd4761822ca3b319fc8ebc06304c94756357829c860f0c1c11b822c96f700dc11643dd96f609bc5fe43db87b60f745fd51d3987a0f7c5ef4c5f8df6317c1ef8bf2968b17142e18b4497272e4c13d827518092e4e5c9827716f54746021809aa39f2e6413a8c0aa39b109429051cb87ae2f6a8e4d1290189471e2fd85f70fba20ba8e2c5f70bfa0bb4106467780b619da8e1c5f70bfa050410640a981520a728d9c5c30bf617dc2da91b3105d4706358829ca37f044406e51bd80ba19da8b3c6af22ce22028ddc2cf072519de33b824ea30b1c848c251b98dae191a8dbc1bd041524662c08918a36b0e8c1c951b38ee61faa8d8c5f70bfa08328d7c0e9169546b63f08864a3570d041ca4225806e08928d4c5990c39469e2cf87b09d0300dc74051a5889a10b26add1a51ab60cec6ed51a586560ca46a851a38b32080478b51a1882a136425b519f821a3da28cec757064145b6020812322d92dbe27584df09e22dba8c2c6b30dd5422603081ad23091c1e2c885e921111b6e383841f098910162f3846909fa1b6c202849ea337114c3318047081d40d62c19034a333161c26c8602a32f053c05b802aa32b161c8b251938b0e0c328c8c4df0df6463c3f885550ab6180c85684b4a31f25844b188ef19b212d42a986029c1b1bec7728787212d1a7634e87ae9bab1ebc0de8ca9808e198c229840c826f04dc0a184a0993f32a46f28dd504de327a654ce0d04d209d46544e0d998209ac706518d926a24328c5c5e90bd61d928c4c6690cda1f928c3cc8f1b0e09ac6bc51858086027275ec5811d79460e27d8618a303080c7a2517f804205ea8bec04902f545ee2f0858d0c3945e6028802aa2ef12e48bac5a10c0545ce2eb8602a2e3175c275860282130424081802aa2df01348b6c0af01b945ae02780530a9545a67cf8604a2cf1f8474251658bb2180a8b1c71d1d4d45862d684b4a2bf16342f0915799ba455c74d515d9d2e1fa28adc1cd0411456674d8cdd02a2455e0288172a2ab16ec2de839283271b8c0c981f31202173c21084c6832715ec0c984c722a711c40155151899613242bd85cf03e50b6e2c782daa29f0124026854a9d8b07b40f881ef03263b128a6c79510113fde07980f700553d5e2778ff6900f20147ab8806a297162430251498b9a127a8a3c1cd03dd17be2f7900c81f3108407c84c6a28b1e1c48a41ed8392063c0f651438ebe20d28a0c78706c1407e0e4901ea27f0cb41b0513d8bd644ee37487e8923f212448f51398082037289bc467097144d614f838ca267173440351318df61fda897c1cf064140c60c990309dcb139c23384151dc93c0640d8f00a127060c0c08a909e03424c30e85690ad63c02849c5bd0b760efc84983bf10090eee1dd81f0a25b165428d861ea2570ef440450358bb60fbc81a470d830a1c3480651299dce213a893c04f0cde091a892c1810e1a3f2a891c0510ec944862d18604a23f176c29f511d88aa110c2bf511b8cfa19ec2bf5083898e0b942624f158e361322719c6612105381e703832d1e29381e7198e0682fb05f430151198306068a29ec3ef0a79445e0548864a22b16942d1838e9c670ca471943af875e3aba889c5950c39444620c850308c1443e27b8606a21b2a0422c4ea18dba3a827afc3ad1ebd442e3c7893682fb256448341778bd61b7424f401382fa004c0bb5109821a3aca883c59b0d421162882c2f11545440e2cb8f34a203012c06d50f980ea047a841c65f0fc941d61b882c91ed140ee32f87aaa03304342664ff78d9212127f7c5b90c313f767478f9fa0b2241a796c0631fdd2a06023876494ff0fac2e9435386a62afc17c8aca92a301e408f49499226218408f49379052249248cc5d50c051ece38584c48bdf25247474353957e0d4c52e8ac70bde20942f2858503fe2a340c089a3133e081451c85972076133c48c8acf0f662af43c78fc50f5a1ec455d875d0d16057449b8ac100ee21d40d08ac310d613ec76f88e921062b1249bc5851d4a1a9c5618aa30bb640623d9c5e5104a16147c48f0b15761d743d949198f7a1e2c4018fa30f621fa43b787670cf241ba2f7cabf06a6297456381ff151a081451c85ef157a2b342ee882b0b2e1e3c3d687b10eba1a2c49b8919158124de2c2818109ea01dc43983ef1586178c30c84fb20a62b1248ccacd0e421a9c7528aa30de22b0c03a84ef0d9239cc22b8ce68bdf2afc4158a5d151a060451c85ef158201dc3148acf07560ebc667881385e2027a2f7c82b159a2a3451c87211d4a1bc456184ef0d9239cc2808ac501d218a483a8ace86a72b2452e8abf06a624dc2f78a7f158e2b042ea84f10c06241c484890b1d76225c7c3886f15822b1c53f872110421e3c409811100ee08241db819506e2092412a825f1546027c347827f19ca3cb41c186a919d61df455d48138f1e20844098ac71472)) (q (ReplayFast.packedGroup 6 0x26b44d4802aa16f1c3c8705017879e1e5c0c69016a117041475c49e593ca279c015504f878e451a81fc0ff0a0a413a81ac5950a02186a816c195079a07c27f1c6fb09aa1cb27e7c5090c36159c2b584c70b9e07aa29ec5db0a793e9e0c2903e90eb160c43a4fa3843a478275ec5d51d793e4640e90d498ab17ec62a4a518cda29427c5c7b7114d30061428c009ef7178c8c14f2d9056440a791c59721d508a62c2908a8427084c11444c38312130a52bc58d14ad3c062cc91809d2707fc7804e4b868e449a711c58f1ef51e4618b87909c0b1bec8b087f48ea71edc1d487529bfb132c264842122a5379e30084f1121a24d439844c383ee3c8a23ec52f08f902e62e980b9098524462338910922f119c2ef891699c707342fe87c30bd6174a4a1c1cd03d502260fa8189037e250c0444c5f88ce468262ac53107d2167c61ec78b0afd30ee4108c398ee61f92619cc33066a0cf46f349fd985e27f2619ce4b06623812617c9f70d9227ea614c6c9182b257444187d898230f9c1f58fce980b16342f08cdc98070fac1f4850901fe131a5edcbdb1f1609cc13c8dd697fb165c2f1861c976b14445da4bf3835a15fa5f5c28b04852f6e6718e2304d637f25e9c3e707d2167422f4bcf8fe62ef62af81d6977713a481a4bb98f861fa2352c59d07ce0fa43528e9282ef13f41f383eb02ed2ed61f383e90122167422d4ba587ce0fa48834b9f8b3e3f125bac28d16e92e662c8854a9713167c29883e916f71e3c0c6857e96f305744e24b6d8ee6167c7d14a2b944e28841f78a2a969708bc1a54b4581ea11c42634b43902a430229fc5dd1fc614fa5a0c4ef20592cfe2818e8894af17842a54a5584aa0f041b84a518a8e103a41fc699216d1c262da87ae8e07168c2d8888c8c4321fc4b287f48acb0134334883e87bb1c24381864687b715941ed83dc8acb2dec09d8abf23a604ec5bd8abf074617142e185fb0bfa2d141c982bf14aa15945c48b428acb2cfc52a85c50b860e8c1c982bf05862d1417b85fb0aca0f7c8ee862114ad15962e285c307460e4c15f82c3168a0bc417b8b7b0aca294259fca550b8a170c1d18393057e2d142fc85fb17122db252ac5c50b860e8c1c982bf05860b145a282f905e20bdc5bd85f9167e0eac52883df17e629545a58bdb17a609bc134827116f22f3c2da8bea94ab477437d8a5494a317e45de8c1518662d048d78a50968309bc134827117312cfe2fc85fd16822e2459f4b418bfa2e2462f8b4097131594310c3df17b60d645e9456598660d6460a43dd96f604ec55f4301857e1a2209dc3d502762fec18083dd02762e7c2b2830104ce2fec1ea832323d247145dc828705820b343104565860204ec5fd83d5051a15948f48bb923891596180813b17f60f541eec2f517f90c0609d8bfb06020f545bd8c1107ba47a45d283d502762fec5bd830118220f745dd91e90aee15945c48bb5180206ec1a28c0487bb17142e1874517c60c0c5dc8b7518060f725d2c04b174930465bd8aa2981f088410f839498171b043234c058b8a170c5d14237846e08625d1cba30721300e1638fa6980304e47964bd792060f625cccc0b173216d462a462197662f4c5eb8621179d2ff68e391b297771d248d94bb98aea15943ee87ae87bb0f7409c8c0f180209ac5c3413b87aa04ec1804bb5976a2ee4602826918212ee6138827717f92ed66078c2904da300209dc13b23612e963378242972716048b44b7d827608325bac6650096090a1eec13907ba09d41348b7c86030c045d28b7517660b345ef4b7587aa46c45d2830116f604c40a08bbb17722dd45c98c3b17692e9618083d5239646c409883d717712d5e01b91c886032d5c18083d5174a2dec61791b0972717142e191b102822e4c1a08ba2974b0f545bd8267236205045c98ba504360d1c1a08f910cca30cc5cc827b18a92e968e78c328b6b19942da430186022d5a5c9c5f70aee17f42b291b68b6b0a3c022824285130a248ec43018602038c1ea85c50b862e4c2da8ba385820e522dad1b1028e05042fb85fd041608842e185730aea15dc2da8565037a0d140a8816b0fd61d143d782c700da197c2e285c10ae6159416082f3017a00ac31d83e708b61aa25c9c3d50bf617dc41783d505f646c25c4cb9317123002180c301174a0f5c5d1430187aa46c418091e718792e265c3827918510c060a3814102220c8c1808223006e300c8f58c37184a2e2461c8b9300b210c4112807d109222228f5cb7b07ae2e1c6148279185d300e05287a1180530ee13a8c2f85e62a8a601c03702220c8c601865b2391300e61d83d7185d0c060a3814107aa2dec2e085730aea16d42b283010e8a471c3d7865f18060a34775845b09421aa431b86ee9807300c1eb8c00860305045bd91b323d20c043a48aa323d62e4c60051eb8bee15dc2fe8565068e46da8f4c5c30b6a1fac8e24b5796ae2dec5ed83d717be17e42fd82fb059e2fcc5678ac50df62b2a8e2c5750bf617dc2b2882f0e921eba5fbc5fb0bee2fbe3a6882e97c717ec2fb8745105d2d5e5ab8bf3059e2e7e8e58bde96af2e7c1ea8b7b17ee4714775830317f62f8c5cf85c10ae616d42b287490e8a1d345f5845917de129c5f3842908fe2d5a8e2c28b16f2044c51c4bf796f60c8c5e78bf717ae4714133822511021bcc8de82bf17a547161ea8aa30606) (q (ReplayFast.packedGroup 6 0x4bc62c892f0a5eb0d0c979c7570f054256209855b212a1332978c8210ee23cd2977c5d90b12242c437890911061f64960833f1f3541b62b3906ca5db0ea437d8bbca51b17ec94652eb9cb2395c3918e54a5570614955511589ee443c88a830ca5b303a427092d9061a16942d0855303b241dc8ff52e98aae49c2973c5a50c0d49c6074927109714b963c592e38e3a4b42851c0e909c24b6430383a3120e202c76f88e90dea428a970d059258d4b7e1868607222b155c2aa9114a5bb1384811455983b2076c2d88558a5b713cc8c952d989c2181c8118906a5af0f0452a837104ba026a96ac69722eb106c22c49058e36133214cc4e101d2161c14c8415120e45d44748904a5a71bd4968c3c921c925664ac88be977b3b7c47b87f50fee16c45de52cf8cde1e0a966c3a9117e231448188f719b244842ac52cb8f1a1ec2964c0790d1e3392963c9070c0d4b1634b87b0a5870c6c1b652c1866a1f620b0c31d02c14afe3e188f4a57b14d42998320a5771fdc2ad8e049bcf10bc6f352b98eba20d295bc7b70fe94ad615380bca5673acc168928ea5630e4c2e982c3058a15b426651eb88d247aa954c07525514abe66c83f7229616947e552ad8b1206041d5878722d21c0c2d2838ea5571e1c1c751b78f1e1a8c8db87ae9db3164476c51c98b124722954c37d034d408e4748edf01d2076c0ec855d20454a9e0c081daa54b162492552a38af60dc25a2c50516894a8623680bc94ff14c453f529f89ee0c320abc31b02ad473e11091cea53b021c760529b81fe13fc8b0c46909911b6e25184a50a8e426212bc25722c1101629785f908d213f436d84049ecb17e47b25299880e152a85bc469216d429607490a4a52f1f5473951dd820a4772949c57900d9428e94990a2923b233448e50a389c2428a94ac0e921464a4e2ae84baa52301e421c528f88d213e4870528d88d21c5c7a0523380ee047a8bac87b1dbe23bc4839175096d101620292329e83191c7648f40a017169430141d583aa428c2d288e9120e402a8bbc87b1dbe23bc48391768f6711a427e87b299af335c6f8826b1c2d4a2e1e7912706e142be12e91609e7315c40c58f38a12f1bec84b900e8ad315a4857505b914a416a944c6fb15f54a1e00a802702e53ed62828fb4a50b19a43b25283809e05ea528c05114a14a0657683ef15d149fe278830ca38f44947cd85a5238d49f620a9193120e23a4854518382ca460a93dc3a507522bd293cc185074a076a92bc59d02da015290fc30f243d03de3b690be8107020c0cb80f69f03088410f838c9ecf1db492b477f8efe3d9a407c80f0f7a3e02402c5bb100910d620a84d1086949de334866719b949d60248174a4e70fbc2738daca4e323c443f81d4a4df12a4253526d8a220fe4250488d8bb222328e4c5d9239149ae02f802aa4d32cb458883ef1639460e0e79182a197432c2505267811649960b581b6a4c70e940c28f5ca0b7416c01552618792490a92fc6330055497623484ff0949496e328822c8c4b0f2489a421984321894116525994ba08bc52d43c58cba08b216bc797078a0c3c16b90e4a43f0f0489a44739d0e11ca8a7c481243e1f6202ac4011296453c8b58054a1a7134486952579722489292ac3f90b1e24fc041845aa4a713ec30d52518b32186a927c1bf03760dc412e91d0a49b11ac15486c0a497176430252498e3a4892923c18103a949161e08daaa4870a7c8aa52058f2e0f149025241882a48be0748467245d48fe3c9857ea47b252c0de523b8f2e0f1487252398cd2102291bc0951d8148d62ca85010c3148be0ed9077245d1afe35f8472a4673b242e952318dea4392917c4d7096d1a4627484670d213bce2c68ef2a45b165420c850108b524fe1f4893ea45713a40904b478f860e4c7588b46a453216408f510d84aa46c2426c501083216548868884908b2134422522791820f62912c797079e202a911c6f51d59488636487d8a43f0fb43ae8c0492b7142418546cf8f7a203c367895a9d571414755521d809647b290dc33b1bd548662e384cca42f0b4c13252038c5e480a39dc4cd0e76131a90ac2af0de142c602990b0a42701dc64b5211a3121022907c04f0489483611a834e903708bc1a74487889a252c206416184420c6c0b044838906168424343b390360eca905c6b70cd2174c3e686eaa037112c80d520982a20e42903c15106d91ade33486b70dd5481638e90e4a40718dc3754e798faa39e2900c5690ad60db28ffc0e9096d47f602f80969a9336746a4819d192147ee15b86f0a3f309741b851f789de36e28fad18f0fed47ce269917283470eac0d151f181fe3aaa8f7c2a3072547b633782449eab21e47aa51eb884213328f3c50b0e1e40e28f0c5f9083211f208dc85d02354776085802aa3b3173c26343b387660f82367c6cf0fd142de28190b6a143117c850845ca3a7038c2664b4588322d128e7c21b069115262c78548a3971c0c3f951c99f36471e789914aa36f15a42b58a54910b165428088848e1b365c30b8e348347060c0d1870d10d616c447b8898a367367472686171c8146c61e08ffca35f0fa4298857ea24f0b2c163880a81ef03dc12e9126a3070c540abc18702ad46062b18571037543662b490d8a2c3062c0365153844208741b75127883a01b2883c46108b643ae33187649387270c4e2802aa1ab) (ReplayFast.packedGroup 6 0x4e9e32f87330dd94e96249901a84a701741294f3f8b263372143c2871e7d4e8e29c8db097d701145f5491f808e43ca349c5790f5101fe349891f00fd4e862128098a73f10e47a5539d820224029cdceeb0a9d4e660fe889094ab063452a539787522ef225dc87f12ca21ec47780e90df612ea9cac5950a023fbc87050ff8b361e3c87f539387522ef47ba53918aaa069a9c2d3850a794e3e07d902ca71b0844106818920a94e2e3c7859f1f862d543d652cda59a24629c4c5eb0dd22ee29c3c1fd26cd4e1647988e921a54e0e3c59078a6c708149bc52978bc216343bc8c0526c63cda899d2971ced20267c2819e82e344cc404405582e2015276cc7791db1428635390a0a703178c27d84a0a6ff165c0ff882b0c3d4df63c58eee9e8b07fc7a2507b8f16205c83d537b82fe4dca9bcc82b0b2e187286fc5990bca18643b887071e4205b47d587ab0f1a406c331849121bd4dde100839c928706240fa8942a6eb06249b9c3c720a94dc63b988a88113167c04453558f563eac3459354a6df1e343c48e968117022c0de536d8ef238b29b5d11b0d514da614f8ee08e271c4c861512582ba44929b3c0fb209d489e4379226a6cb4a3c1728eb2a6c7198c3d4526d8b363faa92ac187129d3dae06a85cf0b7a144416d926d127e053c7e780d124aa3daa06ac5cf0b7a14441fe80d5094143262f586e921914d862348eb308321284091845aa61b166c230516f892645ba2aec66f0ab920163c5880526194d7e110821d06d13b860e687c907960e4a313c6f30fc23b84313821699af4d7c6e9827319ad4d7e111827919ad4d761d48181245d1b7e36f881d17714d6e2cb861ea6b30f4c086880b0b9a1744266857b03e54d5e0c38165129d4d5686c856902b201bc43a53538f860f547a48352a6a31dc43f34f0b90423c2a786c81f1e194d3e35780a701960d6c14e534d8442087c1cb534b859a13329a4c4810e4610ca927c18d249d3bde77b80ca88e711cc2e94f39830e3ce29a3c67b2236113c9a2c591081d0b76354878f05b9486e2c885e9265d39ee0e581ea9cf339e473d48d5807e23541f24d519aa20cfc90d4ddb867a376a8f7c32d1bb9436e043808d1fa700ac45291ee90e713a41f78872923b07d47e948a98bd61ba475143078c8e3b243b5831721b5002e018864d085e14e41fa891d0d250016002889d053a000c0058306800b3b9c4548004a6871bec27187b7168224c49a0c8e911ee403c2ad87f0a67f1e3c1b6533d8b122452929c5e324a54cee2758606a67315447f3804302f54cde3c187aea62f4c5c0f8475590321d52999c1cd26653a760e687c90f163a727eac78b102e3f5299ad0470c8d4cce1e38eb0a66313ec8b048ab8f1e22aa668c78b19a14b3694a890690ef22fc966887711ee41762aa905ca65f1f9c3d587ad0cf63f1a75fc18b010e3afa7d0cfa110154cb62b8856303793a1606980d90055218e43182168c5721947428003001608de311862b046e08b2605c5310a66171c2e48c0a81531abc0544bdf889610225eecbdf17ba15fa10cc89d1dce22a410c532b814e4752994c67f26494c9e37084a2a64b0a5c13280690afd3ba6774822c9cb30064008809a845709a41154da99cb236a430b8e60a6470f4c38e810d22a144661bd9118a64306140ed531f8a36495e2ca8618a1d308048d44f4b8b163d2a416c82d0c3d07260e481eaa0970434108902c9bbf080c8d447f98a121fe249fc0910b3a179c1fc82db0a22495c22d8167127e03448254d5d837643a40db4487836e121c185415f8296057a6accd5d1ab20cac6ef4d5d86760ca46ae4e83868a3a0a98ec46f0999425e26a9096a6371bec94a53198baa175c58b53178b3e465e0df81bb00be010c8cb525f8436497c1225315808a4c4e3328244a41f14d4297817a877706240fb83ba8abb0d1c907455789c24bfa21cc5570aba10e27b7c1cd0f923a72716c5931edd01562c780549bd7080c1a94ddd9bd637741988e2c9bd70c941948deaa62303a469c530f97ca2f9c2e952e98abe2562973c78f14a94a5647488f7097507061d487b70fea07047e552338e161ef45a140c5806a0312878c2d321e120463de85e510221f9a1b1c78706c547fe2ae91fe9d1313e4744505f8bae13b430345a1926224e44748cd90c0e0c342d0855309693f3e0a781729e9f14bc2998782910b1a9c04a88849dbb13cc91944bb897612e42ad905e8ff303f47e781fd0b7216f4263857b03d507763fc87f312be258c2b083f70b5607723fcc5b10b523b740ee44bd89c24a5448392e725d107660ed81d90aba157c2d785b1097a3d3c3fc500b89c24b748bb89072015200e3e488029ac300bc325847f085e0f926a8cd61067a3542785c5e90ee23c2a078c51f2089022607881c901114c362cb88170c3915661d48558a6171ef4406871d21814c2608591eaa60f06343c79152a60b3acc9478a7d85c60b941b8480f94fa203a2acc8f71dbe1562981c81d1249402e0ed81d90aae402a94ac8e91dbe4a528bbc87b22ee4c06477855309754ba6303830d0b424ba297fc5d90c0d4bf61d492d989c242fe811890725b124f63ba859112793f3e0fe8fce82af073c0ab509b8f2642fa35bc48d0d6d14f62c1853c8ea717643a94f338be63cca439c58310e5202684d8808a5f71a5c3d452f988d61b0297bc77119bd))))) (q (q (q (ReplayFast.packedGroup 6 0x261c303890913463aec90f89a702e608a44e28b998bce2e6262dc6290bfe31544e080170052009400f91f30c0e241c76f89b521aa3a440e189a309630f243e485fb07d614c492185d2826704cc9b341f5937216245da8986826704cc3e48a7f24c2268a099d177138218fc31d871f07d614c467189d513b20fac2988ce303f617fc41781f518aa005c0148025003e1edc8f98987139a181c2c486fb2322241c73a8c5b252a12c409988371ed243528bbc3e7262a268a0eac18101d213848bb81d4a70b1f2453f83cb2485439e26b90e69407280437d8a02a6a745c485690d2a693137c48c890b1f0e242447185d50b0e105423383ef269249f29a8c3e7125e39941f789c4931327ac4c4532780f2038298ac51701ae4c9a4f5c07700ea27aa97ac5a10e5d4bc64e0863f0c761c8437d871f0a4e39d28f9c4d909be26e491389cc911b070c446512b920e47ca6eec78b103244aa6edcddd1bb60cd46ee4bd3812a1a9c5e949e587ce005c0148025003e278438389e498ab27242ec8c54a59b27644ea8475138218fc31d86330e3e1bac9d489cca51707f478b50df941e08144bd4f01937a468c4b64c558baa46ba46ec18918a921c63c590df1e0110d600b8029004a007c86a89c312da26f44dc818306f616147a5807707de21c446e8434a50f14645d24f318b2e209c79852278a3a2e928d7c3e7002e00a4012801f13861c1c4ea44b780ee12da050c78b102a028286fcef903ce0e72861c3e7002e00a452b8c05213f1de40b950578f1e3c02829c5910f1e46ba7e2c7d509013d961d391449e9b1de47a6454b8b26152a53fc5fd039a29fa7a6c59325153c062fb8597235d33461479314973f07ec9c74b5d8f1e17f40ca91ae96a717242e1857e84ab09541814b3d8bc61862529c18120a5245e20a83ef122d27de33792f4834b160c0d2853c896f10541f78467086a3ef425b49f582de3d3234ac69507ce1c1a412d24b0aaa40ba34ac5910d29208e2f58f648d9f1bec9a0453b89be1bec96644ab959a12ac29d81fd073914ee56684ab0d9e14ea399c1831f891b3e1ce881f208607fc0fc8abf0d9e2d4c2808a5d06f628e45658ac51aca334456746cf873a07e452e8183073a07fc55f8a3915823f141d183a71df22b3a29dcb3d157912ae5668b5d09562094780935289572a345ae8b3d159a2afc3998111040e2af4255881f0b32179430c84cf074a268c4cf90df158e1b3c56285011ef62b04561853b20b24c2c567453b8bb60fbc2c1899f134622fc47983d90a7a14ec1b981590eba2aec1a787e50cd64cba367c3a5276a408c56788bf16da0f641b98aba8957207c2cc84ab1e622b2a255c5990bca186455f8acb16a6141c56284cf095604442928ac101d249e443f896510f623bc25583a5030a044420a8691096e27d44fb85ad114e1b3c529473396ba1ccc52e820114711cce5668b3d16ba2a3455f819b040e208c55e8b9f158e207c1d285e5263e2b0482185150a122b0c5628e0d159e1ef4861878b0dea1ccc9c28773213d2e7e2f287c3103e4d42411cacb03362b342f28823173d3e161ec8f851e953f1603b858b06f63dd691381a69acb0e9c95d8f74973f165c7db4b5d873a2b3259ecacd167a415c5674b3d959a4efc9788abf27860e041c28aa3173e207c2cb8fc5250e3d4c59e8b5d00260ea41e08d64a78b251c4a58096a787207c9df8b9f0b2e3f149438b5d0026358a978c39d07aa2e7c9788352a7833d4c10353bf94ba2e7e5cf8fb9831a4b9a5cfcf01157e3ee41d48aa307823c0455f881f173e38e41bf8aba9f732a3440f8fb8a19f1e3c86753bd8b9e127a9ddc3cb0312073474e81f2a7731e4c18e836ca51705bc2a7489ba72e226a7fec79725152e361878b8d1ff93c1e0b78ed8915b06240fa8f0686c3060c2c4830d120e242c456886f06c20cac88c53b7874e41641bd8f74a19f165c41390cea76b138c88953b39ea62a8a9d8c7791de54aee47b88e90df6138c95d53af859646c29d6cda30b720b3c870508d831242329d5c8171b95444e1d484baa06b3c1454644bb8df612ec07481d89e8f07347a383cb0afa3dbc0f748fb91f62b027f2c6f90dee218a76ac10d209d02e605c90e491f73f947bc88fb222640d476a839d15862b1451c8acd268647de40b8ace91f73f943908f790bca1bc42dc8acd15861b246e5860b23ee28e46dc84d511f62b127f2cfe515954dfe9bf93790bc61492416c50710594ea637d86c91cf941960fe80f09ea706543c7906495030e040ae8f9a924b165c7a985190d4224942f087ab0af22a02794c58b1e514d7620a935ca1e3490482481b6a0a7162c03b905295031164986866d15011d8e3b190f08a2724bc7798c050cc6014480d844b0a261aa2750c5eb1d413a0e3ab8e829b0f361c13b8d70a3a711bc8e9439785520e5a954c3811a854a1e2f4852f0e0e1dc479087ab05be0f9c3318051250e15d43c687891f9e191c7e393a89ea33d446c94e7f815e39fa1f0c3ad07c145e60488f5b1d7e06dc0c39178a13f14dc5ae47338bca165c3f187a90e6617942cb87e3213e1ea2920c051081548a610080f0a1ef01d49144b5da7562aea5adc58916b3060c95444058bce101234ac7070ee217a48c4869490e713b487b47a58bb621ca0d2c7a50349294e5298b5916b649045ae53ab82ba2b1a9d4c35d0fc5) (ReplayFast.packedGroup 6 0x168439643b185da276a1abc2fb03a90bfe1c283d885ab464c9cb89068533161c86988e92255075609989c112da0a640ea82d50a460bfc37a89c109c20d5c3c5881520f20e8c80589df13ce44dc856855686af1bd44e084e1097a277c4f389e90f6e0d5a17fc4e105fe279c2d68a3105f228541d490be85ff0ec417f45ad8f16205440142ff9fbe0bfa1d8c52309c21edc1d890bf25fe3e9c1d4890711d216b4177869113e627c48858abe8b5b138485f83a905f2283a291c0e907630bbc4ed43578bae119c8c793410fe2241c2aa860285ab075400f8025021e25b42ff89c107ce0fa416a85230b361a8422f806f0b5a1f3c27091af1292246216ac4e1132e03a44148d1e83ab27044b684e10bfe0f9c1f4852705aa1f3c0ea80e913be278c4f28f7f269224644f489dd121a1bec2cd8459126a42e20eac2d503aa17fc293801f004a043c4e0896d09c218fc31d83b11a76203438f8d390df627a41ab8a26876317fc4f18a2306af083487342d583aa17fc293801f004a043c4e0896d09c218fc31986eb05aa1e2c3e483571a6e0ec44f18a230bae428a1d8c4e1076242fc25e83a324610ec64ef86c913cd0d5e27080e913be278c4f392d10dea16845a042d58c6618fc37585ff0a4e007c012810f1382138450d8bb3105e3ffc69d80e913c507562ff8527003e009408789c112da0b54314835701d2277c4f189e903aa279a1abc6330c7e1bac2708d3705d627f216ac8210bfe149c00f8025021e27044b684e10c520b5407489e325e227a216ac4e11a750a6609989c106ae07345cc829905f2192c3e181cd07620e4c1c88643005218cc5a38c3b05aa0c82325ca31144a28b423385d723221ed41d78acc85330a644da462d878e0f8e9c6904e85330a6499989a2853304cc4b68b9906ae270427085ff07c628c44b38a2508ce175c30389071212244c47488f711c6231c5d987210532282c3c383a7114e1fdc74a87b90f761bf44f783c70d4618b46d28e550a461a94108462d8c5a193c3258480976728c441792f114592e661ab89c112da13842ff83e707d21e2c0508f7d11ba3bb42938a2d144a264c37a858926a616843978a1f0d16166c22c48fd8d4e025a1abc7cf0c6618fc47e86eb0bfe149c4e0896d09c20d5c6dc8c2f05d64e144178dbe86af17fc47e89c112da13841ab86291732288c51383df25e12e664e681d513b10d5e1ab85ff0421286e511882f25e2289a1abc7cf0c6618fc47e86eb0bfe149c2ec85fd138225b427083e7002e009446e84c3171220bc7328e730c0e03744838d0f11ee11fc1ab8a0e91fb0be447e82ef157d23f63e789c112da17642708607120e23a414c88f711f928362cd845e91fb028417f8f8b05de27c21abca271f16282217fc2ef13fd0a662fe89c112da13842ff80170c8618cc00f8b5d1f5e3da45c485910b361e0c0718523013246dc07089eb131e317c4c641f585fe268a0eac5d723c504ce0ea813312d9075609985ff03aa07d41ab88fd13b204cc1ab85ff03ea0a6410682f9138212f4502c6fb139923f6314820c905317fc17c820c8b5b03a44cb435793820d5c074829886af007c099802503ea043c4e08bb317120a642d68357141a2ecc5c484e1217e34a425e83a90df628144148af08b5b17fc3c587c918aa428a1abc299003e04cc01281f5021e2ecc5c489c109c2347c2ff863b06ae14a45e982651a2e42fc1ac8d1886af34a42708829217e0eac1d28a168533265c0fac13313823c142cf88dd07d614c467184c316ba13842ff8c550c0e241c47488f7053228c450a8a0b074e229c95d85ad145a07d450f83c72342038c9c6429991ba276426184e10bfe3154303890711ee167c5ae87b7186e229c4da41d5930e0a640998017003e02640ea89c109c217fc1ab889104223d4c4f580e105f214a21abc589138213842ff8c550c06242c4378907002e2e64099801f013207542f88bb50e4214a461b8183143614b44dc841500ee3d2c47e83571975286e79d8a1a986f005c0148025003e43525dac0170052007c01290d50b1213842ff8c550c06241c2f880170052009400f8183138626e44e6852d082a028447e878713b10a660ea859b16ba07d41f5853119c616244e084e10bfe0f9c00b802907d2009400f8c550c06241c48588f710de27344ea90d503062d6c4cd86a708be01bc0d3837b136a18a44ec86fb0f0e41c20eac1330bfe270400b8029004a007c0878c55173208240ba829903ea265c2c484e10bfe3154301890707ce005c0148025003e03a40ea92dd1a3a344c37a83a31386273429c86fb1a4e34a44ec879b21c90a664cb8181053226e25d2c6fb0f0e1fc20fac50f174904ce2ff89c118b607d462a909f02662ed45c491f313b226e48cc890705ee26d41d492ed139a145c1e08c36826704cc2ff8d4b05ee082a6a5c01718b600a45cc81750bfe427c62a81f5138218fc31d8fb1099e145c303871f120e27644c389cd0df64bb46a589b516f20dac4d34fb198b6270431f863b05f61c7c8f989d9139a1bec6dd4b938d1e3ec20facc5b0bfe270400b8029004a007c62a909f23e6276486a83ab0f0e2e4c3db817d0b0e07d25c9c5ff18aa2e4c8d7509f8266265a62dc133132e1d4440685fb1382316c5c4917697330f9c00b80290b22179c66e909f173145de2ff8c5507ce005c01489d523e6)) (q (ReplayFast.packedGroup 6 0x188c14e40a38496028c21346778d6219dc051829c92cf00bc08c807c927b20bc3d087ea924f05440ba492580ee335243bc3a910ed23f61e58f6e89af099c26b4695903a1a52439c5d710e5203e413892484af021412b417782ee203a467c6571281215e40f90ee90531acc9d34129825245ba2fac33b0be903de3e580f6900b300c05046bf856a2dd205dc0bb0d7d1fde2f3893c8f773044050417782ee02823dcc71125191bf62f590628db717a436d46df89c64292352c589238d1a8e2c3927e8d2316247cd40f78f2603da325c78d0cfe469a2f8c7150d8116b693183d90b4a231466c910e8b43097c1b8455b8f96426a2abc6af014e232c3f0829c8a47248c49387e11dce12de8ea8003045912c66f282731ba1108e6e587231b890ec62f39298840b33241358dec83eb36e423f8dac83ab109421141379b9a36fc3928dca82671c749ac40f19cde39cc3918e74814304cc4cb8137014203c41d88a1681e3028431489d8814304dc05089c10c7e18ec00f87ef03aa178c0fa84b1096e03c410282030c1a155c291871f05e209945028017003e026466d8e431c3609bc1d745578bc2179432186331e5a3d7c3c1452385f207d226bc9eb00f625e21d7c98912e1081605081d50bc603c425b81f510564d6c17c852481e312dc05081f5105607542f185e10bca16f42dd87ef138218fc31d820501e21c7c6e686330c7e1bac1f386fb1452288c50e83af07de27f46d844b7814207d441584b7040a44b225bc0a103aa1794319863f0bc64a1c37587ef0c761c7c0fa81331382005c012801f021e037425b8a0507ce34946e38db319f603a423f897a896f165c1f3801707d2007c101860d096d12c6415859707ce005c1f4801f099e4d6c1028203096212de22c88fd08b512c625890df09ba2862258c4d709a225e20eac1d503eb04dc4da41d5814220ac6ef90c3138a02842cb882b0c32133c6ef93630fde27044c3896d0b0a03a40ea89bd03ea1bec4e69287096e26e20fac9c108ce0604050882b24e2070c25881f5259907564b68987003e04cc012810f0fde02844e080170c7e18ec7988ea50e3e27344dc80990df601dc6394137826e0ec44ec41378142075409989c1026e148c4e685f71712155c28f904313a9155e9438f3107aa12ec4c08993144a4d7450f4523826e02840ea852307520f042fb8b8907ce005c00f89cd104e4a1c867851f1ca6027472d8ccf085626e2291c7b7026e0ea43f780a103aa415c0bf81331382009400f810f0a4603a40ed887f12ca1fd41cc83c11a6a209c4fd921f1405148e1d485f71712005c00f897f12d2209c94390cf013225e44b8807b0782333a09bc0a103aa17dc5c483d5026627049da8137097626041cc8975243e25ca25dc207073904de4e083a9014207542fb8b89026e0ea44c38fcb038612c44ea83991346487c4d344b18bee0fac29885e520e504de37d859707ce0fac1f4887b10fe23bc4b291310fea156c3db8e05099e135426d9043144a287c78b85e3026e116a0eac1d5186d10d627184ba87633f5405041d581423f540ea41fb8bca1b7a0eac3a5014217dc4e083eb0a6207544ec81fb13aa410c2f287c326ee133c2e9896d0386403443d88ef097627347989287137a1a444dc41fb93aa0e942fb83e7002e0fac2988029004a007c383881f0bca1f0c4e18f890ba6261c2c289a703860dec89241d593b20e940c28f8b12c60fdc0ea87cf0142270431f863b0c66076c0748f0112da11d491482010dd6273438f86fb03f507567c58965118e0e944c3817d86f60f62050c0a1139104ce05089c902fa04cc4e083b1086a07e44c390c30b2e2d744e68f3103a910d61d8859716ba05f409989c10c7e18ec390907b0e3e27644b686fb03f2138c21a898b074e0f1c6d44435882e26b21d8c17d02660ec44ec8817085f0f4c40243b18fde25b41ce859716ba270431f863b1e0a0ec4390871f085e282c20b8992885f005c00f9343086a3de404c86fb09c60f9c6d98c930962262c4c683a7085e4aec7d944b180ee105c5034435931e282420bc37b1ac90ec61d88ed113990ec62f185e1139a261c0ead287086905f60be81d5139a26d40ea8e9313b2270437d85971e8a18cc31f81ff26f2178c375863b1d261c7c17589fd1b8d07ee3648dc683ab0be44da417d8142284405082eb13f104ee4988fe2826702849b381fd139103b62cb928a814304cc0ea813b02fa03b405089d881db26f40e689c109a6175c23381d3022217fc4ec878b1efa3bb43e484b10dea29fc4fe927d0b4217b43038537120e242447488e3226e42a42408485082e029401c80ed10ae233c1fa864f0e5627320bec13303aa04ec4de89c109a6175c23383b10a461e1c8fa87870762134c2eb86fb02fa155c0fd936682fb0ec42d68587082a134c2eb85f10c0605f4483890b0b5223a462f856101c64dea2d6c8ad1322489c4c645578b120dec49586028a473b8c4d643b19dc64d9c4d683a703f707ec4da4357a52a4b1a09dc133137a07541ab89cd02761e2c4e08f7f25a21bd41d886c90a450ec61768acc827727041d88557145e04ec17b8a128277134c2eb83a90c0e21dc483905915e204ec4c882ff05e627b209dc3c10f1e2e2452a813b184a27b41bf8a008aaf27041d882f709a6175c30389070aae4bb417689fe8aaf0bb455f452389a6) (ReplayFast.packedGroup 6 0xb62bf842b058600b203ec52f220e08aa016c111025a04c409a8127001614bc858802d057a2b0a016c0a70a5e42c49429239046e0054016842505922704063884f1096211c3f08bd123822e54603805b04d601f2215c131026a15fc2158be49407029c500c26b0ced10ae2bf82fb13fe049c09a85c70b6e1284096845b0262186c5bb8be1085611e45b98b7101fe2dba4ffc12702622e724fec7670eb527ee2f584a4889f198c22793450afd27e62c8857e93e71edc7d349f18cca0a3435441f583ea33da3c0c7811d351f1e28490388f8b1f143e38b91229927b6007908093cf035c25249e5a4ee1baa4d5c15d15f92646331866119b9263e1758acc929f07e48d448cd82ba29b2434ca8b03f22aca41ac04f262508d60ca80fb03e5072e41a8869039608d491488cd23461d7425587b7157a2b2c56183a7185242ea466d1a30956177c56142359faa08d45674849a0b223ca11ac235154628e442484ab074e42ec4ae8883119a2b2c25587b703961d741cc8abb0ef21ddc56385dd0fb21b0c3648ac30bc63c0c54693b5158a221427d846920d23fd2466c1cb0eba12ac79890cf101e2af45618ac1074e42ec2ef895d07323aec55d898d0ef22b1a11ac4ab129e08d4466494f831a2336255889515790ce685d83391d2922561bc888f874e3f2485d41cb8396223c0fc8a8c911f072c81a485187322aea0e5c1cb154621441bc83a507b222fc82c88699faa2b3a428cabd106b0634255823587323c7455d41cb909220d44288a391e462b3c0e58835151a12ac42890dd1de61edc78783991f4e070c2d580e301d2268c4cf8ac715762b148c1834f110a08d4560802b0b060a9c2388f33017a104c76780de90a30804862483583963c8c41a8851040206ac0ac84ab14722b2c5678a8d0be61edc9da8ac5110a4b9c5608abd0f0e0e640c28f0f20b23d547d38abb0b5623cc071816f158e160c29e856120a22b0a428c1cb1e4620d425588fb10920d441798a3910a201bc02180851596268c567899f06de2a3427a87b72176444c4b083991e1e3e9c562885d1576070c0719183024200ac05f84712569214647d8f230b3e06fc2b4857b0f5e1a2c1a884ab15962b3c1b78a8d276a13d43db90bb158a25847d3893501c61cc476790fa90933ee455e41cb895606240fc8e99129e010c0428189129e0e640c481cb03d6267c08680a10202059455d41cb829e072c4d1899f005520d641390cc8e130cd41998834844b08944c88c4e8ddb304c604826b172d193632b8ee90d9516d63318bde8acb2f1c62b853918850dbe55e8acf07562a32128c5c70a5e16dc858823f08961292121c6b30cce1f743764035806e00d45e042378a5e15b42b192852472011c230422588f2263a10cc0a72359085632d822c825708dc10c829c818b1f848ea407f8a5e14d40ba4057833a4962017c12b23f9002e02b8b7f044a2ffc03f8283181a016c1468c1d001608bc13382b5174200bc15b8c1f0b961724299852f0a6a0e4c1ca856506420d44128888f112a23344248d6100fa306c212823e80ff03141128bff00160adc60f807f18461f542db85c90fd62ada062c22517fe002c15b8c1900ae2dfc10d826f04f6303460e867f0cca0b2c605407f9832015c5bf822517fe002c15a8ba1005e15c42b1855d178606f4199819d14be49641a1826f182e30340af82c910d22edc42881130189002e02b8b7f044a2ffc2b885630016392c5e18c19037a067452e400b844a2ffc2b785631846002c03f828d0f5d01fe1128bff009e15bc2b182430cca1eba005cc1900ae2dfc5e18031044a2ffc29785710ac606740de821504ce0a0c1468c0d183a016c33a864d0016306c11f842500fd085602b8b7f033a08945ff821b0b92171c297856d0ade3bac60d853914f209bc13d8c0d183a1994164867f0596449c4f38c21099a2a2454386fb1509015e02b82cd13c5015e1128bff051615bc2b180570aba1c241128bff0516015c2ae8c231832011410d85cb0b92171c298852f0a6a16dc15a82b7017a1fac60f802b066a1f5403189ed181a307c5d08c19044a2ffc2e3856f0ae216dc60d84a708fe2da41a0836f182e0d545b54057976e30641128bff008a0a2c10d85cb0b8e14c429785350ade15c45e185b5056a0adc5d080bd183e029401a802b00ae018c606821513ca47b41a1836f182e0d540a58aa713560034138884f183a032c8cd847f1835279660f85c90a5e16dc61187eb0faa2adc59682710a7227922dac22517fe15bc2b18beb0b6a27be33787ae93db42c411f844d094927ae0239284818b029406249e9884a027a4f3c7410e72302a4edc2cf0999270633c89c0844b089460c49c18a6614c432f906e844b089460682c713c51bce2b785630f5d08961988269044a220437989da8cbb14bc29a8043068a05ea115c5c70a5e16dc115456582260b345db422ba196102a112c22b04d214bc32e86571836307c2b28225174108ae115802d006600ec5bf8bc313822f524f2cc1d2336306a4f1c5cb1e5d276e2e585c907260b341678bb7237a30824e2c0410a6214d4057926a938314bc29a81b102e914fe2c2853e93271d34295499188fe30fa4c7c47b188526362c18f589317156448349899c8e0cd473b497f9a0e342423b8d0492e747bc6ed49719aa20ccc19883351aad25a627d820c8497))) (q (q (ReplayFast.packedGroup 6 0x377e2fc92b09bb718bc9a34dd58ee2486a6e8cf8120b51d563c5875483bb17cc0ee4dc787ce45e22bbc5771e71335e282936094a71374529480792be229a36cc3d30db11f8e66b80e0817702ec1c943dd8c66190c1ee47c587d20fac5b746d98f8a201a1cbc7711e4217a440e8f270f861b643f1436987824d7c2ad83c123620da412f88a5072d34ee4528d3a92b708044ad4d379ed634da6e2c0931d8d36ce3c78f2102ce4c1c0c6870700a20f9c3e183c106e2097482d469187021a426d4c5910bd21dc43c787af13224c1c38383e71e4203dc4548ea31e4a1a5c74b4d9580ea321a1cbc30f23620f0410e83968b5b0e942d64d438b3e1de40b78f071e9a06dc86c8d429b2702842fc90528a3b024435090bd0a3935463bc8d50876305b41d84d87871a44bc1c94d83879e48949af8b909aff1da43ba8d729aa33e0c6a847918f2235ce5c892d09ac308847d44a87874e2a1a6abc52f278904ce3c581329a6f165c752850d07f2337c3b487a122ea34ea3b1c57d1ddd0db603a8385034d04b65aa80a10b221e3c0c483c306da0c6c1b8852f0bfa15fc7b481cd16aa04b469b8763011a42f269fc1890ef205bc7a691831c5a42cc1f385bb008e07341e38d3e9aa31de40b78f4d1e0e42cc65487aa9a971c2c5a14d418b221de40b78d411e99350e65487ae9a833c1c6ea4d3fa69a041a69dc52f0fee179c76493349a6f059c0b681009a6b1e347888ec9208d349e3bc8f3713223a7a68ec3a71c190e8629792770741346640687bd1e91345e26380a097ab1b245ea4d138f1e0c22684c51125a9341666f86a899f702847fb4217842e218c44e837923b5338e0c68f1a8a3b024428e930c87bb0f741f590190141336e2e581f2999f1e3c65dc3c3031241d2407cf31101d320e2b5857d0f512cfe350859b167d250e07e894298e71a047664c5f8312316e1e6836d06e20c4412e939c8103062c04081be989f22fc74a4c3f9842128c25283fb20cd2d2e1178b4b1f260d2261dc4fb204930de03c8cba985f409c3984c298bc60af425384a50a1a08fa612c1cd078e3aba5aac10d26e92a263d68b550f6122ae1e0818d0f1e22ac544490f839a0f1c4874c2389ea2542610c6e72371022e0b5808a983f178c27d8ff4983b07341e587c918370b141c94c1987a6305c0f680a11431305e1e98133021a15f40f84c11a0221b543ca4c0d841a3572604d11d0ec5301e03c8cc897231c740508b9098070f2c1ea8bff87c623f63c588fc97e7056495c4bdf8d1e1cba36ec4db0db92f5e28a8b3c97ab13ac39641fb8f9e07ec2554bd381fa3da211ac3a70e6503561e583e28107065411a80fb010603544804bd189aa44da5e1c0d511492f063ae9026976f0bac56347938f260db25dac18d075a22aa5d9c18b037d0e5e76483970c8d211e5c48846974313a40704b9990420f825cac10d20592dfe33c87b096eb16ec2e684a096e71f248934b7189c21e1c1d392bb22621bec483896126024a7a1dcc3b9103320649c140d181a211b40e880f3256927be33289ee96df13340504b6b89be4a525b4c78b10152d460688fba96930dec1d383d8968f0e945eb49899312391c19883331bf215746b440b987961f240e6857b0af215b405c9054908b1a84048884495134b0c99c4a87914e0dec7e44a8584da329253fc7b70f0e06141d5889912ba257c44188af0fb24b0489f4a798df61edc2ef86c908ce4d04470894d229d1b762c5807b172506e62cc81f9031206e2285c0fd0a161b724d5c9ab14c51b761e386dc94eb29e41c0837314e929e65a4837714ed28be23d897e8dbb1c3c8a846d98db21b743838f1100a23fcc8794a2d8f860e52514c1530331289e2dc85bd017928961f483eb098a0282511c3151081255e1f483eb0142142c4ab46938ace1a4a4c6c5db13191db62f487bf0eda1f9a1eec70f01420f7250ec015004e05ea0d9c1b3241e2fca50dc01b001e05ea50cc1011d89285e3c78f8306e128563c78370942700448bf4a118b3e3cd2507ca0f1b0e360a507ca0f1b3609a46bc4a0f84da09c46ba4a0b990209b4641494989ee25247454a098bc64942196c4f70e610cae195832514120cc419a8d730aba3652195cd931ea20cac1968d430aba367a504cd9306663502503c5d10b7a44ea502ca051aea0cec6a14a0586620ccc69f4a0194020cf419a8d749403367c1988d7e93ff173c2de82b524dd259e2e781cf16a2129a3adc18b25390da6187825d06d10c5e18b875a90ab165c30d484783ee062498b9008908b16747fd483390662152218c4eb202910ae2cb882b1ef508de0098927069504d62cd878b102a3fc2096c195079a041a093cc051e4a3bca063c507208901fe1a191ec80fb195401c83e4806b19ac15b8beb092201f2016c57f13fe10ac098857f025a00b401a8051037e01fa01ac52f026a04b409385c70b6e129401a807d856e08fc775828d08c100d61648131025a2ddc01a81310b6e049c09a85c7094a0b0c00580a708ea044403e8237045610945e8805b026204d40888be5179a09ac0634237806a0b0c00580a708ea00544e08bd100b62f945e68be904d610c4063c0c7108a259a03ec475006a029c063884b0fc247045f8402d885604c42bf8135024e04b429790b100fa00540168b7717ca2f3423d8bed058608dc00582c91382029c5e88a0117e1) (ReplayFast.packedGroup 6 0x285e32a8f3a865332e41948c9a850f20843d58a171e6a38cc1434e119f8e45726ecc593095245ac8f68f3e8b47168c4c8475f81d22f4229fc75f02ba14fa657ce11195e09d46ec50579c1638fc1398cbe9adf37e472382691c3d318634c92ca97973184624853917952ece1998d6e863f0fa41f38458852b3b24452802b07220c7c14a4085810a2eca829cfb91ea60822828d0510af6108448050519d7213342e78f2e8a2713bc58e43098ef20c243d5878d0a25411e3c6859b258941161348ca2a0770f7c664503981c63da2700ce011c9209d46724c1d983a4daa81acb411559409e3e488a507253a2e36a8e971e224bea41dc58900ea20ec745502589d62ab280fc4ed09ee2c6a80ad0151565407658f8b390d922cea80ccb3b153e29c49568af2a02b2ae452d8a8b255a2a9a7e9c025003200440108fd29f57137c27b8a449083456442091568ec705bc2c987791a6a3eac3b192369f570d3c7d5834ca02332543ea8c909fa73e047e9500d8b12060441d914a96df028407f8b6e9f570d049cd4eaf89d610c48c692fe9a1316447574cdf8d661c7a61fc3f919be34242888769187d1d6e7d5936f0fc9055e2cf878f031a3f0c0ab864b06e206f43ad8457059602345128dd08da717ac3694b6f8c662dba6e3c16b1eee06da12bc10b04ad2d1620c8b451b8d3fa647e80d49f4b1ddc1a74b9380f22e4a12bc42104ad3cde4f7834e8207167c3509111011a021c015810308e24242777c78f2605317e7b1831103120f3462f8101273a15e404390ae9a6b05bc3bc8f4d1e0e407260ec79f1fd12d9e01483e70e0e05ea143c59b050d2d6e03a894890331b245b343bf877e20623c9cc1d25a10c4e189879292232d6c88246cf89aa1b3a096d3070259064e68b819289a313444884d098b363422291c6570a45048e0918eee8f7f1e2479b43dd8c8a0f7239ac7bf0e69316e2b78d3492d3454c62d49678b7a259a041c3cd010506ce02181b2827b04f44b447558f1a3e921dec3bd0ea9349e2c88d26806b00d485849ff856e27fa804c317107e1eba080c10d014204027cec7cd1f393fde2c0858914d53d8e2ce8ff696a311a427f925d01f22d4243bc3a910ed39de0c48e7720112f3e2de8f6290ef22fc43b8edf11ee16942d18bce87e31ddc1f847918f1635cc3b58790a0171de42c88e9ea0031dac830417187a61c74086817092230fbc2ed89109ff70f248b14ff7831a05ac04681bc9f9f3f3c780807914c93ade8768eb70f553f867f08a5f06e629827fac6f11d8e372a5d7cc4918b211fc5d74ff3839629727f8c75d13193f861bd838115a13f3e0cd80751e011d3e75b92390e9d244620a89109f9301dc9154fbb8b1601dc27490008c971e3c0c68fb90782192c1b84a5398e2294a63ec68f18f93bb67768b009f6f041416c4ed390be0482032c06100ca3b4a7d9d10d15791c361bf870c8f0317849b644878b3217840b78781090d07763c381dc91b71a3c46d86dc9a6f17dc69b4fb180f2323a50cc1ed14313ea637d8a689f270ea41d38a909b2b0e146ca4f8989c6408a7bec4e32635369e1e08da69a7317cc3c3907f1f1534be08a8c6c9a1b132c26485670b72186a681cd2b022633fa678cd0319e2046469c4d03822e044c6864ced9a5e340c08b8cec9a5f044c08c8d2e9edf473c5c741c9813e47f42cd804708b1063e0c781c89a2f0fa41f58d168457114c02386a9045642246ed4f6b8cce40ea608c6e518213d9e50d90dc9ebf15f494940b381660ac488047bd8f7a44f27acc4250a55251603089449e3f16f49de4737808a1cdc22b852901363c7c8f54f518b22166c11f47ed8b761fb27a5c5bb210d3d262de90d696df190c1f58b9116dd3d163388053048a0bf41234ef7814e3bda4fcc52f13f13cee23f8ef69e730fbc4dc41b5836a06bc2bf4f378ed20b7a797d03103e53cb661d85671ef503360258053094d0326064800301993c9e0f4820e9e4b10942924b6f87d22dba206c42508193c8e35788629d03093c8948e80849f00dc49640018002093a78fc05f1e3d1cde22b87369e3b2b0c2698ac48e6f1cdc78e4beb946e13b4556466ba31a45c2313c66b056e2faa109c6271102084a77bc0391dee0f9278fc12f01353c7633c828f1fc13c6e0a2852a843308644254f01946e296c03b8aaa950316145404eef808247f2776d28916093bae27784e7148118268f380ff0e1e18242dc85671f6d3ba60ae8585223d3b1e56590fb09550d6e1ad91c0890f295c2c685e1090d1e660b98fcf2411192e325938a8b431e642d04e77a32e07c26abcd57070639da757d15922ae064499f4d3b8bf20ec61d88d3a93230eac95541278bc2165c09389910f5d371e6e3845a9d27104c84b4bd18df62f4214acec9052939de03a8cc894f3135453c4847876e4d7c2fe88468e331ef4912871d01421c641e78eb101ee3e0474b8f1f0ef63d9a5a5c30f16950c460b28311203d39560b5920c9c9706c45074b6b8df62daa721c5bd129538b61d3913081bf0ba406f4e0d860a44d26d2ce5d1caa185c6d24dfda43e2bc214ac295072527f65128dfc8d3b1ddc34e47cb8f9a493205cc5fb01710f761f483dc80fb11fc03e43178f960c5a39ac78913f9090e39a824295fb2edc57e43b18b260ec2702c04d27491c2e38287010e160284323436187020d826f2cf8121b5)) (q (ReplayFast.packedGroup 6 0x8340a68acd03522af448d92ad07322b1c52e8d43157506a60a681a91582166c0ee841907aa2b340fb8171041a07fc5678a8d07520d441e08dab17ba20bc1cc818d0e1e1a847b885030fee072498641a9959a07dc0b883d5041a07fc5678a8d075228e4564858709e6451455e83c11b562fbc6d1414d83ee05c41ea820d03fe2b3c54683a9159228e40ee814d158213cc96d82d5120e1bd482c8559157a038c1e08dab1b4620742958469099a0954951414d83ee05c41ea820d03fe2b3c5648a8d03ba10640a68ac70baa1604747889b22d2241c48586f5157a156443783c11156038c52e84cd1502173c0d48aba829b1f0c0ff8acf03ee2a340b88ac9147207744d1899f072e3c8438392f723c21004561901f029a175c9708abd0782065c6e841ffa5ca07720fbc1dd021a05c45648a3903fe2afc0ab83bb157a29740fb890b10de24420ffc1dd021a05c41ea862c83ef05c456481dd1472417c96d8ac322122b020b8c171157e12ac3e781dd147220ac21581ff040607dc52e85e1125e48d42838ac10de23b1c03b881319cd07fe0ee8171157e10ac415859709561f3c4168ff483ef37ac55f417183ba07dc54681ff159e4c8c60b861702e107fe25587b703ee2a340ee8b55233e29745438abc83ef07dc8fb81f7104e074c1ea84ab0f9e07741d487b70b2e072c52e8207150e494c55e86f11d8e369a0fbca3903ba07dc56783a903fe1c3c2838f2d272a24bc5618ac1158e13a41f7874f1cc907fe0fb8acf07aa28e456581ff09de13d45618ea5158107fe0ee81ff09f63cb41678e5a83ff2b2c25587cf0de23b1c72f8303058e0b3c16082cd04ce389473e8e2b1fca34f20fbcffb03bb0be456782f103fe2a340ee8abf03ee2b1451c859703961e2c17a42f985e2077455f8a3903fe2a3456280e903ee12ac3db8fa7157a165c0e5878f05eb29741038a5311f50bc60ee8abf147207fc5468ac503ee205c4138acf276a2b2a0ffc1dd03ee2b1451c81ff03f2297417882f5159e2afc255839915763ebc4138abd082e2b2a17ac1f709560bc456781ff03f229740ee8abf078e0e6455d8faf157a0e9c1bd8e3885e341ec0fb41ff83ba07dc5628a3911f607fc4138f471596137455f8acf0df6072c52e841711b64ecc55e41ff958a07dc47d841503ba2afc217917b159e2b1c296858303fe2b2c25581cb1da229742de8d39211e2af20ffc1f709562b1451c934317fa2b0a0eec1f703ba07fc47d842505f24dfa0eec1f7158a28e454682f1076623ec20a8a8d01d22b3c47d8a8d07aa20ac43e83e10ab62af41b78583030a0772178cac5147203a41ea81f7095617dc4d1899f040629741a985e10b1a20ac1de8acf0f6e3e9c55e82f11a261e3c5518d57157507de5628a3915920bd455f815703ee2a3425e92d90dea37741b741f785ea07dc1df8ace83ef28e45628ac909c20bd41f18acb157e055c55e87870df6130c0fb8b9906a6241c47b90711e162b32261c6fb0986413c52e80e3108d0f8e17c8abe85eb2b1451c8ac909c2264c5678b99120e244c46383e3074e4aec74a8acb05ea2a8a1f1cac513262b3c51c8ac9131e2a3455e83cd07c62b2c2708b99122621847b4889101c61da4560895120a62a8a3b4c19507aa243c4d1899f18be2aec777876887c728e456484e11732241c4c78a8d07aa2dac07183e29733246497f92db20be2b1c5668ac125ee2b0a4c9ca39158a2b244c78c031519263e25e92fd25b21bd456783a524762af21dfc3bf157d211e2708589252a404a41fcac5133e138426c8f1d147224fc56047f79f662aea3cccabf0ed30e6456646df8d3a1e422adcbb7157d0f7e22084510afd0ee659b83ad87322b7a1b5c39913a10b6e39387251bf638841358ce084fb06341e085a084531c8c3928e6e8413051c30b899282af0bdc17c81570bfe09f41048f6904521f0c1d6915b1e55055e13e822907be055a143c7152639055e3e183ad1e160a1c0ab8bf3176d09f65cc82298452263a120c59305b508a61208bb705d63a3c4848ebb04fa2974114836b157509f60c68241176e3a3c485889705d60eb45da8abb22860564384833b0f1e167c9738371037a2a8c124806f04f90ede16282c30f89090617c8240876b16242c38a6484830bac565824106d60bac55d884705d629741db878f032a0dc42fe85910a5e15fc035935f16ba2e7c7a98a39154601d41c18b5b01c640b448081f31c8640ea120c3b904810b6e0b6923c84830bac54682eb076a4d7c120818d1b2616843c7837104ba0b6c3ae876905ee28e45658acf09ee4bfc48389091dbe23a444186df0f3234ec56242db85d62a341da8241031a16843c783710b221ebc175868b04ba4d7c17b82da87631fdc68242db831a364c51c8acb159e13dc97f855b120e243476f88e9126a1b7c3988ac50d9217e41d88ac284830bac546824106d60bac52e875d0bb20bac8a5890911061e6455d82eb05e217645518383239240340ac807b05b62b023ccc5d915962b3c56187b7244109061758a8d076a0dac68485bd0b7616443c787af26be0bac2ad85911f3a1e6441f824114b91e6600b83e70f32153a120c241157625c40ac90a7239130fe06b85e7187d37162c491649ab7135436786fb12621caa6a7c3f90a22371267dc0ff19f52dbe3228b6e864b356c1988333064a353a5bfc78d16fd) (q (ReplayFast.packedGroup 6 0x44d20ecc0a116aa005c01280db05d6037432286330f224dc40e0820d05721eea0e0c017004a036c175859f01ba028492981a9105e005c01280dd0352036c2cf80a10c76070417492b30ad22a220e5d3190c0d07264bd8a4712fa40cc4bc41c181420f9c00b801f03823a24174809a8383028400b801f05224acc04d41a9814213f43878a24834f0af404141a38f221ddc79b415b87822d320abc7c30ee21c1c3f58ef121e50536187834b07820da490089ee826b0f042d0889281db16042ea86051226231c07640f98b0217543028913118e2d22076c70907b103ae759928f01c61bd431092a681131e3c4a340838106022455f80eb151a0ea456783a5157a48ec1d18ef9159a2e3442840eb81122afc04183a3029a06a455e83a7159e1f2407d81cd18363e82041c08301130bdc0a64083826a2b140418ac909562afc0a680890a36147c28a8ac115962b0c0758acf102e1e2c1cc8abb10064a5c37a815681d712ac53c86fb02ad02260418ac90b2e04d4562808909562afc0a68111134626844ce899f01f2468c0768f3117ae29745468acb102e060456787b70df64bb43fa81c1117e21ac4b085af038e0e6447784b9096a03ac2a98415158234dc563815b157a1fdc1e08aa3070a38d20adc37b1d2a44640ad81a681f3020c5648597026a2b1404484ab0f9e053407c81a31596072437d91f6834703e437a8abf01062b2409a8ac50396297404484ab029a4194413903d151a396c4978c510b762b1c8608585159e1edc1e08abd1f4e12cc79940f981f2020c564808909561f3c3788ec71ce20b3c72b4157922e2b1a09ac08315922afc7f980831592053425587cf0112142409a85970392205c56787f9151a2afc0ab81a303b2077412188291e12401a0eec4690f8e05320eccabf01062b24044814d0a121fe4546813509561f3c2cb81c9102e2b3c0ab81a308d2178c78b858b0bee268c4cf8c1f093e2d4409283ed0a6a4cc476786f50826107c5de81c111ae070c2d5839908661af47998abb0d162e3c74f8abc8347162c212814d09561f3c2cb81c9102e2b3c56186f11d8e36e41cc860f1576076456393b11a4e056455e837b03450766212853707de398c87690b124820d3a0e4cbd70de23b1c739413581062b240a687f903b102260418ac9029a022409a8ac503922b2c0ecd229104e18220e4c135158a020c5648fd5159e2afc0448a8d099e05340ab84e71586468c52e858b029a020c56491a314ba04d45628fd5159e2afc0448a8d0956401c94d857b0af2104c37a81c10b560e647998abb157a0c3c78c4157829a23ec5608201206e2974551838527261bd48f8413581062b242558fd5159e1edc55f8089151a05344d1899f01f22b2c26a84db25da1bec5618ac1117e21ac3fa8d372346258c5638a5d07ee14b4540858503b212b479987f705fe2a8a07cc2fb029902269c3814c8107022455f80f9159a04d45678157158a3c7404185810b122b1c41f8a5c8107136456087b7029a268c4cf914524962af448388f70fea12bc04185591519055e09a8acf157e022407c8acd029a07740fb9145157a07fc52e815717a62a320abc0f9159a1edc0fb924b120e23dc3fa86f5121621bc76f9145157a24542af84cf1346267c3a981db02ae07240e180e3158e2aec2028f71099216e469341ff957e022407c8acd026a07740fb924b120e2b3c0a689430f322a3455d81570ec62b1a0fbc14d0b12161c52e8845158107760a68acb09d613c45618ca7158104d655f80890f1604d49718ac482ef240c74a41358f9203e456689a3133e136426f8ac115962d0c09a87050e022e3c42840f9933e03e456581dd246605dc78e41dd9346267c07c8acb072e2b1c0ee92bf1e3907767478907159e05340ab850b1519055e267814d1136156437a80e31d56458456084e5158503e6267814d1346267c26f84eb09e2055c5628ac315822a342f584690b36438497b80f919ae1bd45638bc307f6226c3dc8ace82af053426f84eb09e22b145618f431581022655f81570b120c3448988c701122b3c0ee8abd05ae2aec1cc82a1159907760be8abe82af022456781571efe2b320abcabf01122b3c4288a5d133e167c3c58b6d159a4bfc48988c702ae2af474a86df154505c63ae87d5185d055e1978a5c81132afc0a689a3133e055c0b88a8d03ba022452e41dd8b120c3448988c7029a05f47718abc82e3055c19185ff157e074c0b88a5d04164ab455e87f707822a8c1c28d9682e3055c0b88acd0bb24b847ed8abc82e305344d1899f0a9a2b1c2ea858122d23d8455e4157957e2aec0ab87850aaa1e1c55e830d1216244c43788c703522a340b881c995021a441cc8ac702b23c8456641a99dc605320abcabb157e05344cf8157157a0d8452e81a90b02161c5638ac1127e2b0c2eb814d25c222b454641a9829a22b41868f9f1519055e55f81570f1e2aec0a6830d120e244c47b88c71dc62a348e5817194ba2954551837f07b1055e55d814d1346267c2a985810b12161c5638a5d1582063449f878f15864784562909715960e5c3cc414d82e22b240ee8a3903ee2a340ff8acf029a1e3c55e9059120e417c96d8b9915862b0427b90b7159505360ff8acf147205c456481f7151a053455f8157157a416448392db17322b0427b8937159505360ff8acf02e22b240fb8a8d07aa) (ReplayFast.packedGroup 6 0x287207cc2e9010503b6454808281b7230443788bf11ee3b7c7e5905d1f35031e2dd9148814332b470782751bad02660c283a50b0205da014c0170fca3dac2f28597265d00963358bd4803f0bb40414017827a007c050802509fe191400b802901b5009605080991392031c4da89bd261600944e6801f13b213ac050801707d600a432283e9207e33ec4dc84cd0dea0b544cb80dda666020a06dccfb1a2d031e04c89c918aa009400f80a107ce18fc31986eb018e20bc4e689bd13aa1b247ff8e670a0a05144dc8de719cd031e5b7801e8133201400f402592ae007e00f89c912da009407c80a11e62141c41389b9137a13a49a8401f804a036c09e815d003e25dc06e83dd12dd007e09e89b502ba04f42ff80c7002e007c01280f90132036c06e80ed07ba083c90989dc81db036c2c480ed02ba492c06e891310c2009407c813d018e0f7405083eb07d21cec07185ff002e007c04c83e7041e277403b84f303523cf408e8c8b13be1d0c23f8c9082bb03b40ae802501f2036c05083eb07d228844c184f3232a244c43081990e76038c76e4199827a05744c1802501f2288406d85ff018e005c00f8099033e484a0aec02501421f246a540ed804a0284076815d130648cc4c0415d81da17fc012815d018e005c00f80f90132036c05083e703321c1c919881d145624945104199818e005c00f802501f2026406d813d0c8619143198a31143e205438592130f8a3c9c753415d81420f9c1f48ea10f6628c2076c02501420f9c0768ea113a903b60768537235d03b62ff80c7002e007c01280f90132036c1f380ed12f226044bd8a4703920fbc40e815d19aa25d426b8f91075d03b64de80ed004a06641ee89e08333036c2ff80c7002e007c01280f9013204f41f3819900ee0fbc645819f87ba083a0ccc025137203e605083e7167d03b606d813d136a03762c483a9255e1c0c4b187f50dea28943e284cf01c6262c18640db818e261a012c0c7130e04f406383e7002e00a4012801f12da036c0ac819f138603742cb859b042202644dc80772426322c3d185391929037609e896d01b605644e6819f16f2269c014801f002e00944e18585136a020c06380dd0332272410880ed121621bc07c899703020db440d899a81f3005c3228b5d135a03e460c89d88333037409e896d01b605640cf8029003e005c01289c3136a031c0d28199040e2d744d681dd0bca207c43887e713b21ed454341dd83ba27520ccc9bd139a0f9c31f8633073a275437586c92746372206ec13d12da036c0ac89cd033e2de44d38029003e005c01289c3136a031c05083e70c7e18cc3b989d50332069406e89bd0dd613bc36481dd040e07d46d885011e7107765ae907b135a27640e0c7b7150d069609e80c70142005c014864507d2494c7678101040d066609e896d01b627340ac819f16f2269c3b989d50052007c00b8025138617742c28083018e02842fc83e70a620fa44e4821101da13dc4848913121a3aec4308935034a070437a872f0d163a2404c89b924261a3c76e882f0f36266c071857f169603540cc41c181421f1494780e31dba26e20d2c13d018e08444e689d5014218fc31989bd0dd61b246e5882f0f364b8a0cfc13d136a0f9c29b85910a9e46bc3bc8399134d036e09e80c701420f9c00b80290c7618cc00f80db012e26d44e6899b070a01d40cf886f121603b4861922d02ea26e43548c7c81db272462a858909ee180a06dc0c7014217e400b853107d2007c06d806f0132166c353831f099e14044e48c550b12180c485886f034205fc0c1857f0f1e26b206dc13d018e02841f380170052009400f89b5139a036c10882072186165c9168b5d02ea270c4dc89ad00ee13d41bd818318f6069427d89bc81b7031c05083e7002e00a4012801f01b6430c2cb9253245a05d44e189bd1a8a26e206dc13d136a273406380a107ce0fa44e48c550b12443c485886f223226b407689b90b36036c22d40ed802e00a403b8f2918ee05fc6c9817481b713e485040c7827a03b406389b507322752063c9b501da036c2cf80a10bf22e241f380170c7e00a40128633003e25b486a89d5134e3d344e185dd0382494c06389bd139a1bac27786c9275627641d390bb0f6e25744b08883126a1f64398808302e21a2c2b490d9109a0ba48e841c18052007c00b802507ce3d344e180a10bf22e2486a86450c66272474781c1120e265c82c879113b103b606d839d03ba27243e780a10bf22e2400b8029004a007c86a89b5132e46bc1d28fdd13b22db407689a683bb2d5405040db81422d5406d41c1802e009400f80a10bf22e2401490d511ba27641d383e7228a0e642c089a71e9a270a06dc0db027b0bac04140db841a070430b81dd0c66028406d81c10a0e04f431f86eb0dde185c28080170c76007c174809b0d523f045b3859f218d077605080db03821404283859f002e00a4012863b003e0edc0d389f103ba07dc92f87b10f5615f41a381bc83ef005c31982e90f56469c12383470afa42ca0eec017003e0a2c04d41d9853e020a0e0cd1705a2289209ec0a107ce0fac9c040db8b3e005c01280dd0142036c5aa86430bf22e2401481d9064204f492982eb226a4d940e08b6705d230320e0c017004a036c32180a10bf22e2401481d9064244d41e480dd16aa070409ec2eb01420fac1f4813d2106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe041b9837f14de2bc455a8399166e140c27f4101967204041d383b915e104060be81db1672272c2988af106f629bc0808d51165616048a28b370ee61042080c17d06f629bc0ed8b390bfe04044179059120e135a0bec1db167205f457882ed077212b41ec43b987460ea44688a9c85db05f457881db167217fc088878f07720ea454e8891233e17f40ca821116460bb432584e11f8630c488e8e46877317fc1dc44ad917e231447b8cd909ae209459b43b982220ee41e080dd041a365a0bec1db167205f456f8399166e135c4839059096505f659c81db02fa29bc1d385ff139612b459b882f228a35442c08b2a895b05f453784d70ee6241c82c8101082105f61d38787267a2cdc26b8913118e05f20edcb391662076c2568b370a9e1b644478af08db32cc40ed84ad0a620ee22a7cb3103b612b459b85e10db22bc43c7854f15be0e041bf8a6f14aa2ad22a7c1db166217842568b370a9e1b661cc837b15be4db453744ad93960ba640f84ac83b72cc40ed82e906c62cda041d37101051b5e4f38082895f12bc0414295852a020a217c42f01051b567e980828823104404146d38f7a020a368c71901051af6614808287c30f84041466b984a020a1dec3bd0105191e9b480828c8b44f4041464393fe020a31fc81b010518ee86480828c674e2404143af875e020a316d243010518968f280828c433ac404142bd857a020a304c6d70105181e36a808285770aec04142b7856e020a118c231010508e611c808285630ac404142b5856a020a15cc2b90105036606c808285670acc04142ab8556020a157c2af01050ab61568082854b0a9404140d381a6020a117c22f0105180e368808285fb0bf404142ef85de020a2edc6e10105156e37380828a931b9404142338466020a11ec23d010508ee11d8082819f033c04142a38546020a174cb2b16720ba4537839915be14c42ad44ff9ea62a72174cb390f9e178c296859905d218644a78ea51ef6133c54e8b0f16460ea42c1841501d2408c799885915e2254455a910d07710ba659c810107520bb47ed82e915e112ee0ec838c875b1ba404143638106207c9c441db8abe04f459883ad166e2c045958b3913962c6c25984bb14de0d8c56f881f03b50d8e4e5881f06c512ee25981d30222066c25d44b381ba2a721d6cb3116720eb427f8a9d09663c0c53744b381061edc1cc8adf1f5e2bc4453837b0306257c45783c71c1a147a1d6c13d16020eb40418b391bfa0ea4174d059117e3a5404182e915690d8e3b9802883b7410c26785970bca076c587836315e23f0c508868b0cc21d743b387a500f22ad4630860486c70fbc2ed87c30fce1fa43ae86c3131a23cc47c8edf11ca3a342d7848083b7410c26785e507521404591846701d2020c0ed88af09662bc40c283730a3e49e41b1922f060a21ec124841317721cd447782bd226e1e3434b90fc89673f0c50890470cc21d9c25941db81d221e447691ff03b512b649785e10b1a3c843b887070eda180c65a87e500a21f0424890f3095a1522302c4b30105180e8c4877b180915de12f82fe8abf007c525455b83822bc22a7c53115e1035e06b80828a63487c041451f874e4502285c3c106ea141e1e091f885db04f4176881f0a0d0bb609e82ed101a141e1dc8b0085db04f4272882f01060bb4281c0831662074c1068a4b1672135c483905915e236a445544e589ca13fe09e8b0089cb040459c8a9d07aa247440b8fe8820313947828a9c8117062404581bb010a059408084e99cf600aa272c7ef07aa2a740fc80dd105d135e747905f25b62cac58d92f7161d130e1dd87ae897317943f54371919a2b720a6c78f06c20dc200bc017029904d600b81348967005c70844af802e30fa256c0171d150a5600b82948957005c8ee4433802e4142217c0171d0910ae00b86d28213005c0844103802e040a208c0170eb5101600b90088803005c73b43f7802e28621f5c0171edd0fa600b8f2e87cf005c36c43e3802e4e721f0c01718410f7600b8968877f005c62d43bd802e30421ddc0171e21041e00b8106876f005c63343b3802e40c21d7c0171bc90e5e00b85768707005c6ea4375802e3742183c017060d0dbe00b8f4086d7005c2024369802e1bf20b0c01702c10d8600b892086a7005c4524351802e3b12197c0170e250c7e00b90f48607005c7e342ff802e2e3a17dc01708210be600b879485ef005c77d42f5802e3b22178c01712010bae00b8eca857b005c74b429f802e191a015c01700550a461958a011d06281212ac5630ae206fa123c2791ae9090e00b9026841f3804107827704f23322107cf951bd908160ec81a683eb3e5c7224173864625c44b9815103ea05ca101c331066a37da0ffca7506ea0dfc1c18a8283eb07d44b841f7884a1aa20fac1ab1401077633392f2839335cc41741a983522aa41ba8ae483530dfc1b98aa6833f167c3d7411d995e08141379044804f04f44d84023827a04744d84015804e0054011801d130a4c1c86a415d9d1e3c4c540411d934a0e644e8815d033e269408e8027002a008c00e89d7132a1f0c0d490d5002e009c00a801d078237420d4c3a910ee0dcc1ec415d843e08840ae41a58c4a020a0cfc3c91f010666503808282ef1d1c0d3411d827a04744d8415d839a28b208ec9c7134a0dac4d2821b0442207c6ac8e070ee2) (ReplayFast.packedGroup 6 0x2f840538f3a851f15bc2b182110c2e1ec2059c0450b960aac2e382b5043614d4043802b017a17241668374807b171c2db803d056e129a01ec21b0a6a15c4217803d010e3b0415885cb0b9214bc29a91ab22f900f6158800b057604f43c4850d0a1e144423a84250a5e14d42b68563042249d401e8bed17c22efc5bb845f0caa00c41f288d3125213843ea8bf50f422fe201ec21117c211d410d852f0a6a0114147817517d22efc327803d07ca232c3f08795057602cc4e28bed001602a45d8479597c211d42e385b7094e2e741598ef700151e262e385b7093e0aec250477b89d613dc521476d9f5229ca3adc6370c5e1d6a3b4c32312e62e2c4b847338e663eac3b1c4e316411d6e2c884c28ea72f845df853917e9042e210810b098d1cce7d58a488e131f546cf46fd8ae215b429a87088da708d456944ff89a63fe226bc3a707b222fc46288f719b24484453432f87524164627431b8b2e3dea11ac23515ba3f540494235803e28ec0498235151e0c6c56883a525b24b9456c431b8f921e5c91292e30dea12f456c42d580460cba075c80d0da5024e00f823507aa024c5478ae305de2b7c0758ad50d46241c82c8ad10f1e13c416a83c10ab2038c37d8ad91dbe1bd42ff83a9041a368c6d5852b105e11a485a87c30bd6377c2b3857b03864b9c7e5924f14bd03ae11a809305de2b7c5718a8f01d628ec97e8ad908320c6c48390590ab24e5c56880e30dea13341e085cd0b9e12be0ec839286370ea488a40eb812603ac48384ff05de2b7c04980eb120e1d3c56b802325ee24fc2578ae081d708d41778adf15c62a3c2ac92ed272e038c7da8ad881272b741778adf15c608d4547831b01262b443c78753276a2b6428080eb14be063493685c721c229f475440eb86362b741778adf15c608d45478753276a2b6428081110e662b843db83a907aa066c075820715ae215427793ac8127135c56b8ae30e662b847c58965118e258449a878706361edc56e82ef15be08d454783a91f4e3a540718aa5012628ec9da8b4124462b62049c6a70a3640dc0498ad91d264c3226bc31b15c61ccc57087b715ba0bbc56f8235151e3de47d380e31d662b640e093b50df90c6e5718235151e0ea418d8ad120b222fc74a875a8637007c11a83d515ba165c1778adf15c62a3c51d93b515b2135c929820715aa13d43c7818d0ec61b0c60f80d301b2076418d476395ba0bbc56f8ae3046a2a3c9da8ad909f60ea401183c11cae4ee42d083e089af007c51d873315c20bbc56f8ad509ea2b7456b86c90ed22b4456a82ef147608d45478ae307521d8c26b8a5e8ed31ccc57085df05de2b7c3648ae30f6e2b7411a8a8f20b23c3c470894d0b5e12043ec871907da1d746028ada89af2b5456f8a3b09ea165c1e0878f031a192c7dc85a109ae493c6d282090d52197c72b4763846a2a3c57183a903023e141c2875b81f22a92399c2ef15be2b8c11a8a8f0e662b649da8753803e28ea399cadd0e661f0c1778235151e1794571802307aa165c1ce881f05d2081c91a8f7b196a2b6c56a864b15ae1d74568884913191cce56e853b8a12410a11ac23506ef0bbc56f4235846a2b743a98a5f0a762b442c48377061a244c463864716922b8a26fc7871c590dde27584f709e2137c56b875b147508d611a84cf0ea6297c29d8ad106ee165c267935b167a07f456b84ef147508d63b18ad90ff228ec3a9853b14be2b4411a876915aa14041bbc81720862b8c0e08ae0846b297c56883770a022b5411a873315c60e8c9c1437787aa0ddc7234769846a205c57147638ea6297c29d8ad1270e28ec20b864715c50f2e1e591468eb72b547a18ad88ea714ec5689375115a0f1c5aa8f0301c628ec56c8add16e23a74571453b85de2b7c7b68ae31dc628ec29d8a5f1ed2038c8cf8f5315b22a942718f7d21ed14ee7b68ae31ed2038c1778adf1f9a2b748cf812d15b214ec56d474f8bae4cea3a1c80907b11cee5948f21166516a60c083a907b23d7445f88c10b6223dc43793910fe5141e0c285a889871cdc2614029903e00a21e2c4db1725065e0cb8506824b049473f403f807e0f12033c21d00cd1cde6b080228e6b473c011439187823e0417a83911f3a0c7414f457584421d5c14f428f851e1cda1dfc575077d0f760ca83dc8e330fbc47088f31f8a2632389c53115cd16ae1cc8a4c8b531c4c2d585a913211c4e2f987870ac23d52387d06b005d1c2e0888fce8e1301b4015470592e225cc009815122bd1c0e55b839915510c6e1e0935f0a0e0c6c1c6470199d61f5467346fd94be080451d46f180f22e82377c57b217a090430046e99c2637bc1358ccc8dcf132c26485671fdd1b961d684a280cf02bc033802a8dc30d4c1ca46df8f1e067a115c66304551b6600f820c8a8b1e2c6bf409d884a02720bcc01b001e15142cf817885f30be4968460182ce00aa2a7c0910b3e14145a245038f16439227fce8f15b50c6e18d802a86ef3f845318ad306ee2b92257c5d90c024a94532924b095e3fda270c6551281135e56a868f154912ce58986fb161112b62568b2109b62c32256c4f109be2c22208c3b5061907ae1d981ea87731a2414f42ed92be22bc28f41db8f121e3418182bd0fd5040609e81011601005e3c7801682fb1e3c3b98017861e0d341a5804f002d04062af811103b617fc0be810115be)) (q (ReplayFast.packedGroup 6 0x1e66284850114811e56800829e81273dd497483d88053207c0498e3300511e267dc93c08ea716640df433f9ca20cfc6b143ab960a2b941d58a928c0342c47bc823e810b18042c9808484e7461c5ed872304e635ea23cc97f08f228bc71e43b98ada14cc1dc40c1993e09dc060474b9a2a044c679470b9a4234943918d228de716443d745a58b4a1ca43938e028b4b37cc3918df48b474b842d285a28c0305b430046d784d6331232cc663169d195601c865508fe3bfa327c797079e405c2cf924e8b7f1edc3648d5a8413082457d457d8766041a02bc057034d15962cf8c608ac719141d68f4a805317942cb8c61005214963b386048a433b4c49c44d596022be426a8afa89b72c9426d8b1089c3007c3e4866b027a3f5410644d39532138c54e447789563ae21f2c5cd0cd50f5615c84a085cb1c2c5198a4100f63c02170c4ab13f90aee1e9810681271e3c04942b1843a3e8c1b7427384f209b4655423984e635c2104c3991649012e526804b149d0726859857d033d05d61dd91a6828f0f1c8aa413589da048442e890d20bd040e640827b1af10306138827b1931024e2cb87b080fb04f451f404f80be00aa025c3d50bfe1fbc0258a33041a28d40278a3d1fb60e64049404f8732246c11a8d43148d012e02587cf07aa17fc3f7896b147a28cc1d383991f16451411a89630b0e16048c18cd91482291c97f8d511e0e20bc521810309a62912025c7ef07323ebc049402d8a5e012c5db82b5056e012c2978035047e171c2db84a7162e04d40ba81c9005a2cac027932d14d601f430b8d490d92207c596407d8a5e171c2db84a7175e2c5a027c5b7005a14bc01a823f00960adc2e384a7162e04d41458145013e46041048bae805b00b42978035047e012c15b85c70b6e129c58b81350ade013c1458145013e15740cf404f809e14bc01a823f00960adc0ba85c70b6e129c58b8135043614d406081470a4a12ac2e382b70b6e14bc01a823f094e012c58b813502ea149410d856d099a0b2c162807c805b14bc01a823f00960adc0ba85c70b6e129c58b8135056214940a28147005a013c060402d8a5e00d411f804b056e05d42b185b70392171c2538b17026a0ac429281470c3a1e840a2856d0ade15c42df802d13e219fc10d84e1055608e403e42b18b9214bc01a823f00960adc0ba8665051a1d842e385cb0ada1334128c2c3044b0b341c941c98a5e00d411f804b056e05d42e385b7094e2c5c09a85bf0ada15bc2b885630a56148401684cd039219e44f841c98ae2158c2b6856f0b7e00d4297823f056e012c2e385b7094e2c5c09a81750a5600b40a38f1b04aa1484266821b0a6607244f787af063e20bc3b98a6b002635245f0847f1739072601a852f047e2eba0bac52f0b8e16dc2538b17026a1d345d74135844a2e9c5d584771751012e15b804a818314bc29a825502e901f62e585c70269012e297853500fa03040254135817a1bf2025c1c900fa14bc01a823f0b92171c2db804b06861fac15a84a70556002c117813d0a5e00d411f834306460c3c09a8bad185a311c23f803c826b1abc2978035047e1f54329839f162222cc45d87e10dfe475436680a707de2e9a025c07d0b9214cc29a856f0ae20c8409a804b0a1504d629a853300fa0c840e4852f006a08fc10d85cb0ae20944337813484a316dc2e384a70b921fac09e83e505de08d456f881916c5072603e852f006a08fc61581c90aca27dc1a18bc70b9216dc3f4833310421b4a0e4c52f0a6a0306027834102f5015e07c855c807b2ab457c837915d100d6297803d216219c410d85c70a6615c42db8563018200d48cd844b027a015c3c187a1068e1a5c8598b3d07c21b5c0e44057807a14bc85885c90f42191201ac03d006a0304297803d21621434288844d0ae209441a38ec1027a08445ec8b7717d22efc13d805684a302cc01e40358a5e42c42e3856d0b6e158c01a82b5094907261088bf8818300f42e585c90de603041c9852f007a42c410d853303921a5c1f041c9807a030429790b12336014c338821b04a2034c34b8c0b05ca0b8437e40c185620acc12840b381f212a201ec0b3007a0d0403ec5cb0b920aac1ca403d8ea602cc01e83430b9617241498394807b0ad403e852f0b6e2edc2b1856d0182116c22f874b007a2c5c332821b0b9214cc2b782b70fd60aac00582bb165a1e2462c8617039101f6212807d0c9e1094059807d06460adc2b282ab0faa002c05391d50aaf227c1fac8b9073d01f615b807d0ac90306313803d0b9216dc3f584250a5e155c58b8b2d0f122eac6218c57044a00e432c83f5028a232c1558a470fc2002c06088648f131e2423f87d5188d1e263ea8bac8aaf10942b2807d0c9e17242db87eb007a1594212807d0faa2c74112847f08ae0aac2ab874d1795155e62085cb0b922cdc39191bb188901f66238bad00fa155c3a9c2ab0015193e5cd8539174d192605e802a89c314bc1f282350ea62d921f2c3e517920ccc61643e5866a0cfc5e243c38b961724299853507260e541e18320816714bc29a9283056a15b42b180b308be116c33282ab056e002c15d932d027a051c2e485330a5e15bc2db85630422185c3f487830f590aee2128b9d17da2f84147c0a7142d02ce15a84250ada158c0228cd10c4e0a2c22c813d055609140a2800b0c9202cc1478b9d17da) (ReplayFast.packedGroup 6 0x3dc5308aeb010a17e41538e8708e2074405e40f78f863c8438380510ee217a43c780f70de6055c34c842a82db15343f7909d02023c8438380510ee217a42c887c31d461b0c0b6878f0de6055c34c836882db243449a890720b223dc1d48a3d14c20cb481491ca8277087c011815b135102060ba81d902da296c0cc8ab703464554381817501022ae47c5896319b204ec55983991d1e08d49b68ab0834704f40ba8199156e05b452d8081157204ec55983c707822a2c2d38aa715620e642d182351e0e34d46a8816f17d61474417419981022ae409d8ab313320374545819907822a9c82c85a3120e3a3c55886950ee22ad40769024833305d40408ab901ba2a2c1d4813b02da296c5598621038606642a68531156217bc5534199827a12ec18280dd151605d40408ab9154a066455381a91162061428f4199827a037409d816d14b6266436c801f02cd05b609e817501022ae409d819b02da0374545820b202a0ea41e08531154a0e046cb416d82762acc2c4817501022ae455b924b120e23dc7c58702810305d4040879725a20a849d787f7156d02060ba813b15662a9c3238a8b0102296c1d287c90792076477c8393111a2ada040c17513321e2c9728aaf1efe2adc96886f502da28dc04087f682db1f2409d8ab3097a19ac54540818b3e1f241e481a309c2288c0b5808106e9059e2cf818d0aa21e3c1e088ab0b42059c0b6924f0a1616ec84282f482eb04f4554413b827a05d45568f31156a04ec55485ff1faa165c40f9043073a0c6c55c8bd71d4a2abc51b86fb276a2a2c4348a5b1fda0b9420b8ce9154e0b440cc900282eb04ec40f81751faa2ae20bac2ef027614ec0888999071e04f41ce85e50f862ee433586070a9205d4103438f827a14ec088813b0bca0e3c91a847513322aac174921115620fbc624839d0b2e17dc71986a90cfe19ec3b0867d2236385473487c3177219ac0ec8857196a1b0c1038e27154a1d745dd81b50356029c33b87ba8a7704ec1c7853b146d0e3e09e813b0bca2aa4557838f05de28dc2af90e9263e1bec52d8aab21a6347447888ef154e21fc4b0939915160ea47e585b10fe90e3e557813d02761f0c5548f8d0cd62ad49da8a8a8277200c177813d1faa2ae45548aa70ff2266455a838f027614249db8a5b0402256c8d1854f15622ab4878927315551fe67ea8a8b05de0e3c3fc813b955e2adc55c87b7156a201455686c90275201609e8ab9071e2adc3db8aa92346296c54387038e062a9a1c7c38f10072adc09e8aa90a621fde1cc8aa48e071c0c2eec53104690e3e09e8ab5155228dc55b8ab90f6e17fc5538f8b074e1e1c543896112ca23dc52d8935118e0e6411a8781156217743fb880310d206141c793b51f4e16bc55780e3100a2aac2c184f50a0e1c642098ecf0079201651b8ead1d661bd481a4803827a2adc55c87b7155228dc55a8aa7150e296c1d38f8b073208d43c08ab10bba258449a859711ee1e1c7818a8b030a0e3c9da8fa70b5e2abc0719253155a13bc5a087190dea3ab455547f7827a0f6455447c7827a2bda3e2c13d15f6138c58047bd8aea0baa381c13d0e0516ae09e85ab147d1eee63f833319911ee609e8af707322c4219fc33f066a2eca0d1c78b03451ece1d4887707b10c860c6818706411e660c3816503791d4627584f1160d13662568b0f164613645984733827a1eca368c3030fcd18a671d8e4108fe25fa2d3cab715722a9c545891b15650d463d587b10f1a0bfa16dc1cd078e0e4a0f6c4691e29019e0f6821d00ce0d420a7cbdb05b61f8a041c083029e04f42d383ad034e04f431980dd103e2df22d3ca050da5148e19d83331bc5053e07683ad034e053c06c87730ee205ea25ac523119d053e0a78151145912c6328826d16c10d668cd8ed91951028e1ac80a2800319d4773846300024082025c04b1491105601b9020861b109452842d98cc215d2120c629146608443a88815149628fc5248f47146a090451e923b0b121f249248733061a242c43782c502b61b4c5408399148e1b445264241830216241bd8b46824f3f5452782ef0abe3c0c51a8415148612c47758a4104820b6451e878f096a049c52342d99faa293c177855f1e060b6451a44b59fce154436f806f02b21a2c43a4241896229041ce8a4d1faa293c177855f1e0628d420a8a430bbe1b243db83a90eba1f644a6895511ee2324453902f131a28f43c28a47031a3f9c2f0824125ad12c61ce8a4d1faa293c177855f1e0628d420a8a430bbe1b243db83a912d610943d9935709621d743ec894d11ee1b3c3fa88a7148a1bd451e87991ec60b82258cebf073a29347ea8a4f05de157c7818a35082a290c36487b712d64d5c6e3802b1f6e291409dc6cf02750b661ce8a4d082a290c2ef86c90f6e16644b5889914fe25744b082351d76220c49a878126ae1f64523875d1b8e12c475f802b1fc6291425582d88963371c520853d02b218fc6ae4415873a29341d485990bc6494c7bc9251148a290426786fb082a4adc4b088ef096a169c2588a3d1e66160c5238d430f670e6436944b1831a3f9c2a8878f00864b5a0eec34503b90ee62b783b88183030425847ad9bc238241368e368963327c2588a85193512c613c84b0848f366c1238c868f4b330c65e847f18c51e8e27784ed1661013e02080af009d0cde27a8079066d))) (q (q (ReplayFast.packedGroup 6 0x3f54599867703a60e940c2820d01b63b7c0eb81c30f9212ba06dc677117e241c74a8e8f0e9e1a8c0408b2d163a353c04740598cee274427884eb011e2c7449f9037165a0264040403194e200c457981830cee0dec02c8a9f078e076433584bb1dc21ed41828b3b0a3e22bc403405983a6007c103403194e217743008a9f040e00c47ea8b3a806319dc08882ef166e15dc4e989cf07520d7c9538fcb038a071c9c985a907b21bec02c80db01de00c4419435f8cee0ea42bb835e8c03177453881fd1ed2073401480e3233e23fc5928b3b05de2cdc7be84e310b243e40b645dd84163b8c0ab4577870a0e04040910d0da5005e00b82a90aed0db61b68f8f21f116762ce808e852b3e0414a45ab89de138c58a456b8d6a18f46c3450f941a023a274c71d1022149a22fc2f301010ebe22f808e86eb143c04743698086154211acb690b4d08562b583612651063e0c4818f09d105f619e821482eb0c2c30041279a36044c67a40d599a220d40de4085856e128a03ec92b2055012e20c808e805301f406a8a3d0b56049c06a8a3d010a293c4b5804b02ea00a42ee4175946a0ea402583c1103e38e2014c37f0051049e0ba804a81ab012c0ba8085149e0e9c51a9059117e0da2042c4e1009602147ea8a4e810b0214526839d009502163db8399046a02145198531150e28f2042c1270097035403e8a4f010a2934524804b254a241c47b8f8b1005021606a807d1492293c06e8a3510ee0ea4106896b02fa291c04280811d2a1ecc51e838502ce28ca0bec20d146a035403e8a4f149214dc2ea858122d228f4455817d1466057411a4241a4da023a06ac24100fa3f7c524896b01aa083451a855f06ea023c27886a31226231c3278a3d074a3a54040859f07921f245b48d971b460dcc294871104690dd61e487c91df229341cc823523063afc1d7926506e9035647e80d482eb0f1c7818a331faa293c33587c3149a12ec1828175100728f42d5c5310b5608d22cac595011d1fe692b808e82c30a94151816080ab015404747f79faa040238bc7c91d22070c257c3c9095d1c463c587110e2e0bfc20247f58746140a314ce3f04d2385a29dc53b0bbe1a6223cc4790c5104e609c81a6827b07e49284127827a049a3c4c13d0f110eae09e83aa89ab04f426a403d827a00f2104c13d04111b4e09e86d2835304f40d447c7827a3bb23ddc13d121d035609e80d48f7304f44d541ff827a07fa3bdc13d12791d8609e904a8ea304f48e14713827a2fda383c13d23891c0e09e8be28de704f48f4420d827a0832105c13d0415081e09e82068ddf04f457d46d9827a29da354c13d15fd1a9609e8ae48d3304f457c4691827a298a33bc13d160517be09e89b28b6304f44d745a7827a20ba2a7c13d152514ee3db8c1520e108e68c382790471012e09e804b147d14762a38782847f166c9a240358a5e00d411f450b827a2c1226cc091011d0cd66d08331066a0ccc6c08dcf0aba353222ec45d011d12ce2dc85cd0fd112b604a808e88573de404744118c2e33921dac4f5071f11a4150d0e1011d068e2f188548333030404040d180f20202047c13d011e2c4c0688a9507a6066400f8bfe81a3007c5208199161a023c589878b01a22c442ec87c921464b8c5844199811e3f5458940d1811e3dfc589408f81a2023c1ce80d103460a840cc85e90ee21c1c7908ea300a203b487942a18346023c78241a3827a1f1c58681a30da6023c53283b507020a8454a889109ae2b9a150c7c707022c3406883a902ba1a947d68b0a834703440d18a6505422a541c78b0d255a05f4573438f81a2023c1ce42a181ba03420d1c08f1e0a03442a6808f073a066654a8b0b011e2c342c085d522d222ac57340d1827a0bbc58887ef0f8e0344586882f0f7208d40d18b0b03323a3a0d1c08f0f8e350c0d140d185de0e3c15080d114c90f461cc85dc871f023c1508a6511562b9c0b68b11112a1f1a1b4c0f91d2a0202150c7c716220e6411a81c10e2504b61c280750b51023e3e3808f025a07e406e8b110f721edc11a87c714ca3ebc5438ae6825b04f43e38a95025a2994047820705424edc57342a18f8e17743e382ef161e1fbc3dc838120864e4c28484b2825b2a5404787c7025a08d47ed8ae703f70cbc0b6c0f9010104b62cc89b70f721f0c2f29043103e07ec3f484cf0c962c3c36186070a922b9c1dd9059054100a6014808081a304f44db82e90f0205b2047c7c7161a04b45738787074e023c0688a65267a037458840d18f8e0bbc5878b0d16aa22b49ba8b091482038c5b8408f827a1f1c0968ae7074e0bbc5878b0d136e2a54105820d10ee168c82c8e95099e12b43a88907010203fc23480d11d1e023c12b84c71616179c377412d827a1f1c586812d152a082c7dc8fdb01021b4c176c37f0f6504b6177919f02590b962b685c7210630d2150c93118e21cc2108c3d316d1059e7dc81668347344c1da8f6515cd066648388f71f161c4a0bacf8b06f6060c176412d832a2c245878b0d025a241c0ba8b1307a2073447f9054825b2c3426c8919161604b42084175a0722daa0b6c7b90da5055e09e821082771a3c27a929081ef0dec26b408587521fbc84e8101010a1a8c96f84f70ef64bdc5204085827a1fbc84e81011e4205642f4852f120e242c2ac939720b221bc07186fb027605b436986910f86) (ReplayFast.packedGroup 6 0x1b320efc6a7011d076e047851b0051028605081db194209bc6f441db84d21b5a0d6c519011d0466286808e822f1f2485192e31645045608b8c65022a31ba08bc117023233ba09cc7670046181204fcd331a16044c6654095a16210b42c780530ce2462c10d82b705de0e0c3b88d1905d2076c0f087ae8043011c04f80210ce242c4216918b0a9a02546ec40918a4602441988d528043011c01088b50cda3c843b240918a46357a010c09f004215344f580910b6e17243f54091813e008404881ad069d024604f804700421534205809508a2021c1ed8ca907be02041ed878f242e392c1a74021813e32a401086070a9227ac2c981e28043027c0108139012244e41024139a09217a475140218272008407c8e588043011c01087e50046027c220825b02f606b42f48e230de6076c23e409f808e077c04f81e90eca19b4009825b92e21b4a09cc2a3027107a600f80f9013e40144f68f20813f07a407c801f013d07a60ef804703d2096c3b242a78b4a09b470c87231c35096e3be82578696249c1a742178c5237c20f4c45103d232a4711877f0f82078a0f4c91f13d632a42c7854903d1077e6548671216210b42c781df03d3181c0f1c7710985077e21680470ce2462c8588ca90ee2163c3f587c10985071e0ef81c683c31dec34b8302824f049c64441d789261d920e3c1e103c60bc20c2c57119b5059e0b38dd304de378a0b3c27504d6382a0b2c2c50601057634c84ed0d5104c6098802881b707a40f28a1481173a940474017a362005c0ad405d81de2a1a02cc2ef006300c4045802901b62bcc02c938f153d016606d8af3011600a402c8b25166e017459d86fb006219dc976893102ba02049c9838514e206347ad808f09b62f7a0aec08b02770bcc01440db811600a402c8b25166e017459d8677074e137c4b288c71d2a117a045c05d167601645928b37006219dc4e893b5153e036c57984171aca29c41bc837301021b4c2cf808a81b701645928b370cee017459d93b5153e00c4448405d838e0164592805d0052036c57987971faa2ccc96984bc81b719dc1d292d90275017633b8b371faa2ccc3238a9f00ba2bcc1d280db1dbe1c5a02ec6771faa2ccc3238a9f13a20f3c3e4923b03ae4ebc53886d302ba2cb42c883b70c5a210202cd2e5167601740148b370cee059c57983a702ca059c02e8029166e00c4599818515e62cec0e985a300b240620b3cb3b00ba00a459b80310cee2e5454f83a902ca169c922416581fe00c428490410b2e186c6868b1d0b7240fc04784e701bf0b3c6d1405d80ba2ccc0b28b3b01be085c0b38a70842f00c45ca8a9f0cee0ea41e085771b2d059e0b2803100ba2ccc06f811113a2059a0cecea9011d037e59d803101be061676a8a9e81bf19dc57983a7022200c44e88f5520b24edc197883d117e29c4040859707b2095c442925306e6023c36991830f02499c596802b09560d4c1af82a701be02f20b2c05d02773f5459940f78a02023a02ed2e5166e017407b808f25b6242c7c3858709ee17fc33b811100622cec2d38dbf07ae14ac6d582cf059a0b1c1608dcd1a5242d46c58d910df21bdc209813b10c503de04792db1226231c2c385ff0cee044407b8b3b030a1ecc26b8a9f0ec22bca07bc6770c8e2a7c2d6920515e501769598419166e13dc33b89d1163a017453880f7167605941bd838507022bcc04086d30f2e166c9be86a70d3a402c3ae876b165a3af418f8159033a096c1f591d3129105963a78913118e19dc1ec920515e60e940998a9e81ef29c42c485ff0cee04443f780f70b4e2bcc0b287b30ec22a7a0b2c38521fe020202ecb37163a1d3c48988c70bfe19dc01881651676169c0c283d71b560b3c16382cd058237346c58d291b221be437b805d042d0616018867707b21ecc1d18327153d059648988c70cee1c740b287f507b1059620c871d211600c433b89d11d7e061404a808d010200ac1bf925502ca1b4a0c2c0310ad24b8a018c2ef006103be3da866a806303bc59d867705ca2bcc1d38031166e06140408e95117e23dc82c84df153e2d545924201840200a20c2c0ef166e2cec1728af30f0e19dc1d385f300620aa410081f900522a7c21a81851eaa4164592883d117e095c44283d9011e0dcc369878123062cb429685830ac2104c18d861706be131416884c686bf2744238846900562c747f88e5486370b945798031055207e454f818501de2cec2f987871eaa2cdc33b83a7040200a421a8b25110a023c82c88bf07b20dcc3698781165a160c2968561082627442b2831b07e20c1c9348eb708de1c549a58e52855303bc59b8b3b0cee0b9457983a71666169c15486d306e638e41e38a9f041a416406d42a9806215941728af301de2cec4e88d5107e20c1c59682f5055216042ea82db22d22a7a172c2e505db007c01442e582220b943c4808085cb0b9404782ed05de2cdc27a867701de2cec01881f9153e0ea47ed864b07821c3436942ed82220b940478b33041a4b6c279891310c20bb4040903912a10bb6088905285cb00c41af8a9f05ca00a417980811fb603bc59d86770062080459982ed0da50b963c780310cee03bc59d835f153e0ea40c68111041a203c59b93b5164a140493693050a260b921afcccf006103be0778af30062075e0c687c91ff903be7ef8b3701de071e3238a9e81df)) (q (ReplayFast.packedGroup 6 0x58607681610ee203b4336840f00a6163a0b0c0ed0b021b4c07683630bd60eb43b7859b0b8e4af425380d701b205841e18207177e0ccc5ec459b91ea0d8c411843f05d916466aa8d6b067637fa2c7c1d90105161e40f87e48b0318845d183c11d0515de5a9857f0b960e4a28dc08d0a3515ce2bd81af011d15c690b8297010e023a2b5c2ef2686007a2b0c46b0775157e0d390430d6d155602580f709f20b4461d454d855a0ad4041452b93fa1c5438d83068a530f24121452781ba0162291c097011d147e07c820c8a37021c0154519821a13e226fc61b005213d42ca434d831216747eb8311079a023426f431985460a9401582ff053e0c641a645178a6a171c2e592b50055145639f867f03ed13ce2dc909888fb062c23e434185de169a08ac3411db103ee07d904e813f045404f449d89e62c8224dc2f3011d123e248840c884f35f46e1826d1b110d6633c81f685fb13dc23840df88e200a406f84f705d9037e9ad802901be2c6427782ec851b077c04040dfa6b6037c01482ed09c62c8409bc4f900962d7a06fc02905de007c27a82ec8053366401488810fc205b40ec805b1aee36341348d85059636ec1648ef51a3d00a602d8d77005236b428b803e816b21542d340338346169a014c1d900b600a404180df00660ae46dc80590faa36fc3d08dbc806700cc4508853005211d402d8d7703b236341278cf6806700a40ec8d8d0066127405a8cf6806704dc6dc402981be016c6bb8ca9051a323401980291b72195c11688810fc204de0ec84271b1900a606f8ca9191a076402d8d771b1a0ae467b80291a3e0b246c28a0305a236ea06fc05b1aee36dc32881d91b1a0bbc09b81a719ee19a4053803701be0a341168881110e1f8445c829d073e1aac3e786ea81bf04dc02d81d9034e36dc177801f01be2f945f3808309320ff42808dbf0b4e0b943c5828f0792076412141379b6e0bbc00f80df03b2016c5f28be7009a0ae46dc87231b7636fc09b808301a6126c24785010b4e0b943fe88010ffe174c1c68155044200ac147c301128a023a09bc2b91b7236dc09b804d0eca0a340ec805b1aee363400187d51b7a1de4369428d80b635dc19e833b1b7a22d46a34003873e22dc4598ee70fc2000c92d413783b2016c6bb8d8d0cda36f43ea833d073e22dc4598ee70fc205f4001c00323a9037e347816c81470c04047405b83b236345f28be7056a0adc67b8db900b60a2c02280a31b6e199466880df0e4208ac6d6828f03ee19e433d81370f4e09be4a2809b05d908ae115835881bf028c6db801f0e9236fa051c05b0516020415b8db91b3209c46c282cb0a2a36ea02dc2b71b720ad467b81d91b1a32340148d1f1b3209bc6db827b01020bf4141801f1b0a1c8c02d8dbb0146037a137c28d0592361413780808053038c08980288a2f0cc46cc45158e4611c204ec9450139144e3848d9c808301040c68361012e033a288c3a908c11436074875f20ee4c82284c5db0fd9141608c87f88a03165408c861a89ff0e6402c44f988d200c20e9c1d3021a47620c9c04b021a10f404780470325098e13188df273d13b6179857e89d3018c04d44e59e62007a208c07909ea104407044df810e0f8a26dc9450afe026c1ff44d9a1623e943b244d78096105c26544bd80560d8490344af8b3e3f5a255c66d081d11f6180857e88e30bbc00f409381260f642aa895888c30bcc21e445f8096132a22dc2e506f7012c04741d3821a400a08bc37b030601d47ba4101811e43ac21a401f8abe1fdc00f81d30202045c27281571e8d045e080907d003d00c602584c6803f040400f87f716622a74018855f0f16176408b411182224e8204dc111013511660888f2488af04447ac443f822210fa04bc111012d11560888526821f0444087420d822227a2103c1110419055e0888156829304441034029829200a220cc4190051105e20b802888a7136401440d781ae00a2228c5170051113628a8028870f1424014413f827e00a20a0c141005104be09780288287050c0144145828a00a207fc0ff005103ee07d802883fb07f401440fd81fa00a2067c0cf005103d607a802881e703cc0144161870e0582225c57318e511262ef8718888f1ae42b5423980de08e2222c3230e09000613680008887175c27f42439f02090a220c3ad0db5075e02681d685d31a541744425875a27ea04dc425013510fe212852888131094204440f884a103a205c4250815023e230808e887b1164047443588b6023a216c4f9011d1076225808e8837113404743f987f2023a1fec3fd011d1066288808e882f14140474403888a023a1ffc441011d0fee21f808e87e310f404743eb8d42023a1efc3ff011d0f3e1fd808e877b100c04743b78d3e023a1d4c697011d0e0e223808e87031a6c047437788aa023a1b9c443011d0d7e229808e864f115c047431f8892023a18dc451011d021e043808e811b023404743038b1e023a180c41d011d0bce20d808e85cb166c04742d5883e241200fc01f101a040200fc2d50fca0eb44e5801f0abe040458d8811077a1e8c10684e91b7d0b5608082d50ee60dda16ac32305a90b8e44e8ee7007d0aa62df8058817717342e780ba84b7007c10640db8bc2036c69341e98ada48620f1c5cd08de1e5206dc1950f1e165c2808feb0b6e171c42a90e11d520b8c06d41e18f9e) (q (ReplayFast.packedGroup 6 0x32c41568c63006e08b444586ff0d9a11d43d285b5203610740288ef308ad02ae00f8003198602a46628725197e1c8c6608001198e1f5464d833d0526069c7028cbd007e0fd444340a98002331c0018cc319360cf40008cc70faa0b141688cb118da155c05440038002331c64d833d0cb60abc15c8cb118c600dc11688810fc20b641578cb119360004663833d0cb60ae46318037045a22043f080a705a20a743588cc4800300040ec8cb08003000466182930d5e031464d81a70cae04ac3368003113a228c77386ff0bea31e42a388b503ae11d465f86cb0e5205f2001c14b0002330c0018887015202aa001c0030002330c0628c9b0cae12da055c8b900060a4c00080c5034e02fc66182ed17022e148ea80ab015a0e7c3e987d7023616ca001c12b0cda031464d800306460cec979854718f1052e0628c9b19720ca4315412b84de32f400080c519860c84095874d199104ae6608c9b003e1c8c66282cb05a23294060821318d9031600082b5025632f43d280c4825704ac0008cc3056a318c33786af00a622d42068c79053632e41a1807f1e8a077c1338283003e330465286750e463c8c66282d118d904ae23a80c5197a014c09580f900fd04ae23a80c5197a014c0008cc3056a318c337821b0d5e0a4c0018cb9053631e41a38547259e259c31c82ea818b000466182b518c601260538039125a03144254001856e00041578cb08003326c33380030572318c01b80a7000232e4194812b029631e40248245049e11d437588b50d5632f4171829c848b213c4258ee70fc2092c11640498e821d1c2ed88b50641000664d8667000600042ba8049048a1d1466442459936330432882b918c60a4c3758475049e3a0442580c10fc21a0c12240018eae0ae463182930cce000c30186b3003e33140008ca504de33043938cc9197e0a2c44087e1048b0b24122428b8c06007c35a86b300b200dc20a925b0d1e0c8c1cc82c7088e360c11a80f70f8d00063598cc50572318c05391c1113a00040bec26f198101263a08c9b0572318c05382930cce000c0be86eb198a11d41ad824e80070a2c3e78cc300060ad4155866f18c632c405386af0caa32f404a805300260d0c1a38cb9053631e2001ccc304de33045c38b8319360c3465881a7010633243ed87df1d0e1f3c1768003067646fc0248c78861b330c6648c9b055a318c01b826f061a1c843a6873d197e0c84662847b0d5a1934191833b002622d463c430d84de330400f872306190c8665f8cc1197a10a422e430d858a331216cd11718d909be3d08cc882fb326c6588679061a0c8416c8cc704de0b446369117113a3b9c01f817d197a00dc7028c6286430b3c1c6430d99360cf419482d9198d0a2e3ee8cc884330864065426f997e0bb4663828b19360cf4137428b8d7e318c1688d2e84df1ce400f84ef198e09bc66187d519360b1425a8cb084df1ce400f82c519620ae415b8c631936029c01b865b067a05f45ab888909de214c127424598da32c477a8cc4847f018c04b42318b4e0b943fd41d19c9a39243918e4e82a703e40a940cd819a341a0b2c5950b1a103a0a9c2ef003e05e425184a9034e1b4c040878d02a6074411885910d1e0bcc0b2423182a61e34040801302f2128c25481a70c7218bc7a787830a82179c20383f9094a170415f826f018107460bc84a30c7218bc009851d02f2128c028862f047e054c31b84c282a71b4c0bc84a3095218bc1d4815300a20c3411f840f241e179c25285c102e6446a0a9c67d0f1a1b4c0bc84a3095218e4317801303a212942e0846d12e21e0c20389f902a60c920e8c6390c5e004c2f3878312e105e606b80d903a20204369862f048a0bbc00f80130f1a05e41d4867d0f4225c419b87690e0e06ca0bcc78d01ae0364177808100260164369862f048a007c31c817905ca14441fc933682f31a3c27a8079189a39ac6f88c4b01c21f5419d809b1cda359c0bc894483a30bbc04080130da618bc00f86390f1a08c40e887830f52096417241d184b20fe40e842598d1e13d47374231875213d44c441d185e60b9421e413b89ba1272009c2ef002503ae3e28afd12321aa2066ccbf022634c2009c0cd2086007c3e781d1002603ac09d86d302ae00a427b86a90e7629b41b892a882ab055c01440eb803e074400980ed0ede3c8436980cd208603ac2f583ad00463d9c2cf81550b9a11ac259877b05f60964118809109ea04ea118c231081e0ad43724259895a126a0aacf210bd60eb4212849f01b210bc2078187095a42ca009c54d02aa03341d6802308821b942128a130026286c02885c70b8211ac279859f00560bec3cd830d030e13b20e8c0cd03a217ac1d68ea3243a163a0aac0cd075a008c32287e50f821fb406387710ede0bec06c917d061a004c11f83bb030e05520e8c6e50952163a0b0c81f0ac503360ec80cc829b16742c9840e819b020c0a685eb075a03b451685cf019905360a6863282ab0bcc5a9414d829a0b940aa41538046054c1b0919c82ab163c0b082b502aa03b4337814d08321d5c01185c1091211ac14f82f30eae1e6c3d0857f075e0c8402280610516025a0b0c0ed0bd60eb4066c0cd01f247b20aac5eb075a171c01a84a6829b03b42f583ad004605842e78155233a07441c58389010603348f6835304b205320b0c7c302c10cce3368771081d) (ReplayFast.packedGroup 6 0xfc420d831f00b20e3407a857f0f36404412382750205033e06d80110076076c20d8003022a03e404081290c2e052406786ec8253000c00880f901020abc08a85cb0b92107420d80b3024f0b1c1c9411581f2045208dc6990dde4d0c2854115810200ec7ea866901b600440d681db023217dc20e83f108360c7c00181d90572044437586b505b6052406082c705920e3409380f50afe0d9c1d5927b1b2a2962088c39d01ba052207ac06906ca28a206dc03b01f2004408c841d08360c7c00180f504aa02042fb80c121c61d4c0db8569264a18bc06d40f58076185c079c0f90102004420e841b0006083a058c04d237e02c423940db80a206ac45a9123090e05cc36940c59cba39843918e5e807705b40018011083a106c06082ed0022087417782c905960b1c01d80c526ea055a062c3f103de0fdc2e783fd099a115201dc0030022106c20e82ed05de007c15f82cb0592031410380db0076323c13a824680771a3401d40db840e040c123403b84f231dc6358c93190a00ec19d8ec2819f0b241638184818b01441768011083a0fc420d831f0006033c0ab8207035617f4060820f043a1d3416582c9057e0b1c219818503e611542bf85d109220f3c06240cf85da0044001841b083a014405983f1063e0bbc16582c9057e0b1c1c680cf124e0f7c1fc854708aa4c7426140cf8ad23f9c74187ae8167461c11c8a0a80b725c41a786d28023004400181d9016601340bb805a816702cc0d3813f092646fa02dc1d900b6000c02681a70922115c176401185da0bbc00880b300b6000c22b84930546069a059c669091d0256347841080b7016c04a8669075a103420480511e41025602d80950666161a04ac003009a081202dc4710006016c2488493040902263bc84aa80b70bb402d804d099e000c1f680f901021a3c03c80a91f0e24cc39886c30409016e001840d0cd20814206866d081616342f08e9b0cd2406c3908059099e000c1f680bf027e04a422c91bf00b61a64364848311ce218461986d302de3f24348405b803216342f08e9b00b20e64369816f02221ebc2bc8eb901f20b2c0cc40538a161a6453c86ee800f082c01440038166000c8588779000e4db43c08d4302de19c4029840d0606086c02d820708a642cc3cc81c903160ea40158319019e03cc513405b800642c469f8007800642c411787790102001c04482b705da1a4404a805902ae057403a805b234a4042044c007000602541178059010242c43bc808905da055c15b8512811302543388053081a42c41c2837914c2402c68983eb05ae169a003c00705d900d602583db0f1e402c4fc83a906c2078c07a84c6800f000c858822f0612209c00f8fd5012a01640408779022a046c095800714f21a641c28a66800f42c41848827003e020408a87790ce2014c206830307b600d406d86910dde01d41be80f7000e1a94044809681b719c4029840d21620e141bc8a6914c203dc06d814902e904ae285838514e5046e04a80ed00b104567ea809500b242c426784ef0b5605d434c8a67163e05240e080db15d103b615b91b30faa391430b8d9e81af0aac17340a9886e154c21d40999faa142a001c00305da02648c182b5055602a42dc85bd0bc6455433582cd040e02f406b40a98132460c1ed8003006a3e6410d80530ce202a428d8f07081d02a604c918307b6000c01a8f9901ae0bb433582070436014c01582ab056e0ad4338814d0152103c35e856108f9035e3388053029a086c015818b037e146c4fa840e81930eec4a2409981920bb4001822f00a619c415b80810cd6052404c840f00f21dfc02c87792021026615582b700060bb411780c9056a02040ad866b01320e3416792f9058e014c10d86e1059a3d7c1ca8f490ce20c0420e8689060d02660a4834301da016406b83f90856404403a8a6b0d2229b4530809914b1035e03c901081930bb4001822f07b6014c33880350436083404b841b06be0c6c14782b5056e0aac7a48393059e031697c83ba815b052421540a980a619c40a6818b1d6901ce1dd857e8013007c3b687c7070a3dd40498585165d000e0018009083202a2004c07300120ad4284400980e619c410d82f500060bcc2e885bb045e0f6c0298035001210ac2ca83bf07520a3c2bf85730a45002633880ad1ea20022056c67104360bd400183a8815713dc3b140098f861f240044073800619c43e187c9063e10741ba81190013169c2e885bb04360efc3d840038f86174411780530ce2086c207808100b202ac00185db1e620dac0568079027600243bc874d0e01000e10d867100a6103c0558073045e1f0c3e482f50cf61de416f85a70102007c02c800300f213d400384910c2e4042001c0d7089a000a039c22f0f861f242e88081003e1a3c08a821b05ea16ec03985a70b2e0efc3bc87ae80e708bc040847506463394718807900e601ec06b8d110192213c433815f1ada15743ad40ad81ae114428440ab845e19c4029840f01563c1c10640ab828a02a606b8003856e1fb2000c2ed0002331c00182b705560ad46618cb118c6194c3ea86af0152030c36689230fc24caa054c003056a318c15b8cc3055632c43578001198e1f540538655197a194c02c86af012a11d40f08efd1259000e1778001198e326c19e865b05da007c0018cc30faa02a466286ad0e461c946608cbf0156))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2056c00300220bb407c8007001e010403582ef00e200a4056801e8163007c10b82a7019e169c6b740ad8102055c043809f8d1e085a030c0610312025a038c5fd0cc60d7c8cd81f7041a14bc0c48dda80d70044028800f01f2000c0314065840e00a2031c0e102ce0202028c04105de007c1768011009b13d427184f708be2c82020c00f000e0bbc00f80f905da004400185f7008207a4265841f0dce3434264845f22c2159c2bd85790c1e1734237840b081a196426d80f513ca053c04040418082003c177801f01f20bb40088003009a020402882b9054e01946f8806302290196001801101f2003c0208081022a0134007805101f2004404082ef003e010400182b9054e0bb431480638cc60d7c654919b041a07dc783817880a303e400880810082003c031806500a234b41348d3080cb34041348d0680a3018c07c80110082003c176811301c200a40fc820d06be0144040406381f200440408041001e0bb40018d2b19fe044c070802903f208341af8064809b01042fb800f05de007c07c82ed0022000c02682e7055e0ab40b6806900c60384035826b1a0501ae69681131a0101a6153821680c7198c115835f1952054c0fb404d809a010417782ed00223f5437787c72622153a026c16d07460132028c0690c51013617680f9000e00440208003001e059c07082ef003e165c026805100c601966f88dd304e2378a031c01105da03e400380410006003c0b380e105de007c2cb804d00a2018c361806500d309dc1368e0a80cb385c39882691ee624ea031c2a70c5101461af919b0f3e019404d404d925e37e470f8e75167a466c136822913d639aa020c00f05de007c176801109ea117c020804d05ce0f1c00c404d80220bbc00f82ed09ea117c003821f05460abc16082ad009a1b8c2be8f490b55013602082ef003e0bb427a801108be0062020c01105de007c17684f508be003c07c85ab0bc604f40ec803b89a6007c3e2808109c60b9c1e483c1164e0cbc575401989ea02b42d5400f85920044177801f05da003c27a845f057e0b1c10e800701f2455400c862f0c6e19fc34382610d0a01041a9823f06360e4c2e68b5300e2061c21785aa80330b1c15f82c900220bbc00f82ed001e13d422f84e3043a001c07c80190076010433182f50cd60e4c5b480810f8a2c9c2698353065e0974575404185ca023a01dc4f5043a0c0414b835307220f3c2d54019871a0874031823f06360ffc8eb8353031a0d9c5a98392801f0afc16382c9043a001c177801f01f20bb4008800f05720064600806309d216741af83ff25d618941c6915526ea14a41a980db0726172401d91d700823b6a01dcc01058e0bbc342825f036a02d476b83aa80330044070800f05720afc163800701f20e340268019079e153406987cb00b200ec7d1831502f100ee16382bf071a189400782b9043a001c177801105ea302c14a829f0aea01ac0348759226615fc0b2823480330b24008800f01c2013422f82bf058e455431282b9043a001c17680bb00321d94297830300760bd436080b080330b24008800f01c2013422f82bf058e455415c800705de007c07c82ed0c5e19b475191bf00b2006429482650236056c399404d81f20344176400f857e0b2400380f905da004400181a70cd2003c206916109d20142007c003057e069c33482c70592087400382ef0022003c05e87650a5e150c04f80db0099027e16382c9043a03e4176806304c201ac12e8069013e023c31282f520aa4c945b483ab0f3e3b5a05ec003034e19a410e83f9075a1234304838d03ba054405e8261053e1d6418b817a817b0d4c324400f8592004422f8003057e069c334821d000e03e4176800f09321234304805100c60c6c1ff8517017a170c2e28751261d02f611f8063043a02f4132829f031a48fa05ec685036a00a2038c21d0a2e18941a9836f017a0ac40c382d280a3182416382c9043a0bbc176809f01c233c417c87c707ae0332007c2c90022117c00182bf034e19a400380f90eca0c0c028800f010101460038003057e069c163821d05de033c031804d8cd21d94297862522aa0d4c905400f8a6e0afc16382c9043a0bbc17680e100e233c43a58ced00ea20e48aa889d1d36219c3b881630a8a01641cc87c6800f0bbc00f80f905da0044001800f009a011c02880f305920afc0d3800702060384678808100ea01e41fe845f1faa410c3b69203095e0992081c4f507fa117c2d5400780220bb407980f9009a011c1648051001e0bbc00f80810206038403a807919e2117c00391df095e48ec3b6400785ca126c13284af1ed2001a079c04705de007c07c82ed0022000c0798081022a040e27a84ef09ee0ff458c40f38022410c02382ef003e03e41768011010203cc1fe84f5264d03ce001801105da03e40798081008e0134081811582ce0382081c2ef003e13d42d583fb08be131416186b7034d03ce177801f01f20bb4008800301e6020207ac6690cda12e2079c0470fc613d427784f707fa16ac025808f0b2a2c62067c3ad0041019e3d0805a807719fc24d401182da019c008803b01e6185c20e841b00060b2c0594067802200ec0d6801f01e6185c067841d0836000c13982c7057e278c01d80f30c2e0e7403340db86a61882033c03b01e6185c1638003019e0afc0d3804d00ce004406d85f7083a) (ReplayFast.packedGroup 6 0xb72035c7212429015e390920280931c8435b40418e4247ea01fc7211d9900e6390871e80271c842d340098bf630f2000c009002200042ad8bcf1e960942005c3d701890026000855b040a0024000823b002601643698233010219bc2ad82ed00163cc41ba815700f21d3438081b1067d002e000823b0026016411980810cde19942ad801f0556002c08c86170d1e39e2005c0110002156c7a582ed05b6081a004c00104660204332855b002211d41558009085a13f400f868f19f236bc6c780491b8100260008635047a00442ad8bcf0cca0aac95081eb04760bbc3698013179e3d2c176801f00b20e4c16782090e1603a41cc854e80030044004803f059a0b44281803f05860bbc0058001002211d42d38db519fa364401c80a7043100fe1778001007e169c005801108ea36d467e8d2903b200e405282191b2100fe00580f9079206940ec87c91f02140c1c98b910f22190c18e82910da5002e000801105da081c00585db00ad002e1768001040e0f1c00882ed0002081c005803f0ac601640ab84cf00821b4c035937501c60e64354850b0f8e1bbc2ec835680d70bb41038b5502ad010600582ed0002081c01f815700822d5421f404182da0bb40ab82071f0210b4041804100d5020e0c48011069a0c4418985a102d60f845e78106808316740088f810d1641b41a883af0c120a94235808d1e962f3c36082d1008101ae00f84cf00d61aa43e392f50ddd01ae17680110ac6016410384cf008a4bfc4868935065a1b0c02bcf4b0cd501165908b3515de0de46b2403f87ce0f4c7c0400b80020bb40ab820700224eec2d3800980d6004a000c0f9002205841768f31003e020408c8079001613ec2f185f70022133c23a803f0002185c3098149172e4b24634807106b207dc0f2819503ce19fc63a808301ae0214651400180b2007c040868f00f23f542cb861d191e007c040868f00f21e841ac879f19ba00040958c950f6e05c449c88df0872324c00483d70f8d010e040868f1f6100fe02c82ed1e62007c04081190d1e01e400584cf08ea00fc39880430d861f540db81d900ae3252021c0110c2e31a466a8039269e076465b403f8b320bb408c808100f2002c798801f09f6178c2fb8043007e2e5c96491a9035601c201fc2ed1e62046427d800b12623f542cc8059003e020434780790c2e3f9c00090ab191e1e8464a88f70fa200fc377850b174a1a92021c9311faa06e425780430c2e06da021c08100f2007c964835919d200043e3803f86f20f5c5758f891521002e798801f09f604642f185f7099e0bb423a806f008a1b0c304800b01f20204106868f0b3246a40d881af0e621cd449c88df10be02a408f8121014a00e4065884f08c63f541dd91a700e2270428a81f718ba30c460986730f8e0de4129400b808a002c05080f90bee3cc41d686090c2202b430b80590d86007c27d81190bc6133c17680810d1e1cc4498893911ee237c7ea803f078a160c021809b12962bf45768f8b165d02b600e80c8808715443c78043015900fe02c89bf0dde2c9c1dd8f8b128a2bac1b4809a8017011415b85cb0b922e8c2b6856f0bee01140508617230206cc19185330d8601bc798801f0232133c110865d07c2067c0ec86790d16002c398893911be02a45f88839113a3b9c01f8bcc808b0bb42fb81190bc6004425385c7014203e42cc846b179e3d2c02240ad928a026a022cc0f0776251404d80450409028608c851f05d9021605280370196213c4258ee70fc200fc11686230cae0a7466982af1965020e0ff800100ee01e436c839914f501c688d81f680d71dcc31d404d8f4e3072020d2a107d100be0018084804316dc2e384a0801f08dc02d4007809a008417680f905de003c02082cd058601ac2aa842b0006020c00f80110102016405684e30f8a001c0d380af00e202841cc87250da61ba42708531164e0e9c575400780420bb407c82ef00820b0c026806b0aaa007c05684e3137e1f14001808300b20f3c304800707321b4c1d48306800f03e4003800f008201342fb82ed05de0084035842b079e155400f80ad09c626fc3048003077606641af83ff005e0ee40da40ad81f2020401082ed05de001c00780410586013403583cf0856165400185f7015a069c30480b106be00bc0d881af0e6a0eec1dc84da8163000c07c8081001e004408a40ad809a008417680f905de003c020806b0aaa10ac0018011057202bc08a807180be1c3c0fc810e80d7007c07183ed010213d4611885b00f21a3c7c380a88043013402082c3000e00440018021081a102c334866d0616069c0928ef28043013402082c3001e001c17780f905da0044001806b0b2a17dc00f80810b5601c43f1805f012e00848b681a7250a0c2c2f083a103f202dc0874071803e16ac040835f022901ae02680410586001c17782ed0022000c082804b098a46fc2af404d85de007c1768011009a13d427784e309ee018e58c838f164101467708206809b013402082cd0a050136177804d0b4e010416180f90006003c00880830042018a026c04105860b340078011000637e470f8e751cb638a441c889d08c60934723404185da0044020804d00a20192030cdf91c3e09b4737404d80820bbc00f82ed0022013417680f9000e01ac03082ef00e201040078011000600a4056809703621cd404082f107a6)) (q (ReplayFast.packedGroup 6 0x75405283ff1e3e3f5405840a581a60364002800108ba0f3c14a406d80022824272800505da062c052806d012a0c02052c00500020bb404384f5013d025e16882b9009e3f44000806301a603640028ecf03da15e421082950cda067a031c04f006e0f1c027803700c6034c06c90551f020eca01bc4e50bc6000401b82ec80c70b2402784e505720ad4002800101f20b440408123029d01461688006809f11c415682b9056a0364002800105da03e4040804f0156018c02880f105960182028c01b05da0144009406380020bb406c80f90102013c0558028809f03e400082ed08d2042c01c84f501364c9a01cc001026d00de0a484de8067055c6ca8a6c803f02b404b4019800200dc176400588e20004176800509ea076400f8679008600642fe81cd05b614640a385c9007d006600f800105da001427a801905a213e200cc00503b2007c021867905da13d400080db007218c4320846b0d7602ac2fb85e30a0a0064252849f0f421e7c0ef80a50066034c06c919b07f60e5c22782cb0df9010e17684f5000217ec77087c9034a0f2438e822122aa0e4c05585cb0b9e073c282859500321ffc23e8243085e0ff42504037840e037a00fc00105da001427a838f03b2138c27b847500c602ec4df85f70bc6001c00f80af006e010c02782e70cfe017c17a839280bf00042e783d51e3d013e1e083c915d62c9c197828c8087001c00082ed09ea0e3c2ad83b7018e3c7c093803a806f07640038001006e156c0638f1f044900de176800509ea07642718001071e26fc23a84f700c617dc2f18505003e1404270803381c6001417680af09c626fc00d805909ea2c9c3cf83a90f6e0bd47d38aeb0782065c36a810e803f073416d85cd0f9a0e041d4836e803b000400182b309450016019801d000a0ad400f86d3061e0ae400087a1006e39046f980f9010209d413480e10512386201bc01b00b200043ea8e451bee03e4040827504d203841448e1c8067001400e801b056a007c36982ad057201640008e731bf238a489983451ad2459c2fa4005803a006c15a801f0da60ab415c805900020e341a587a11ce637e47148e471c5e1b14363800506aa0b1c70f401f8002007c7238de3067a1e84722401f80020cc410187a11bf1007600e8001005e0abc01b801f0f42080c0fa401f80020bb40218065003a00bc15780370da63f5400d8703000200bc304865f05da00cc3d3879f0f42052439b805b062e06ac183801f0042446a021c01b000200bc00e82af006e182432f82ed1dc21e9c3cf87a100261cdc2f1813d088a1b4c183834b080a0ea41828081041a30da01bc00108ea343c6fc8e291c8e093c05380370662091200fc3e10cf2001a00ec0010946000c102401b875a00042a686e5005e069c16280068017165421e40018086000407c8081092e02fc06c80d3099e0bb42a682ad056a016400584fb0232139402f801b0136007400f821d0056061c3a9401d81f2000406c82ed0016046426780430a9a0ab415a84fb09ca034c05f849700b2017c00d809b021e062474c401b803600740c580b3009e1d4a059c18b0ea6020405f84e9003f1a3c03c812110ba2184461893b0e5e1bd417383a307920f040428e95003d017e040868f00f217dc2678617024202cc42e8861013613a4461893b00be1cbc37a8fd505ce02141d18e950782007e57586fb15e9002e23880e901f2000406c82ed0016026c0378081017e133c34780cf26121bd4290872e801703a4000854d056a0ab402180f9092e122c24a80d901a60044176801f085a1674043800b043a0b1c07a802b040e061c1c681510375002e1938081141e133c05f808100de0c9c0758403010e081c0d881af02421cd42a5885d00560bc40e3890d0a6a0b4405e80c500160742075c0eb078e081a075c2cf084e108c1e4801281d300042a682b5055a010c07c8081092e125406c80d300220bb4074801f085a1674075820f023a0b1c33f838d01e609940c580f5040e2fec2b48bf9181103d6164937481e708740c6836704ba12f40de40eb8b3a020400987130f1603ac1d782f30602030485e821d058e12f413240eb8f1616741b983a907021e8439b82f7072e3a642bf82070a6a172c15d40e980b2020403c84710d1e033c2fc80b3002604cc10380e8816701e45cb92c90e0219843ce859f023a01c410e82148087000407c849700220bb423a82b5008604640ab80b31b02372c6da8657066a2352059c04305ca0004176811902ae03e404082b50a9a11c424a80d90022004c389878b01d603cc5b980b281e7300404b90d1128903ae3d08cdd001d010e00080f90102153402c82b508e2125c24a80d900220bb43478079041a010c27d8157192e03a664787a12021010e106808100f21a3c06785f70b2e010c075861701d2323a075c07925922e5c380879d26520472021c0cf0b2e17dc106808100f2010c9648b970e0218743308149032a01c2021c0cf0c2e010c074c7a1180a003a021c20d008501c6390807081b71c8466f403b8e4200ea06bc72113c903463908456819f1c8421f40cd8e424732065c72108b103263908454818b1c8407540bd8e4208c2019c7210065007e1ba801e81771c843e240b78e421e8a05ac72109a902c6390844a815f1c8426940a58e420ec2026c72100990286390901c810b1c843e340838e42) (q (ReplayFast.packedGroup 6 0x90c5504033805600bc079890d126a244c46382fd00520344016859d0192012c00883af0d16036404d80331fce2a42019c05901a203240ef930b0102045474a402d81f200ac17e8029010200b40198379016600bc4398a5880670344064804b005600cc38e805d019e0e1407480e3212613342e6924880bb48ec5304033805600cc5398a5914c21ecc298837f0da500ce06880c9009617e401582fd070a03a403e817f21260e8c172878f03b215da016c02b05fa00a476a80c8805703ac05b8067005629b40aa80c900662a6c0998b95166a0174577402b80ce00b407c89c700ca0324068811b080602340438083005611dc01680650236034404689c7010e03e403380c900e2020c01582a301022a6c167871d05960e3459a8a0f00fe0cbc36f8aee81074d5c92a815106561b4a038c10d031d01962cf8067005a03e404080eb016e271c03285fd031210041e68aef06f20112033c20702ae333c0ab859f040e06242fe802d01f2020407580b715de0de40268045984e38fc030857120ae382c1368de30006189c15a8478806703ac05b8155019229b407c8081025a4b9459a402d81f2020407580b7005a00a406480d1064e0ddc0198e9921c606242b48aef15360cbc9718b34805b03ac07c806707520e0410381570312167c2fe80b7138e00b40d880450ada14bc29980a3053e10d4064810d050d0116022820702ae01365aa80c8808b055c07580b701f2081c2fe818900ce167c040804d0f3e15fc0258cbb0f260112026ced71c8e0f341bc8aee805b0ea41c0859f010206f41938383005a020c0268aef06f2391a033c20702ae06242cf85fd010202dc06886f103620474038802d98a600b4033411d8cca198402d411b81a20324008804b0a1d04663618068822b0e9c1d28aa0809f013c2384045808a11c2038c07108e1036e06d8470800311c4000811a80a700040298470821f3d5c23840d788e2000406b40d18002034423840cd88e2000406640cb88e20004065410b80021362064c47100020322083c2a908e104162868470820300040804103800214ea07ac001250102de05b8470816b11c400080b4807b000401e40f38e9e11c2078c00103950096012847081d7000458c40e9907611c2026c04d08e1028600080a108e10366196847081a73abc23840cf96b611c2042c08508e1031e3678470818b2f4423840bd8dba11c205cc001017102ee2188470816716b423840b1922e11c2057c001216102b695d84708107020c238406b88e20004035405788e2000402b4049809211c2020c4710002010201fc03f08e102ae5a08470814f11c40009184814b3b9423840a38002448a04fc6fb08e1026e3648470812f00043b240958002299a048c4e708e1022e2758470811313bc238406d8e5611c2034c72d08e1018e00085ec80c31a3c238405f89ea11c2028c4f108e1010e000869880771cbc23840398e6211c201bc001163d00be0008a9680430004574401d800211c400e85ab00420524099800108e213d427784f71632133c58f802114ce00740a486990b56012c82180590382074c574402188e2000427784f716321a644dd801d099e07e454b8021163e410c02c802f03f62ba2017c399002e1b4a010c471000213bc27b8fd51631007e71987670752181200ec471000213bc26784f709ea16ac58c804b09be16e4841862c8037056431f40198f6e149a009c50b0a9e1aa42d186a4800b0a5c8eb83ae8003000401d802f0026006400d801d000228240d8873500b6178c2cc803b000a007c251846100be156c30482af0f79007e00c80130002282400e81b10e6a016c00d8087011a12b400285990ae62cf42fb803b05da014428b879b09b5007600d801300321664238803b000a000422e849b00c601a400383fd058a069c29480da8037004c00c8001141211c400282ed003602540b6401b803611c417684f50026000400c8a090362016c04886d3003a011c044401d8036004c00c8001141206c402d847105da13d404886d306921d5c39a81af0b3217dc01d84a300420f8407c82d30072020200dc001007600ba00cc01d006e004e00e8019003a11c400d800105da004c0278065076a007a009c01b08e2004c3c58043007600040038b751015010e38e801e807311c417684f5000a000404f401f803a11c400082ed0156019200ec471003600740308007058a007c7708012803f0184001803b000e0b140d380f901020b2c00e8471000a00040d181f90c2a01b401c801f09361f8c02180da803f018400e84710002068c07c808103f201b41fe8615000600ec00382c5034e18242ad82d1059e06142fe801f05d901b600282ed041a0252030c001007601b200ec03b00c20074000800316ea0b6a030c03b00020184003806d89462dd415782da80c3001400082ed08e203e4165808104b2018401c808b015501a600280010145018e00280010b2a0dea027c801002500ee00082ed056a0ae4156804f0bc61394031813d00da03e40038081018e3c7c7e88393059a0b1c01d8005000201a2036c2cf05da0004027806305a2282427282b501b2001407c82cb010201b404b80a501360252052c001009e178c03185990c3228242fb82b5000a023c2b981b100b61cd4217879b1f7d025e15a804f00c600042f1809705a20b2c07c808100da139415c856d0d02) (ReplayFast.packedGroup 6 0x1edc00b86d30a7e00ac1858afc805700542ef809b030214fc0088afd180a295c029875d02b203dc1c387d910623ca2011c39d00430054000854f004e1fbc354808b0b1245cc0148013120e0f0476f80210056016431080230386038c923402b802a022c2c4917301361edc00b92ef0da5008e1e087c30c4212ec0ec85bd0b9e0c7416a82bd0fd617c417d402181920bb200fc0c70ddd007607b861b0b7200c2000c0fb0fde037476a800100b10056001804280173a64229800b028a00a2005c09100a203aa004cfd503b603dc00040078266142a002c0430122022c05a80050d51000e00182ec800b012c005400381f2020400f800500b20024001805f00c2001c1cc86d300f23f54298801524f60cbc74a80a1118624d401c40158f0214c407a80210152026c7c389330071001e7ea8f03005e2a8404d87b7007224c447b88a7002a1cca002c081000a0dfc36983790012000c00380158a623c0c5484007803a000c0cd8081000a0de400a837f0da6002400f80591faa16642989183007a2bd42b58aeb01ee012c011893100ca001c170808d0869008e04d80ab00721bd4345800700150016004801f00b23f54040800309fe1b4c2988f03004649ec1ec88bf118624d4002803720b20082002c531003a016404085990bee026c8d980570572010405580390dea1a2c0038005141e03043d681b1035e021c04682cd0e6a016c02283530a2e0bfc306835c80472a845488f930671007e00480810006215c82186d300220dfc007c8570046207c2f28599001e301c015801f07020ea4368402b809a0eba007c8570046207c1ce85e50b3217dc0d78f0d18621d543b785248007000c0198058800700b4001806102d9000e004801d005a003c0158a730f9e025404d856b14d2165c34580f70096023c0058003007637cc1cc86511c8209dc0408227050a222c70c88bd096100ee3348049014e0a82007c0f9010200cc02c80091faa017401b85df0142013c007875d0ef22cbc2c280630a622bd493d8b59154200ec436406380ea0e140048fd5022e3dd457a81811f5e2a82007c08100ea0e1402e804f0012165c7ea802d0d163a7c57a800f022e1d0c2c2815927622cba007c05d00123f54040802d0d16165c74f8af5030600741d183a51542003c0088c05165e16141b680e3209e415430b8c82801f01740048fd50102013c016868b0b2e3a7c57a83a3074a2a840e68f9d0c5a01d41c280330142016400e861901c246cc0768f7701ae003a02ec04f006601640048597005a1a2c00e81c100ba026c2b5806307463e0407c8081070a01840338e9f15d63e4c07b819280cf1ddc1d18f81001246cc02b806b05ea2d343358f9280c700cc02c87b702da0e1403a809280bb07042988020809f00cc3998058809b1a4c17987730ede04e201dc88301de1f62016c03300b21ccc2988009006600740168fd5009a00e449d88c7009e0f641d18933112e24e442f803b01f2020403a90f904c609fc140812101c6092411180bf03b2069c1738057033a036a027c02d070a05b201dc0f90075013602c80a101360704010403b8b9a002400e802d006601647ea8081070a01d401d91b30fa602843358f93012500ee2e785cd0d8600e449d88c703b246d41ec403382220022016c0090222025400e8059013600e449888f7005629cc7c583d114c100ae7ea8009801200b40ab820700560bf4019804d1c8d00ce016820701ba13841a0400981f2020401582fd00121a2c13d82770066046c64e403381f20204004827704e209ec030868b005a055c2cf837f0da6066c1bc8015040e06242fe802b05fa06c404680870066032400884031e9a03c4483891311ee218408f80e305e20f5c01d87af234e06d43b9804f03d100ee3c2878f0f162bd400c87f28067167c0c485fd006615bc2bc878f0ae210f40018dd28067167c0c48d410f5e469c0858773087a0d0403180b8801300b40ab80f901020dfc369819b06f2005410381890bfa00ac17e803300de002401d8d4101e2244c4308fd9023d00ee17e85790f1e1e2c57a802101e6244c4868861126a047c01d80e30dea027c2658aea801301bc2cf82fd019203440088403064e3d340788913121a218449a811f0076036407186f50d864c7426681e906a216e42e681b500120d043cd87ea806700b40ab80f90102167c1bf86d303360de400a8207031217f401582fd037a1e640b5816f01e2241c486893500761bd401980c901a2046c025810903d20e0498e8072806702040708079020215e4025830107c60f741e983a315ea02b4575402d80560bf401480c901a2012c01680330312043484681f10b9e276a019c02b05fa00a4068802d0b3a032402585f9006606342a88fe719c61e3c1938e9f0cba15fa019c02b05fa00a4068802d0b3a03240258011006612b40ef83ae806700cc015808100ba00840158033010201744d482fd0052034401680c9009603cc48380652116020c28d802b05fa00a4064803300ba03cc4838065121a24d4068802d0b3a012c00883af0d160364361809b00b2019c26680e30ab22bd42b492d080cf13cc3d084b280cb1bd438e939715e901761bc80b2806700ac17e802901a200b42ce80c9009617e4017899501e6244c4638861006601bc256808d010e04d408f8081017e038c28b8b7b15223a541d18f9303b2)))) (q (q (ReplayFast.packedGroup 5 0xac04240219ed21a943c380190fe1006e00a80e301fa03143774009800a066c000820b0af61eea002c0150fde001400d80850dde00242b385790826403c4758883004200542f28413201e23ac75d8027103e0ba457e80230d861f9461c875d1dd21b4a011c0150826403c474893100da1344345804c8043005402c81070136177c3db8bc10fb1002600a801b0dde119c3f78085000a00042cb80090c2e207c02c81070136177c3db80530d16031c57e88e1016212041f6843c80131fbc002801b010a002400a85971cea410c02c809b16fe036c7394009801203e400a80010c1a006c37787ef010a00142fb8081004217243da85d1007e031c46b8859126202f40ed807500d20044090847f1cd1002600a859700361bbc000819b18c2020401087b5018e235c05e81db0012149c0a44021802a006c377802103b602947de80bc80430054000860d00361bbc3f78085000a066c0a480cb003200240638059126204643f4401b8002066c00d8021070e0524086802300570f9426640238002066c0a4810d0002066c0a4857b26e5008600d8001033600840a4810d078e4542010c01b000207f407f854f0996132426b81e90ace15ec2bc84130b7211942c585070d4a00142fb904300b24b9c00a85df0136162c0cd808100f601840708843013a0fbc4a58afc80371bd4002802120860bb4000819b0292043400d83e50061006e00a80010336052402c87b70136162c03b80e1041a3d4c35281830f0e1fc4081895f0eba21bc82681a100361b4a010c0150dea165c38d8715000a009c000819b0c2e0e1c07b84bf098205242c5801900462bf4296802111ae236447b8ebb212a263441b875d22061a92010c01515fa01dc0cd80211f7623cc47b909480471efc008829f0eea3012010c015004e2bf41f7853d01521ee434583510da500162679043002a01642ef809b000202240fe854f016a024402584cf0bee066c002892f00421b4c53f86a50f1e27e40c8915f0f42050422d40218bc201642a78027276201543bc8169180a0f7c01a86a513e6038c2954005802a01643db809b0002066c57e853f0da600143bb8020800b005405a8091004e00141d48307002a024404484cf08de04c40184005802a02d404884cf000a116c02380968043005404884cf0702001405783bd04ad00060108001003b00540448091016a165407f801c8003005400087ef00561a941d5802300b2026c2ef87b7217625744af88f711c6220c43787d9002a1d742ef809b004200042a7818100523c3c4f985af090a12041f68c0515fa161429c84490342044c0ed402b802a0084000854f004e1fbc01180590136) (ReplayFast.packedGroup 4 0x16400280010fde0054782839d0d52022c0098db31155002600a800500023c143e7809b0bbe1edc2a7800b003a0034014860b001e0e1c00487d90eba005c0088f3e802f005400280011e0a153c005801d0052003c07b8afd11561a9478790590b5e1122007c015000a002c00e800100523c142a787ef010a1bbc0298afd115602c435283ab020a076a006c0150002002c2cc8005003a3c142a787b70bbe026c30f917b15fa22ac352889912ba220c3ec875d0f563e0c9aa83271d31002e3e7800500023c143f78341002a1aa404580df17f2004c0c6878f001a002a000c0010d2100360688241019100160008691000a0804013800d0f86179442b9043103e1fa436980110fce15243b386050aca0204007827d035100360008691000a0fcc10080270bde16c402c8009002e00343524017802a016404d85df0f6e1f643ae8201011216640c680171f72440c36f86d30c2e03549608f96801b00542ef809b14fe27cc78790590736039407385af038a238445b810f01860032004c01500b21edc04d808900021a444a6895320b2031c49a86a50dde06341e0878f1f7202040ec803913c601841204005802a000434886a901e6241c12d801916aa007a000c015000200140cd815704161aa4045858922e6241c47b800911d2006c3f780210dea)) (q (ReplayFast.packedGroup 3 0x238c22183ed121a24d4000850b05ca002c21e83af019204bc0a183ca80170054000850b004e1a2c1d4838101760bdc37a8210800f002400080068013002c004800d8af20004285800d25c61bba006c6a9082615e400a80010a1603cc48388e925a642a2005c00101310026000850b1faa002400084e10a15002600a80090d520004285878b011600a497180cc8013005435480010a161e2c002805900121a442c492d10dea0092004c015000a016417286a901e6242447180010a161e2c045825b0052002497180c88013005404d80010a16114c20b86ef08860fb496883af0dea1a2c069400580023dfc28540018012) (q (ReplayFast.packedGroup 1 0x17ec354808b001a001c00280590f16003c00589191b8a2bf4348818913f1003e00a80070002142c3c586ef0d524b4c14c400b802a026c37786a91212) (ReplayFast.packedGroup 0 0xc000850b1faa005400480010a16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31777 : (runProg 6 (evenMask 217) (s31777,get4 s31777 0) p31777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h88 h92 h93 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3246,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,Z4456,Z821,Z821⟩,⟨Z1772,(R Z6312 u92 92),Z1772,Z1772⟩,⟨(R Z2456 u64 64),(R Z7482 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z172,Z3488,Z172,Z172⟩,⟨(R Z1015 u24 24),(R Z4961 u22 22),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1964,(R Z6764 u16 16),Z1964,Z1964⟩,(R u113 Z2613 113)⟩,⟨⟨(R u87 Z340 87),Z3722,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 Z1246 88),(R (R Z5153 u14 14) u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2080,Z6953,Z2080,Z2080⟩,Z2815⟩,⟨⟨(R u43 Z519 43),Z4044,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,(R Z5989 u92 92),Z1425,Z1425⟩,⟨(R u43 Z2243 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3303 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z6438,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2490 49),Z7557,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z193,Z3524,Z193,Z193⟩,⟨(R u87 Z1072 87),(R (R Z5072 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1991,Z6790,Z1991,Z1991⟩,(R u124 Z2671 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3800,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1304,(R (R Z5173 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2096,(R Z7063 u16 16),Z2096,Z2096⟩,Z2840⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4131 u14 14) u22 22) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),Z6050,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u45 Z2299 45),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R (R Z4759 u14 14) u78 78),Z931,Z931⟩,⟨Z1867,Z6634,Z1867,Z1867⟩,⟨(R u113 Z2517 113),(R Z7755 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z251,Z3616,Z251,Z251⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2032,(R Z6843 u92 92),Z2032,Z2032⟩,Z2731⟩,⟨⟨(R u88 Z396 88),Z3843,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨Z2195,(R Z7177 u16 16),Z2195,Z2195⟩,(R u88 Z2879 88)⟩,⟨⟨(R Z617 u92 92),(R (R Z4164 u14 14) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z6174,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u109 Z2319 109),(R Z7388 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z981 87),(R (R Z4909 u14 14) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1888,(R Z6710 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2550 113),(R Z7816 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3671,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1192 87),(R (R Z5125 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2058,Z6874,Z2058,Z2058⟩,Z2776⟩,⟨⟨(R Z484 u14 14),Z3884,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1383,(R Z5497 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R Z7255 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2968 u60 60)⟩,⟨⟨Z752,Z4232,Z752,Z752⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z6266 u16 16),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u109 Z2356 109),(R Z7445 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3262,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z825 u78 78),Z4484,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1778,(R Z6346 u64 64),Z1778,Z1778⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7523 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3495,Z178,Z178⟩,⟨Z1025,Z5046,Z1025,Z1025⟩,⟨Z1970,(R Z6771 u16 16),Z1970,Z1970⟩,Z2626⟩,⟨⟨Z344,Z3759,Z344,Z344⟩,⟨(R Z1276 u29 29),(R (R Z5158 u14 14) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2084,(R Z6997 u92 92),Z2084,Z2084⟩,(R u87 Z2820 87)⟩,⟨⟨(R u107 Z545 107),Z4060,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1504 93),Z6000,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2249 43),(R Z7317 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3308 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u22 22),Z4680,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1849,(R Z6552 u92 92),Z1849,Z1849⟩,⟨(R u49 Z2496 49),(R Z7622 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3557,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z5078 u14 14) u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1995,Z6801,Z1995,Z1995⟩,Z2677⟩,⟨⟨Z383,Z3816,Z383,Z383⟩,⟨(R u30 Z1312 30),(R (R Z5178 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2100,(R (R Z7067 u16 16) u64 64),Z2100,Z2100⟩,Z2852⟩,⟨⟨(R Z591 u16 16),(R (R Z4142 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1582,Z6078,Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R Z7374 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z3099 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4763 u14 14) u78 78),Z936,Z936⟩,⟨Z1874,(R Z6650 u64 64),Z1874,Z1874⟩,⟨Z2522,(R (R Z7762 u64 64) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3620,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2046,(R (R Z6847 u64 64) u92 92),Z2046,Z2046⟩,Z2748⟩,⟨⟨Z401,Z3866,Z401,Z401⟩,⟨(R (R Z1354 u92 92) u94 94),Z5353,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2202,(R Z7184 u16 16),Z2202,Z2202⟩,(R u88 Z2884 88)⟩,⟨⟨(R u109 Z657 109),(R (R Z4172 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6226,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 Z2323 109),(R Z7393 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R (R Z4914 u14 14) u78 78),Z991,Z991⟩,⟨(R u109 Z1918 109),(R Z6730 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2554 113),(R Z7831 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3680,Z309,Z309⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5130 u14 14) u78 78),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2062,(R Z6882 u64 64),Z2062,Z2062⟩,Z2780⟩,⟨⟨Z495,Z3976,Z495,Z495⟩,⟨(R Z1407 u92 92),Z5630,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2229 107),(R Z7282 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2975 124)⟩,⟨⟨Z758,Z4252,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6274 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),(R Z7450 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z829 u78 78),Z4572,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,⟨Z2478,(R (R Z7530 u64 64) u92 92),Z2478,Z2478⟩⟩,⟨⟨Z185,Z3501,Z185,Z185⟩,⟨(R u88 Z1034 88),(R (R Z5061 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1981,(R Z6775 u16 16),Z1981,Z1981⟩,(R Z2650 u60 60)⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨Z1283,(R (R Z5163 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2088,(R Z7030 u64 64),Z2088,Z2088⟩,Z2827⟩,⟨⟨(R u107 Z554 107),Z4108,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u93 Z1515 93) u94 94),Z6008,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7331 u16 16) u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z4732,Z921,Z921⟩,⟨Z1856,(R (R Z6566 u64 64) u92 92),Z1856,Z1856⟩,⟨(R u113 Z2507 113),(R Z7726 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3578,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R (R Z5082 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2009,(R Z6808 u92 92),Z2009,Z2009⟩,(R u49 Z2694 49)⟩,⟨⟨(R u88 Z387 88),Z3826,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u30 Z1318 30),(R (R Z5183 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7131 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z602,(R (R Z4150 u14 14) u78 78),Z602,Z602⟩,⟨(R u93 Z1601 93),(R Z6106 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2311 45),(R Z7379 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z4787,Z960,Z960⟩,⟨Z1878,(R Z6669 u64 64),Z1878,Z1878⟩,⟨(R u49 Z2526 49),(R (R Z7768 u64 64) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5115 u14 14) u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2050,Z6863,Z2050,Z2050⟩,Z2764⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z5441 u22 22),Z1360,Z1360⟩,⟨Z2206,(R Z7192 u92 92),Z2206,Z2206⟩,(R u49 Z2898 49)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4182 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1617,(R Z6238 u16 16),Z1617,Z1617⟩,⟨(R u109 Z2327 109),(R Z7401 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u30 Z3165 30)⟩⟩,⟨⟨⟨Z153,Z3436,Z153,Z153⟩,⟨Z998,(R (R Z4919 u14 14) u78 78),Z998,Z998⟩,⟨(R u109 Z1931 109),Z6742,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2558 113),Z7837,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3688,Z328,Z328⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z5134 u14 14) u78 78),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2066,Z6898,Z2066,Z2066⟩,Z2784⟩,⟨⟨Z505,Z3988,Z505,Z505⟩,⟨(R Z1411 u92 92),Z5791,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2234 107),(R Z7293 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z2984 124)⟩,⟨⟨Z775,(R Z4324 u22 22),Z775,Z775⟩,⟨Z1745,(R Z6282 u16 16),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7474,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3297 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6410 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2482,Z7553,Z2482,Z2482⟩⟩,⟨⟨Z189,Z3517,Z189,Z189⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5066 u14 14) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1986,Z6779,Z1986,Z1986⟩,(R u124 Z2663 124)⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨Z1290,(R (R Z5167 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2092,(R (R Z7058 u16 16) u92 92),Z2092,Z2092⟩,(R u87 Z2831 87)⟩,⟨⟨Z559,(R (R Z4126 u14 14) u78 78),Z559,Z559⟩,⟨(R u30 Z1532 30),(R Z6028 u64 64),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2275 107),(R (R Z7356 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R (R Z4753 u14 14) u22 22) u78 78),Z926,Z926⟩,⟨Z1862,Z6612,Z1862,Z1862⟩,⟨(R u113 Z2512 113),(R (R Z7747 u64 64) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1137 88),(R (R Z5087 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2020,(R Z6829 u92 92),Z2020,Z2020⟩,(R u113 Z2714 113)⟩,⟨⟨(R u88 Z391 88),Z3831,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1322,(R (R Z5189 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2175,Z7160,Z2175,Z2175⟩,(R u88 Z2873 88)⟩,⟨⟨Z613,(R (R Z4156 u14 14) u78 78),Z613,Z613⟩,⟨Z1605,(R Z6132 u92 92),Z1605,Z1605⟩,⟨(R u109 Z2315 109),(R Z7384 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,(R (R Z4904 u14 14) u78 78),Z970,Z970⟩,⟨Z1884,(R Z6698 u64 64),Z1884,Z1884⟩,⟨(R u49 Z2530 49),Z7805,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3653,Z292,Z292⟩,⟨(R u87 Z1188 87),(R (R Z5120 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2054,Z6870,Z2054,Z2054⟩,Z2771⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1365,(R Z5480 u22 22),Z1365,Z1365⟩,⟨(R u43 Z2221 43),(R Z7201 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z748 u16 16),(R (R Z4188 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6254 u16 16) u92 92),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R Z7410 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z160,Z3463,Z160,Z160⟩,⟨Z1005,Z4946,Z1005,Z1005⟩,⟨Z1956,(R Z6754 u92 92),Z1956,Z1956⟩,⟨(R u113 Z2602 113),(R Z7845 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3712,Z333,Z333⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R Z5149 u14 14) u78 78),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2076,(R Z6927 u16 16),Z2076,Z2076⟩,Z2792⟩,⟨⟨Z509,Z4016,Z509,Z509⟩,⟨Z1418,(R Z5968 u16 16),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R Z7302 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2988 124)⟩,⟨⟨Z810,(R Z4352 u22 22),Z810,Z810⟩,⟨Z1768,(R (R Z6290 u16 16) u64 64),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7478 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z822,Z4468,Z822,Z822⟩,⟨Z1773,Z6320,Z1773,Z1773⟩,⟨(R Z2457 u16 16),Z7483,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z174,Z3489,Z174,Z174⟩,⟨(R u88 Z1016 88),Z4992,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1966,(R Z6765 u16 16),Z1966,Z1966⟩,(R u113 Z2614 113)⟩,⟨⟨Z341,Z3738,Z341,Z341⟩,⟨(R u88 Z1253 88),(R (R Z5155 u14 14) u78 78),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2081,Z6965,Z2081,Z2081⟩,(R u87 Z2817 87)⟩,⟨⟨(R u43 Z522 43),Z4048,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1427,(R Z5990 u92 92),Z1427,Z1427⟩,⟨(R u43 Z2244 43),(R (R Z7310 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3304,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z4636,Z883,Z883⟩,⟨Z1833,Z6442,Z1833,Z1833⟩,⟨(R u49 Z2491 49),Z7558,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3525,Z194,Z194⟩,⟨(R u93 Z1076 93),(R (R (R Z5073 u14 14) u22 22) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1992,(R Z6792 u64 64),Z1992,Z1992⟩,(R u124 Z2672 124)⟩,⟨⟨Z380,Z3810,Z380,Z380⟩,⟨Z1307,(R (R Z5174 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2097,(R Z7064 u16 16),Z2097,Z2097⟩,Z2841⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4132 u14 14) u22 22) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R Z6064 u92 92),Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z7371 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R Z4760 u14 14) u78 78),Z932,Z932⟩,⟨Z1869,Z6638,Z1869,Z1869⟩,⟨(R u113 Z2518 113),(R Z7756 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z260,Z3617,Z260,Z260⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2038,(R Z6844 u92 92),Z2038,Z2038⟩,Z2734⟩,⟨⟨Z397,Z3847,Z397,Z397⟩,⟨Z1342,Z5257,Z1342,Z1342⟩,⟨Z2196,(R (R Z7178 u16 16) u92 92),Z2196,Z2196⟩,Z2880⟩,⟨⟨Z618,(R (R Z4166 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1610 93),Z6182,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2320 109),(R Z7389 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,(R (R Z4911 u14 14) u78 78),Z982,Z982⟩,⟨Z1889,(R Z6721 u92 92),Z1889,Z1889⟩,⟨(R u113 Z2551 113),Z7819,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3672,Z300,Z300⟩,⟨(R u87 Z1193 87),(R (R Z5126 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2059,Z6875,Z2059,Z2059⟩,Z2777⟩,⟨⟨(R Z485 u14 14),Z3885,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1385,Z5609,Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R (R Z7256 u64 64) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z753,Z4240,Z753,Z753⟩,⟨Z1678,(R Z6268 u16 16),Z1678,Z1678⟩,⟨(R u109 Z2357 109),(R Z7447 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z826 u78 78),Z4508,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1779,(R Z6348 u64 64),Z1779,Z1779⟩,⟨Z2475,(R Z7525 u92 92),Z2475,Z2475⟩⟩,⟨⟨Z181,Z3496,Z181,Z181⟩,⟨(R u88 Z1027 88),(R (R Z5057 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1973,(R Z6772 u16 16),Z1973,Z1973⟩,Z2628⟩,⟨⟨(R u87 Z345 87),Z3760,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1278,(R (R Z5159 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2085,Z7010,Z2085,Z2085⟩,Z2821⟩,⟨⟨(R u107 Z547 107),Z4076,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1509 93),Z6005,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2251 43),(R (R Z7319 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3309 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z4692,Z907,Z907⟩,⟨Z1850,(R Z6554 u92 92),Z1850,Z1850⟩,⟨(R u49 Z2499 49),(R Z7629 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3559,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1122 88),(R (R Z5079 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1996,Z6802,Z1996,Z1996⟩,Z2681⟩,⟨⟨Z384,Z3817,Z384,Z384⟩,⟨(R u30 Z1313 30),(R (R Z5179 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2101,Z7076,Z2101,Z2101⟩,(R Z2861 u64 64)⟩,⟨⟨Z592,(R (R Z4143 u14 14) u78 78),Z592,Z592⟩,⟨Z1591,Z6086,Z1591,Z1591⟩,⟨(R u45 Z2308 45),(R (R Z7376 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z957 u23 23),(R (R Z4764 u14 14) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1875,Z6654,Z1875,Z1875⟩,⟨(R u49 Z2523 49),(R Z7764 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3632,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R (R Z5098 u14 14) u22 22) u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2047,Z6857,Z2047,Z2047⟩,(R Z2757 u22 22)⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5356,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2203,(R Z7185 u16 16),Z2203,Z2203⟩,(R u88 Z2885 88)⟩,⟨⟨(R u109 Z659 109),(R (R Z4174 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1614 93),(R Z6230 u64 64),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2324 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R (R Z4915 u14 14) u78 78),Z992,Z992⟩,⟨(R u109 Z1924 109),(R Z6732 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2555 113),Z7833,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z318,Z3682,Z318,Z318⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5131 u14 14) u78 78),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2063,(R Z6883 u64 64),Z2063,Z2063⟩,Z2781⟩,⟨⟨Z499,(R (R Z3978 u14 14) u78 78),Z499,Z499⟩,⟨(R Z1408 u92 92),Z5685,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2230 107),Z7285,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2976 124)⟩,⟨⟨Z772,Z4280,Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6276 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),(R Z7451 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4576,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z6398 u64 64),Z1784,Z1784⟩,⟨Z2479,Z7542,Z2479,Z2479⟩⟩,⟨⟨Z186,Z3503,Z186,Z186⟩,⟨Z1042,(R (R Z5063 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1982,(R Z6776 u16 16),Z1982,Z1982⟩,(R Z2652 u60 60)⟩,⟨⟨Z354,Z3764,Z354,Z354⟩,⟨Z1284,(R (R Z5164 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2089,(R Z7037 u16 16),Z2089,Z2089⟩,(R u87 Z2828 87)⟩,⟨⟨(R u107 Z556 107),Z4116,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u93 Z1516 93) u94 94),Z6012,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7343 u16 16) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R Z4733 u14 14) u78 78),Z922,Z922⟩,⟨Z1858,(R (R Z6568 u64 64) u92 92),Z1858,Z1858⟩,⟨(R u113 Z2509 113),(R Z7732 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3598,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R (R Z5083 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2015,Z6811,Z2015,Z2015⟩,(R u113 Z2708 113)⟩,⟨⟨Z388,Z3828,Z388,Z388⟩,⟨(R u30 Z1319 30),(R (R Z5185 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7146,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2867⟩,⟨⟨Z606,(R (R Z4151 u14 14) u78 78),Z606,Z606⟩,⟨(R u93 Z1602 93),(R Z6108 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2312 45),(R Z7380 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u23 23),(R Z4812 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1879,(R Z6670 u64 64),Z1879,Z1879⟩,⟨(R u49 Z2527 49),(R Z7802 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3639,Z283,Z283⟩,⟨(R u87 Z1185 87),(R (R Z5117 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2051,Z6865,Z2051,Z2051⟩,Z2768⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R Z5444 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2212 43),Z7196,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z724,(R (R Z4183 u14 14) u78 78),Z724,Z724⟩,⟨(R u87 Z1618 87),(R Z6240 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2328 109),Z7405,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨Z157,Z3437,Z157,Z157⟩,⟨Z999,(R (R Z4920 u14 14) u78 78),Z999,Z999⟩,⟨Z1939,Z6745,Z1939,Z1939⟩,⟨Z2575,(R Z7839 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z329 87),Z3707,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5136 u14 14) u78 78),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2067,Z6911,Z2067,Z2067⟩,Z2786⟩,⟨⟨(R Z506 u78 78),(R Z3992 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1414,Z5792,Z1414,Z1414⟩,⟨(R u107 Z2235 107),(R Z7296 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z2985 124)⟩,⟨⟨Z776,(R Z4336 u22 22),Z776,Z776⟩,⟨Z1754,(R Z6284 u16 16),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7475,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z6422,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,Z7554,Z2483,Z2483⟩⟩,⟨⟨Z190,Z3519,Z190,Z190⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5068 u14 14) u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1987,(R Z6783 u92 92),Z1987,Z1987⟩,(R u124 Z2668 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3793,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R (R Z5168 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2093,(R Z7060 u16 16),Z2093,Z2093⟩,(R u87 Z2832 87)⟩,⟨⟨Z565,(R (R Z4128 u14 14) u78 78),Z565,Z565⟩,⟨(R u30 (R (R (R Z1540 u14 14) u22 22) u29 29) 30),Z6034,(R u30 (R (R (R Z1540 u14 14) u22 22) u29 29) 30),(R u30 (R (R (R Z1540 u14 14) u22 22) u29 29) 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7357 u16 16) u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z4755 u14 14) u78 78),Z927,Z927⟩,⟨Z1863,Z6624,Z1863,Z1863⟩,⟨(R u113 Z2513 113),(R Z7748 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1140,Z1140⟩,⟨Z2021,Z6833,Z2021,Z2021⟩,(R u113 Z2718 113)⟩,⟨⟨(R u88 Z393 88),Z3832,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u30 Z1324 30),(R (R Z5192 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2176,(R Z7162 u64 64),Z2176,Z2176⟩,Z2874⟩,⟨⟨(R Z614 u92 92),(R (R Z4158 u14 14) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u87 Z1606 87),Z6140,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2316 109),(R Z7385 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3394,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,(R (R Z4905 u14 14) u78 78),Z971,Z971⟩,⟨Z1885,(R Z6705 u64 64),Z1885,Z1885⟩,⟨(R u49 Z2531 49),(R Z7807 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3654,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z5121 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2055,Z6871,Z2055,Z2055⟩,Z2772⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,⟨Z1368,(R Z5487 u22 22),Z1368,Z1368⟩,⟨(R u43 Z2222 43),(R Z7238 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2942⟩,⟨⟨(R Z749 u16 16),(R Z4196 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1659 88),(R (R Z6256 u16 16) u92 92),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u45 Z2334 45),(R Z7434 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3185⟩⟩,⟨⟨⟨Z161,Z3464,Z161,Z161⟩,⟨Z1009,Z4950,Z1009,Z1009⟩,⟨Z1959,Z6758,Z1959,Z1959⟩,⟨(R u113 Z2603 113),(R Z7848 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3713,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5150 u14 14) u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2077,(R Z6929 u16 16),Z2077,Z2077⟩,Z2795⟩,⟨⟨(R Z510 u78 78),Z4020,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,Z5972,Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R Z7303 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2989⟩,⟨⟨Z811,(R Z4356 u22 22),Z811,Z811⟩,⟨Z1769,(R (R Z6292 u16 16) u64 64),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7479,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z823,Z4476,Z823,Z823⟩,⟨Z1774,Z6332,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z7484,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3491,Z175,Z175⟩,⟨(R u88 Z1021 88),Z5036,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1967,(R Z6766 u16 16),Z1967,Z1967⟩,(R u113 Z2616 113)⟩,⟨⟨(R u87 Z342 87),Z3756,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1254,(R (R Z5156 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2082,(R Z6994 u92 92),Z2082,Z2082⟩,Z2818⟩,⟨⟨(R u43 Z531 43),(R (R Z4050 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,(R Z5991 u92 92),Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z7314 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z4644,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1837,(R Z6540 u92 92),Z1837,Z1837⟩,⟨(R u49 Z2492 49),(R Z7563 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3553,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z5075 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1993,(R Z6796 u92 92),Z1993,Z1993⟩,Z2673⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨(R u30 Z1308 30),(R (R Z5176 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2098,(R Z7065 u16 16),Z2098,Z2098⟩,Z2843⟩,⟨⟨Z589,(R (R Z4138 u14 14) u78 78),Z589,Z589⟩,⟨Z1578,Z6072,Z1578,Z1578⟩,⟨(R u45 Z2301 45),(R Z7372 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z4761 u14 14) u78 78),Z933,Z933⟩,⟨Z1870,Z6642,Z1870,Z1870⟩,⟨(R u113 Z2520 113),(R Z7757 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3618,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2043,(R Z6845 u92 92),Z2043,Z2043⟩,Z2736⟩,⟨⟨(R u88 Z398 88),Z3854,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1343,(R Z5317 u22 22),Z1343,Z1343⟩,⟨Z2197,(R Z7181 u16 16),Z2197,Z2197⟩,(R u88 Z2881 88)⟩,⟨⟨(R u45 Z631 45),(R (R Z4168 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1611 93),(R Z6194 u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2321 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R (R Z4912 u14 14) u78 78),Z986,Z986⟩,⟨Z1890,Z6723,Z1890,Z1890⟩,⟨(R u113 Z2552 113),(R Z7822 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3675,Z302,Z302⟩,⟨(R u87 Z1194 87),(R (R Z5128 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2060,(R Z6877 u64 64),Z2060,Z2060⟩,Z2778⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,⟨Z1400,Z5611,Z1400,Z1400⟩,⟨(R u107 Z2227 107),(R Z7271 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z755,Z4246,Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6270 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),(R Z7448 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3291 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z827 u78 78),Z4512,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1780,Z6350,Z1780,Z1780⟩,⟨Z2476,(R Z7526 u92 92),Z2476,Z2476⟩⟩,⟨⟨Z182,Z3498,Z182,Z182⟩,⟨(R u88 Z1028 88),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1975,(R Z6773 u16 16),Z1975,Z1975⟩,Z2641⟩,⟨⟨(R u87 Z346 87),Z3761,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1279 u29 29),(R (R Z5160 u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2086,Z7024,Z2086,Z2086⟩,(R u87 Z2822 87)⟩,⟨⟨(R u107 Z548 107),Z4088,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u93 Z1513 93) u94 94),Z6006,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u107 Z2269 107),(R Z7326 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨Z35,Z3310,Z35,Z35⟩,⟨(R Z908 u22 22),Z4716,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1851,(R Z6562 u92 92),Z1851,Z1851⟩,⟨(R u49 Z2505 49),(R Z7695 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3572,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1124 88),(R (R Z5080 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2003,Z6803,Z2003,Z2003⟩,(R u49 Z2682 49)⟩,⟨⟨(R u88 Z385 88),Z3818,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 Z1314 30),(R (R Z5181 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7089,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z593,(R (R Z4144 u14 14) u78 78),Z593,Z593⟩,⟨(R u93 Z1599 93),Z6094,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2309 45),(R Z7377 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u23 23),(R (R Z4766 u14 14) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1876,Z6656,Z1876,Z1876⟩,⟨(R u49 Z2524 49),(R (R Z7765 u64 64) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3633,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2048,Z6859,Z2048,Z2048⟩,(R Z2759 u22 22)⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5433 u22 22),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2204,(R (R Z7187 u16 16) u64 64),Z2204,Z2204⟩,(R u88 Z2886 88)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4176 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u87 Z1615 87),(R Z6234 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2325 109),(R (R Z7396 u16 16) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨Z139,Z3433,Z139,Z139⟩,⟨Z993,(R (R Z4916 u14 14) u78 78),Z993,Z993⟩,⟨(R u109 Z1925 109),(R Z6738 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2556 113),Z7835,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3683,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5132 u14 14) u78 78),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2064,Z6888,Z2064,Z2064⟩,Z2782⟩,⟨⟨Z500,(R (R Z3980 u14 14) u78 78),Z500,Z500⟩,⟨(R Z1409 u92 92),Z5692,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2232 107),(R Z7286 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨Z773,Z4300,Z773,Z773⟩,⟨Z1731,(R Z6278 u16 16),Z1731,Z1731⟩,⟨(R Z2381 u78 78),(R (R Z7452 u64 64) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3295 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6400 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2480,(R Z7551 u64 64),Z2480,Z2480⟩⟩,⟨⟨Z187,Z3505,Z187,Z187⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5064 u14 14) u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1984,(R Z6777 u16 16),Z1984,Z1984⟩,(R u124 Z2659 124)⟩,⟨⟨Z357,Z3765,Z357,Z357⟩,⟨(R u93 Z1286 93),(R (R Z5165 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2090,Z7047,Z2090,Z2090⟩,(R u87 Z2829 87)⟩,⟨⟨(R u107 Z557 107),(R (R Z4122 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u93 Z1517 93) u94 94),Z6018,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u107 Z2273 107),(R Z7351 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,(R (R Z4751 u14 14) u78 78),Z923,Z923⟩,⟨Z1859,Z6606,Z1859,Z1859⟩,⟨(R u113 Z2510 113),(R Z7742 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3599,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1133 88),(R (R Z5084 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2017,Z6812,Z2017,Z2017⟩,(R u113 Z2712 113)⟩,⟨⟨(R u88 Z389 88),Z3829,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u30 Z1320 30),(R (R Z5186 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7151 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2868⟩,⟨⟨Z609,(R (R Z4152 u14 14) u78 78),Z609,Z609⟩,⟨(R u87 Z1603 87),Z6112,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2313 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3105⟩⟩,⟨⟨⟨Z87,Z3384,Z87,Z87⟩,⟨(R u87 Z967 87),Z4845,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1880,(R Z6688 u64 64),Z1880,Z1880⟩,⟨(R u49 Z2528 49),Z7803,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3641,Z286,Z286⟩,⟨(R u87 Z1186 87),(R (R Z5118 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2052,(R Z6868 u64 64),Z2052,Z2052⟩,Z2769⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,(R Z5446 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2213 43),Z7197,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2916⟩,⟨⟨(R Z746 u16 16),(R (R Z4184 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R Z6242 u16 16),Z1625,Z1625⟩,⟨(R u45 Z2330 45),Z7406,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨Z158,Z3439,Z158,Z158⟩,⟨Z1003,Z4940,Z1003,Z1003⟩,⟨Z1943,(R Z6747 u64 64),Z1943,Z1943⟩,⟨(R u49 Z2579 49),(R Z7841 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3708,Z330,Z330⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5137 u14 14) u78 78),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2068,(R Z6924 u16 16),Z2068,Z2068⟩,Z2787⟩,⟨⟨(R Z507 u78 78),Z4000,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1415,Z5960,Z1415,Z1415⟩,⟨(R u107 Z2236 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z2986 124)⟩,⟨⟨Z808,(R Z4338 u22 22),Z808,Z808⟩,⟨Z1755,(R Z6286 u16 16),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7476,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3301 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4608,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z6430,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2484,Z7555,Z2484,Z2484⟩⟩,⟨⟨Z191,Z3521,Z191,Z191⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5069 u14 14) u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1988,Z6787,Z1988,Z1988⟩,(R u124 Z2669 124)⟩,⟨⟨(R Z375 u16 16),Z3794,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1293 93),(R (R Z5170 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2094,(R Z7061 u16 16),Z2094,Z2094⟩,(R u87 Z2833 87)⟩,⟨⟨Z579,(R (R (R Z4129 u14 14) u22 22) u78 78),Z579,Z579⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),(R Z6038 u16 16),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u107 Z2277 107),(R (R Z7358 u16 16) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R (R Z4756 u14 14) u78 78),Z928,Z928⟩,⟨Z1864,(R Z6628 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2515 113),(R Z7750 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3613,Z244,Z244⟩,⟨(R Z1146 u94 94),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2022,(R Z6841 u92 92),Z2022,Z2022⟩,(R u113 Z2719 113)⟩,⟨⟨Z394,Z3835,Z394,Z394⟩,⟨(R u30 Z1325 30),(R Z5209 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2177,(R Z7169 u64 64),Z2177,Z2177⟩,(R u88 Z2875 88)⟩,⟨⟨(R Z615 u92 92),(R (R Z4160 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u87 Z1607 87),(R Z6168 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2317 109),(R Z7386 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z979 87),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1886,(R Z6706 u64 64),Z1886,Z1886⟩,⟨(R u49 Z2532 49),(R Z7811 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3656,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1190 87),(R (R Z5122 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2056,Z6872,Z2056,Z2056⟩,Z2774⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1369,(R Z5493 u22 22),Z1369,Z1369⟩,⟨(R u43 Z2223 43),(R Z7247 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2946⟩,⟨⟨Z750,Z4220,Z750,Z750⟩,⟨(R u88 Z1660 88),(R Z6262 u16 16),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 Z2335 45),Z7442,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3195⟩⟩,⟨⟨⟨Z164,Z3465,Z164,Z164⟩,⟨(R Z1010 u24 24),(R Z4956 u22 22),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1960,Z6759,Z1960,Z1960⟩,⟨(R u113 Z2604 113),(R Z7850 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z3716,Z335,Z335⟩,⟨(R u88 Z1240 88),(R (R Z5151 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2078,(R (R Z6931 u16 16) u64 64),Z2078,Z2078⟩,Z2804⟩,⟨⟨(R Z511 u78 78),Z4032,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,Z5976,Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R Z7304 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2990⟩,⟨⟨Z812,(R Z4364 u22 22),Z812,Z812⟩,⟨Z1770,Z6296,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7480,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3261,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z824 u78 78),Z4480,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1775,Z6338,Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7488 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3493,Z176,Z176⟩,⟨(R u88 Z1022 88),Z5043,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1969,(R (R Z6769 u16 16) u92 92),Z1969,Z1969⟩,(R u113 Z2617 113)⟩,⟨⟨(R u87 Z343 87),Z3758,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1275 u29 29),(R (R Z5157 u14 14) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2083,(R Z6995 u92 92),Z2083,Z2083⟩,Z2819⟩,⟨⟨(R u107 Z542 107),(R (R Z4052 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1503 93),(R Z5992 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2247 43),(R Z7315 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3307 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z905 u22 22),Z4648,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1840,(R Z6546 u92 92),Z1840,Z1840⟩,⟨(R u49 Z2495 49),(R Z7617 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3555,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5076 u14 14) u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1994,Z6800,Z1994,Z1994⟩,(R u124 Z2674 124)⟩,⟨⟨(R u88 Z382 88),Z3813,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1309,(R (R Z5177 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2099,(R Z7066 u16 16),Z2099,Z2099⟩,Z2846⟩,⟨⟨(R Z590 u16 16),(R (R Z4140 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1579,Z6074,Z1579,Z1579⟩,⟨(R u45 Z2306 45),(R Z7373 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R (R Z4762 u14 14) u78 78),Z934,Z934⟩,⟨Z1873,Z6646,Z1873,Z1873⟩,⟨(R u113 Z2521 113),(R (R Z7758 u64 64) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3619,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2044,(R Z6846 u92 92),Z2044,Z2044⟩,Z2745⟩,⟨⟨(R u88 Z399 88),Z3861,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1353,(R Z5319 u22 22),Z1353,Z1353⟩,⟨Z2201,(R Z7182 u16 16),Z2201,Z2201⟩,(R u88 Z2882 88)⟩,⟨⟨(R u45 Z633 45),(R (R Z4170 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6218,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 Z2322 109),(R Z7392 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z4913 u14 14) u78 78),Z989,Z989⟩,⟨(R u45 Z1892 45),Z6725,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2553 113),(R Z7829 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z3679,Z305,Z305⟩,⟨(R u87 Z1200 87),(R (R Z5129 u14 14) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2061,(R Z6880 u64 64),Z2061,Z2061⟩,Z2779⟩,⟨⟨Z489,Z3966,Z489,Z489⟩,⟨Z1401,Z5615,Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z7278,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z2973 124)⟩,⟨⟨Z756,Z4248,Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6272 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),(R Z7449 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,Z4560,Z828,Z828⟩,⟨Z1781,(R Z6364 u92 92),Z1781,Z1781⟩,⟨Z2477,(R Z7528 u92 92),Z2477,Z2477⟩⟩,⟨⟨Z184,Z3500,Z184,Z184⟩,⟨Z1031,(R (R Z5060 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1976,(R Z6774 u16 16),Z1976,Z1976⟩,Z2647⟩,⟨⟨Z348,Z3762,Z348,Z348⟩,⟨(R u93 Z1281 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2087,(R Z7026 u64 64),Z2087,Z2087⟩,(R u87 Z2823 87)⟩,⟨⟨(R u107 Z551 107),Z4092,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u93 Z1514 93) u94 94),Z6007,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u107 Z2270 107),(R Z7327 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z4720,Z920,Z920⟩,⟨Z1853,(R Z6564 u92 92),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R Z7722 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1125 88),(R (R Z5081 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2006,(R Z6805 u64 64),Z2006,Z2006⟩,(R u49 Z2688 49)⟩,⟨⟨Z386,Z3823,Z386,Z386⟩,⟨Z1316,(R (R Z5182 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7101,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z596,(R (R Z4149 u14 14) u78 78),Z596,Z596⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6098 u64 64),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2310 45),(R Z7378 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R (R Z4767 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1877,Z6658,Z1877,Z1877⟩,⟨(R u49 Z2525 49),(R (R Z7767 u64 64) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2049,(R Z6862 u64 64),Z2049,Z2049⟩,Z2762⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5435 u22 22),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2205,Z7191,Z2205,Z2205⟩,Z2887⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4181 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u87 Z1616 87),(R Z6236 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2326 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨Z997,(R (R Z4917 u14 14) u78 78),Z997,Z997⟩,⟨(R u109 Z1930 109),Z6740,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2557 113),(R Z7836 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3684,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5133 u14 14) u78 78),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2065,Z6893,Z2065,Z2065⟩,Z2783⟩,⟨⟨Z501,Z3984,Z501,Z501⟩,⟨(R Z1410 u92 92),Z5789,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2233 107),(R Z7292 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z2983 124)⟩,⟨⟨Z774,Z4308,Z774,Z774⟩,⟨Z1742,(R Z6280 u16 16),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7464,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3296 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1802 43),Z6406,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2481,Z7552,Z2481,Z2481⟩⟩,⟨⟨Z188,Z3510,Z188,Z188⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5065 u14 14) u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1985,(R (R Z6778 u16 16) u64 64),Z1985,Z1985⟩,(R u124 Z2662 124)⟩,⟨⟨Z360,Z3767,Z360,Z360⟩,⟨(R u93 Z1287 93),(R (R Z5166 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2091,(R Z7054 u16 16),Z2091,Z2091⟩,Z2830⟩,⟨⟨(R u107 Z558 107),(R (R Z4124 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1518 93),(R Z6026 u64 64),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7354 u16 16) u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R (R Z4752 u14 14) u78 78),Z924,Z924⟩,⟨Z1860,Z6608,Z1860,Z1860⟩,⟨(R u113 Z2511 113),(R Z7743 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3601,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1134 88),(R (R Z5086 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2018,(R Z6817 u64 64),Z2018,Z2018⟩,(R u113 Z2713 113)⟩,⟨⟨Z390,Z3830,Z390,Z390⟩,⟨Z1321,(R (R Z5188 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2155,Z7159,Z2155,Z2155⟩,Z2872⟩,⟨⟨(R Z612 u92 92),(R (R Z4154 u14 14) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1604,Z6118,Z1604,Z1604⟩,⟨(R u109 Z2314 109),(R Z7383 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨(R u87 Z968 87),Z4848,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1882,Z6694,Z1882,Z1882⟩,⟨(R u49 Z2529 49),Z7804,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3652,Z289,Z289⟩,⟨(R u87 Z1187 87),(R (R Z5119 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2053,Z6869,Z2053,Z2053⟩,Z2770⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1364,(R Z5473 u22 22),Z1364,Z1364⟩,⟨(R u43 Z2214 43),Z7200,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z747 u16 16),(R (R Z4186 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1626 30),(R Z6244 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2331 45),Z7408,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨Z159,Z3460,Z159,Z159⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨Z1955,(R Z6748 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2588 49),(R Z7842 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3710,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z5148 u14 14) u78 78),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2069,(R Z6926 u16 16),Z2069,Z2069⟩,Z2789⟩,⟨⟨(R Z508 u78 78),Z4012,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1416,(R Z5966 u16 16),Z1416,Z1416⟩,⟨(R u107 Z2237 107),(R Z7301 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z2987 124)⟩,⟨⟨Z809,(R Z4340 u22 22),Z809,Z809⟩,⟨Z1756,(R Z6288 u16 16),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7477,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3302 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z6434,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2486,(R Z7556 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z192,Z3522,Z192,Z192⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5071 u14 14) u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1990,Z6788,Z1990,Z1990⟩,Z2670⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3799,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1299 93),(R (R Z5171 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2095,(R Z7062 u16 16),Z2095,Z2095⟩,Z2834⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4130 u14 14) u22 22) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 (R (R (R Z1544 u14 14) u22 22) u29 29) 30),(R Z6040 u16 16),(R u30 (R (R (R Z1544 u14 14) u22 22) u29 29) 30),(R u30 (R (R (R Z1544 u14 14) u22 22) u29 29) 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7360 u16 16) u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R (R Z4758 u14 14) u78 78),Z930,Z930⟩,⟨Z1866,Z6630,Z1866,Z1866⟩,⟨(R u113 Z2516 113),(R Z7754 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2025,(R Z6842 u92 92),Z2025,Z2025⟩,(R u113 Z2726 113)⟩,⟨⟨(R u88 Z395 88),Z3842,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u30 Z1326 30),Z5251,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,(R Z7173 u16 16),Z2178,Z2178⟩,Z2878⟩,⟨⟨(R Z616 u92 92),(R (R Z4162 u14 14) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1608,(R Z6170 u16 16),Z1608,Z1608⟩,⟨(R u109 Z2318 109),(R (R Z7387 u16 16) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z980 87),(R (R Z4908 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1887,(R Z6708 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2549 113),(R Z7814 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3658,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1191 87),(R (R Z5123 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2057,(R Z6873 u64 64),Z2057,Z2057⟩,Z2775⟩,⟨⟨(R Z480 u14 14),Z3883,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1371,(R Z5494 u22 22),Z1371,Z1371⟩,⟨(R u43 Z2224 43),(R Z7251 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2965⟩,⟨⟨Z751,Z4224,Z751,Z751⟩,⟨(R u88 Z1671 88),(R Z6264 u16 16),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u45 Z2337 45),(R Z7443 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3196⟩⟩,⟨⟨⟨Z165,Z3467,Z165,Z165⟩,⟨(R Z1014 u24 24),(R Z4960 u22 22),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1962,(R Z6763 u64 64),Z1962,Z1962⟩,(R u113 Z2605 113)⟩,⟨⟨(R u87 Z336 87),Z3719,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u88 Z1242 88),(R (R Z5152 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2079,Z6940,Z2079,Z2079⟩,(R Z2813 u23 23)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,⟨Z1424,Z5978,Z1424,Z1424⟩,⟨(R u107 Z2241 107),(R Z7305 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2991⟩,⟨⟨Z813,(R Z4368 u22 22),Z813,Z813⟩,⟨Z1771,Z6298,Z1771,Z1771⟩,⟨Z2435,Z7481,Z2435,Z2435⟩,Z3242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31777 ok31777)
