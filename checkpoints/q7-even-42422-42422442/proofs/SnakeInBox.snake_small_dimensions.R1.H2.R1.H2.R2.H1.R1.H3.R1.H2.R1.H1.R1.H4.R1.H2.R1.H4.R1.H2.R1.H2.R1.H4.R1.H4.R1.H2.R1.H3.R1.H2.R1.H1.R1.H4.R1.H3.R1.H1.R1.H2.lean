import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s18901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112160387203096) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 792710503989641228) (lf 128104984289417) (lf 128104984289417)) (lf 61028331806735) (lf 8121147449)) (node (node (lf 2885804043) (lf 12214255660) (lf 2885804043) (lf 2885804043)) (node (lf 12953460905) (lf 129753110380604) (lf 12953460905) (lf 12953460905)) (lf 6510288969) (lf 3195157)) (node (node (lf 10182981044251920580612) (lf 136352864600136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064438813) (lf 1062946276330930224) (lf 33539064438813) (lf 33539064438813)) (lf 1892581) (lf 3375445)) (node (node (lf 15100813471) (lf 950373881993625642) (lf 15100813471) (lf 15100813471)) (lf 97926681115941660810297348) (lf 8255299691) (lf 918841536971112478))) (node (node (node (lf 1597587) (lf 100059182366748) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 8707718963693170966540) (lf 33538124898341) (lf 33538124898341)) (lf 114912858317001) (lf 2056435)) (node (node (lf 9887797121271134789636) (lf 1144030862041055276) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16443023509) (lf 8707655926492527198244) (lf 16443023509) (lf 16443023509)) (lf 761931) (lf 3178789)) (node (node (lf 12282175639) (lf 136354475212896) (lf 12282175639) (lf 12282175639)) (node (lf 106115691405495) (lf 1098982770468175932) (lf 106115691405495) (lf 106115691405495)) (lf 7047258149) (lf 3514795)) (node (node (lf 10773096719422698307588) (lf 116012436029500) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8486430125394151096454) (lf 1639370194860736556) (lf 1144021519950659638))) (node (node (node (lf 13221568645) (lf 864777994169057310) (lf 13221568645) (lf 13221568645)) (node (lf 11879669927) (lf 1044923084413141012) (lf 11879669927) (lf 11879669927)) (lf 64327135043605) (lf 69827243729007)) (node (node (lf 10805698701) (lf 123157516910646) (lf 10805698701) (lf 10805698701)) (node (lf 1107986125593821334) (lf 91263492096038) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510321749) (lf 3244337)) (node (node (lf 972865490711134344) (lf 950352989393338382) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819292319) (lf 15369543845) (lf 3482023)) (node (node (lf 127005875314855) (lf 882780298319200264) (lf 127005875314855) (lf 127005875314855)) (lf 8560226109437932765320) (lf 2007157) (lf 15033172035))) (node (node (node (lf 1122313) (lf 139648580960286) (lf 1122313) (lf 1122313)) (node (lf 16040583335) (lf 93469226270762) (lf 16040583335) (lf 16040583335)) (lf 1777863) (lf 3293443)) (node (node (lf 14027202721) (lf 8265042170506912530496) (lf 14027202721) (lf 14027202721)) (node (lf 34638710399019) (lf 855777391849996330) (lf 34638710399019) (lf 34638710399019)) (lf 1843423) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 116009483042852) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115691323553) (lf 66527500509225) (lf 3539327)) (node (node (lf 57727649128485) (lf 6272631652368769122316) (lf 57727649128485) (lf 57727649128485)) (lf 100344827885064449117683724) (lf 2023543) (lf 1008889885857513496)))) (node (node (node (node (lf 155655) (lf 123155503644696) (lf 155655) (lf 155655)) (node (lf 1044931881915957384) (lf 8707655913298387664908) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 100948774286038799349235726) (lf 8121032761)) (node (node (lf 13624254603) (lf 12482723884) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 747687701855387684) (lf 1466419) (lf 1466419)) (lf 8120901657) (lf 3424537)) (node (node (lf 14295441557) (lf 123158993305676) (lf 14295441557) (lf 14295441557)) (node (lf 1423172670715166748) (lf 1062947375842558002) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 1925351) (lf 3539285)) (node (node (lf 123708011454617) (lf 1098994318964588586) (lf 123708011454617) (lf 123708011454617)) (lf 125908377247941) (lf 16846266603) (lf 1144021518340046878))) (node (node (node (lf 1409359877) (lf 12214255644) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 765690006005432334) (lf 59927477723179) (lf 59927477723179)) (lf 15101206735) (lf 17114816747)) (node (node (lf 1171471) (lf 16643981356) (lf 1171471) (lf 1171471)) (node (lf 134152365310100) (lf 855774093315112996) (lf 134152365310100) (lf 134152365310100)) (lf 1810635) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 950352988990685192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575607) (lf 1071964470836232252) (lf 12953575607) (lf 12953575607)) (lf 7852564549) (lf 3211625)) (node (node (lf 10773348923200854310916) (lf 134154579509308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 44535120437257) (lf 130307833233612) (lf 13087752250))) (node (node (node (lf 11074183301) (lf 1116979577059901470) (lf 11074183301) (lf 11074183301)) (node (lf 12819243175) (lf 792714902304587796) (lf 12819243175) (lf 12819243175)) (lf 134704470204565) (lf 1148555360443547838)) (node (node (lf 14026924169) (lf 7600923351756606799930) (lf 14026924169) (lf 14026924169)) (node (lf 66524816023607) (lf 1044926379994873894) (lf 66524816023607) (lf 66524816023607)) (lf 6241820701) (lf 3178809)) (node (node (lf 1946378259) (lf 950349691261059092) (lf 1946378259) (lf 1946378259)) (lf 9371810785588751548574) (lf 7986864231) (lf 3277173)) (node (node (lf 26940786663461) (lf 1071931485487333384) (lf 26940786663461) (lf 26940786663461)) (lf 1663051) (lf 16712114419) (lf 17046986878))) (node (node (node (lf 79791760605869319544422404) (lf 100066832859176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176731369638) (lf 1062942981286101034) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 2023635) (lf 3178761)) (node (node (lf 936845490254889100) (lf 8265069192104676802624) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 94905178124558541550665754) (lf 1062942977796046890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1843297) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 1044951123033391140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115624206496) (lf 108807751456828358694338600) (lf 107214597963804)) (node (node (lf 31339370061833) (lf 7674584201973245181964) (lf 31339370061833) (lf 31339370061833)) (lf 130305886871749) (lf 113039213253971786519593014) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204357) (lf 9372062965723380514840) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 855760899175579660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 8781650092566125265038) (lf 1121531563521933528)) (node (node (lf 13624500363) (lf 13422362668) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 765702100633337892) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 14564368537) (lf 3440925)) (node (node (lf 1677910035) (lf 116562057658446) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956091) (lf 114354578489400) (lf 69823350956091) (lf 69823350956091)) (lf 1925315) (lf 3539287)) (node (node (lf 319523) (lf 116010422566962) (lf 319523) (lf 319523)) (lf 8412670170696942895236) (lf 16040943787) (lf 1335340))) (node (node (node (lf 2483134469) (lf 954875276826345500) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 882783596854083598) (lf 59926672416805) (lf 59926672416805)) (lf 1008921229322191048) (lf 137455329968348)) (node (node (lf 1171595) (lf 9150422830154240180278) (lf 1171595) (lf 1171595)) (node (lf 31339772796967) (lf 1062939679261163556) (lf 31339772796967) (lf 31339772796967)) (lf 1728715) (lf 3227943)) (node (node (lf 10330573011789929414664) (lf 950363984107126792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341567) (lf 1062977062656868412) (lf 17114341567) (lf 17114341567)) (lf 16443580645) (lf 3195245)) (node (node (lf 1368103) (lf 87970057519112) (lf 1368103) (lf 1368103)) (lf 99135164195684672269221896) (lf 17114718443) (lf 13423370312))) (node (node (node (lf 2617319431) (lf 9150422816960100646942) (lf 2617319431) (lf 2617319431)) (node (lf 16040583345) (lf 765702107344224292) (lf 16040583345) (lf 16040583345)) (lf 9003002017000365523092) (lf 8523817057)) (node (node (lf 11879424137) (lf 9371873833230728282170) (lf 11879424137) (lf 11879424137)) (node (lf 66524816023593) (lf 792726996932493354) (lf 66524816023593) (lf 66524816023593)) (lf 1843421) (lf 3359035)) (node (node (lf 10671579275) (lf 950363984912433172) (lf 10671579275) (lf 10671579275)) (lf 4362592317) (lf 16577798375) (lf 3449251)) (node (node (lf 31339370061863) (lf 6493920523659648335884) (lf 31339370061863) (lf 31339370061863)) (lf 15772278987) (lf 16712114389) (lf 837753097467166744))) (node (node (node (lf 10268778629) (lf 9150485872852442087464) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176328683662) (lf 855780696961564720) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1630359) (lf 3244301)) (node (node (lf 3422773267) (lf 116561118134336) (lf 3422773267) (lf 3422773267)) (node (lf 138001260109995) (lf 801737494722134064) (lf 138001260109995) (lf 138001260109995)) (lf 1013431976714764448) (lf 3457353)) (node (node (lf 8191210140627843104918) (lf 950356289807319082) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630403) (lf 136904835915945) (lf 1335324)) (node (node (lf 97318121824421) (lf 747674507984289804) (lf 97318121824421) (lf 97318121824421)) (lf 130306960629957) (lf 16712130743) (lf 102264782405656)))) (node (node (node (node (lf 1597575) (lf 1008898681950502940) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1062926485121630220) (lf 26941055131685) (lf 26941055131685)) (lf 53331750412365) (lf 8523833451)) (node (node (lf 24740957888517) (lf 1144026463994478636) (lf 24740957888517) (lf 24740957888517)) (node (lf 8929061901273685835922) (lf 792723698397610020) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16711885001) (lf 3440927)) (node (node (lf 3691241495) (lf 123159530176596) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 1044949469739221048) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 3318163)) (node (node (lf 1368227) (lf 116011630624824) (lf 1368227) (lf 1368227)) (lf 13893181639) (lf 1941613) (lf 12214255651))) (node (node (node (lf 4630814725) (lf 15033171996) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 1071934784022216718) (lf 33538124849165) (lf 33538124849165)) (lf 1728707) (lf 137455329968348)) (node (node (lf 1302671) (lf 112162400469046) (lf 1302671) (lf 1302671)) (node (lf 93696104730989123407757334) (lf 765703200144965670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1663131) (lf 3162411)) (node (node (lf 88520954912905) (lf 1004399483322499084) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866551) (lf 1099008059235991612) (lf 140200551866551) (lf 140200551866551)) (lf 15906676933) (lf 3211631)) (node (node (lf 88859811120682653817520134) (lf 792708305234821128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912455598217) (lf 8255348851) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 112160789856286) (lf 11208302727) (lf 11208302727)) (node (lf 12819193999) (lf 91270203015206) (lf 12819193999) (lf 12819193999)) (lf 581655) (lf 3195139)) (node (node (lf 14027202701) (lf 9371954898024021098554) (lf 14027202701) (lf 14027202701)) (node (lf 11511308769138242404392) (lf 9002803834970951778346) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 794719) (lf 3277117)) (node (node (lf 837756402512576650) (lf 116009886548010) (lf 837756402512576650) (lf 837756402512576650)) (lf 35738222010417) (lf 16040911015) (lf 3416479)) (node (node (lf 57728185999399) (lf 87970325954572) (lf 57728185999399) (lf 57728185999399)) (lf 59928820162573) (lf 16712114389) (lf 8264898033328603856920))) (node (node (node (lf 7379454317793297612932) (lf 9371954888128416448552) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381414440) (lf 104464342564924) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 6510288981) (lf 3244303)) (node (node (lf 1220629) (lf 112163608428616) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 855780690384879664) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 876645) (lf 3457357)) (node (node (lf 10805829785) (lf 116009885728810) (lf 10805829785) (lf 10805829785)) (lf 46734143692805) (lf 1117020816129425576) (lf 89620801224734)) (node (node (lf 128104447402121) (lf 7231889365801174908940) (lf 128104447402121) (lf 128104447402121)) (lf 8707854109071898132620) (lf 16577781943) (lf 9150449835259330035736))))) (node (node (node (node (node (lf 90117) (lf 113259898847256) (lf 90117) (lf 90117)) (node (lf 792726454291169416) (lf 792710504258076684) (lf 792726454291169416) (lf 792726454291169416)) (lf 61028197556295) (lf 8121131113)) (node (node (lf 9597722763) (lf 1144014369366392876) (lf 9597722763) (lf 9597722763)) (node (lf 1450153) (lf 130852622024764) (lf 1450153) (lf 1450153)) (lf 6510288921) (lf 3293461)) (node (node (lf 10268876947) (lf 139651399532616) (lf 10268876947) (lf 10268876947)) (node (lf 35738221912093) (lf 1071953475719888944) (lf 35738221912093) (lf 35738221912093)) (lf 1925349) (lf 3391829)) (node (node (lf 123708011454623) (lf 1044951123436044330) (lf 123708011454623) (lf 123708011454623)) (lf 97926681115943859833552900) (lf 7449960523) (lf 954870333990141982))) (node (node (node (lf 7158066364012550996100) (lf 102258474057756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 87970460172302) (lf 24741897609229) (lf 24741897609229)) (lf 14027448525) (lf 2056427)) (node (node (lf 13758472331) (lf 15033172012) (lf 13758472331) (lf 13758472331)) (node (lf 11946721428) (lf 9002803831672416895012) (lf 11946721428) (lf 11946721428)) (lf 614427) (lf 3195173)) (node (node (lf 10671546515) (lf 139653010145376) (lf 10671546515) (lf 10671546515)) (node (lf 12953575611) (lf 936856480001851452) (lf 12953575611) (lf 12953575611)) (lf 7852630117) (lf 3162467)) (node (node (lf 10773348923201055662114) (lf 122609505796156) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1646665) (lf 1639370194458083372) (lf 12482723875))) (node (node (node (lf 10000375941) (lf 918821190502809630) (lf 10000375941) (lf 10000375941)) (node (lf 12819243179) (lf 738671706776043540) (lf 12819243179) (lf 12819243179)) (lf 102762974726248130400632900) (lf 115457101795695841518534718)) (node (node (lf 14026924173) (lf 9371954895824997842998) (lf 14026924173) (lf 14026924173)) (node (lf 1107989974220062870) (lf 1044926379994841126) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321741) (lf 3162419)) (node (node (lf 972865490711117960) (lf 116008006647822) (lf 972865490711117960) (lf 972865490711117960)) (lf 17114325175) (lf 1892455) (lf 3178869)) (node (node (lf 15503646887) (lf 936823494652952584) (lf 15503646887) (lf 15503646887)) (lf 8560262138234951729288) (lf 1675405039932162148) (lf 15033983072))) (node (node (node (lf 40134926082057) (lf 9372062969021915398174) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040386703) (lf 882798996190953514) (lf 16040386703) (lf 16040386703)) (lf 2023641) (lf 3318163)) (node (node (lf 792721504878035080) (lf 109964048269376) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 33539064487979) (lf 882798990016872490) (lf 33539064487979) (lf 33539064487979)) (lf 1827023) (lf 3195205)) (node (node (lf 85837127663780156267462668) (lf 116009483075620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115624206496) (lf 13282196222757368004680) (lf 13087473688)) (node (node (lf 31338833158153) (lf 6493992581253686394892) (lf 31338833158153) (lf 31338833158153)) (lf 100344827939109294114947084) (lf 8523817079) (lf 10200907800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954879332323426328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915941000) (lf 9002803818478277361676) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8781650092566125297862) (lf 1121531563521933528)) (node (node (lf 10403045515) (lf 1144016568389681196) (lf 10403045515) (lf 10403045515)) (node (lf 11289668611578869858322) (lf 747687702123823140) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 15101272277) (lf 3522841)) (node (node (lf 14295408773) (lf 9371954907919625748556) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 8707718984583891894322) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3359063)) (node (node (lf 15101075617) (lf 96762593771568) (lf 15101075617) (lf 15101075617)) (lf 8412670172896167502018) (lf 15906726091) (lf 13087604776))) (node (node (node (lf 2483101701) (lf 12482723868) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 792711603769704462) (lf 59926403964941) (lf 59926403964941)) (lf 14027432137) (lf 17114816699)) (node (node (lf 1215988393071165446) (lf 17046683692) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16375906452) (lf 882795691481989156) (lf 16375906452) (lf 16375906452)) (lf 2056413) (lf 3326245)) (node (node (lf 1253401) (lf 950357387037261832) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 1044949469739221052) (lf 106115691372703) (lf 106115691372703)) (lf 7852564517) (lf 3228009)) (node (node (lf 11342749829) (lf 630578718649188360) (lf 11342749829) (lf 11342749829)) (lf 57729259970569) (lf 1957999) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 100066161770526) (lf 13221666949) (lf 13221666949)) (node (lf 11879637135) (lf 882786895388966932) (lf 11879637135) (lf 11879637135)) (lf 9003002018649834406084) (lf 1148555359906676926)) (node (node (lf 14027071631) (lf 105565599039546) (lf 14027071631) (lf 14027071631)) (node (lf 31339772715033) (lf 1062940778772791334) (lf 31339772715033) (lf 31339772715033)) (lf 6241755165) (lf 3211577)) (node (node (lf 3959660571) (lf 950352989795991572) (lf 3959660571) (lf 3959660571)) (lf 1581121) (lf 7449927719) (lf 3309941)) (node (node (lf 31338833174565) (lf 639588116927201292) (lf 31338833174565) (lf 31338833174565)) (lf 5302231115) (lf 16443662549) (lf 17047249022))) (node (node (node (lf 10268778631) (lf 102265856147496) (lf 10268778631) (lf 10268778631)) (node (lf 1071953479747289230) (lf 1098971778305130538) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1728663) (lf 3227913)) (node (node (lf 936845490254889096) (lf 113262583201856) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 94905178124558541550600218) (lf 1071950177185005610) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12986944728738600517712) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 950352991003951142) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12953452704) (lf 13282196222757367775272) (lf 116559171977244)) (node (node (lf 57728186064937) (lf 8560027917512914272268) (lf 57728186064937) (lf 57728186064937)) (lf 130306155323589) (lf 16712130803) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 86864371630108) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 882782497342455820) (lf 12550758539) (lf 12550758539)) (lf 8781650092016033906830) (lf 136905708339416)) (node (node (lf 7453250302387237781643) (lf 1144024264971190316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 7674611236765148987428) (lf 12550856883) (lf 12550856883)) (lf 15101272265) (lf 3522845)) (node (node (lf 2080579607) (lf 123159127523406) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 127550328635448) (lf 35738356211743) (lf 35738356211743)) (lf 1990851) (lf 3359067)) (node (node (lf 352291) (lf 116010422599730) (lf 352291) (lf 352291)) (lf 8412670172895966150788) (lf 16846250155) (lf 1597484))) (node (node (node (lf 4630618117) (lf 13690830876) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 936826793187835918) (lf 33538393350157) (lf 33538393350157)) (lf 696403) (lf 16779215084)) (node (node (lf 10671480967) (lf 105565330604086) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930791) (lf 1071946878650122276) (lf 34638441930791) (lf 34638441930791)) (lf 2056403) (lf 3260711)) (node (node (lf 10330573028832560988180) (lf 1044951121154342920) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117023) (lf 1071984262045827132) (lf 140200686117023) (lf 140200686117023)) (lf 15638241477) (lf 3244397)) (node (node (lf 10846928731713944436742) (lf 738665109706276872) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 99135754527527676485877768) (lf 17114718439) (lf 13691805772))) (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (node (lf 12819194023) (lf 90170691387428) (lf 12819194023) (lf 12819194023)) (lf 974937) (lf 8523817025)) (node (node (lf 14026907785) (lf 8265096210403906191418) (lf 14026907785) (lf 14026907785)) (node (lf 66524816023577) (lf 7231916403891613597738) (lf 66524816023577) (lf 66524816023577)) (lf 14832804045) (lf 3391803)) (node (node (lf 12550660251) (lf 950367283447365652) (lf 12550660251) (lf 12550660251)) (lf 35738356228145) (lf 15638257863) (lf 3187075)) (node (node (lf 26940786663433) (lf 666609714691473420) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 2040053) (lf 864774695634042904))) (node (node (node (lf 11342651529) (lf 116559507521576) (lf 11342651529) (lf 11342651529)) (node (lf 1450033) (lf 97867272781874) (lf 1450033) (lf 1450033)) (lf 2023575) (lf 3293453)) (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855786745484361882) (lf 96761050234928) (lf 855786745484361882) (lf 855786745484361882)) (lf 1013431976714698912) (lf 3539273)) (node (node (lf 8191210140627843104910) (lf 1004399485335765034) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1663171) (lf 136904835899561) (lf 1597468)) (node (node (lf 92919941079177) (lf 6494019602851450667020) (lf 92919941079177) (lf 92919941079177)) (lf 130305886822541) (lf 17114783987) (lf 9371783742546483036184)))) (node (node (node (node (lf 1204363) (lf 11274616860) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 1071933684510588940) (lf 33538393350187) (lf 33538393350187)) (lf 53331750412361) (lf 8523833403)) (node (node (lf 42334217805837) (lf 13825065004) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013838485) (lf 7010555471708161441828) (lf 12013838485) (lf 12013838485)) (lf 14564270233) (lf 3473695)) (node (node (lf 10268893331) (lf 9371954912317672259668) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 882809985133166652) (lf 69823216705591) (lf 69823216705591)) (lf 7315726437) (lf 3375457)) (node (node (lf 1400995) (lf 127557509644344) (lf 1400995) (lf 1400995)) (lf 15503794375) (lf 1639370194860933196) (lf 12215148598))) (node (node (node (lf 9463472261) (lf 16643981340) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 765699907515662356) (lf 59927477723173) (lf 59927477723173)) (lf 1990867) (lf 16376496348)) (node (node (lf 13892837519) (lf 113261912113206) (lf 13892837519) (lf 13892837519)) (node (lf 855784546461073558) (lf 792724797640802342) (lf 855784546461073558) (lf 855784546461073558)) (lf 2056347) (lf 3195179)) (node (node (lf 720660063086346376) (lf 116007872462860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325087) (lf 1099009158747635772) (lf 12819325087) (lf 12819325087)) (lf 15906676901) (lf 3244399)) (node (node (lf 12282306727) (lf 801715504489578504) (lf 12282306727) (lf 12282306727)) (lf 128106595131529) (lf 7852679219) (lf 14228676692))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (node (lf 16040583339) (lf 792727003643379754) (lf 16040583339) (lf 16040583339)) (lf 103367511432038938879508502) (lf 3219847)) (node (node (lf 11879587977) (lf 136351925076026) (lf 11879587977) (lf 11879587977)) (node (lf 11511308769138242289688) (lf 801734196187250730) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 778319) (lf 3350935)) (node (node (lf 33537050976269) (lf 950352990869733412) (lf 33537050976269) (lf 33537050976269)) (lf 4362575929) (lf 16577781927) (lf 3359103)) (node (node (lf 57727112241161) (lf 882793497290637324) (lf 57727112241161) (lf 57727112241161)) (lf 59928551661581) (lf 16443547861) (lf 92369177608216))) (node (node (node (lf 1006739467) (lf 136350717116456) (lf 1006739467) (lf 1006739467)) (node (lf 167129056116776) (lf 107762877497404) (lf 167129056116776) (lf 167129056116776)) (lf 5973385289) (lf 3293455)) (node (node (lf 46731190542357) (lf 113263120072776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126002723126591642) (lf 882802288551755824) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 876647) (lf 3359055)) (node (node (lf 106113677910169) (lf 122606955495466) (lf 106113677910169) (lf 106113677910169)) (lf 55531042086981) (lf 1049465172316979368) (lf 107212987269150)) (node (node (lf 97318121808009) (lf 7674611223571009454092) (lf 97318121808009) (lf 97318121808009)) (lf 8707854107422429315212) (lf 9372063017957968363702) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 8265096191712208519192) (lf 155653) (lf 155653)) (node (lf 1044931881915957412) (lf 7231916387398939181068) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 61028197523471) (lf 8121131065)) (node (node (lf 10403029131) (lf 918836583665713196) (lf 10403029131) (lf 10403029131)) (node (lf 1581233) (lf 134151156957244) (lf 1581233) (lf 1581233)) (lf 8120901705) (lf 3375385)) (node (node (lf 14295408787) (lf 113263388508236) (lf 14295408787) (lf 14295408787)) (node (lf 11658630518499585654812) (lf 1098975073886765104) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 1990885) (lf 3424597)) (node (node (lf 12953329817) (lf 1062965521945559082) (lf 12953329817) (lf 12953329817)) (lf 117111747322053) (lf 7449960491) (lf 1008913529518686238))) (node (node (node (lf 1089541) (lf 360476) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 738668408241160206) (lf 59926403964965) (lf 59926403964965)) (lf 123709085573321) (lf 2056379)) (node (node (lf 13758472325) (lf 1117015860944044076) (lf 13758472325) (lf 13758472325)) (node (lf 16376021156) (lf 90163980468260) (lf 16376021156) (lf 16376021156)) (lf 104576584825608356753915930) (lf 3227941)) (node (node (lf 10671546503) (lf 139654620758136) (lf 10671546503) (lf 10671546503)) (node (lf 106115691405471) (lf 1044942872669356092) (lf 106115691405471) (lf 106115691405471)) (lf 7315693637) (lf 3309923)) (node (node (lf 88255274378863047984037892) (lf 127557509644348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120453641) (lf 15906726093) (lf 12483584058))) (node (node (node (lf 11074117765) (lf 1008893184392396830) (lf 11074117765) (lf 11074117765)) (node (lf 11879669903) (lf 6494019607249497178132) (lf 11879669903) (lf 11879669903)) (lf 102762089264516544363790356) (lf 140204310388927)) (node (node (lf 10805698697) (lf 136351656640566) (lf 10805698697) (lf 10805698697)) (node (lf 35737953558569) (lf 882796790993616934) (lf 35737953558569) (lf 35737953558569)) (lf 6510321693) (lf 3359031)) (node (node (lf 1269787) (lf 116008006680590) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 7449944167) (lf 3195253)) (node (node (lf 8486322021408760414342) (lf 1044909887320457224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560262142083443769480) (lf 1675405039932047444) (lf 16644333688))) (node (node (node (lf 9740061028098481635332) (lf 11274649640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040583311) (lf 936842191719497770) (lf 16040583311) (lf 16040583311)) (lf 1777815) (lf 3350935)) (node (node (lf 936836692953890952) (lf 8265060184905422045248) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 67624059232307) (lf 936842186350624810) (lf 67624059232307) (lf 67624059232307)) (lf 2089183) (lf 3227973)) (node (node (lf 1302559) (lf 122606552842276) (lf 1302559) (lf 1302559)) (lf 12953567408) (lf 13282196222757368004648) (lf 107212987154460)) (node (node (lf 57728185999397) (lf 738667308729532428) (lf 57728185999397) (lf 57728185999397)) (lf 100344827939109294114897932) (lf 8121147447) (lf 1116976278525018136)))) (node (node (node (node (lf 1106053) (lf 136349643374616) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 76969840934924) (lf 1400875) (lf 1400875)) (lf 8191291231262545068174) (lf 136905708437736)) (node (node (lf 11476787339) (lf 12885426220) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 8560036937906308562980) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 14564368585) (lf 3375389)) (node (node (lf 954846693886673028) (lf 136353133035596) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 104457765879864) (lf 35738356244535) (lf 35738356244535)) (lf 1892547) (lf 3408215)) (node (node (lf 1008911880453079192) (lf 116010288382000) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 7822338331541218279556) (lf 15906726059) (lf 116559171977260))) (node (node (node (lf 4630585349) (lf 12885426204) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 801718803024461838) (lf 33538393350181) (lf 33538393350181)) (lf 15101206733) (lf 16846332141)) (node (node (lf 1216014781350232070) (lf 8264979114614571089974) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1499191) (lf 936838887815741476) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3162407)) (node (node (lf 31337759285257) (lf 116007603994632) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117047) (lf 1062963868517138492) (lf 140200686117047) (lf 140200686117047)) (lf 6778560549) (lf 3309929)) (node (node (lf 15369314469) (lf 639585917903945736) (lf 15369314469) (lf 15369314469)) (lf 57729796874249) (lf 1648386740300103782) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 9150404802561591132190) (lf 13221798021) (lf 13221798021)) (node (lf 16040468647) (lf 1062930883168141332) (lf 16040468647) (lf 16040468647)) (lf 8117540287063797563540) (lf 1148553160883421374)) (node (node (lf 14027202703) (lf 109963645616186) (lf 14027202703) (lf 14027202703)) (node (lf 66524279136281) (lf 1071947978161750054) (lf 66524279136281) (lf 66524279136281)) (lf 15101305045) (lf 3277113)) (node (node (lf 3959676955) (lf 116008409301012) (lf 3959676955) (lf 3959676955)) (lf 35738356260921) (lf 6912794663) (lf 3211639)) (node (node (lf 22542605918217) (lf 720657313635139596) (lf 22542605918217) (lf 22542605918217)) (lf 13893214411) (lf 2007283) (lf 756688302966538264))) (node (node (node (lf 13490004103) (lf 105564391079976) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731369614) (lf 96767761121328) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1827015) (lf 3293449)) (node (node (lf 936845490254872712) (lf 9371873836529263165504) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 105015911276715) (lf 1098971775351881770) (lf 105015911276715) (lf 105015911276715)) (lf 1013431976714764496) (lf 3408201)) (node (node (lf 86441664369572064459407374) (lf 116009617293350) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 565315) (lf 13282196222757233557544) (lf 116561319460892)) (node (node (lf 57727649128457) (lf 8707601870102859120652) (lf 57727649128457) (lf 57727649128457)) (lf 114912724033677) (lf 17114800375) (lf 7084387477402337886232)))) (node (node (node (node (lf 1597573) (lf 10603446300) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 936825693676208140) (lf 15772115115) (lf 15772115115)) (lf 1712209) (lf 136905574121688)) (node (node (lf 1155085) (lf 954875276826345516) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 8707628904894762926116) (lf 12550824083) (lf 12550824083)) (lf 16711950553) (lf 3359007)) (node (node (lf 1677910023) (lf 136353267253326) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956087) (lf 129749620326456) (lf 69823350956087) (lf 69823350956087)) (lf 1597603) (lf 3391835)) (node (node (lf 417827) (lf 14160461880) (lf 417827) (lf 417827)) (lf 1630279) (lf 15772246187) (lf 139648916504620))) (node (node (node (lf 2483200005) (lf 13825064988) (lf 2483200005) (lf 2483200005)) (node (lf 59927477755949) (lf 1044913185855340558) (lf 59927477755949) (lf 59927477755949)) (lf 679955) (lf 16779215068)) (node (node (lf 1171591) (lf 9150449851752004452406) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407855638) (lf 1098968476816998436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728667) (lf 3309863)) (node (node (lf 10330573028832560988168) (lf 1004392886252634124) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325111) (lf 1099005860212703292) (lf 12819325111) (lf 12819325111)) (lf 15638241445) (lf 3342701)) (node (node (lf 10847144912192706764834) (lf 747672308961034248) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 128106595147913) (lf 17114718415) (lf 13826023502))) (node (node (node (lf 4765048839) (lf 9371810767442782191646) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 1062939682751217700) (lf 11476983951) (lf 11476983951)) (lf 729111) (lf 8523620417)) (node (node (lf 11879587981) (lf 116560715481146) (lf 11879587981) (lf 11879587981)) (node (lf 66524279021593) (lf 7674638261661448142890) (lf 66524279021593) (lf 66524279021593)) (lf 1810645) (lf 3178813)) (node (node (lf 12550627475) (lf 1044951121959649300) (lf 12550627475) (lf 12550627475)) (lf 4362592313) (lf 15638257831) (lf 3195259)) (node (node (lf 57727649128487) (lf 7010429357724455305228) (lf 57727649128487) (lf 57727649128487)) (lf 59928820162629) (lf 136905641205973) (lf 10200776728))) (node (node (node (lf 13490135177) (lf 9150539916047970631720) (lf 13490135177) (lf 13490135177)) (node (lf 35737416605737) (lf 10737909816) (lf 35737416605737) (lf 35737416605737)) (lf 9076798002143725928598) (lf 3326221)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 1044931877552980016) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1013431976446263456) (lf 3375437)) (node (node (lf 8191210140627843072142) (lf 950357389318963242) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1613893) (lf 136904835670185) (lf 136350381572124)) (node (node (lf 128104447402149) (lf 765688906493804556) (lf 128104447402149) (lf 128104447402149)) (lf 8707854109071898132676) (lf 17114783975) (lf 7822284261949826400280)))) (node (node (node (node (lf 1597579) (lf 1116985074618007580) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1098955282677465100) (lf 26941055131661) (lf 26941055131661)) (lf 53331750395977) (lf 13946306040905086091322)) (node (node (lf 9887652997285959254020) (lf 1008922871206674476) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16443138213) (lf 7674638258362913259556) (lf 16443138213) (lf 16443138213)) (lf 16711884953) (lf 3490079)) (node (node (lf 10671562903) (lf 136353669906516) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 936853181466918972) (lf 69823216705567) (lf 69823216705567)) (lf 7852597349) (lf 3408225)) (node (node (lf 1466531) (lf 116011227922492) (lf 1466531) (lf 1466531)) (lf 13490512007) (lf 1639370194860933164) (lf 12214362166))) (node (node (node (lf 10000343173) (lf 17046683676) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 87970862825492) (lf 59926403915789) (lf 59926403915789)) (lf 1728659) (lf 2089087)) (node (node (lf 1695887) (lf 8265096208204882935862) (lf 1695887) (lf 1695887)) (node (lf 1107989974220161190) (lf 792724797909237798) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9224371956932425629850) (lf 3178801)) (node (node (lf 972865490711134356) (lf 122604942229516) (lf 972865490711134356) (lf 972865490711134356)) (lf 17114325179) (lf 16443547845) (lf 3285391)) (node (node (lf 11342766215) (lf 74770817679368) (lf 11342766215) (lf 11342766215)) (lf 8560262142083443769540) (lf 16443662515) (lf 1144030866671910996))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (node (lf 16040419471) (lf 801734202898137130) (lf 16040419471) (lf 16040419471)) (lf 1777875) (lf 3227907)) (node (node (lf 14027071625) (lf 139650460008506) (lf 14027071625) (lf 14027071625)) (node (lf 1531963) (lf 8707664936990316838954) (lf 1531963) (lf 1531963)) (lf 1040479) (lf 3375425)) (node (node (lf 10478164980977407000588) (lf 1004396186398179364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362543153) (lf 15503777959) (lf 3383707)) (node (node (lf 31339370061861) (lf 1062937482385784844) (lf 31339370061861) (lf 31339370061861)) (lf 100344827939109294114947140) (lf 2007269) (lf 819738698689380376))) (node (node (node (lf 2885787659) (lf 139649252048936) (lf 2885787659) (lf 2885787659)) (node (lf 167130062790696) (lf 114359947362364) (lf 167130062790696) (lf 167130062790696)) (lf 8120901717) (lf 3424531)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738222026797) (lf 936845484885508144) (lf 35738222026797) (lf 35738222026797)) (lf 942183) (lf 3457359)) (node (node (lf 123705863954585) (lf 950363986388828202) (lf 123705863954585) (lf 123705863954585)) (lf 46734412128261) (lf 7449976939) (lf 819744752982736926)) (node (node (lf 128104984289445) (lf 8707628891700623392780) (lf 128104984289445) (lf 128104984289445)) (lf 8707854109071898083468) (lf 2039929) (lf 9150485864056349065240))))) (node (node (node (node (node (lf 90119) (lf 116558433779736) (lf 90119) (lf 90119)) (node (lf 8560081976655523119240) (lf 8560081960708442816524) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 100949364644900102929465414) (lf 66528306077753)) (node (node (lf 11476770955) (lf 1008908577555300396) (lf 11476770955) (lf 11476770955)) (node (lf 12953460905) (lf 6494001601647080685604) (lf 12953460905) (lf 12953460905)) (lf 5973286937) (lf 3408153)) (node (node (lf 10268876933) (lf 116561923440716) (lf 10268876933) (lf 10268876933)) (node (lf 1423172670715281452) (lf 8707718983484380266544) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1876163) (lf 3473749)) (node (node (lf 15100813465) (lf 1071972721200316458) (lf 15100813465) (lf 15100813465)) (lf 112713432342661) (lf 16040960235) (lf 13087522846))) (node (node (node (lf 872488965) (lf 139646432804892) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 747675607495917582) (lf 33538124898317) (lf 33538124898317)) (lf 14027448521) (lf 17114816755)) (node (node (lf 112159649513604) (lf 1144037459110920236) (lf 112159649513604) (lf 112159649513604)) (node (lf 16376021140) (lf 1044925280483213348) (lf 16376021140) (lf 16376021140)) (lf 1810643) (lf 3260709)) (node (node (lf 12282224791) (lf 950340894362599432) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117051) (lf 1062957271447273532) (lf 140200686117051) (lf 140200686117051)) (lf 7315693605) (lf 3178857)) (node (node (lf 10773348921001831055364) (lf 129756532932668) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 57729796874309) (lf 15906676941) (lf 12482797626))) (node (node (node (lf 13221601413) (lf 10603560990) (lf 13221601413) (lf 13221601413)) (node (lf 16040468651) (lf 765693304540315668) (lf 16040468651) (lf 16040468651)) (lf 102762974726248130400632852) (lf 1148555360443678942)) (node (node (lf 11879440521) (lf 139650191573046) (lf 11879440521) (lf 11879440521)) (node (lf 35737953558553) (lf 936839987327369254) (lf 35737953558553) (lf 35737953558553)) (lf 6241820749) (lf 3424567)) (node (node (lf 2080612379) (lf 122605076447246) (lf 2080612379) (lf 2080612379)) (lf 17114325151) (lf 7047274535) (lf 3228021)) (node (node (lf 1384489) (lf 1062924286098374664) (lf 1384489) (lf 1384489)) (lf 8560262142083443753096) (lf 16712114419) (lf 16644595832))) (node (node (node (lf 9740205152082650513412) (lf 8264961092519480180776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780697633505422) (lf 1044928582776586282) (lf 855780697633505422) (lf 855780697633505422)) (lf 1728711) (lf 3547567)) (node (node (lf 936845489046913160) (lf 112163071557696) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 34638576115755) (lf 1044928579018129450) (lf 34638576115755) (lf 34638576115755)) (lf 1826975) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 950363985986175012) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12953567392) (lf 13282128667113555558440) (lf 100066497314844)) (node (node (lf 57727112224777) (lf 7010501415318493364236) (lf 57727112224777) (lf 57727112224777)) (lf 130306155323595) (lf 8523800631) (lf 1143997876691894296)))) (node (node (node (node (lf 1138821) (lf 139648178307096) (lf 1138821) (lf 1138821)) (node (lf 10994736873683535806474) (lf 1062926485121597452) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 8781650092566125297806) (lf 136905708437720)) (node (node (lf 11476885643) (lf 1008916274136809516) (lf 11476885643) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 6494019616045590200356) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16711885013) (lf 3391773)) (node (node (lf 1237015) (lf 139651667968076) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 107756703416376) (lf 35738356244511) (lf 35738356244511)) (lf 1990891) (lf 3424599)) (node (node (lf 303139) (lf 122607358148656) (lf 303139) (lf 303139)) (lf 8412634141899923931268) (lf 16846282987) (lf 116561319460908))) (node (node (node (lf 1409392645) (lf 13422362652) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 78069352562702) (lf 26941055082509) (lf 26941055082509)) (lf 15101206729) (lf 16443613405)) (node (node (lf 10671480971) (lf 102266795671606) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930803) (lf 1044925280483246116) (lf 34638441930803) (lf 34638441930803)) (lf 1826971) (lf 3211559)) (node (node (lf 10330428896601853558792) (lf 116007604027400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575583) (lf 1071971067906097212) (lf 12953575583) (lf 12953575583)) (lf 15906709733) (lf 3342697)) (node (node (lf 1026913085091496068) (lf 765699906710355976) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 99135754527527676485877828) (lf 1648378493627318350) (lf 1116998271643877440))) (node (node (node (lf 1006706695) (lf 102265185058846) (lf 1006706695) (lf 1006706695)) (node (lf 12819243151) (lf 8560226080294565445652) (lf 12819243151) (lf 12819243151)) (lf 9003002018649834406036) (lf 9408965512754617893054)) (node (node (lf 10805682313) (lf 112162668904506) (lf 10805682313) (lf 10805682313)) (node (lf 35737953443865) (lf 1098969576328626214) (lf 35737953443865) (lf 35737953443865)) (lf 15101305037) (lf 3309881)) (node (node (lf 10671579283) (lf 116008409333780) (lf 10671579283) (lf 10671579283)) (lf 35738356260913) (lf 16040927463) (lf 3252619)) (node (node (lf 57727112241189) (lf 6272559594774731063308) (lf 57727112241189) (lf 57727112241189)) (lf 13758980235) (lf 16712114405) (lf 83565836730392))) (node (node (node (lf 110511187370119) (lf 7822320299542938452008) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731336846) (lf 96767761154096) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 2023623) (lf 3326217)) (node (node (lf 3422724115) (lf 8265096213702441074752) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 8707718980185845383210) (lf 102816351084699) (lf 102816351084699)) (lf 8302034753247350751392) (lf 3424585)) (node (node (lf 8191075032088930599054) (lf 122606687060006) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1614019) (lf 136904835915977) (lf 123158389325852)) (node (node (lf 57728185999369) (lf 9002749775282748817420) (lf 57728185999369) (lf 57728185999369)) (lf 130306155323533) (lf 16712130791) (lf 7379535382582227583000)))) (node (node (node (node (lf 1138823) (lf 864783491727163420) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 1044912086343712780) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 44535523156041) (lf 2056315)) (node (node (lf 24740957888523) (lf 13690830892) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308986035) (lf 792723698129174564) (lf 16308986035) (lf 16308986035)) (lf 15101272217) (lf 3408159)) (node (node (lf 3691192343) (lf 139651802185806) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956063) (lf 130849266171960) (lf 69823350956063) (lf 69823350956063)) (lf 8929278100447367282850) (lf 3440987)) (node (node (lf 1351843) (lf 116011227922488) (lf 1351843) (lf 1351843)) (lf 5302198343) (lf 9224444023324234301610) (lf 1008913531129298998))) (node (node (node (lf 4630683653) (lf 14227767324) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 1062927584633257998) (lf 59926672416781) (lf 59926672416781)) (lf 1745107) (lf 16779149532)) (node (node (lf 13892706439) (lf 109963377180726) (lf 13892706439) (lf 13892706439)) (node (lf 93696104703966975552176150) (lf 8707718976887310499876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2056395) (lf 3326247)) (node (node (lf 10330573028832560971784) (lf 950352989259120652) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911309471) (lf 1071986461069115452) (lf 105015911309471) (lf 105015911309471)) (lf 16443613413) (lf 3162479)) (node (node (lf 10847144904496058220550) (lf 765686707470549000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 128107132035269) (lf 1144045712696983758) (lf 1008922877850550356))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 765703206855852070) (lf 16040419495) (lf 16040419495)) (lf 680007) (lf 8120967233)) (node (node (lf 14027071629) (lf 123157785346106) (lf 14027071629) (lf 14027071629)) (node (lf 11511056563710617518104) (lf 8707655929791062081578) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1810637) (lf 3244349)) (node (node (lf 12550627467) (lf 1062965520469164052) (lf 12550627467) (lf 12550627467)) (lf 4362592305) (lf 16040911047) (lf 3219847)) (node (node (lf 31338833174537) (lf 765699906978791436) (lf 31338833174537) (lf 31338833174537)) (lf 44535388872717) (lf 16712114405) (lf 86871619387416))) (node (node (node (lf 13490266249) (lf 123156577386536) (lf 13490266249) (lf 13490266249)) (node (lf 1369129474381414440) (lf 104464342564920) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1777753) (lf 3162383)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 1062946276330897456) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 843877) (lf 3391821)) (node (node (lf 8191210140077751713934) (lf 116009885696042) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 46734412161093) (lf 1117020816129425608) (lf 139651063988252)) (node (node (lf 128104984289447) (lf 7010528436916257636364) (lf 128104984289447) (lf 128104984289447)) (lf 8117504253868195217548) (lf 17114783927) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 1144006672784883740) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 7231979437793722482700) (lf 59926672416811) (lf 59926672416811)) (lf 1513262256791060552) (lf 2089211)) (node (node (lf 9887797121270128132100) (lf 14227767340) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16443138197) (lf 8560081973902582349860) (lf 16443138197) (lf 16443138197)) (lf 9150593986187708924056) (lf 3522847)) (node (node (lf 10268893319) (lf 139652204838996) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 1062953972912341052) (lf 69823216672799) (lf 69823216672799)) (lf 7047258181) (lf 3440993)) (node (node (lf 1351717) (lf 116011630624828) (lf 1351717) (lf 1351717)) (lf 13893165191) (lf 13429720636300764741676) (lf 13087719478))) (node (node (node (lf 11074084997) (lf 92369580261406) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 882793497827508244) (lf 59927477723149) (lf 59927477723149)) (lf 1744981) (lf 8523735103)) (node (node (lf 9597722761) (lf 116560447045686) (lf 9597722761) (lf 9597722761)) (node (lf 1107989974220161174) (lf 8560081975002093977638) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1810525) (lf 3211569)) (node (node (lf 972861642219094152) (lf 950340894765252622) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866527) (lf 16443547813) (lf 3342703)) (node (node (lf 15503532199) (lf 855758700152291336) (lf 15503532199) (lf 15503532199)) (lf 7969930299079227113608) (lf 9224480056519836713138) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (node (lf 12819161231) (lf 93469226237994) (lf 12819161231) (lf 12819161231)) (lf 1827033) (lf 3252619)) (node (node (lf 14027202697) (lf 9372062984415078187066) (lf 14027202697) (lf 14027202697)) (node (lf 34638710399027) (lf 93462515351594) (lf 34638710399027) (lf 34638710399027)) (lf 778271) (lf 3408193)) (node (node (lf 10478164998020038606868) (lf 1004399484933111844) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 11806208975238779568176) (lf 9076870068535266164902) (lf 3506559)) (node (node (lf 26940786647049) (lf 1098966279404814348) (lf 26940786647049) (lf 26940786647049)) (lf 100344237589254090412032012) (lf 2007253) (lf 954846689523761176))) (node (node (node (lf 1812062219) (lf 1008906378532012076) (lf 1812062219) (lf 1812062219)) (node (lf 1369129474381414440) (lf 127554087092284) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 5973385241) (lf 3178773)) (node (node (lf 10182728842672787832836) (lf 123158724870216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 1044931877553012784) (lf 35738222026781) (lf 35738222026781)) (lf 106994141370981130044981282) (lf 3211601)) (node (node (lf 12953329823) (lf 950367284923760682) (lf 12953329823) (lf 12953329823)) (lf 97926681079912863791333380) (lf 7315742763) (lf 878301993499017246)) (node (node (lf 128104447385737) (lf 9002776796880513089548) (lf 128104447385737) (lf 128104447385737)) (lf 61028331806791) (lf 66528440393785) (lf 8265060162915189489688))))))
set_option maxRecDepth 524288 in
private def p18901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1384441c4d1030e13c243fc65311511e562b0889087670e5c1d94695908218944328c37111a30f43ca87e1059e044c43f86950eba1a14441847f113a17445c4487f828e137c5a1816910fe0c5c61788a69107302c099889d01f22e9a3cacc3d186e1e5423c8483188e1f7a3cacc37111a220c61786550f2a174c14982a5054e01240d7853b0c65220e61b888d0c4a19544418c291142311e26a8c14910721044468c3d0caa30dc43286251852051c26f87e711060b3c08980fb17b22cfa61ecc3d1145311624e860e987b30dc61e888c988717c4620c5d30c1d30fe0cb82a4987b12742e986550c1e17b44554c3b8bda183a61cc049021930ae1528c2b054d30de4518c35986a22a2330c00b0e321982084c5df021130d632b888c986714bc28b4c31822604ca044c4df063e0222617c4e5067130ae02481ae98530cf46164841908204dc42346fb8eba1bea60ac6251797174c31a41378676060409b4b418c4a2f2a09bc4d109c22d0423284f0825f04dc22a812e82fb1344270817d18292dae21b8b6a88a7115422982b8889710dc2254b9f886e2e7a424c653114d211623284730c1d21066158c0f108a2104312833d185a195c4244c0f8c4a0cfc2728c0f185130b627285ed0c910fc621b84d50bbe0fc2615c8ab185622325b5c5d116d530ae32a88a29853054c613c4e7017205da612c47f1815308e56583d913e1042621b84d50211308608e84e702f205bc0a0813d015e30825d3c5d3174d3086081806a983f03ec0af42bd886e0422082c10b020a008a15dc2bb08e60af260ec4c901f6044c5e04c1b8bee2f325a6c4e1182901c603a8b4c80d701c403580229833139430f85f7065a1922369c7590da5305e219837708851b163ae86c4982b125c2784c138b623042385c75d0e16116a608c5f30bea145a607c4730c911bf63a086fc981b177c5c44c0b81f604ca227c4e117650426084844e981315542bd4c07810a008a602c5f10c1d300e142836497ff139c5ff4c01829e008a5ffc32516812e9e21b8ba6971710dc5c5469f8dc21a7a5fec341057d2fee267842d09dd2fe625d863497ef1a6415a86c78ea21b1a5fac71f0d131d443444bf38bde17ac28b4bf189a22fbe31286348e8f1d3c3a34bed89ca0ccc0b884bb0c912f1e5e386948c53120c26c814d17b205a2313c6290c4e145a5f5c01b014d2fa605d840c97cf10dc269844e97cb10dc227444b870a112a538ca7706b229c25f1c43708952f862c3873297bf052c17f815e97bb057c5edc68f0d0d2eae0a38113175605a25ecc41f02652f5e0898bc297ab187c268863497a7153c297857a97a316c42d98516977703ec2198bba979f17b45e6c4e50c3e19225e5c29305ed2f2624e813c978f1d7438d4bc582a202bc0b74bc188fe10cc5e0475b8eba1d6a5cdc293057d0ce619c8b9a977b13845de4bc389be0c3c0a681688e071c0c3ac86ec8e0b1d443824bc1888e04cc5dfc7030eb21a1a5dec49517652eee2238bb98e0a1d44348815e976f153c3234bb58b8e173c28b468f8eb21a3a5d9c4d109e12ec634a875d0db92ebe18982c914ed2eb60a38b431757057c5d4c6950eba1a325d3c4d5091e113a5d2c5ed174717645d0c48f0c1d069601c81a4973f134c1c2844c973b0b4c24481348abb15742ad8474973718ac5ccc5f70c912e5e28e86030ac9017e0cc855d00bd2e5602180a6972714bc2bc47338a5e16a2352c6a50e9e1ccc2ce473b8c7e16b2358c6b10c7e1d3c39d85ac8e6b09dc39a86a29723023c25e46d58daa1a925c7c49d027d1b6639e86d8971b174c30f8634971713342274b8989aa18d2374c7190dd12e1e35686a0970b151c2b44683810e1a0a5c1c39d004518561b684410701027603d809c80bf017c0e2460d8c1a118c30a4b818d821cae3a7872a82ab055c0aa802296e3135c31a46d782aa0bda32cc65900151b563a786d68cb7196c398859a8d872dc413e439386de0fcc1c943f1891a113a1f4c3f107d212f2345c7530d85199e333868a8c771b5436146338c6612ac31d4b7f86de0e4a5bec6050b852dee2a7857896f31b9c3a4c73d0e911b563a986d496ef167413c87310e6b1d5c35f46658cca1cd2356c7530d59197e32f86b096eb16242c584bc96e709e45b8c6ad0ea61af235dc7570d750a2e077828a96df0dbc0268541071d2db61b7804d0a820e42341c58d042d198e33186828d731d4c35c43c78b1a16a2004c19503b20ac41e38009051d0ff626b83fc8ce71c643394b6b89aa113a5b4c6710dcb1d3c3724b67832e01342a081ae96cb1d3c35245958b2a024410b4b638326014c0db4b618eba1a525afc5390c612d7622d86990ea21c3a5adc0510a8e06da5acc209040614d42bb46f18e821bc25abc4e1092610bc2774b5589c21254278472189c61c825a9c15100452d461ac82d6878f151c0dc43c1878e11841e04b4f893604fa5a6c49b02812d2e38e856d8eb21c0a2b5c56d09ee15aa3afc7050ea21a421efc3cb07bd10862718399079a108420647218732104237fc62b0c951a763128638883f1a543ae868482871a74390875e8277050c232813a85eb0ea41bf841f0dc61d5c37f42f385ea12ec1794b498a6215da5a3c5a50b4e145a5a2c2ff0606221a5a1c4df028e2cfa5a0c15302e12cfe1898089823205a2042c085011212f259ec18f0349) (ReplayFast.packedGroup 6 0x118c1908b9a9683054c5a04c3985262d0415382a501ea30e2653c6370a6e2f34614864a994b2d843f04ca385020d92650c24105e531b60a187e0913b0edc58847e1829a31b23efc7e10fbe120c44e47e188fe11e43f0438f8a720e3a64fc147011132760a3816898a7131c1ef8c530885326e07c813e99330e642054c97968e22843184c95828e057a2dfc5eb0b7d324e023838c992311cc09e4c8f8a7a0e42646c3970e99322e1c8853907f132265e384ea990f187c2f68646990b166431845738ae6145a641c54116fd3206239814098fb31f42234c7f8d2a31f62b6871d09d531ee20c874c98f30c640a68bc28b6316cc2d88bb498ef161c2d44c758d1e0572639c6250c6d2fd65fa874498e3187c2fb83430c9131be08b82cd184931b618e884898d7011c1c74c6988e605c2377c6ef076117e625b83fa838307042fc855e98cf1834632c5750ae60e3a3aac755025d318e31b8635097a14dc2c585a898c31cfc1e1475986821d6262fc21305f131761cc840c98b714dc3084c598106029a62bc49509d93156089814702cd314e37c87068167131c1bb80b30d293146245844e989f048c0114c4d868e2f3a616c8a10c692fee26884f28e6b1cd459e40eb850603aa381c70307612eee2ef8be2976f11445b782aa97571664319473b8c3e192a388c4cb01f630941bb873a8cc319843884b5b892613b23aec533071d1d660dd82c28eaf133424584ec8eab181422347538b22085a3a8c30b18351d3e30f86468e9b0f2c2034745898a2eda3a0c29305751cf62e8848f0c1a2f8c5f285730e791cfe23786128e7b012c1c7473b977e1a5239bc57507811cc6005867087130e245f146f587ba101c37d86f485eb0db417a472f89be2eaa392c4c917751c8e2a2873a834b14b40d2428b832a0a2a148c1db16b505ae26f816a836706440d9428f832a0a3a146c1950519083e0ca8290836f06440db41b5832206d20c9c193041d08460c9821086ff0db41bf438186da0e021c1c36d0705068e0c781a28353063c0d4440989b61022223c433088d110e219844282db137c0b6416789be059a321c4dd0c85101e26d8406834f063c0d341a1831e0682005c74f001519ae3a7866a8c3b1d5c30e46598eae196238cc7570e891b8e3ab86e28d031d5c34046a38eae1a8a38bc7570e611be63a086f88cfb1d4433e40f38ea203ca386c7590e191bde3ac86f68e1f1d7438746d18eba1b4236dc6db0e7d1c5636d872e8dd71b6c375467b8e3219ea336c7190cd91b3639e86cc89ff1d4c27f47138ea61cda33bc7530ced18763aa861c8bd31d342f444ff8e4613fa388c72509fd129638b84a48e1f1c4c252470d8e2a129222dc71108b519f6387845a8cbb1c3422d40f38cfa03ca005c65d00152f162a381b9832206e25e1c11902d3137c0b44bb7890613ae26c84ea88971234269844a967f137c59f488789ca221a5d9c4e117f52dae2728bb28dff139437f438b86de0e2a1c8c36f072116fe21d85be835f065c0d741c583320712279c4e109e513c627084f089df138427744ed89c213b2228c43708a1113621b844c871b0dbc1c6438f86de0e3a206c4e3081913d627084f487430dc41d042178336085a207c4e3081d102e271840a8823138c208441389c6104a327c4e50c9d191e27286468c9713943254299833a0a620bac4e702e905be273816e82e3139c0b8417389ce05ca324c4e50c911936272864c8d07066c3414595833616520bbc4e702ed26fe0a6889386162122445c399084e0f12443c5f5176d220e30f88408c53138c1cc8474883f1b4c34b43af89ce2f1219cc4e50c5626fa059c703075d02be05780b300450b464328339111a220c31482d1083e123c24a8499110d107e16886291106223419c88651116228c449888885a318a4441888d067221941688889083e228c249848b16d5212626f811302d11b8626480fb17bd107e4328339111a1b84441862911120b4427288a30fc613445d9841f09d918a644186e1111a0ce443288490c52123c24c888916d60b3c3f14b6b8fc6227c5e188908c5321243148888914f1f8c07d889e8c53222c30f8c2d06161f8c1a38847022618a407c80fb16d6227a441c88d1106127424b88491145220e3708c0b111a1b8442484e51106228a424c65711511b86446833910ca212443f88a7091e125424c86e1110d229e432888d109221fc445888d1092219419c8889111e228c449c4d109c213b422787e3083f06042178847083e2242424c88d1126229c24e84971091229e44988a71145312e446887f90fe22aa450c6230c42145a449c88d111f195445546ef8ea21bba222c43301f62f7c3af8444910f223c443889d0fc21f9e03182cf11491b8637082cf0caa1f9a370c6e10caa224a445c2c5059e310c3ee46e18caa222a349c6e10d25224e3f3889311422f0e03188a5899203ec0978bdb17bd107e2438063022604d420f8bc2909321244524c498bda3102605c5ed17d312746204baf8ba618325ccc4e70732109c5f4410989220422420c4e7068a2e6234ac43308890ce634a84d1182a1a5442084d1111a302c43f8625067126fe19e86488673219416884e1115222ac3f1833d06721924440846306262ebc27680dd085e26fc031889085a30b4416787e4987b132461bc0fb178130a62c38c1098171a545c4c497114f)) (q (ReplayFast.packedGroup 6 0x1aa538c43906e212742f6847494db29c41a6834f14d935ae58a8a0d07b62c3a6b4c0770861359e20984309acb19443e54d638ba618ca6b0c0730af5357e24584cd17c535761b98371085202f420649fb83f606ba4f4c9e913f5329665287009ab7067c5af823b152904862fb812087c7130c20c83cb07c632b26acc36f06e201d424d83be9957105c65547a18f42355e24e8c429aab07f46154121824211d2199c3331805224e44981689aa704a423a4d5186862f3a6a7c32306cd25ee1988c0282670b4c099444988920e422b9c5710ae51c9623f872492e7153c2c7851692cb125c5b5495f9a9e0d924aec95f12ca25ec116895c92cb086c4b2495f931e257c11089729a9f0c8c3414393808e14e41c94d4d8ca223ca6a5c1fd035d35261308208852306740cd82fa832306441484965843225926a3c53b0c7133860228ce09a8b14d449ec045035d24e61018864926b351449c893d045a24d26a2cd4512be08cc4b24d45845e08e44c74d4380e606326a0c53503fe34be01f81ae83f307e46974d3f8d5219b40324d3d8cda1aa269dc57b1a7314242d44d03843a340a69bc0590ab2071269ac25306c934ce2e6851685970b2c5e14d318aaa0712697c5551a5b01640e24d2b907a20e4328883a9a5303141b54d278286190a692c29d0c692e1e5c38d1a9a4716ec2e1481f9032195440f4d2180a23452040c0810325347e02881b89a3b15142b34d1b80a6345268cc0590045345e02981b69a2b152c0db4d13819e082a5bbc0530a8e06da27dc4f709f62dda688c147098a0572656c4791959343e2b38d0d8e2a1ada685c0310341342624e86129a0f126424e80789a0701f46814d0587722dba681c58504f62f1c0c94d0189ee13ec2cf46eb80ce1bac3374cc9865e33225d9c497030e2eca67fc39708361022664c17f199133f6142818506c52416239864704c2192247dc8fb11f2106c48248fb8832107447d4cfb881603242094cf9891e13542e88be287770eec29980410721316e2978c5a811703d4045802299ef280c54c823d160133d62c68cf38a7616a2678c045014d33be06780dd07ed33b63cf8763059a1eec3cf8763186e1dca675c4d509ae2dfa674c5390a7a18ca503caa30472282a4f5c9eb155e285c1178afe93d733a4503822d13d533a611c8233153d339e26b85a70c6d1e564328795115127a64f48aad044628524f4c227044227a24fdcae513f608e45494ce5855603de07b829898272f3430f8c1296bf33945af89f5044a27925afc22b16bd339650c8ab104462ba254acce5044e08e454a4ce593fa08844f64b07830a1f7a57cc1cf03aa2a6255bcab715f22bbc1138a2095f308a411f89f6956f2c7c570822b142106b60d685dd0549192e29d864b035d2a6e54d8af9156e08d45544af9845a08c458f4a9b95362c1c11d8af899c700fc670c53b035d31f623c8c7c99bf1824506489388f2224a66ec189089d336e298857896bf08f454845db89aa176c5af8be28c97004c00a8c1082c7132c04d81628c4f192c32685f50c4d0ade0c88195056d0f8e1f1871c98eb31d434b4b9f8b6a1bfa099c48902652d4e25584ad05f111362468b9e8247010c023844c815f048c0574207914218da092c52f040d02be057812302ea05cc0928b5299b302c405a802297eb2fd46124cd78c4e33563248c139826192a669c17f064a0da21cfc4b707e905c60a98172816f0e7c05b840c8247053c091817099a3135c5f74ccf88f2131434b8b610d1e15b438d815d0d2a0f5c2754ccd8ace019c665c66d0e59313e0928c4e999302e40b94cbd899e32f25e1c0fb08fe051c5e14c69865e2fb605c817489e331a4278846308ca2fb2634c4ad09560ccc63483330c9113d6249842f09e930de2648117186d331e0a38848997b10b42794bd98a1e16a25e1c11917b22f0a547ca8f198e32f4568823913e5331e10c822f045a27d265ec2210446280a547ccbd1532278c1138a8e997b32f44f082331521331610c8231045a2ba265fc221044a2c0265ec21d0436279256ccb051416089c56c4cbb82262f6442445538aa6154423a4cb98982111a36ac53111410f8e37b83e28a6314c465f430983461b541844cb7822e04ca659c3770d2932c613c8bc78d761afa3efc89f111a062c3ef4bc182261f8434c86050d1230923efc7df0fc5224e5e38cac8fbf224c41287df111a228c65888a31782220465d88a31782220407d84c9108e174c08985f10c1a183c2328499112232e444487e10d2e1a645b08cb2978332c45e08c9f02fe211a5e0c11701f6132434b869916c215b4344871b0d2a111c612813109d6170416583a90c1a21942ba8890912720943ef888d01f6132445188ab1832187c4408117112622a41668c6f17821a1c34485c10d1e15b438f869509d618d426b889707ae05740bf8147108d224e5e78cb7197a0d8442385c1028e03ec26484470e022d844498364994f187c1938ca717dd330e24a8c4299830a141948364997f14bc3194cbd8c1a18cc29786330c3e17b431a864709ae31da65dc5d3024e17c419582c30c1a183c24c85550c660d9429781f70af532e6190863306ca0b0c2978287181132de1998bce996b0cac5a04cb38ada1a2438d81310d2a0ea46564cb18ca222a2657c373097932b626084ea99570ddc5914ca98a9e14c428b4b9b88ca) (ReplayFast.packedGroup 6 0x188e20e8cac8207046c0818bc88b2b16542c68b91042d14e62ef84d50eae357c31986350a720fac31185a891630c4c18788b0992b0c3c6b9412189ca04820b6c11b02d92d362688b4c95232a446628c9515a12a4654c8ab1043e2a426e5c48f09aa369a6e4c011053136b60eb89b08b9318242e44ce583c6075c5454b35958e072c55646298c3e33922e4c605166916fe5cc84b10c510a5e2e482970b7d0e06014851d075611041c08dad0ad10c9e1938c029b8f0c8c6514c29892a13446b185d30bae369a5e6cbd509a2189431b8537179a30a437f4dc589a230522d8c74f0b6230ea6e1c5ed0b621d3a6d3c6350c1a183c2a888a094f330443a746ef89020e5c20d86ef09d5175e2eb852f0c1929b60938c2686a729e4536835314e933de13c86c10cbe346a650c323042d2f9617f8da68c9b17b432643f3994211445f283f3091a31aa5bcc52916f115fe2998390810315fc0404ca587aa0ea41bf4b79888218545bc85c4970f100447589130caa245a02fcca519ed017602f81c500ba11d25afcb87034d2a5653781c914b127865af8a95047e08a44f0410181de04026e0c5bb051d063e016818f00cd36fe00781ae9b7b14840d3413d856204f20c9c1cb034d001e0db8007032536ee18b872e996f0b1c65b44f5830213d25adc42f16b535360c38b4c89df10a42774d3d81de03fa1cdc39b07850f461e8841299ef23d44908655124932964188d4d11ed20c632986571245130e26084c3098a20c25e0c05f038a15541e14b0b832e0664101418f9a7a063a553c87b10ee194443e4aa183022d5a09ec6ad0d16347c27e828e80af050409e8057007a022a4f2c51b0a8e0eb42b346e386fe1b8c35749e393ca278a248cb0b042d0af624882bc952f11fc2648bc1194a111a2c9c593042d0cae195836693db2a5c55381d5151127964f289ed045a08bc50c49ed93ca282411c8cf693cb08ec11e82311405278e4f689e513c608fc67b49e5846a27924f6caa113da08cc5584db98bce0ae26dbc4d50c3e18c222bc45708061c32277c0bb09de060425484ad081a11c40b74c219842053c03548ed81f632ea468c0fb0e5d2326464831d061e23b2464c8c9062e23422eac655123d0e262ea848f071113be0c084ee997311e465c4cb388f632ca388c47f0e210bd601682f48c1715bc3054db58ba2112a602c48f0ba2301239fc4610e7d279611b89e49b6716d46d844ff89fe170a6d1c213012532be6d188e297cf123c5f34b4f887232ba59ccb3915da087c58242e7833a0b9a037c06f169d36c605e84231b5f0f342074dad8dc61ca26d5c33d19a936a61948ca2865b17dc196864c980f187c6be416d88d6047c6034143828605b2640c4631901317e0aa8c5f0045369e180888c888f03ec2234d9d812a36726d2c085014d368e20d88ea844b08945304da199d231aa6cfc02b0a4e069a36dc8870aee2d2431844498096112235bc6db0d6d32162e08c849b3b038c07680a9082a10226cdc5df1715366619e8b6b96d6118c5e64d9783a634821a9c34d06a629ba075c07701d529e65368a7885e706740cd82f2864313541904d958606362a1d8c397082e0ec26c9c05b0389364629c853717c5363e021810c883f04d403080ec870b10ac1c283f685d7107c1754d8d80ae008a645cc8b07ed324e1f68c9289ff13fc3a14d8b8996026c0b04c8d85120ba2221c377088632326c4c09501d1323620b8c8c9b0f0e142468b8300da0efa6c2c2d319751bbe377871e9ae70c4c45744439ae611f42638442871714e41c5476d8732109c3b64d338bba34ca6c1c3c90e1919c632f8670884b124c2124d8196460f6c50a464788d2191a5c5c48b17152e0e1b88b82842b189417c82150b5135fe2cc83e085c706ec17143bd8a7214bc1de4d7d8bee191a212c42509d935ee03b85778a5e15da3b5c3cb0ed535e618b8313118535de2ee85cd17a135d621387209ae71bf4383455d8aba07126b8c5070a1a15da641c04d190533964438cda97b301dc1044b7f99ca0a9249ec52f041512862828bd887cb163410b43e187c212841f243218bbe0c823aec3b70eb918ee29f893c860b18ec182453d8a7a011c5bf4d6d8bee193222fc45f0979328629b853908a12ede30f8636961702341374aef864e1bfa56ec41911d51d063cd879f00450c863a08be485770c84149836519420aea3a0c48d176d0b9e0cb82a285c70cd43a042e185c22bbc58582e3163d0b861708ae905be2b72170c2e705c22c22678c371087211d2505c24d0492193a4e8ca0b08822742648c46319212c8657d8b050882292258dcb1b08822c823bfcafb15fa0f54580476d878a0efc2998b7e8ed710cc263870c8ed31dac3b680228ecf1da43b380228b7b0aac15185bd05311df63be877f004505c619d8170997f02f462ec42718b9176e30f864919aa118c2ed4175824e0d040ba44ef885213bc2308465081a12e40b74cb3898e32ca059c47b016531f62608c7c992b086465f4435898a3252079c43501e529c62728a70889314f42244b938a9e2e4a634c08719e12d060bf8c68866f125461d41a5866e2d020c7c18f034931fe23c84c118fd337608e8d6c892f125c66e44f1830613c262bc4d118ad35be3128c0c9adb05ec5ff440788360e5c20346f587961bd21d7c15309ce189426b84bc80d705e408e8141075e))) (q (q (ReplayFast.packedGroup 6 0x2d4a02bc829098a002c343868f0115002e03887eb10521314005869100ae043c089884b00da22cc0bf8bff011622ba036c829098a2f7c32b8655115e23145c888c680af01c43f5882900161c7c3a2869109061314098806100da22ec20c88b909ae01fc4258057116604cc5ef814e80af01c43f588290e8a22ec20d88b7083222e402b8cc880ff01c43f588290e3e1d1420a86910d32051c68881671766025405488b3050a039a036c0710fd620a461284830262002c38f87450d3210cc26c806d116e01fc31183a50ada22e432e85e10c02231405b884b028e05a45d9830b180622ca05bc3cd00e21fac4148745082a02ec2068461188101b6271800b016e212c05d806d173102de1cc84e300e21fac414871f0e8a105434c814702ce02a4206806d884212a425884b70972318a005c0710fd6120c41484c50e0a32e434a8375001622ec0368c250262018403f88b70732109c1df8499030d01fe41484c500e21fac241869506ea1e6c3cf8cb3075222e43a284d708460f3438e80b707ee1a3c04a80a50146057468880230296212c21e83af115d01b62718829098a01c43f584830d2a0dd43cd879f0226212c05d806d116e32cc45c84d708460f34207840d016e0fdc1fa855708ce029405185a71142300425e406d80e21fac089884b0176043c24184270e4211b40bb816f02fe22cc32a88c70c8a16fc24c80e4801701c43f5800b116601b408781131682212a036c0f3116e1c1465c8829098a01c43f584830d2a0dd42e08c25026201840c388290932183c23783bf0856358c45c85991102026c1f1400b82da03cc45b87051972170441484c500e21fac241869506ea052438e868f0e361bec036852905ca22e420c837d06f22fd422c8111022a31ec204807f00150de62e08605089a2312172c61f16e1052630f882900e21fac3a2841916e222e2036c0710fd620a425183c9079622e426b842b00ae0fdc04a80a5014611543468b610292231c272861f097a1174233843d077e01b43a0414980e21fac32a88b317de22bc3f08cc9109503ce41484c500e21fac3828cb90b8232cc20d88b90e8a135c38e868f01e6128c0af888106022fbc45740f380e21fac414841b0e8a1c74347871b0df60e5c26284830e0a1a541bc8cb90a5210cc26c840719fe308403f800b02920444079815f0e1e2fd433e85bb05ca19042c085ff0a9218742f4407f80f601fc22a400b886620a426284d900e21fac3ce8799001619e46278cc50cc216e46484cc5898a13642c08c918e1e051c0554c4f890613642a480ab022619f2610c04f022a04c25c1c18b16a9022e0a5808a92cb135c60a47098992111a349c8af1ade22fa23ac5df1abd053e0a788ae88e303e46cd4455899203ec0ae444d893230ea1c2c75d0c19061e30288c482d7231c3288c47118905060c38bbc80e301c41c288c7028223040c38154829f3054462414188ea01c208dc49d184101c6459844d00d7046c4598385118e01ac347816b00e222bc0c28d4e80e312740c28829098a1a4c440830102be03e46488c4080d70e144638829098a1c7432888c5093a01ac4258697030a053c275841508e201c40a088b700e6107420d88b911760f34207840d08de155c684860f0b9e15ea0a7c82908aa11e464e88bf063a311c457406b870a231c3cd879f023a05ec0b7814f02d6127403546939052051c0a5884b19ba22ba08dc11b116516c62e88dca82370e14463811b02d71944462411b823602a40b580b9109505ae0c28829098a05ac2758cad090222fc45b85d1108a01c20b5c829028e1c6c5b0816b061633f208dc415023622dc20d80bd117511c62398c40823706143cd879f093601d4038813b08e2046c1df804b19b10e161c288c1095f061c4b2444d892e23021c2c97b070a22cc3cd879f0cae231424e85b0873b08dc4e3438780e604fa1c2c5ed118a195c4bd88b282e3165c699416d8caa231a0aacbbd0ca623120a2c0b902e103d632888c680af0e1c215879b0f3e03d43f584af00ad03d63cf879b01ea22fc1c3842b01f611fc0a288c102da212c0a88c4f08d9051623f80fb09920514256879b0f3e2d5c55084930316212c4598113070a0554036839d077e0dd434a87010e122d843338693109230941a6815e870b13244578c9505fe23420b6c79f0f3603d40b688be81eb0e1c25c84ad085611341c280f50146361c082416d870e10ac5c180fb02da1faa5c1c479098a05142158b830fd6044c5d988b3198a1a443448705184a04c4223869500c217043028375118a1264307846f077d331626281450116331445788c50ca20c9c4634cc5897612b45e54bb388f2131432b8655118a231c5e7830b19760d6c4684b83870e10ac0b6c16d095f2ecc4608185116611d632b8655118a302c463416d8f361e7c02b40e58cae231202bc49b00ea12ec25784ad0276015c038816d01c90e1e25c84ad08560e1c662446d905213140a988af02a2053c25c84b5028a12b4273879b173222ec23684eb082a106445c808b0d221c145a088b30cae195446288c7093236d42f688bf08ea1a545c18375198b02941fb408b8116057a236c153115e20a438e868f17be2d0445943b58d1e10d4045c3011101015e045811f00ad001e2a58585000d0806236846108e2119c2a98201076a15ea5e4c1b71a1a15925c8c33f179d) (ReplayFast.packedGroup 6 0x31445b5833f02dd04ce31e816d00fe13446a687e311520b4c42383e90fc604cc3a8818687d3227c1e6c48b07990f7e219845a879b134427685df066e366c0858be307d610bc1c743cb830e0d6c0ba416d80fe01b44554169858e30da081cc2900fd04060a38435175205a203fc07f0206061408041038796228a080c10102da01fc08083cd020505b62e9816c820704040b6863306ce01fc1b58baf0206175c3c883b507920c8c14c43cd9aae05b203fc8a300fe0f2e4468101111d01fe1a583b10fbe177c319810102da1e443c9807e81ef03dc14c82ab0022352a1e4cd5505490ed63108b7109410ec6142836a82030de445183b10f22195c4548bcf0bda1e4c31e8dc302020d0c622813287630ec4451897b18690ec62f683b11742227a1d8c5d10f1e1e346e143af858e045c1d2c6e117b630921c8c28717b10de64bd888c866f177c6db43258bda0ce2172cac303c22aea15ecce5136908961af8bb11685061e0a3847f11d9056600e802102b22d3a0bac4c911a105ce5ed8cb682df22a43f18889113e20946378bdb0dc105b645488a30ca222aa0b5c1471975059e2e08c36829310643a2413d883632b2099c7e3110202dc4124101908e0d1c45540f587460e2c65540f3809e0eac0338ccb0ad501361f6875c800b04cc0028599029100262998c6a800b0024002821f045216640798a7b14de29d42a08b670262071c0fe81f1136229fc52c854700a2036453e83ad13ca1c9c39686ad0cda06e41588a73053628f4096802900d10026002821f045204cc2cc814914de00240e381fb03fa07c44d88a7f14b2151c1d585251a1e0642004c5990266052407980050452087c5378d450c7629fc0048a3d14ea2a14303804d006e2de2004c229043e29bc31d8a851a8a29fc14d8a7514e60024026c3ab01a226c2004c6070452087c5378525001215ac2b181d90a8a29641268a82801316ec30385250e521c642e1400594be16640998a51009a0e8c0808a630a4a04f40b38a6b01e601146a281af14ce140430380f514760a6c52e85bb0b861d0c3a586ad0d161ba40048a5702d60dfc002802d1b8226bc1568d2c82d716640808a6301e6298411a8a5b07aa036453240f59a8a299c01b80f482cf14fc0d7804501e504f60808a63009a0e8c0998a51038e298411a8a5b03f607c44d78a57005a01440ba8baa820304cc5288541020226bc098816a8203297c0998a5116ce071c02683a3020229ac150829d1476298452e8029025a08d40778a5b03e2295c0288172820304cc5288b670202295c0f8816a8203148c0998a5116ce071c02683a300a2040451d8029025a01a4337871514c208d452d81fd14ce181c5c2411181de04f2080c523026629445b381c7009a0e8c14d8a6114ba08d41588a5b03fa299c303854702222f12026c13314a216640b389af02d605b40e381fd03e2299c52b8a5f0a36151c0b78a630a8201341c8843f020229ac30381870536297415885c51a3e07de3568742830f01342a0810114d6181c1c88b6f09a60af451d8be7025a1ff41d68a6507da03ca080c04d0a820e4421f8449053a28ec52e8029025a03bc080813d0cfd05be0b5813314a205b40fe8a6703e2295c2a38167135e014452f81c7005a0eac0b78a6b02eb0a8414e8a3b14ba04b4077817380d204f4334416f8756146c30383810ad228ec394829b0e32348c52e416d826629442cc816d14ce3514079416d826629442cc816d054218ca0b6c167135e04cc5288b6714c60eac0168599147603cc07acb6714c6149431d8a6b08821854373874901ea17120b3c16702d7296c11a8a6082cf166406880f282ab151c0298bc8829f07dc60440f381e627644eb822913b905265288a550452294a099c23b044904c601f89fa822b15a46658068822334342b440f58c0e297a079c0f314d2089c54040f3847e08ac53040e5830202ea071c49918c102ee05c8174816f0c4c1638bc2815f132407d830f05fe1cba045c397079636741ef407181f61a5202bc4d5086e2e9c2e88cf90c62012c1f4838e801701c43f58829001603e407d88bf1b3623045d388c5181a187c07a400b9052002c46084d100ae22cc0c58b8316b6113c62884f3197a231445b8477117e105421488b9099222ec659837707960e5c380870701661bec37886f90ac210241d883df10d202a40308095050e038a02bc00b1182134403887eb1052015c4638b5b116e022c425818116d6314465e833f117e22e44578cb30ebe1b82045c00b1182015c463879b0f3e022c1858bcd1929022e414814700e21fac00588c109a2015c4638b5b116e121c6c288c500db174c19b4057905201c43f5800b1182015c4258113028e0c5c0b486970d321a3c2b686890266231462b842f085a22dc45c84cb19662f7c3494057801623040c081548017015c459800b117e19544638657174a231202bc00b117e01c43f5879b0f3e01b43468b6100ae22bc04588c70fc2194442588c502fe2e9c67c804b065e02ba045c0710fd60ccc60189bf109501fe2eb8dca80db01b44578829098a022a036c00b117e015e26a879f0f36329c0b5400b80e21fac2418829098a002c34386890d1e15b438f8cb90d2a1d142e08057109634441eb83b511723344457405780161a1c2b68cb90b821a3c03688b302fe015c4578bef064a334c0a98173048a)) (q (ReplayFast.packedGroup 6 0x134e21b843d1b1d117e22e845e899f0734015812d1a7e064a260c54b1a361adc2d74493822219a2242c21b143108a6242849313e608a45014493847e08ac568448594122b5c1138b0088f711ec60b447794362acc11e8b3688eb274450244598c5636aa0bcc32702f101c623f8070885f14946524081843e0202201cd5d00290e262698388868b131423a42e593c601fa168c12d00d1085e2938b3c8207085c08189ed03a2076454f4217842e0b940ee81e5157d085e5448a8703d62a32081c1c9039e040a035c00f042d005600a806b05a20d1419384030f850d16168806b1aca1f0a168c2d1002a01ac217834508b1116e1668c1c88b313443d6844f092e2fbc62885c1173633b2217c2d11b3200521e4c4630e9d0b461e4806b002a10bc16884d10c4a144428386370672118c1f485a8888f0c0c03f442f87920d161a2806a87930f243d644038cae1eb21e4c06b0792194400a83270f950f260c587c28767179408b870a874b0c7c2f38d27193d0526267818116a901ae3e381490f8e259400ac0150f51006607d8cb6802b006400a87c68043062c65e401580d6008400a4333898a307a0bcc4e502f10086328897b0f95005603580190f6a1f0c24b87630ee60b741b7801500420f242688333021a1eec3e58a970f0e060c2798b57082a35c43d880fb147e29041d583b286671344270845a82f30ccc22c411d95ca2b541168a92821f05e408e840280d7111c03587ad003211dc1bc877308720dc4249810f074a1d8c0908344874b02bc32987870f9617dc217410f8016194c3e5810f0ec6045c1d244778f7601ac246845786de13545dd444780321f1a201c34717d901ae035801907bf1eb41bcc7c705a3195c3e1406b80321eb41bc8d7105ba1ec43e3806b0ee6121400a80210ec60b4c1e487bb021a132407d82d1088a22943d983a9075610b4527437980321eb43e383458ca61f2a195c18119790b4626583770889043e16e806b89ca134430f817d02b1006600c84e30f95006608787ad05a201ac31e85110a1a16dc286801906561e1c0bf80bb050a02e4137833f03890cae00a8021003a006419783290ef90b4603582ad05ba0dbc1958786827b05fc1b3406b80d604f43da8cc100160b441bc85e702260c740a6861b09b61284219847f0fc21a5c34c869f0e1a19f43b084030c850b462f38113063a053430d813d0f6a136c24188490d2e1a7c1bc87610c86115c1ef834480d71d8c23b82d100d60ab416e836f065733e419542d18f0e01ac27184c1027a0b4408c87c3088e0d12271c97b08ed136603f8d5b13c1130618c831b0f1111de08787ac80d704f46ab8797021e01aa23acc891939111e223889286f30de43b784c909410de626284c108ed0c3e128864885a305340a587648293144428385a91ac504f608782d10f59043e09e810f02821d8a087c7c302921e1c1bc830f029a195422383451126043c08c8a710f41111e3da8415083635643d84379827a1d8a0a4c655189a1f2a09ec14906f21f0c0a4813d022e19543e58883001504f609e834586de33e43dd413d8f6a05241bc83a5055a111c24c83450dc21a3c38e87c3027a1ec21a2c76f0caa0d143bb4379892a111c23a83790f760e963b983a500150de624a8447022e002a0a4c14906de33e43dd80af0ee505263da837906de1e2430f8cf909ca1e0c16e876502b21b8426884d70d1e1e143c0871d02910de63c384d908ea1dcc1bc87ba89b319543b78379094112e61b78cf90f7912861b78cf90f6d11de1b780150042007400c8cf90ed10d1600a8021003a00643b38345179d0e9616383a488eb0dbc2ec8d5e88db2f74618445b89e2116630f815887930dbc23a432b8042144c14c80150a2a174c153810d02f60f2205dc17f01750a1e0bf832b050d11360a38ccf193d111e2f8842f89ce049c67844098daa18da203c25906c90a1e2e98d6306d6175c30683b5050e03dc133cc3f185505464d981d31515051653a8a3d025a26c202ec17f09ce02e40a28cc916820a1413384b502a21194239805d0a12156410b826c84cf05fc05c814519920a14133826f02a21d4a1e4c5d31ac618342eb83c906d50cfe143836283130cfc5b5416f858e0b243f241338c3e1b6a081c1cb15e902ce38480710a5213fa045c04317d6043203fc07f09a2022c5ad88908117040c2fe813310fe01fc0c4812b011614e43ef408b80fe134403f84f300fe022c214889a811704cc45581030ca622340c4812b085e0e5c1d185fd00fe13440b78415104a1024265818b18a2229c44f80b31966101c3ca87010e0e018414386fb0df2022a0c4c1890fc510be03f837508ea10bc0c4c07f020617f409984470312312a223cb4d00fd10be44f8377088e1f7c204842e888f040c2fe813310fd10be5fd807e881301fc2168896876703ec264848508120ecc3048603025e2efc22344098dda1bcc2b686670ea9101e26484870e0601c2081c103080e22a21b3c32f06cd101e03f83f583022ef20b6c1270be21d62081c8a902da1de43bd810282db05b403f8495112e0fa6267842d09d905b61e9816d111a01fc168c4d1170505b60b6807f069613440a08b5b104a1f8c1bc82d10e7a227a1bcc4c901f60c5c6dd835b030d04ce099837882df01fc3ab87df09e504ce412863d02da187c03f84d11a9a04cc42081811102) (q (ReplayFast.packedGroup 6 0x11ac088829d133a264c15f82af00150446234846b0052009403f8233022206c4161827308ba0d7430789a9133a0d9430282b31169044612b896c81ff255c1ed8952810700a40128591033609cc155825701fe020c081c22f0466258a07fc43b087232a2041c20502062192018c031005e2522034c1eb12c100f614e89a8806f0744158854b036900d625986468053087403f4025804a256c08a84b3094e18dc0d0802512b633840148979007a25c4234846b12ee0d6401a829d12ea00dc6a081f3130625ac16082b10ba6182445a4037929600944ad8035053a25d407784b3096a0bec01481a112f200f44b8897706b2223421b839312fe00dc67081c708d61174494813f025a1fb418085d301fe1fe433f86090222260c0fa896a806b25e401e897112ee0d640d08437072625fc012895b19c200a44a5846b08ba262401a84410a521fd4034813e805300944ad84b3094e34940144069838e0684012895b032e020c6a081f31282260c4b5860716ee07dc2e2403592ee06840968929019e2562014c94b12ea068c01481c712ee0d2c0d0802512b6065c0968929010607cc0ff894112d6260c1588b770d661b3430482d88053068c0e38069129625d40778977069600a44b582b105ae1b2436586ad0d161a041478d3d09fa00040dc40298346071c0348975129625dc01e8971004a256c0f981f51252260c0148d3d0cc61b3c01a4093855e0b7c182828a80d3068c012895b129625e425984b505f625d44bb81a108d6117403f830103f60ac44b581f303ea24a409f8983012604b403487ee83f700944ad81c712ee0d2c4bc803d12e20a2c34586c905b22d44304812d1306350449441a3804a256c0d084b3094e338431b41a1807a25c44bc8937033f08cc03f411589660a842538634812710dc233845d07860f141f68c82807b024c494802512b612d4259846b08ba00f4150853f129604540d7863b001a25e449b829d02b625d417d8977027e04b43e787cd0fa2075c0f782fd05be25ac4c187d312fa0ca46984115812624a4012895b007a0a844a58029038e07c40fe896b12ee260c0288547022a25fc1d582d10cd21ab40dc82b1053a25d208ac051004a256c150894b005210dc5b683a3053a0b442498974807b024c012895b086e119c22e8989022a00f40e381f103fa25ac4bb89830a3a181c0cf8c8316da0f141f583ed12f2261449b823f00fd067e4c1854712520144012895b12fe0eac2b487270d5a06e4158829b12e900f6012895b00922624494846708d211745b381af12fe25dc29a89830c220f0c30381ef007904564bb80931252252c014802512b610dc235845d025a04fc0cf81c703e207f44b5898300a2151c28e8607070225fc5b683a30229067e0498929025a00944ad843716ce25fc2208806812700944ad84b3094e024c1508d470261064e25984a70c71024e4a58977004a256c01f81fb086e11a422e81311a822d9c29f898312fe262430884410c0e21d40ec809312d501a621b8068827311041ed8894812710e421e819900b2008c25a84b101a2031c049402592ee25e40128971045a077409c86a30d7e25c44bc835904f104e6012897103ba25e411681a1034604e42938984827310dc01c803112fe0e4c49b4025850a25e4012896b049225f41a684b509660be4235824b02ee250423384b1049a104c4c38469141604e431f8854827323244ac840101c22602034c3a307560eb44bf8c93130101060278066807b0eac43840358c120d7416d4025839610dc01286a90cda00d429685270a5614844bf89851312260c1c983bb126e24a4018805100ce01941d1812d0892252a01ac0350082093c0e5803d126e01a41588975033a010404189790362067c4b88203045a2192020c02500d20ac44ba843b055a10f414c897905ba1a9c36c804112e20d6411683068083072c012804112fe00e44a08b5f130e094401a4069804a1a843568035039606d40d9854b00a6261c1328940807b2564034819f027210f4155803d086e138209cc19f039601a44bc8239027225d414f894b02b60d6c1844139836212d42598437087a11a4235828905820bec0c9894b007a043409c8958832710f407c85bc80d30094020897f00721aa433681cb036224a4028806712b224a41d48981033e25e411c80e112710106354866d00d224dc02086ab0e2a072c21b8193051a24a41dd83b91306323c2a38b9713110a3601881cb086e10f402884cf00ca252c095810c832701a449b80310396064c020c041009624a44a58051099d064e35587150d5219b42588437094e064c4c185470ace0e8c645838c832710dc1dd857f12520e8c028806680d31aac38a86a90cda072c21b80470326260c1dd857f12520e8c015805100d20b4409584d31295064e21b80470a8e159c2b283a30c0e323c4c44025804a072c21b8192806b072c21b828d0d5e1a8c01a81938a5a149c4bf8985072624dc685823912f100d614686af0d4600960c98025005600d4494894b09c62562146c97d0566072c21b828d0d161a842788bc50372260c27b8193007200ac4bf83bb125113c60e58437000201440c98dbd125214b44c183bb12fd0a364bc897d056611a423581b10586072c25a84b3087610f417c829912ea06d416f84fd0519020e01d8439087a020c6c644e3886e10f4270c1390219) (ReplayFast.packedGroup 6 0x247432b891885b7050c4784075893601d43b6417b830a12746b18c41175e064c2eb817b1901050e0a1828f830a0ec2145c4191231050e0a1828783160ec20a1c143029f0c8c6014143906e2354403835b050e24641ad82db120e174c6b185d7051e053c4bd814b0016216c08b8319023e105420c891f05161eec488861b0bce12641cc81430952369a0a7c329029d0a2e42d828b11f90d9e2548363896e18d21adc91912f60d8a16ec4d70ba6358c2d38da685b70b7465e82da869f053430d831d02850b760c582db87a6246441b810186fe04041a78c0b06b504061bf82db12f604020bdc0751ac10406080885b02f60d9a080c363093a0b746ab8be9175e174c00584730bd601fc18c811916fe0c040808d4119350dfe483837f069e055c1ad437f85b6241c1bf8c190652053c1b1437f92f6201c1b184d70016174c31a807f0c2e0c041b185d30296131416e8285050e0d9442d830b18f21cbc34b80f90da632341534363923e194448e415789ae2e32051c0a3079e055c0588da286b723c432b891c869f0d3c48f4359882600521a7c65511e1053e2e98845029d0b6e16d8906867f05fc19f42db89ae0b6c478865705850b6e16d891f064e235216dc65109ae0b0e48e8c1511a9053e2f88c430ba6358c3068365058612642eb814e836b01d40da422d976a18ca10cc21905b608b41178a1c85b7281c5824219956a2a8c11989ee824710dc0918da4823b047416d822104310b6e16d8aac869b1b0c5bb432d801a005c053430980a2151c6664307819e0daa182c51d0c060552079c02d01e50bf6310829885f72e0413e42f9819609aa17bc9b715d60bae6cb8ab885cf26ac50d8d9713e10b7e0fa85551b250b6e08e821b15390866572821915f90b5e5298a61043229ba168c37106e6102c00a423f81ae0daa114c22900fd08d6168823f140208d4507423f847e08cc57b42d195e6283411b8b14852b0a5436b42c1810e1a0c2c98636857f31e464f87f28077021c01d42b397e6184a157c1af06ca003c65042ad898e11ea14fc4d50c42172c31a428f8026007c08682e6851b136c3b5428b883a047a11ccad90472287410e8aec847308cc10d89fe845308a411c828b043a1212145c23915d208cc4fe4239846a08dc10f89f48023006c00880a684272fcc307403b8076029a0fdc4d508a107de0a682eb18f107161bb841d18fd07061e4844e837329d44d881ef14fd047e0898483068901be08f806e836b126c4454143881610342d580a90286190a0d4c4cb1759068e458884d061a2142042c085172906862b9860c833f1494019837e8327140469c417791fe0ddc48c417587ae23e20b7c4d707f104e629a81fd0af5049629a81fd0af1045626b83f6822312641df4103802a335c2db40ff843e02045e3827a813f0cb40054029805226d204ec1e714a5024e111888c805300a45644083951e01fa034c53b024900f6548807e805f26e40ed8afe8053079c54540258fb6206c4398175107d008e03f8103010600a4012846708d201a4011807f013a03fa011c03d00d2008c0418029004a21942338469046603fc5b3894f134a14ec04f899f005e06bc2af803f04aa24bc0798944807b01a401180830052009425a84b3086e119c234845d0126044411980ff16ce253c4d2853b013e267c0d7855f001e00fc1f2892f0736094c1d582f710de110401e411180462194049c09300fe03fe1198237134d024e034808300520094233846908d6117404f855f038207cc09f8093033e2652049c273086e024c11986091349024e2fe8093111a1f7c1b5409d813e06fc2af409385a605bc3ee4069894e01a4259863680d3067c0148025013e1554259846908d6129c31a896d053a264c16089950562002a011c023039207444b0802303aa074c0e8892d1a82266a011c02300fe08cc4b640318afa0f6c2cf40238062008c2aa809300d225a2049c1dd03c2266a011c031020612d401181c7010600a401284b308d211ac12a82530c9e05dc04e81c500b203fc088815b0126258a088c821104e0c7c40940ff92ce077c498409d88d600a40128255096a094c0bb808308d212cc327803100460a8c149809d0466056c411882710260c744b381dd132d02764b181dd1329024e0ef892e8063008c0e38029004a066c04a84b1086e129c018809f0126027407f8dbf16ce14fc1fd89a71352267c11b8138813b024c497809303d22652049c029004a00c401181c7033608cc0ad809d02220a7429f8dbf01fe24ac49683590126094c4984111813e064a07fc439087a00fc68c409d813e07a40f6819302b608cc0178095053a26444cd819501de095407f8943133201ec027809d06da1cc207fc4b1086e129c6418b6d076e0fe204fc19b087610e42c6853b0a2d00c62aa803103d207b44cd40318aaa00c449981eb125900c60e385011a5d008e01480250062020c0e38023124e07a44a640238336025425a84b3096210e421e846908d6129c01f80590046095412982131b7e193c0bb895116ce14ec4ab80ff07f608dc4428843063a2262018c19b087610e421b8031129208bc0f081df12aa249c12a8555077624fc4a9807b0a5a06a43548673013e03fc2c68c328107020c4ca80830222265c139843704660d3c4468b0706c50446014825b0049020e014802504b6020c03f823308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5020a9c2ff11b5050608584cd1a9a111c0258c71124a042c025890d10be203426584711b7504d6139835d083d049e1b8837306b1042e025834b00be006402581b100c7187c6064057899611b2025c04b00c6015a080c0770e6d018e2ec8b8b0216357c24a875707d20e1202bc04b1986012c0a0804b18ae1054268849500ae00640808b5b07d210a4483885b0016201c47e8911062604645a182c7090e0e5c34b86990d362d8434786890dfa1b7409a874d00da0b0c031891f05fe186c16d835f1a0607da080c4bf099613b421689068097006402b804b0202049c26a81090caa30540ac41278202175402541018bda2e8c6058bcf0616321c025885b0202201c08f828b0b6a2442025c04b180a2462025c4a10696054c48c84d50212063442e8d79182a0d24025812714ed054e5d28c0b117a2014163815305fe0c9446941538696302c0c68a74825f0c4c1124127824e0b12078c19d187d015e1fa8056816f06046284057803202dc02b80f10caa2d12078c655025e3014078848f08ae012c6028ba701f2174426a800b11ae1efc43b814b174617bc2f5807f07021b7c347816312120e2464b404b974e33e402585d109aa2e8c30685ef0bd61efc2998c9718c9015e05b8655003202dc09784a10ba2015c2258152825f195448c40b787ea02dc00c8c4d097204bc2ea8153021205665d380f9091e131462188dd17be1a44344800b101e120c65b412f9236311c46c81091216132c5d380f917be1a3c36f86910d121a3436282ff19f2012c2e8848f1016310c4618cb7061a0b1c229835f025e074c633887882a718940a9829109ce13540a98437174e33e402585d1091e083c34e838f16ea36445f9860b0a2d05262068014824f0b1c1678866816f00640a483d3189a02dc6da8057174e03e46da8109180a248c26288dd1206203c0058bdf090205ca02bc4e702a6189402b40b78202246a057c4c90815006609384d11a9a006409380b702da0394057815f07f62032057c0b702b2237c40880af10c505b605b83c4803302dc0b6812709a200646a6880c803302dc08b801910be0694005416d816e05644924169895a2fe20afc311062e214200cc3af0031049e0ac80b702370d2c02f411781f60a5a078c315062222b2059c23d13b1006626e847f086605a408b8019058e179c18a83c90d0a1a1c344870b06da14a4362875b0ada36e415b80b3056902de05b8c57092a330c6e2800b023605040ac816d01e20fa4214814b0c360ebc40088030fae0a3415f411b87ea02da078c3150bce137421987f10f461e9c23f8019058e05a408b86850d0e1a241e486c50eb61c2c2b68529056a36e4059c54d016502de0ac80b7093a13242e98d57108a002c078811b0caa0c5442e814716861a5c5b0807f0d1e1b74181815f070203e41c388768237355c00585d3108a12744308313168601fc5b083030dba2eb41c080f9070e21f2078c0b701e2195419a40f18f961f2408d40b7887e03c405b800b024e05b432a835b101105b64078861015e237205bc0b70caa0c5442e83cb101102de40780b710c103c6264844902da195440488d701f6052c17f861b06222f7c34686910da21a241748019051203c4005416d8992203c07d88dd17be1a443448019001605b4621887d09321f9c48144498ba6068c0a9833b182a18cc232847309ae316c10a43358f861efc08d4127866a049a14bc3cb06a2051c264815f0d221a2423f872f06aa30c2107c625052d049e2e98c3881e317c40938bfc816716ec23f84dd099210cc05985c30c321d0c321868b0b06083c07884a488730d04536440b977232ca1fbc5e709ba327c08c8b5c803311fc00c4319822e0b1c38841a382a60cec613415998e2056425783f682b3002c18c83f7081601fc18184390892217c0a381a309922d0c08c8bad0d2e2d8444980f90d1e1b7420a8d9502c202541c0890d0c3e139426b81590c3e339c3e2887b19aa01cc227438184ea0e02227c283087a039c132874e88930c64490443d88c611cc1c3443b89ae187c67386370c6a16946bb8a78887301fc181862b08160c64264833d06f2002c42f87c50dfe33545d683131aee33a458d44138e2e1672205c10f07ed0fe61a3818116d50fde1fb8319101a0fe418583fb8796217a1fccc1b07ee0c64005880d016e217a1fbc8830632303c1e243c9899230945df8070878b236c00583af10190eee51e8a7b08822a121dcc4a90b2d0ec61a3826c873729d41ae8a6e858b1fa416287d885530434154438d8b6a00545e84381858a0d7a18ccc0b06310d6e42e80af11ad0c66626806d06b635441c087d706322f3a1c0c34b031a13245e78c8706160f2c1c084791002002c26b8b4302321a5c1a2868f082a30543f8825104ca362416d4381979e0c2c1e5861f0ffe135c5e5435b86b61f5c1ad806d179e321c404847906160d0c2da800b1006046420c834486ff31c4005435b979e0c2c1e583198bda0ce41a18318851b0a3434b4319909e0ebc00541b186322e240d842db82960bfc0b041b185b60c6448e81b10ca6247c30f87bb0f720d6a0d8c2db100e2474169831909a2216c0a381130ca6247c1bf800b0bca2cfc189869916c21a2436386dd173a0ae403081b116b623f4099806310e60824139844706bd0dfe48e865318e2247a1adc34719aa17745ea431985b6) (ReplayFast.packedGroup 6 0x5ce00180c1008105ae4db821f138d05960008c69000235140fa8003018209aa0a9cb17162a2b045178b110afa054a0afc1ed03a62b220a8c1d1137904d60f48ac0800f26dc4e489b504f21b0435e865f0d72001a01bc9c9137a26d401b89ba822f2dcc6cb40ad815a27140f48b12815b07b40f589bc808328bc58a80ff15bd00e65738b3101fe28d2000c001008200e2000c041153200044dc81e315e50106000807f00820b9413a8173007a033c52981c9022e02b40b0411783c208c459840ad85ca033c0fc825315360da46b680a78c7e23da052c1d11549013e02789b303da2aba027c1e103be2712020c001008226cc0f48aa4808300040ef81dd137900260a881df039226d2000c009000226e401cc2e5019e29ba000c00905ca000401c80cf14a608c4540400180120b94000802b1365000600082e50057033c001c36b073620b2000c0410012270c4e389c9005626b4200827b0d821af45b28677042e000400180ac805700244e389c90056057c4da402b8a4e15f401582170002013c68a404d880e20b41ab835d04b22c32023cd1b1461010600482e501ae034c4d84039936608c44e3402b8afa1a92004c2e50012011c0158afd160629bc0608a2b1b5e045a015c02b02e601fa015c047007a01fc0158ab1155a15f40cf8a8b02a605ac512402b807a0b94004804700fe01041e9802b04622cb4052804d159601446cb80390d6a2c9c3368db100ce20d41d1841b0afe1d5c41c404d846200f40ca8b14808f002402383d315322c04581857d0a4e367c35586650b35011e00482e507da0f4c03f8173008e2ac4555857d0a4a01345458d970cb61aba026c19f0079011e172807f0462060a020c17300822ac45578aad0afa146c2a283ad1a3a1c9c35687131b2e058412a8a25080216ba020c02b04622cb459883ad0a423474184872d02c219b4020825502c900b61d5813480130024030820b1035002601e82e5010e013402382e5009a00b403f805102e6365c35a866d001208c42be8aad02a6029c5124009965a2ac4015806707460ea40048b26814f01fc01e857d02d500b6172804d007a021c016804795fa2c040538833008e0f5457d402d85ca00f4043807f02c2095405380470059067e552819586ba34d4416418981820daa0b9cb3704622aca0b5c54b04b234843588a9a809f104c357404d809a030c0b9802d807a021c0b58aab144a2a94016804e82c30584545404f809e0d7413e86c10cd601940968b951485060e06b8a8082e7035c537416b805601fc1188b15164e0d74296827d0d822d940d34165945608c451b4161957a08c4565415f84aa00f201cc52d0072073402883a90dc634520a5c261020505066068c82826f10744174135805a147c0208ccb1a3904ae01686eb0349046e29d8130806700cc11b83db033e2da40504117880220d2087c4d1176d042e4e689db0882277a002c005150104265068aa504462b7a059ca810166294a07ec8e306ee239a02bcab31436088c575405587b62c92025c32f03060da200cc44702e604dc00580550256012c07e81170362006402b834b02ca06342ef811b066e135403f8113028e12241698b430626042c34b869902d61a3c34480f91b2a0fcc228890907d604d207ec17300ae217402b801901fa10e425d8841106103f600c865700aa015c025811b068e04241bc800b0f7e235c2ed80fc82130ce423981a310b903f61d781b080ab05cc02a40ef818a09ba057c9b915fa0ea457d4055888e04dc02a4097853a18ca02ac10f0296002c0e380af0212051c26f80570032012c2f282c902322d0c18981410d2e1a640ca868f0d8e0ae40d887c1086611f4264867d175a05842a6805501de03f404b414b8016015c085887704ea01fa04bc1b700fe1abc04b8658826f31c408d410f80ae217400c865302e602bc08780571245046e02b804b023504ce2c28051025f152c0db86b70b5902be00c86571012015e00c865300ae012c05781b1022e13446a68b5b101e1fec1bf8019015e13446a6844700fe015c02581b108fa10cc0a384df0bca2d0c08c86970d3219f434783971b16200c6d9880082170064164812e815f042c2688d4d0352052c17f818909a22d6c0258133026e015c0d884e90032215c3eb80fb05a6057c4528725015e14a417a83ab10b210b458c41a9826e062402b804b0362006442787d7185e2fc4169816700150626430813789a22a8427781370312187c4208181197a07042d584f3082a015c02581b10992134400c800b075e1fec4018801072e0ddc2218c850de906262688aa100ae012c0d8832b121e203c481837702bd04de0c081370c3e21040c484d11542060465e8057009606c43f8800b119a0c644674137826e23720acc3cf1915015e084810b0352366c07c8159016e0f342238056835300641e681a880af006424482d310c2243c0a380568353194c407405d865e01720afc4c902bd067e1ed819e80e3132403841a5805a10ba026c047009905ce32b8018809717f402540f587a603d20b6c2f318bd02ee24483b280bb02ec02e4163876a18ca0afc47f0889054e20084c08217194c00cc0190096042c0d8414182322fdc5a1410b821631440af81811ade012c0a981410216012c6cd80f9121a06a442f41418016006402581b10282057e085815989160fa20a0c10b01ca)) (q (ReplayFast.packedGroup 6 0x18dc26b863301f200cc21e8d330b22070204acd630166000400c805f0c3e18cc31b84d709aa14f404a80d3019e054c47340958166029410480b30002017c30f863709aa06c426b86330a7a12a405281c7110e14c45a48095031f187c31b84d718d218cc00084a9003206543d68d330b9a0e342cb40958b82000404a8019051a239c23c818f082a035c21388eb18a60dec1be8a8114a629bc1188734831f02543bf818f0182054a0c7c47907463174475841907c6314c4e18aad00a208c40c741658d8605920eec6c303b9075e0eb8b3682cb07740b282371b2e2cda0eec9ab1b2e286a02acd6b0c122cc402a8a1683af13ec0db416b82d626e20eac0a50166080a0c1c183003223d20dcc1b91419074e4d5822b136d06e61158ade81670a0c052c0b3014a358c000801910da25ec55340a58166029455e81b903a32b240f58ac0837302940dc80b3157a2b040ee8d411515029605980a503be07260ea81d1162502960dc8d41014906e605981b9026900be01781d503a6271209acabd026a26d20dcc0b302a306e40e98150837326e40eb8af2814b02cc0dc80a5153106e60e581c915e506a600481e11531069602881a8816702cc4bd81b8826329646d68a74816702cc13c8b670262135c15b8636826318cc05985d30a7e04c45b3807f04f20692106c9f1141a075c4d541a5828a2a9c695809b034902ce03f8279041a02ca100c1db028902ce319827901662d9c1fe81db0ba6051648689090ca2243a059c07f04f202cc10784d9048e091423b82170c7e21f40f2827304ea14c410084010822245a09dca5314b2072c53a40b383720d84319827901662d9c29f82a107fa076c098813b028a2002059c279037202cc03f42b7895617e20dcc6330ba606e215ac0190fa90a2e48788e70caa24220dcc28b04f2017c0d3861f0c6e135426b8c83039e037c07081b904f5073e0ed81ce839b03840e641cf839e20ca014c1a70052062a0e7c01911cd00a601480db039d031e06382728567090c39d416f896e05ba13cc28504f10a5e26b8c73058109e606a80d104f609e40e6429190da006440d428d91e6006441c428b84f607940d38251051318cc2e9805e84f7068c128818b84f6062a128cc8704a22f3a0d1c1a304f7006443642798c7618ca0eccac71622076459541a59ad606940eb89f084eb2cd45884235846a270a0e6ca5913620734529427384e60af4560427384e607346728aa484e726cc0e589bc83ef2b3455981cd139107960f281f71626072c557423d944a07345134235955a0734563422596622b9c1158a1683f30e9c1d489c4839f294c52c81cf14fd001606a800483ef07940ec81cf1549076e0fb8b2d03f22862014c1db005102ce1b080b2842f28dc4e5823d1449083e5548b1f047a2842106c0e10165076e10681cf03b626ca106caaf138a07345644207964a27040ed8ac483cb2b2454581e5158107e61eb8b2683ef36041ec83d5142507b6310853112e5055612b8abd15f205520f4caff15e60d940ec82611579078e5158155157907860e689b883bf2bfc0ec8af2833f2bcc55e82b115e1012e0f98030800306540008633033e077c26886370b1e012c2e784950ee60aca025c1df09a218dc30f86250c2e00042d5882b107a060c41d85e3092e1f540258815063a31b432141df8c66174c0c1897b1a55068e40f8816807300e43048040833f18cc2e985310002153c31981951692067c26884250345067e29880010c66065469585cd071906560cb819b0079062e40e88170cae20620a9ca8114f60f5453e4079802e003c03c40a1814207240ea8aae81432a2c0f08ac8813f2b1c1ea8ac48067239c01987f6809b0c6c18f884e8067027c6b54005800a01fa018cd4906c900ae5458a25155e0c1455a402185e20bf2000c001005618cc2e98021030500ae6b18001107600c441c40019ac60002001c7ad0f9619543e140018306000441c818b06d500060018b0110761dcc4198001032e194441e861f0c661d3c5db853f182212a426a8597190631a457d83db1405000e6b1802b030620ec01888390316000a018c651107a135c5db402b800200ac01980310142206c419803f000606140c587d51072065432882d5107a35ac5db854119d500ce0158229009a0004015803103e620cc114820d04de0c2c019835d105a36a4198832f0646002c41e88151056186c0fb403383e6071c6b58d0502a500c6019819f006600ac11480311a6a08220d4c02700cd00c60158001030620b41ae86330ba2320c01840338002350401940a19ac6060a019c001005600cc4198b67103600c40f481a48063283411a89bd162e2c546b58b0f004e028429286750cca00c204fc09f025a069204fca4d13a60f6c5254033805606a41d1857503be0dac419809f141a2c5401983d91139077e0d48575030720b40c1883a835300040fa802b16de06a40ef836b1ac6027e0c2818b10721f5441d8651059a027c41e41df805600040fa8b6f03520d7441641c18e9e017a0d4c9bd141a08d458b8d6b1582009c6cb86710141069e314805e8067283458a8033161d06964d589c707b627020d1c015040d05961ce89aa805700ac0b24173976a2fcc30984610abd0596000816518d205cc0cfc0ad103505ce0e3800302e6030401c8609032b358c41d41838cae194c41c810f1079) (ReplayFast.packedGroup 6 0x9ac0038c870002001429d819700fe35040598077038e15d42b880af017a00542d88b47190610c414580b50192041410e835d15bd032657d83d715f902d62188a13142a23ec0bb40af832e011406182d1168e316203bc055000e321c09281a280ab001c5d780070002001429d811b190e02cc0fe81a30ba606bc024805480cf135c1b1811480ab099c4228b8f00ce02e402a827080cf0634098405586760d0407b400780aa019c07f8067000a001c01f8055000214ec0cb826b018a032430f874f035e0b4423785f30bea304403b8c0d168e162c67d839b11d6239c47180f511e1019e003805500be34a4135400780aa001400080af00ce18f405a80b101960d2c08b8105000d045e1048ce0819702bc02a80670c7a02d40588209031502d655e8ad1160626e40178132800f02c400380cc816300bc09a40af80ce04ac002805500ce0494057800104d6062c30f888716b204ec06180cb073602c2057c06700aa000455e8b03137202bc5018629038e348435a866d034a0e8c2bb85510e9d02be033863d00aa00140008ce1038e045a033c05500be09ac0c48067015e017c1a580b1820a01fa057c0550249019e002805500be09ac0c48197157a2c0c4dc8a0300a2009c05880bd016a00540928d210d6a19b41b58af300ce019406583a3015d04ee3a785f308de118c30f819705a20efc5a38140826b057c4da412b80aa03fa003c27f000e1b0432f812b159a0644599412f93a6284c2208a1c8257340c175410584fa1b0432f82e7043a0bda057c0af025a2db40828a48824b054409a41238392074208bc1171579033650181dd13e101561428055019a0b4400080050a76065c02f824f0c4d015600282850002046c02f874f0506118c237864b19c22d9c13d80550b4a0f441e18207086208340ec81f902e9037e2468122800b037c041800504d602fc101411f85ae01fa08bcad1160604cc4dc40ff866209a206fc2830009036e0d0857302e502ce2e38162800b02cc0418005018f062413540b3850a0012056caa915c2088c50840ab81b604ea052cb530c6902865da8da6813f2a545294005800a068c643818a800b0014041826b017e0022049c0a1157a2be457f40098352002455e400584f6031c002403d976a30b2002c27b000a289c51281cb145d00160f28005051a006432a8055107900160f2800503ee2acc57580d10126286a002c001006601fc002803d01be073202ac2510c5100f611a80d113d100ce2978db11aea34ea002c40111d500060198005000234d401e8633000a08a431d8001000a00cc01e836b045203041b286330a7e06640df8261024e228431b84a902e1014e689836a807b00cc002803d1a6a000201ccaa700f60c1c02740019ac6027c14480050002006401981830c3e18dc26b84d51906239c02981f503e601540e3804518d2316401c807c80a7027c3198033000a18ec0298228813f001401e82890066095c04f82530c99027e0198005007a014e12b825300a502760068bc0812f02b457f8af303de26e2027c04f153226e40f38afe812b09841b2408184be0d9203ec9b914562bcc57d8aff0c1203ca002c0330482001203dc55519b50016019824d01022ba459b858500f601fc002803309b22cc450c807d04922adc39187390d76084404b82e080f700cc00284d9049a01ea040c033049a001401984d900f601fc112809503e20a14040827a812b00cc00284d903e201fc5b381d301be0ff414281ce810307bc0dc407b8332155429a824b024e049420488a1077208b2020c0411361014e39d805e8083027453f40339ac6010456580b3157a000400c80a5038e00cc17289f1046e014c564851b1582182413b86c10d7e1cac38b856b0aca0e8c03d8d0080a72b2c55e89f1046e0b940008019038e09fc35f87170156308c1ed807b158e0edc562403380a603fc0194053808200cc56580b30002006405281c704060dac0608053052e31a2029cabd1572087c5138cb1010100ce019805300822b2c05980010032017c30f86330c6e135c26a88e70a7a034c04f4053816602941048053006501ee1e983db16de2b12029c0410166017c30f8531110e063c0b0807e8083358c059804105ca02540528053007e01dc1b5836501ba18cc29f807b0662045a03dc07b07f9045e5b7820080a702cc0208229012a0d9412c80528157168427c85a280f705bc675863680a702940598041045202541b280e704b6105418580010032071c03d816504fa1b0432f811700a633dc0eb407b8002262c58089b9140628ac581807b004e01440e38d1b0afa1ad4260812f0cda19ec20281a500ca02ac243811f07ee36a44604117935a045c51c40418082025407fc0b3060d010605980a504120254059823f012a02cc0ca836b0182010414b84d701fe18dc1b781ed04d5010604a80b3014a07541b580c1000200640e38c690c6601fc0b580410bbe0144641812a81ff135c1cf8636808301fc0b5805104fa0104360865f0e8e06dc0d984f709fa0ac407f829d16fa2ce2095cb0115fa2bec057812a81ff28b458480ff15b5025604a8d63006702cc17280010032029402f861f0c6e135c26a8c83006607fc0c1805511cd00ce05982e5000208a40ca80a50412017c30f863709ae1354641801911ce076c20a828d036218cc2e0888718fa00643d6805f0c3e))) (q (q (ReplayFast.packedGroup 6 0x140048021002e187c0178051007600a2028c5870c960c3a017c017004200ec0d3818b012600bc000403b8002175c00080050012055c63b402f99c600ba018c8f5003220ea012c49f1aa5005e1418009000a16cc00080050b0e0084004861f0076081400280090002161c010861f0076009400b8005001216d401880210aea080c067839b14fa32bc479403b832e33cc26b86351a66174c1ef4031800200142c3801707de33cc0698202805723ec47f8909082e244a00bc005001216d42d980210002161c0158031003a020c0cd825d020614c429b801700fd00c61a3826501d2350c073402b800a00242d985b50002161c01580830336096c08185a71ad201a2015c005001216d400a8001032e14ec21d8c76804b08140158202804325ec004401d8b0e065c29d8102801300745d78025003a0024002800100420dac01d80cf006100ee010802500120004002836504b6161c2a785b7017a020c0ff805101cd00860108001000a153c004801d0a5e009402a81ff007501560108001000a161c2a785b7017a002401280e7040601462118cf2807b195441e4021800200142c3854f004a00740048021019e07fc000852f00fe009c16b4021961602cc010403186ca09942c3803104062c2c67980b307de001c2b9403b804e020a01bcbb50425009614180088047000c01e4021800615ca00ec01d0046008402f401d80be008c004803b06ca00dc1a581c7000a096c012801d00fd009602f8023060e0092023cd3302c500ee01b8023040a002201bc02500120004002802b8a9e35ea012c02300120014000820900d2161c2a785b70aee108463b402380be0a04004402180460012004c021001200145d780010b0e153c05e85b6804300245d78001000a161c2a785b717a610845f04009800200145c98aa70012008402f402384ca0d92010c12303d1007600e8021157a28ac57f8ad115e6151c5b186090d66078c366851d05b22c1414e819e8043006c10e8ab9069a28a200eca0313e2007450b401793d62a3c0498017043200ac301851d02aa28aa00dcae7043a285a00bc093006e27aa003c37106e60522002c001000a1634003801700362bbc19884908037001c01a84e5000a000400d873b19ea135c30f833d0b29006e00380050e76096400380170002001401081c7024e16340cd874f0be617d4608807f168e01a429885370076006c4f54021802e001c64381a70126062a00dc0210c06086200bc0050566001e00080050b1a009402380230a760194003808d1942328a003c001000a008c29d80070b1a066c093801700020014011853b004a011c67a84d700ca071c028834b000e16341b5836504120e4406e8ca10652018401f8d2b02b236bc00d809100160a7c6b785df19de0a641ba819f04fa1b0432f80550b922c5c5608d1b145d01564908901122a13143774023804a001c1028007004a024c0038aa7000200140cd858d0f16008a023c007000200142c6819b00be000c011402193d6146429b82190042078c015c22f005500de0108218804b0a140028001048a049c003858d0336017c011c5d7002d00864f88305139500761a689ca802f05cc3064007800200142c6819b0a5e001c010802509ae015403283651942007400b80b301b5005e0028001000e008401284d700aa16341b28ca10146001400080071a820084297802509ae0154032836500a21634650808d01ce10ac5ac850b00360dac0bf8329002e061409483eb001e023c04881c706960f4c03f829900460a9c086843f001603346958099033e09f4360865f0dca011c01b83830a522cec6908ace8047350431682a108be019c2a180cd04fa008c36085530cbe25bc68b894680cf263c4c6859480cb163415740558a5e163402f80270ae206bc60a806a80a31a0c6708c151b8e017a012c005000233d40034021800a0004003852f0b1a07f439981af09ae003c1f28c1500130a1402f400780020014003800900a20094297858d00fe16a449a806509ae0d9465083290036024404784bd0c5a00841524025810e0092028c2850011011e5628047165100962c68ca101de0da2004c05f000e00042978005004e15c42b785ef034600945f48008804b017c00080050a5e009c2b881a30156001a004c09f018a063403c83e5067609ba003c02504060014003802500120144000895f00aa14bc2c6807f0b5224d426b83eb07ce33e4032858d06d60d940c28ca1001e006c047810d097a18b4155406592c62634117893a80ab21dc07680e7030a05fc05487db103620fc0a38c550d2e1a3c21a833301f22e9c4394051804a002410181a2804f16340cd85a90166000c5a34025850a00140cd80010b1a001c0598245024e15cc0d1803303ee00945c381cd0469009611e89ac800f001c0048203154d001e02f828104e62a9a002c007175e00146a08055004a009c1408208804f009400281fd000e01540e3834b0bfa01fc0338105157a2c0c4dc8a0315e6009c69080510d661ad4366866d00ca04b4524829b15e20ac416c406780aa00140fe80c6804b001c5d780670002001429d8055000e065c092836b06ca06140bf830b05f20b442d8802480cf00040028ce100aa001c29d81af16ce174c0248cf90286019c07083ba80cf174c033819302721264088846f188100be01780b1157901560038baf00aa) (ReplayFast.packedGroup 6 0x16c2027c0151b8500e600a8c10806f34ac0108036805f005427485d3175e358c078852f0b6200a4017401d8ee2174c01c801d005f000401780150ba6058c3b880391072330403f86330bae16c441b85990c1a2dfc02681a10aea07f42d2858d105e0e2c4198377083a188c63f80350e3a03e437b803d07c101365bf82671b9206ba00ec7710ba600e441c801d105900e600a86330bae134424a8da6802b00e43e38403002a00e41ef87c30ca213540bc87ca802b013400a8d5d0f85013601c84e9009e0f7a01cc04d00a20dbc67c803880a300542148c56809f00a43b9404d8ee600643d6404b8c36179c08c814d1b060d3a023c32302d901063d580190ee100fe10d89cf088227e201ec233044e29142208ad28077051c63a8cc680731dcc01487c2806f009446b4029829e00a2017c5d3175e358c60a8169064600ba01ac62316960ab2014c97b005200940a187a50f5200dc01a87f0806f358c5d7802b109e1ea43d288dd01f63304005804d089a0b2c467886b0b4a02cc2b94035893a0b740bd402989d200a2013c107004d00ce5f28000805704f4274802b0892303c02f402f89ae14c410a402b803204f4446802b005b0c04465402b89d20002014c02100fd009e0d582aa800b105c002402591ba194446d40218602000200ec0190079003600c881480130ad43fb400586ee131c0024007867a2e7a002c3970de9000e3fb82cd00150006002800304960004002800304aa001c05f8082800f0024000803f000a000c040805b000e2ebc6838c4305bd00060008009001a3384002800304aa030408f400d800a000c12a8263010600740e18c0700020034004805f034614ec04b857b0932310a00ec0010006001412a80830a76066412f80091b261434609805b1a62003400480970345005e00c882e801b00140408002801300140018255001a02f400a825f033200040048c130a7624f2004c00500060024040805e801b02fc0f9808280130014001825f04c619340408baf017202f40dd825f04aa0b7c2ba8083018603041a9800b11e623dc4298caf063e2c72003c00100be338c00640038006001c06a80d100020024670828504f601040008003000e0a14002824d04921cec06c80d5001200cc53e8a83170e288a003c0010012000c6708007001b1394002897b0c3e24140068035180e321c3a7818b034e118c02780590ab9003630f897b000a00042c38261004a2f3c3248531031617dc69b804e800f0004004800319c20014003803900bd001e002800900062ebc00081990aaa14bc2bd807b093202cc0038127168e310c1968d30800f14bc2aa85870b6e15640cc8b93000e2f4a001c003000a003400b82490e75006e47b80191079005e006800300120014000801700be2ebc03f82410492175c2aa857b0036042402b80ad06aa029a00dc499023606bc5b38c430139005e142800d8002001400180170e76094c041853b180e00240064017802e002402f8003000a00045d785d7024e06642aa857b093200dc2c68c430019005e1b280030012001400082530652020c29d800d810601fc0d78b67001a00fc69880970035000e001824d0009000e00280090002008412b80830a7615642c3819904c2009400e805f000e2f4c0018016800f109c62e8499000e12a40504021812a0012004c2830011006e03e801b0042009c304835d05f6147c2b58565075615144e440218042284a013cb17141a340c56f40219652340c5714009804e0004002800900421d3c2ad8199024e17cc5a3807f08de118c30f89051afa1cec643803509ca094c1d8833d005216a41e8802b010600b4039846f08c6082c2bb8c81027e035c021808519d60efa016c18d05ad00ae0e3800503ea07cc0a083c3005610c44e18b2314662cac0168b2e805314ec29b8b7e804f25ec00440258ab206642da814a80430084004402381fa23c2010c61f000a15640008587033206ec2da825704c2040c00e85050a6e169c041863516a6004414c81ac80130004010858b0b1a140c002802500be06fc004802700a2066409380b3168e01fc2d883930046103c08e81010055008e012805f00420014004807f000206fc01380510b1a008a010c005037e0024012805f0166049c0cc8020804f017c01480830bae009a014c199024e02cc5a3853b03ea07cc28b88a101ce162c0a0804a804b011c004807f000a06fc0dd81bd000200a4017850f0b1a16942c585890bf609b41978323004a257411f811d081e00ac07581850076135406f403b8022022c2de4025805200140fa81f3028230341b580d7030a004420783c100560e844d089a3004900be00281bf0012011c0938001000a066401d80530a5e00ba014c12700fe00140cc8001016600a42eb836b168e16342c585b101ae033c1c9840f0e6e00ac08e805183ea2eba023c00900fe071c0028001008e16342d2858b0b122a3c0a081f503e6039c03e801b00960514695809b139626ac5098cdf01e5012e071873f1acd011e0028d35000a06640df8009024e01fc0008a8f007714ec017c0470a2d00a60598021976a0682004c00504c20d940018005037e00042c385b70332098412b800901060d9402f80b300fe2ed428b836700421034011c0d705ad0086230846f18b5005e5da860c801307d429d81bf0332161c025805f0c1a18bc01140058002)) (q (ReplayFast.packedGroup 5 0x544178cad06ee1c6c38e8b610dee358c605859900120f742518849189a2052014c62b005100e6001897b0006010402c4033803620b401988ca806f1ebc00c8774805f0cf41798054805b14dc02b40298dfe19242c38038804b0d44000402190a600240c38014803b25ec001401b8696003c32b80308023013c61d40098012203c15a897b0fed002631e80038006004400484e9005e34aa004c00300fe002418080110052006c6b780248037000c0178010801300dc001c01d0036000c47a86510011000e00e802110a620b400d80410012000c000803b11e210cc23c803d0016355c62187f7093203ec47181c511ce135c03f8c15005900f626288530ba60d9c08c831f07ee0d1401e88cb182a135c473841d15ba32fc471403d882a0e540a380890d2e137430d804b074a0ffc475403b8ba618cc24784d51b220142010c01d105a00ac004401d8036194c018801900390026008800f0006006c010800910a602dc00a400988661374010882d10a6060427784f5197a23ac47180fd072e0fd4018817d001201c407287010176002a010c0190ca620541fa80308007006c001804100a5000e29c8015006213443298d4d105a1fdc54b811311962fc42e08c3d00060b541718290802b20dc00c88f080230a1c007c28d00fe20e400783230042235a007c28d001e0cfc02e400f807e248c146885d001e0c7418f801511ad003e00780f9051a01fc41c803d1212026c0088a110602235c42e8147099600fc491815d0d1a2d8464f80158576002a007c28d00fe20e401e890901360044508830111ae189414a89d50642246407d88090076003c64181ab143e05dc0378014807728444f382ab047608842ee8a21078e27da008c85d007a242441c84cb051a01fc04d828f1012004401d80f901f624642ef81fb07e23682008c03d051a0cb4008803f12460c7418f88d70016189400a8293008a010c151403f851a0c9c023403d80fe00f401f88d6808f235c03f803f804220e201ec839051a0a3c14684d7182a2484404803d10ba35bc5f782bb0286170422d800a807b202426b828d182a248465a800b059a35bc5f78167028500de1438000801f0a1c0a7800f0ba625ec01b807e801f2d9c03f86330a7633840d78267001e01240fd803f06ca050c01e82ed07c900fe319853b007e33040b1804c807f2d9c319853b035e01240fd8ce100fe18940a18047007e0d8405240478c6614ec13382ef0486334410a403f8776042c1138a6314761104535403d847200f4590812f043a291c2208ae2807b00f401f8474802b00540234059802a10ea02bc0151825015600a845880a700546144051802a) (q (ReplayFast.packedGroup 4 0x5c18584d116b6001c6a68009002200345ea85c100da004c30f80390042002c166801b003200144158bd70d2e15b460682ad0029006e00f85df00390036006801a804320cc00c8022803b00740104015803a0052011c01d11cd007e00e882c80370074429401797aa00b40874013803a00c2008c3f90001003e00e8040800f005c00e88e2800b0cf40878bd50a6e00a2000c0390006000400284991891001600d801d000a23d40018005000e000424c8010800f007430f819d0026007c0cb80371816174c60682a8800b001400e85dd0bfa000c0178032800b003c00e882d0bfa000c30f863509aa06c41b38633000200ac4738853028e001420a8add193231740548007001203ec6678c54800f0e6424d81b500ea0ef40138b7a800b17f430f863509aa06c423e84bf094e18cc2cc84eb0e361c745b0868f000a026c03f4005803a00ac429814708aa0f8c00488eb09360e64090800b18f2001c4654001803a00040128005001e00ec41681b10046238c4738623038a00d420e871d02b6170437b8d7f0c6500ee0318002800b0074012803b11c2000c472801d174a23bc64385ab1ac6166400285b511d100ee00e802511ce238c0018ba511e220b40e28c0b01f60022012c00300320094007801b007604dc419403b803a2e9426180191066) (ReplayFast.packedGroup 0 0x8003001e005c1a18003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18901 : (runProg 6 (evenMask 217) (s18901,get4 s18901 0) p18901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h72 h78 h86 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5032 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,(R Z6972 u92 92),Z1034,Z1034⟩,Z2006,(R u64 Z3059 64)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1232 87),(R (R Z7366 u16 16) u94 94),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u43 Z2247 43),Z3413⟩,⟨⟨(R Z483 u26 26),(R (R Z5811 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1527,(R Z7656 u94 94),Z1527,Z1527⟩,(R u113 Z2506 113),Z3707⟩,⟨⟨(R u72 Z812 72),Z6426,(R u72 Z812 72),(R u72 Z812 72)⟩,Z1755,(R u49 Z2692 49),Z4224⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5090 u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z7012,Z1100,Z1100⟩,Z2076,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z273 u8 8),(R Z5498 u86 86),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u90 Z1353 90),Z7430,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 Z2299 45),Z3488⟩,⟨⟨(R u107 Z548 107),(R (R Z5863 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1599,(R Z7774 u94 94),Z1599,Z1599⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨(R Z904 u26 26),(R Z6578 u94 94),(R Z904 u26 26),(R Z904 u26 26)⟩,Z1833,(R (R Z2758 u56 56) u62 62),Z4512⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5212 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1175 87),(R Z7183 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2175,Z3222⟩,⟨⟨(R u72 Z381 72),(R (R Z5698 u56 56) u120 120),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1410 u92 92),(R (R Z7522 u92 92) u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2330 45),Z3547⟩,⟨⟨(R Z616 u92 92),Z6118,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u87 Z1615 87),(R u113 Z2558 113),Z3830⟩,⟨⟨Z971,(R Z6849 u94 94),Z971,Z971⟩,Z1886,Z2946,(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5309 u56 56) u120 120),Z141,Z141⟩,⟨(R u87 Z1192 87),(R (R Z7323 u16 16) u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2228 107),Z3325⟩,⟨⟨(R u72 Z399 72),Z5756,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1468,(R Z7597 u94 94),Z1468,Z1468⟩,(R u109 (R u107 Z2409 107) 109),Z3620⟩,⟨⟨(R Z695 u16 16),(R Z6310 u92 92),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1659,Z2648,Z3886⟩,⟨⟨Z1002,Z6933,Z1002,Z1002⟩,Z1966,Z2999,(R Z4961 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5047 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u92 92),Z6978,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2018,(R u64 Z3070 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R Z7401 u92 92),Z1254,Z1254⟩,(R u43 Z2252 43),Z3434⟩,⟨⟨(R u90 Z501 90),(R (R Z5828 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z7701 u94 94),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,(R u113 Z2511 113),Z3715⟩,⟨⟨Z822,Z6442,Z822,Z822⟩,Z1774,(R u113 Z2712 113),Z4252⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,(R Z7098 u94 94),Z1104,Z1104⟩,(R u72 Z2084 72),(R u109 Z3145 109)⟩,⟨⟨Z300,(R (R (R Z5503 u56 56) u86 86) u120 120),Z300,Z300⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z7453 u94 94),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R u109 Z2315 109),Z3495⟩,⟨⟨Z559,Z5978,Z559,Z559⟩,⟨(R u87 Z1603 87),(R Z7779 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R Z908 u26 26),(R Z6594 u94 94),(R Z908 u26 26),(R Z908 u26 26)⟩,Z1850,(R (R Z2783 u86 86) u120 120),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5219 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1179 87),(R Z7229 u94 94),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2201,(R Z3260 u128 128)⟩,⟨⟨(R u72 Z386 72),Z5710,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1420,(R Z7534 u94 94),Z1420,Z1420⟩,(R u45 Z2336 45),Z3581⟩,⟨⟨(R u45 Z625 45),Z6174,(R u45 Z625 45),(R u45 Z625 45)⟩,Z1621,(R u49 Z2586 49),Z3847⟩,⟨⟨Z990,(R Z6853 u94 94),Z990,Z990⟩,Z1890,(R u90 Z2976 90),(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨Z165,(R (R Z5359 u56 56) u120 120),Z165,Z165⟩,⟨(R u87 Z1196 87),(R Z7328 u16 16),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u107 Z2233 107),Z3351⟩,⟨⟨(R u72 Z403 72),Z5769,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1489,(R Z7601 u94 94),Z1489,Z1489⟩,Z2435,Z3639⟩,⟨⟨(R Z747 u16 16),Z6330,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1675 u94 94) u128 128),Z2652,(R Z4144 u78 78)⟩,⟨⟨Z1006,Z6940,Z1006,Z1006⟩,Z1975,Z3021,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5055,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1068 u23 23),(R Z7001 u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2047,(R Z3102 u92 92)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1279 u26 26),(R Z7414 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2272 107),Z3454⟩,⟨⟨(R u43 Z516 43),(R (R Z5839 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1576,(R (R Z7735 u92 92) u94 94),Z1576,Z1576⟩,(R u113 Z2516 113),Z3724⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6494 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1781,(R u113 Z2720 113),(R (R (R Z4354 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5166 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z7138 u94 94),Z1108,Z1108⟩,(R Z2096 u120 120),(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z5660,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1362,(R Z7457 u94 94),Z1362,Z1362⟩,(R u109 Z2322 109),Z3501⟩,⟨⟨(R Z587 u16 16),Z5998,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1607 87),(R Z7787 u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2550 113),Z3811⟩,⟨⟨Z936,(R (R Z6770 u16 16) u94 94),Z936,Z936⟩,Z1859,(R u87 Z2828 87),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5265,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1183 87),(R Z7294 u16 16),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2206,(R u64 Z3270 64)⟩,⟨⟨(R u72 Z391 72),Z5737,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1431,(R Z7569 u94 94),Z1431,Z1431⟩,(R u126 (R u109 Z2358 109) 126),Z3589⟩,⟨⟨(R u109 Z659 109),Z6202,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u64 Z1629 64),(R u113 Z2603 113),Z3861⟩,⟨⟨Z994,Z6905,Z994,Z994⟩,(R u109 Z1930 109),(R u126 Z2984 126),(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5387,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1200 87),(R Z7335 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u107 Z2239 107),Z3375⟩,⟨⟨(R u1 Z423 1),(R (R Z5775 u56 56) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1510,(R Z7634 u94 94),Z1510,Z1510⟩,(R Z2484 u128 128),Z3656⟩,⟨⟨Z773,Z6402,Z773,Z773⟩,(R u113 (R u65 Z1720 65) 113),Z2663,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨Z1016,(R Z6950 u94 94),Z1016,Z1016⟩,Z1986,(R u107 Z3035 107),(R (R Z5008 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5083 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R Z7005 u94 94),Z1096,Z1096⟩,Z2051,(R u45 Z3119 45)⟩,⟨⟨Z264,(R Z5487 u86 86),Z264,Z264⟩,⟨Z1306,(R Z7425 u94 94),Z1306,Z1306⟩,(R u107 Z2276 107),Z3463⟩,⟨⟨(R u43 Z531 43),(R (R Z5853 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,(R Z7754 u92 92),Z1584,Z1584⟩,Z2522,Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6542 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1815 107),Z2734,(R (R Z4497 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R Z7142 u94 94),Z1112,Z1112⟩,(R u109 (R u107 Z2139 107) 109),(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z5683 u56 56) u120 120),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1385,(R Z7492 u94 94),Z1385,Z1385⟩,(R u109 Z2326 109),Z3517⟩,⟨⟨Z602,Z6056,Z602,Z602⟩,⟨Z1611,(R Z7792 u94 94),Z1611,Z1611⟩,(R u113 Z2554 113),Z3820⟩,⟨⟨Z960,(R Z6820 u94 94),Z960,Z960⟩,Z1876,(R u49 Z2898 49),(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5288 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1188 87),(R (R Z7311 u16 16) u94 94),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2223 43),Z3319⟩,⟨⟨(R u72 Z395 72),Z5746,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1435 u26 26),Z7576,(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3602⟩,⟨⟨(R Z665 u78 78),(R Z6242 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1636,(R u113 Z2614 113),Z3875⟩,⟨⟨Z998,(R (R Z6923 u16 16) u94 94),Z998,Z998⟩,Z1959,(R u90 Z2988 90),Z4947⟩⟩,⟨⟨⟨Z191,Z5411,Z191,Z191⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z7362 u16 16) u94 94),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,(R u43 Z2243 43),Z3385⟩,⟨⟨Z459,(R (R Z5792 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1516 u94 94),(R Z7652 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2491 49),Z3675⟩,⟨⟨(R u72 Z808 72),(R Z6414 u94 94),(R u72 Z808 72),(R u72 Z808 72)⟩,Z1746,(R Z2676 u120 120),(R Z4194 u86 86)⟩,⟨⟨Z1025,Z6964,Z1025,Z1025⟩,Z1993,(R u107 Z3045 107),Z5018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5038 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1036 u92 92),(R Z6973 u94 94),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2008,(R u64 Z3063 64)⟩,⟨⟨(R u65 Z221 65),(R Z5453 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z7367 u16 16) u94 94),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,(R u43 Z2249 43),Z3418⟩,⟨⟨(R u90 Z488 90),(R (R Z5813 u56 56) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1533,(R Z7657 u94 94),Z1533,Z1533⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨Z813,Z6430,Z813,Z813⟩,Z1756,(R u49 Z2693 49),Z4232⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5091 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R (R Z7059 u16 16) u94 94),Z1101,Z1101⟩,(R u72 Z2079 72),(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z7432,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,(R u45 Z2310 45),Z3489⟩,⟨⟨(R u107 Z551 107),(R (R Z5865 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1600 87),(R Z7776 u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2527 49),Z3765⟩,⟨⟨(R Z905 u26 26),(R Z6580 u94 94),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1837,(R (R Z2760 u56 56) u62 62),(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5214 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1176 87),(R Z7193 u94 94),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2176,Z3237⟩,⟨⟨(R u72 Z383 72),Z5701,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1411 u92 92),(R Z7526 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2331 45),Z3553⟩,⟨⟨(R Z617 u92 92),(R Z6130 u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u87 Z1616 87),Z2575,Z3842⟩,⟨⟨(R u87 Z980 87),(R Z6850 u94 94),(R u87 Z980 87),(R u87 Z980 87)⟩,Z1887,(R (R Z2968 u26 26) u62 62),(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,Z5311,Z161,Z161⟩,⟨(R u87 Z1193 87),(R Z7325 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2229 107),Z3326⟩,⟨⟨(R u72 Z400 72),(R (R Z5757 u56 56) u120 120),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1471,(R Z7598 u94 94),Z1471,Z1471⟩,(R u109 (R u107 Z2419 107) 109),Z3633⟩,⟨⟨Z696,(R Z6314 u94 94),Z696,Z696⟩,(R (R Z1672 u92 92) u94 94),(R Z2649 u56 56),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z1003,Z6934,Z1003,Z1003⟩,Z1967,(R u43 Z3005 43),(R (R (R Z4962 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5050,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),Z6980,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2043,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z231 65),(R Z5463 u86 86),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1275 u26 26),(R Z7402 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u107 Z2269 107),Z3439⟩,⟨⟨(R u90 Z505 90),Z5831,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,Z7708,Z1572,Z1572⟩,(R u113 Z2512 113),Z3716⟩,⟨⟨(R u72 Z823 72),(R Z6457 u94 94),(R u72 Z823 72),(R u72 Z823 72)⟩,Z1778,(R u113 Z2713 113),(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z7109 u94 94),Z1105,Z1105⟩,(R u72 Z2088 72),(R u109 Z3147 109)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z5505 u56 56) u86 86) u120 120),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z7454 u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,(R u109 Z2316 109),Z3496⟩,⟨⟨Z565,Z5986,Z565,Z565⟩,⟨Z1604,(R Z7782 u94 94),Z1604,Z1604⟩,(R u49 Z2531 49),Z3795⟩,⟨⟨(R u90 Z923 90),(R Z6722 u94 94),(R u90 Z923 90),(R u90 Z923 90)⟩,Z1853,Z2787,(R (R Z4574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5254 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1180 87),(R Z7258 u94 94),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2202,(R Z3261 u128 128)⟩,⟨⟨(R u72 Z388 72),(R (R Z5713 u56 56) u120 120),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1421,(R Z7535 u94 94),Z1421,Z1421⟩,(R u45 Z2338 45),Z3582⟩,⟨⟨(R u45 Z628 45),Z6182,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1625,(R u49 Z2588 49),Z3848⟩,⟨⟨Z991,(R Z6892 u94 94),Z991,Z991⟩,(R u45 Z1892 45),(R u126 Z2978 126),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5369 u56 56) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1197 87),(R Z7330 u16 16),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u107 Z2234 107),Z3353⟩,⟨⟨(R u72 Z404 72),(R (R Z5770 u56 56) u120 120),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1490,(R Z7602 u94 94),Z1490,Z1490⟩,(R Z2457 u16 16),Z3641⟩,⟨⟨(R Z748 u16 16),Z6350,(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z2653 u56 56),(R Z4166 u78 78)⟩,⟨⟨Z1007,Z6941,Z1007,Z1007⟩,Z1981,(R u107 Z3028 107),(R (R Z4998 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5058 u78 78) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1082 87),(R Z7002 u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2048,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z244,(R Z5480 u86 86),Z244,Z244⟩,⟨(R u90 Z1281 90),Z7417,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u107 Z2273 107),Z3458⟩,⟨⟨(R u43 Z519 43),(R (R Z5843 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,(R (R Z7736 u92 92) u94 94),Z1578,Z1578⟩,(R u113 Z2518 113),Z3733⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6498 u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1782,(R u113 Z2725 113),(R (R (R Z4356 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R Z7139 u94 94),Z1109,Z1109⟩,(R u45 (R u43 Z2103 43) 45),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩,⟨⟨(R u72 Z331 72),(R (R Z5668 u56 56) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1365,(R Z7458 u94 94),Z1365,Z1365⟩,(R u109 Z2323 109),Z3503⟩,⟨⟨(R Z588 u16 16),Z6010,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1608,(R Z7788 u94 94),Z1608,Z1608⟩,(R u113 Z2551 113),Z3813⟩,⟨⟨(R Z957 u23 23),(R Z6784 u94 94),(R Z957 u23 23),(R Z957 u23 23)⟩,Z1862,(R u87 Z2831 87),(R (R Z4636 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5273 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1185 87),(R (R Z7298 u16 16) u94 94),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2213 43),(R u64 Z3271 64)⟩,⟨⟨(R u72 Z392 72),Z5738,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1432,Z7571,Z1432,Z1432⟩,(R u109 Z2360 109),Z3591⟩,⟨⟨(R u109 Z660 109),Z6206,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1630,(R u113 Z2604 113),Z3866⟩,⟨⟨Z995,(R Z6908 u94 94),Z995,Z995⟩,Z1943,(R u126 (R u90 Z2985 90) 126),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5404 u56 56) u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1201,(R (R Z7344 u16 16) u94 94),Z1201,Z1201⟩,(R u107 Z2240 107),Z3378⟩,⟨⟨Z429,(R (R Z5779 u56 56) u120 120),Z429,Z429⟩,⟨(R Z1513 u94 94),(R (R Z7643 u92 92) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R Z2485 u128 128),Z3660⟩,⟨⟨Z774,Z6404,Z774,Z774⟩,(R u113 (R u65 Z1723 65) 113),Z2669,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z1018,Z6959,Z1018,Z1018⟩,Z1988,(R u107 Z3037 107),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,(R Z7006 u94 94),Z1097,Z1097⟩,Z2054,(R u45 Z3121 45)⟩,⟨⟨Z267,(R (R (R Z5490 u56 56) u86 86) u120 120),Z267,Z267⟩,⟨(R u90 Z1341 90),Z7426,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2277 107),Z3464⟩,⟨⟨(R u107 Z542 107),Z5856,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,(R Z7769 u94 94),Z1585,Z1585⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6550 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z1818 107),(R (R Z2755 u56 56) u62 62),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z7175 u16 16),Z1113,Z1113⟩,(R u109 (R u107 Z2140 107) 109),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u72 Z335 72),(R (R Z5689 u56 56) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1407 u92 92),(R Z7502 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2327 109),Z3519⟩,⟨⟨(R Z612 u92 92),(R Z6066 u94 94),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u87 Z1612 87),(R Z7794 u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2555 113),Z3821⟩,⟨⟨(R u87 Z967 87),(R Z6830 u94 94),(R u87 Z967 87),(R u87 Z967 87)⟩,Z1879,(R u49 Z2902 49),(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5299 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1189 87),(R Z7320 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2225 43),Z3320⟩,⟨⟨(R u72 Z396 72),(R (R Z5747 u56 56) u120 120),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R Z1439 u26 26),(R Z7579 u94 94),(R Z1439 u26 26),(R Z1439 u26 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3613⟩,⟨⟨Z688,Z6298,Z688,Z688⟩,(R u64 Z1638 64),(R u113 Z2616 113),Z3880⟩,⟨⟨Z999,(R Z6925 u16 16),Z999,Z999⟩,Z1962,(R u126 Z2989 126),(R (R Z4948 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5412 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R Z7363 u16 16) u94 94),(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,(R u43 Z2244 43),Z3388⟩,⟨⟨Z472,(R (R Z5798 u56 56) u120 120),Z472,Z472⟩,⟨(R Z1517 u94 94),(R Z7653 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2495 49),Z3680⟩,⟨⟨Z809,(R Z6416 u94 94),Z809,Z809⟩,Z1748,(R Z2677 u120 120),(R Z4196 u86 86)⟩,⟨⟨Z1027,Z6965,Z1027,Z1027⟩,Z1994,Z3047,(R (R Z5025 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u92 92),Z6975,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2015,(R u64 Z3065 64)⟩,⟨⟨(R u65 Z225 65),(R Z5456 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z7368 u16 16) u94 94),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,(R u43 Z2250 43),Z3432⟩,⟨⟨(R u90 Z495 90),(R (R Z5819 u56 56) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1540 u26 26),(R Z7658 u94 94),(R Z1540 u26 26),(R Z1540 u26 26)⟩,(R u113 Z2508 113),Z3710⟩,⟨⟨(R u72 Z820 72),Z6434,(R u72 Z820 72),(R u72 Z820 72)⟩,Z1768,(R u49 Z2694 49),Z4236⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z35,Z35⟩,⟨Z1102,(R Z7073 u94 94),Z1102,Z1102⟩,Z2080,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u72 Z286 72),(R Z5500 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z7444 u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,(R u45 Z2312 45),Z3491⟩,⟨⟨(R u107 Z556 107),(R (R Z5870 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1601,(R Z7777 u94 94),Z1601,Z1601⟩,(R u49 Z2528 49),Z3773⟩,⟨⟨Z906,(R Z6582 u94 94),Z906,Z906⟩,Z1844,(R u126 Z2768 126),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5217 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1177 87),Z7215,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2177,Z3255⟩,⟨⟨(R u72 Z384 72),(R (R Z5702 u56 56) u120 120),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1418,(R Z7532 u94 94),Z1418,Z1418⟩,(R u45 Z2333 45),Z3572⟩,⟨⟨Z618,(R Z6134 u94 94),Z618,Z618⟩,Z1617,(R u49 Z2576 49),Z3843⟩,⟨⟨Z986,(R Z6851 u94 94),Z986,Z986⟩,Z1888,(R (R Z2972 u26 26) u62 62),(R (R Z4710 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5323 u56 56) u86 86) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1194 87),(R Z7326 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2230 107),Z3328⟩,⟨⟨(R u72 Z401 72),Z5763,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1473,(R Z7599 u94 94),Z1473,Z1473⟩,(R u109 (R u107 Z2420 107) 109),Z3635⟩,⟨⟨Z724,(R Z6316 u94 94),Z724,Z724⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z2650 u56 56),(R Z4124 u78 78)⟩,⟨⟨Z1004,(R Z6937 u94 94),Z1004,Z1004⟩,Z1969,(R u43 Z3009 43),(R Z4963 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5051 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z6992 u92 92) u94 94),Z1042,Z1042⟩,Z2044,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1276 u26 26),Z7406,(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u107 Z2270 107),Z3451⟩,⟨⟨(R Z507 u78 78),(R (R Z5832 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1573,(R (R Z7733 u92 92) u94 94),Z1573,Z1573⟩,(R u113 Z2513 113),Z3718⟩,⟨⟨(R Z826 u78 78),(R Z6458 u94 94),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1779,(R u113 Z2714 113),(R Z4346 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,(R Z7119 u94 94),Z1106,Z1106⟩,(R u72 Z2090 72),(R u126 Z3189 126)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z5658,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1360,(R Z7455 u94 94),Z1360,Z1360⟩,(R u109 Z2317 109),Z3498⟩,⟨⟨Z579,(R Z5990 u92 92),Z579,Z579⟩,⟨Z1605,(R Z7783 u94 94),Z1605,Z1605⟩,(R u49 Z2532 49),Z3799⟩,⟨⟨(R u90 Z924 90),(R Z6739 u94 94),(R u90 Z924 90),(R u90 Z924 90)⟩,Z1856,(R (R Z2809 u23 23) u56 56),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5255,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1181 87),(R Z7261 u94 94),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2203,(R Z3262 u128 128)⟩,⟨⟨(R u72 Z389 72),(R (R Z5721 u56 56) u120 120),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1423,(R Z7536 u94 94),Z1423,Z1423⟩,(R u109 Z2356 109),Z3585⟩,⟨⟨(R u45 Z634 45),(R Z6194 u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1626,(R u49 Z2591 49),Z3852⟩,⟨⟨Z992,(R Z6901 u16 16),Z992,Z992⟩,(R u109 Z1918 109),(R u126 (R u90 Z2979 90) 126),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5378 u56 56) u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1198 87),(R (R Z7333 u16 16) u92 92),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u107 Z2235 107),Z3357⟩,⟨⟨(R u72 Z405 72),Z5773,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1503,(R Z7603 u94 94),Z1503,Z1503⟩,(R Z2482 u128 128),Z3653⟩,⟨⟨Z750,(R Z6366 u94 94),Z750,Z750⟩,(R u49 (R u1 Z1688 1) 49),(R Z2654 u56 56),(R Z4168 u78 78)⟩,⟨⟨Z1008,Z6942,Z1008,Z1008⟩,Z1982,(R u107 Z3031 107),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1083 87),(R Z7003 u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2049,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z247,(R Z5482 u86 86),Z247,Z247⟩,⟨(R u90 Z1286 90),Z7419,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u107 Z2274 107),Z3460⟩,⟨⟨(R u43 Z521 43),(R (R Z5847 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1579,(R (R Z7737 u92 92) u94 94),Z1579,Z1579⟩,(R u113 Z2520 113),Z3735⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6534 u92 92) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1784,(R u113 Z2726 113),(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R Z7140 u94 94),Z1110,Z1110⟩,(R u45 (R u43 Z2115 43) 45),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z5669,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1383,(R Z7459 u94 94),Z1383,Z1383⟩,(R u109 Z2324 109),Z3505⟩,⟨⟨(R Z590 u16 16),Z6044,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1609 87),(R Z7789 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2552 113),Z3817⟩,⟨⟨(R Z958 u23 23),(R Z6797 u94 94),(R Z958 u23 23),(R Z958 u23 23)⟩,Z1873,(R u87 Z2833 87),(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5276,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),(R Z7303 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2214 43),(R u64 Z3274 64)⟩,⟨⟨(R u72 Z393 72),(R (R Z5739 u56 56) u120 120),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1433,Z7572,Z1433,Z1433⟩,(R u126 (R u109 Z2361 109) 126),Z3598⟩,⟨⟨(R u109 Z663 109),Z6214,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u64 Z1632 64),(R u113 Z2605 113),Z3867⟩,⟨⟨Z996,Z6909,Z996,Z996⟩,Z1955,Z2986,(R (R (R Z4917 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5405,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1212,(R (R (R Z7353 u16 16) u92 92) u94 94),Z1212,Z1212⟩,(R u107 Z2241 107),Z3380⟩,⟨⟨(R u65 Z437 65),(R (R Z5783 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1514 u94 94),(R Z7647 u92 92),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R Z2486 u128 128),Z3671⟩,⟨⟨Z775,Z6406,Z775,Z775⟩,Z1731,Z2674,(R Z4178 u78 78)⟩,⟨⟨Z1019,(R Z6962 u94 94),Z1019,Z1019⟩,Z1990,(R u107 Z3042 107),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5085 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R Z7007 u94 94),Z1098,Z1098⟩,Z2060,(R Z3127 u62 62)⟩,⟨⟨(R Z268 u8 8),(R Z5494 u86 86),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u90 Z1342 90),Z7428,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2278 107),Z3465⟩,⟨⟨(R u107 Z545 107),(R (R Z5857 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1588,(R Z7770 u94 94),Z1588,Z1588⟩,(R u49 Z2524 49),Z3759⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6570 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z1819 107),(R (R Z2756 u56 56) u62 62),(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z7179 u16 16) u94 94),Z1114,Z1114⟩,(R u109 (R u107 Z2141 107) 109),Z3211⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z5693,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R Z1408 u92 92),(R Z7503 u94 94),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2328 109),Z3545⟩,⟨⟨(R Z614 u92 92),(R Z6068 u94 94),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u87 Z1613 87),(R u113 Z2556 113),Z3823⟩,⟨⟨(R u87 Z968 87),(R (R Z6839 u92 92) u94 94),(R u87 Z968 87),(R u87 Z968 87)⟩,Z1884,(R u113 Z2928 113),Z4692⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5303 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1190 87),(R Z7321 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2226 107),Z3321⟩,⟨⟨(R u72 Z397 72),(R (R Z5749 u56 56) u120 120),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1466,Z7584,Z1466,Z1466⟩,(R u45 (R u43 Z2394 43) 45),Z3614⟩,⟨⟨(R Z693 u16 16),Z6300,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u64 Z1643 64),(R u113 Z2617 113),Z3881⟩,⟨⟨Z1000,(R Z6928 u16 16),Z1000,Z1000⟩,Z1964,(R u126 (R u90 Z2990 90) 126),(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5414 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R Z7364 u16 16) u94 94),(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R (R Z1226 u8 8) u23 23) u56 56)⟩,(R u43 Z2245 43),Z3405⟩,⟨⟨Z477,(R (R Z5803 u56 56) u120 120),Z477,Z477⟩,⟨Z1521,(R Z7654 u94 94),Z1521,Z1521⟩,(R u49 Z2496 49),Z3684⟩,⟨⟨Z810,Z6418,Z810,Z810⟩,Z1749,(R u49 Z2682 49),Z4206⟩,⟨⟨Z1028,Z6967,Z1028,Z1028⟩,Z1995,Z3052,Z5026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5043 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1038,Z6977,Z1038,Z1038⟩,Z2017,Z3067⟩,⟨⟨(R u65 Z226 65),(R Z5459 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1244 72),Z7399,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u43 Z2251 43),Z3433⟩,⟨⟨(R u90 Z499 90),(R (R Z5824 u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1541 u26 26) u62 62),Z7663,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,(R u113 Z2509 113),Z3712⟩,⟨⟨(R u72 Z821 72),Z6438,(R u72 Z821 72),(R u72 Z821 72)⟩,Z1770,(R u113 Z2708 113),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5101 u78 78) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z7086 u94 94),Z1103,Z1103⟩,(R u72 Z2082 72),(R u109 Z3143 109)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5502 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z7448 u92 92),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,(R u109 Z2314 109),Z3493⟩,⟨⟨(R u107 Z557 107),Z5962,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1602,(R Z7778 u94 94),Z1602,Z1602⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R Z907 u26 26),(R Z6586 u94 94),(R Z907 u26 26),(R Z907 u26 26)⟩,Z1849,(R u126 Z2777 126),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1178 87),(R Z7218 u94 94),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2178,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z385 72),(R (R Z5704 u56 56) u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1419,(R Z7533 u94 94),Z1419,Z1419⟩,(R u45 Z2334 45),Z3575⟩,⟨⟨(R u45 Z622 45),(R Z6136 u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u87 Z1618 87),(R u49 Z2579 49),Z3845⟩,⟨⟨Z989,(R Z6852 u94 94),Z989,Z989⟩,Z1889,(R u126 Z2973 126),(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5358,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1195 87),(R Z7327 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u107 Z2232 107),Z3339⟩,⟨⟨(R u72 Z402 72),(R (R Z5764 u56 56) u120 120),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1477,(R Z7600 u94 94),Z1477,Z1477⟩,(R u109 (R u107 Z2421 107) 109),Z3637⟩,⟨⟨(R Z746 u16 16),Z6318,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z2651 u56 56),(R Z4142 u78 78)⟩,⟨⟨Z1005,Z6938,Z1005,Z1005⟩,Z1972,(R u43 Z3018 43),(R Z4965 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5053 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1065 u23 23),(R Z6997 u92 92),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2046,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u65 Z237 65),(R Z5476 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1278 u26 26),Z7411,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2271 107),Z3452⟩,⟨⟨Z512,(R (R Z5834 u56 56) u120 120),Z512,Z512⟩,⟨Z1575,(R (R Z7734 u92 92) u94 94),Z1575,Z1575⟩,(R u113 Z2515 113),Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6460 u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1780,(R u113 Z2718 113),(R Z4348 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R (R Z7128 u92 92) u94 94),Z1107,Z1107⟩,(R u72 Z2093 72),(R u126 Z3201 126)⟩,⟨⟨(R u72 Z328 72),(R (R Z5659 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1361,(R Z7456 u94 94),Z1361,Z1361⟩,(R u109 Z2321 109),Z3500⟩,⟨⟨(R Z586 u16 16),(R Z5994 u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1606 87),(R Z7784 u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2549 113),Z3800⟩,⟨⟨(R Z932 u86 86),(R Z6766 u16 16),(R Z932 u86 86),(R Z932 u86 86)⟩,Z1858,(R (R Z2810 u23 23) u56 56),Z4578⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5264 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1182 87),Z7278,(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2204,Z3263⟩,⟨⟨(R u72 Z390 72),(R (R Z5728 u56 56) u120 120),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1430,(R Z7537 u94 94),Z1430,Z1430⟩,(R u109 Z2357 109),Z3586⟩,⟨⟨(R u109 Z657 109),(R Z6198 u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1627,(R u113 Z2602 113),Z3854⟩,⟨⟨Z993,Z6904,Z993,Z993⟩,(R u109 Z1925 109),(R u126 Z2983 126),(R (R Z4906 u78 78) u86 86)⟩⟩,⟨⟨⟨Z176,Z5384,Z176,Z176⟩,⟨(R u87 Z1199 87),(R (R Z7334 u16 16) u94 94),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u107 Z2238 107),Z3359⟩,⟨⟨(R u1 Z414 1),Z5774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,Z7608,Z1509,Z1509⟩,Z2483,Z3654⟩,⟨⟨Z772,(R Z6368 u94 94),Z772,Z772⟩,(R u113 (R u65 Z1714 65) 113),Z2662,(R Z4172 u78 78)⟩,⟨⟨Z1009,Z6944,Z1009,Z1009⟩,Z1985,(R u107 Z3033 107),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5078 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1093 u86 86),(R Z7004 u94 94),(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2050,Z3105⟩,⟨⟨Z255,(R (R (R Z5484 u56 56) u86 86) u120 120),Z255,Z255⟩,⟨(R u90 Z1287 90),(R Z7424 u92 92),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u107 Z2275 107),Z3462⟩,⟨⟨(R u43 Z522 43),(R (R Z5849 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1582,(R (R Z7738 u92 92) u94 94),Z1582,Z1582⟩,(R u113 Z2521 113),Z3737⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6538 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z1789 43),Z2731,Z4496⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R Z7141 u94 94),Z1111,Z1111⟩,(R u109 (R u107 Z2129 107) 109),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩,⟨⟨(R u72 Z333 72),(R (R Z5676 u56 56) u120 120),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1384,Z7464,Z1384,Z1384⟩,(R u109 Z2325 109),Z3506⟩,⟨⟨(R Z591 u16 16),Z6050,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1610,(R Z7791 u94 94),Z1610,Z1610⟩,(R u113 Z2553 113),Z3818⟩,⟨⟨(R Z959 u23 23),(R Z6809 u94 94),(R Z959 u23 23),(R Z959 u23 23)⟩,Z1875,(R Z2834 u120 120),Z4676⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5281 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),(R Z7307 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2216 43),(R u64 Z3283 64)⟩,⟨⟨(R u72 Z394 72),(R (R Z5743 u56 56) u120 120),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1434 u26 26),Z7574,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u126 (R u109 Z2363 109) 126),Z3601⟩,⟨⟨(R u109 Z664 109),Z6218,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u64 Z1634 64),(R u113 Z2613 113),Z3868⟩,⟨⟨Z997,(R Z6919 u16 16),Z997,Z997⟩,Z1956,(R u90 Z2987 90),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5408 u56 56) u120 120),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z7354 u16 16) u92 92),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,Z2242,Z3382⟩,⟨⟨(R u65 Z440 65),(R (R Z5785 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1515 u94 94),(R Z7648 u92 92),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2490 49),Z3672⟩,⟨⟨Z776,(R Z6410 u92 92),Z776,Z776⟩,Z1742,(R Z2675 u120 120),(R Z4188 u78 78)⟩,⟨⟨Z1022,Z6963,Z1022,Z1022⟩,Z1991,(R u107 Z3044 107),(R (R Z5017 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5087 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,Z7009,Z1099,Z1099⟩,(R (R Z2075 u8 8) u56 56),(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5495 u56 56) u86 86) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u90 Z1343 90),Z7429,(R u90 Z1343 90),(R u90 Z1343 90)⟩,Z2294,Z3467⟩,⟨⟨(R u107 Z547 107),(R (R Z5859 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,(R Z7772 u94 94),Z1591,Z1591⟩,(R u49 Z2525 49),Z3760⟩,⟨⟨Z883,(R Z6574 u94 94),Z883,Z883⟩,(R u107 Z1828 107),(R Z2757 u56 56),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5204 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R Z7181 u16 16),Z1115,Z1115⟩,Z2155,(R u64 Z3220 64)⟩,⟨⟨(R u72 Z380 72),(R (R Z5694 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1409 u92 92),Z7507,(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2329,Z3546⟩,⟨⟨(R Z615 u92 92),Z6102,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1614,(R u113 Z2557 113),Z3825⟩,⟨⟨(R u87 Z969 87),(R Z6840 u92 92),(R u87 Z969 87),(R u87 Z969 87)⟩,Z1885,Z2942,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5307 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1191 87),(R (R Z7322 u16 16) u92 92),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2227 107),Z3322⟩,⟨⟨(R u72 Z398 72),Z5751,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1467,(R (R Z7588 u92 92) u94 94),Z1467,Z1467⟩,(R u45 (R u43 Z2395 43) 45),Z3615⟩,⟨⟨(R Z694 u16 16),Z6304,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1646 u16 16),Z2626,Z3885⟩,⟨⟨Z1001,(R Z6930 u16 16),Z1001,Z1001⟩,Z1965,(R u126 (R u90 Z2991 90) 126),(R Z4960 u86 86)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z5449 u86 86),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7365 u16 16) u94 94),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u43 Z2246 43),Z3412⟩,⟨⟨(R Z480 u26 26),(R (R Z5807 u56 56) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1522,(R Z7655 u94 94),Z1522,Z1522⟩,(R u49 Z2505 49),Z3690⟩,⟨⟨(R u72 Z811 72),Z6422,(R u72 Z811 72),(R u72 Z811 72)⟩,Z1754,(R u49 Z2688 49),Z4208⟩,⟨⟨Z1031,Z6969,Z1031,Z1031⟩,Z2002,Z3056,Z5031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18901 ok18901)
