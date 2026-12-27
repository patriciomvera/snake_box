import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 9445615761434799013924) (lf 57349)) (node (lf 11879686309) (lf 918829986595848216) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 1080959579623637036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941739) (lf 1008922872817385556) (lf 1941739) (lf 1941739))) (node (node (lf 1679533) (lf 3391859) (lf 1044932977064640562) (lf 1679533)) (node (lf 31339638579237) (lf 131955220398104) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 8264961095818015064110) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1062972119417978928) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 131954482937896) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 131951998959646) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 139646433460276) (lf 1007709) (lf 1007709)) (node (lf 113643749955258445950812216) (lf 801715504489578504) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727112241189) (lf 1008919579315667022) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441873584) (lf 6420241649148895789096) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990851) (lf 1144016568390221882) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 6567779561946705330196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 9002812839971183280166) (lf 2483200005)) (node (lf 16040468655) (lf 8321925144) (lf 16040468655) (lf 16040468655)) (node (lf 12249124504285802504260) (lf 7600878308063751618604) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873101) (lf 139654083887224) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288457225) (lf 3441021) (lf 1153022668267028536) (lf 3288457225)) (node (lf 64325524299813) (lf 139646433427480) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 1008901982364893230) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 130856849883196) (lf 7852679219) (lf 7852679219))) (node (node (lf 253977) (lf 954870335063883822) (lf 253977) (lf 253977)) (node (lf 68723570860077) (lf 7822257243650597011486) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056347) (lf 7822338321638029361206) (lf 2056347) (lf 2056347)) (node (lf 70926889607277) (lf 936823494652968968) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 89464347826477860678582280) (lf 139654084452478) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125908377215173) (lf 131952670048296) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 8265069192104676802624) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 828743699323617300) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 801737494722134064) (lf 2617319431)) (node (lf 4362477613) (lf 954865381221548056) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 7600923344060025405484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503516619794991923246) (lf 116008006680590) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 107214866432024) (lf 1071964470836232252) (lf 12013756563)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 954865381221548084) (lf 581655) (lf 581655)) (node (lf 112434676557187077582389300) (lf 1153051261945249900) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274414894044227608610) (lf 1008913531129298998) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823350956079) (lf 8265042151815214858270) (lf 69823350956079) (lf 69823350956079)) (node (lf 778319) (lf 9371954895824997842998) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 9002677718788222386190) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447385737) (lf 131951998779416) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 7527172394363048755240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8265060189303468556360) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 7674593222366639472676) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899020807) (lf 3260777) (lf 882802288551772208) (lf 4899020807)) (node (lf 1466419) (lf 927851479636181016) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1080980470344876076) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773255855) (lf 122606552842276) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691241495) (lf 878304192522305566) (lf 1153052355081388092) (lf 3691241495)) (node (lf 66524816023607) (lf 7379481342685233922078) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 112158508154932) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 738665109840494600) (lf 17114783987) (lf 17114783987))) (node (node (lf 100617059377319) (lf 131954483134528) (lf 100617059377319) (lf 100617059377319)) (node (lf 70922862583869) (lf 9371873817837565493278) (lf 70922862583869) (lf 70922862583869)) (node (lf 1153045214564909264) (lf 7822338323837052616762) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889394241) (lf 9445561706144642564110) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 128655344124076) (lf 94561490010136) (lf 128655344124076) (lf 128655344124076)) (node (lf 128106595147973) (lf 9371954888128416448552) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 8265096220299510841420) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 9445534696641506197540) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 8707908128071660404772) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 131953072652312) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 819749693805723692) (lf 13893214411) (lf 13893214411)) (node (lf 2056427) (lf 131955623428180) (lf 2056427) (lf 2056427))) (node (node (lf 5301854223) (lf 3375481) (lf 1098976173398409266) (lf 5301854223)) (node (lf 33538661834773) (lf 131955623100440) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080987069898670284) (lf 7600923345159537033262) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 116010825252920) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627475) (lf 900827139401121836) (lf 12550627475) (lf 12550627475)) (node (lf 12886417576) (lf 6863008537417445982238) (lf 12886417576) (lf 12886417576)) (node (lf 104576584825608356753915930) (lf 1080966177364590646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 828737102388068360) (lf 2056315) (lf 2056315))) (node (node (lf 31338833174537) (lf 1144027568137027662) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441873584) (lf 8264916056523206393896) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852597349) (lf 8265042170506912530496) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 9002749779680795328532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 11745419407) (lf 918834384642424856) (lf 11745419407) (lf 11745419407)) (node (lf 15906480331) (lf 819749698503360556) (lf 15906480331) (lf 15906480331)) (node (lf 132507057627309) (lf 1004399483054063624) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5436219407) (lf 3383707) (lf 9445615772429915291704) (lf 5436219407)) (node (lf 93091568025198314593337364) (lf 756691602306826270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 95665834098734) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 140751649374268) (lf 16443662515) (lf 16443662515))) (node (node (lf 794655) (lf 107214061666350) (lf 794655) (lf 794655)) (node (lf 68723570810925) (lf 837756400431480862) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321741) (lf 9371864823832450269238) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 9445615746041636225032) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402149) (lf 756691601501437976) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 7084369471799921393704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 954868682440998976) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 936830091722719252) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 828759092486406192) (lf 4765048839)) (node (lf 132503030849709) (lf 102262903357464) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405666967755) (lf 864785694508711980) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 1152999578523033614) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 113262784528408) (lf 1062963868517138492) (lf 46732801155093)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 954868679756480564) (lf 1827033) (lf 1827033)) (node (lf 16443654372) (lf 6051171642093026263048) (lf 16443654372) (lf 16443654372))) (node (node (lf 125905692598437) (lf 878307492936286266) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 7600977379558972555294) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 100063880609846) (lf 1827023) (lf 1827023)) (node (lf 1153061709118554334) (lf 9002749776382260445198) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 128105521160329) (lf 774711497837576216) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 8265060171711282511912) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1080977173688991816) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 6789194542823244169252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 9002893910262034235440) (lf 40134926082057)) (node (lf 92487031319406406334308386) (lf 109959216431128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395977) (lf 1008900882584829996) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372022478413690945710) (lf 1153037514090479652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282224791) (lf 927848736225869854) (lf 1153029265336860734) (lf 12282224791)) (node (lf 35737953542169) (lf 1080959578684112926) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 116556286296116) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 8707601867903835865096) (lf 16577781943) (lf 16577781943))) (node (node (lf 100617059360903) (lf 927851487487967304) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592305) (lf 954849990743326750) (lf 4362592305) (lf 4362592305)) (node (lf 876647) (lf 954865383637680186) (lf 876647) (lf 876647)) (node (lf 141304358772929) (lf 1044913185855340558) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1417261) (lf 900814488306286616) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 92367299215400) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 1008918475039309900) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522871) (lf 9002839860469435924516) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 9445831934216913190948) (lf 1204359)) (node (lf 34637904994319) (lf 105557411659800) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 954857684640104492) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 1144030862041382996) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113811198697607) (lf 3473785) (lf 9445831941913494585394) (lf 113811198697607)) (node (lf 64324987412501) (lf 131956428505112) (lf 64324987412501) (lf 64324987412501)) (node (lf 942163) (lf 864786794288775214) (lf 942163) (lf 942163)) (node (lf 141303419117745) (lf 122609505796156) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 8264961087021922041886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810587) (lf 8265006136212335362102) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 882780298319200264) (lf 8523833459) (lf 8523833459))) (node (node (lf 26940786647049) (lf 116561319788628) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 9371720700947792756776) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 9371846814931498893376) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 792714902438805524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1351813) (lf 3539285) (lf 1044926379994873894) (lf 1351813)) (node (lf 1071953480082833550) (lf 131953609588760) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306960629957) (lf 7822257251347178405932) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 950373879711924232) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 663601) (lf 3506559) (lf 114354578505788) (lf 663601)) (node (lf 34638441930791) (lf 7527028273677414498334) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 864791188308672564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867123) (lf 1062965523690389572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 303139) (lf 123158389325876) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 7600923336363444011038) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 8265096208204882935862) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672121417788) (lf 9002947931467330224136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335497) (lf 819741997224149016) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 7527136365566029725736) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1008911877969543232) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1153002877057728532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 96761184485424) (lf 13355786375)) (node (lf 106114751766697) (lf 927847081589604376) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405532717199) (lf 9371846803936382615596) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058031) (lf 1098959680724262932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645083369476) (lf 123158389325848) (lf 1062977062656868412) (lf 10182981059645083369476)) (node (lf 1107986675685277846) (lf 7822194193255813709854) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728711) (lf 105561438289972) (lf 1728711) (lf 1728711)) (node (lf 16443539668) (lf 7674485120582419595272) (lf 16443539668) (lf 16443539668))) (node (node (lf 125355601207428) (lf 131954483085370) (lf 125355601207428) (lf 125355601207428)) (node (lf 34638307647519) (lf 918821193455861790) (lf 34638307647519) (lf 34638307647519)) (node (lf 8657838161) (lf 1080969476167958586) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841401) (lf 792711603903922190) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8560118005452542083208) (lf 900812289282998296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 1080977171541508136) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 9371900862525073948744) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195187) (lf 8560081973902582349860) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92368171745412) (lf 3162479) (lf 9003056039848619868208) (lf 92368171745412)) (node (lf 133603213631667) (lf 954875276826345496) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 131952939073580) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 122606687060006) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301653) (lf 107212987891742) (lf 1153055653616320574) (lf 31337759301653)) (node (lf 66524279119897) (lf 819741997224329246) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901705) (lf 123153356161076) (lf 8120901705) (lf 8120901705)) (node (lf 70926621122665) (lf 7674593206973476683784) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1035927981531660455) (lf 927853686511222860) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4362575921) (lf 1008893186271871006) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 1008908579166224442) (lf 1925349) (lf 1925349)) (node (lf 141304291655872) (lf 1152999578522845198) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 59927477723173) (lf 1008900880973791256) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668971721) (lf 6715398563727063498796) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110232232) (lf 112158508515404) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391803) (lf 1044925280483246116) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1089541) (lf 3391821) (lf 7674638259462424887334) (lf 1089541)) (node (lf 61026049777679) (lf 116553870114840) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 94566321913900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 123153624793184) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113261375774854) (lf 3219847) (lf 1044936275599523896) (lf 113261375774854)) (node (lf 31339638464533) (lf 16107110424) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 9371873826633658515502) (lf 1728659) (lf 1728659)) (node (lf 9445818464107209818288) (lf 129756532932668) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 122056462254230) (lf 878307492130979886) (lf 122056462254230) (lf 122056462254230)) (node (lf 35738222026797) (lf 9371765731446508404766) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056403) (lf 1080973873946099766) (lf 2056403) (lf 2056403)) (node (lf 17114816699) (lf 1071931485487333384) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112224777) (lf 123158389555296) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 783718702461075496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1080976073640476736) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 6789203541226405904404) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 1153012772662378534) (lf 13221798021)) (node (lf 35737416622121) (lf 864793387331960856) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132676) (lf 837764097012875308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 1098953083654496264) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 107213926793240) (lf 140746078797884) (lf 3422724115)) (node (lf 65425170161703) (lf 1080956280149180446) (lf 65425170161703) (lf 65425170161703)) (node (lf 729159) (lf 100063611633716) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 1153049062921994344) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29140078370853) (lf 878304194132918326) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356211759) (lf 864777997927317534) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 9371900852629469298742) (lf 14832804045) (lf 14832804045)) (node (lf 70927023726655) (lf 9003074032256896827400) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 97318121808009) (lf 918821190502694936) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 1080969474959999016) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 1144046259633373248) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 9445831925420820168724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 1062946276330930224) (lf 11208417415)) (node (lf 864788446912544936) (lf 105561169854488) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8781650092566125265038) (lf 7822347323339725979692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 1004399484933111844) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558232961156) (lf 13087211544) (lf 1071986461069115452) (lf 116558232961156)) (node (lf 35737953558581) (lf 774706005648179230) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 1144024264971190324) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 7674512142180183867400) (lf 8523800691) (lf 8523800691))) (node (node (lf 88859811120685952419553314) (lf 918841539252813888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 96111964126363120197550110) (lf 8265069173412979130398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746397716005191888) (lf 1080973874214535226) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023808577) (lf 828740400922951694) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15772016813) (lf 92367030124568) (lf 15772016813) (lf 15772016813)) (node (lf 99135754527527676485877828) (lf 9371900844932887904296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757367775272) (lf 1144046260170244168) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391797) (lf 9445525689442251440164) (lf 3391797) (lf 3391797)))) (node (node (node (lf 109962438189188) (lf 3285391) (lf 9445831940813982957616) (lf 109962438189188)) (node (lf 133053122240658) (lf 112158508154904) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595529) (lf 1144008871808827436) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 96763399077936) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759285257) (lf 900827139132686376) (lf 9445831958406169002064) (lf 31337759285257)) (node (lf 66524279021593) (lf 918821190502875166) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 16107143220) (lf 14564368585) (lf 14564368585)) (node (lf 70926621024345) (lf 7674638242969750470664) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1384489) (lf 112163273244748) (lf 1384489) (lf 1384489)) (node (lf 8657575993) (lf 1144046257351671838) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 131953878597690) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9445669792535699652622) (lf 3187075) (lf 3187075))) (node (node (lf 15906250925) (lf 1144008871808172056) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769540) (lf 7527055302971760164908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 1144046260572897358) (lf 7315742795) (lf 7315742795)) (node (lf 3195197) (lf 1153011673150750756) (lf 3195197) (lf 3195197)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8560226089090658467876) (lf 155653)) (node (lf 130304007577765) (lf 927837185984806936) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 783720901215895596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 1008922873085821012) (lf 16846282987) (lf 16846282987))) (node (node (lf 13691617412) (lf 3277173) (lf 1062947375842558002) (lf 13691617412)) (node (lf 31339638579221) (lf 113257751363608) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 8264979110216524578862) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 1153037514895786032) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1532059) (lf 107213658980392) (lf 1532059) (lf 1532059)) (node (lf 105565532897448) (lf 86869472083998) (lf 105565532897448) (lf 105565532897448)) (node (lf 761883) (lf 7084387493895012302902) (lf 761883) (lf 761883)) (node (lf 113643491687329514818043960) (lf 7674647250169005228040) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31339370061863) (lf 131955221356622) (lf 31339370061863) (lf 31339370061863)) (node (lf 17181450424) (lf 774711498374479912) (lf 17181450424) (lf 17181450424)) (node (lf 1089999768121016514) (lf 7527172407557188288576) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3318163) (lf 6789140490831622602772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 828753594928267302) (lf 4630683653)) (node (lf 97318524477583) (lf 139646432870424) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432139) (lf 7822239236948668891180) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873069) (lf 139654083887228) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435940873) (lf 3473789) (lf 936849882932035640) (lf 5435940873)) (node (lf 64325524299797) (lf 139646433460248) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 9371954891426951331886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 134154579509308) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 4362330137) (lf 1008913530592428078) (lf 4362330137) (lf 4362330137)) (node (lf 35738221977645) (lf 8264979101420431556638) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956932425629850) (lf 8265060179407863906358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889558125) (lf 1098953083654225928) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 97318121824421) (lf 13087244408) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 92367030222888) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1080977173152120896) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 9002839851673342902292) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 8707664940288851722288) (lf 4764803079)) (node (lf 4362477609) (lf 1008908577555300376) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 7822284272944942678060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538449985582) (lf 122605076447246) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7748434236364146507923) (lf 107215269134360) (lf 1098986069003108412) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 774706000816341022) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 1008908577555300404) (lf 974871) (lf 974871)) (node (lf 112434528969722038816768052) (lf 1153055653616320595) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274378863047984037892) (lf 131954483052598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 1080973872335487006) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 131953610129462) (lf 1040479) (lf 1040479)) (node (lf 141304358985975) (lf 6789140487533087719438) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 101716705222793) (lf 86869471903768) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 1080973873006575656) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1080976074177347656) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 8560036937906308562980) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3309929) (lf 1044931877553029168) (lf 2751668233)) (node (lf 32439284441139) (lf 954873077803057176) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 954857687056285740) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017742) (lf 1044957720103157796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 1153055653616320572) (lf 10671546515)) (node (lf 66524279136297) (lf 7527055295275178770462) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 113257751363636) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 7231862342004387381256) (lf 16577880247) (lf 16577880247))) (node (node (lf 96218610196615) (lf 107215269593152) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356228145) (lf 8265096195010743402526) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 8265060181606887161914) (lf 843877) (lf 843877)) (node (lf 70926620958785) (lf 78069486813198) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15704899756) (lf 819749693805658136) (lf 15704899756) (lf 15704899756)) (node (lf 114912455614601) (lf 131952670605352) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388457) (lf 954875279242330188) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408183) (lf 828752495416639524) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 9445777891021384646692) (lf 1106053)) (node (lf 34637904994343) (lf 95665565057048) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 864785690750517292) (lf 15772262603) (lf 15772262603)) (node (lf 1925323) (lf 1144046260975550548) (lf 1925323) (lf 1925323))) (node (node (lf 5301985295) (lf 3408249) (lf 9002893911361545863218) (lf 5301985295)) (node (lf 64325524299827) (lf 116556286296088) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080987069898670280) (lf 8265006131814288850990) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314385) (lf 14160478268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269909) (lf 918841537910636588) (lf 1269909) (lf 1269909)) (node (lf 1531963) (lf 7084369466302363254814) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 837769594302578742) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 7674674271766769500168) (lf 8523849851) (lf 8523849851))) (node (node (lf 57728185999399) (lf 1008922877850550356) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 1080958479843557416) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1080973874617188416) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 9445471637450629873684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 91263626346534) (lf 11074084997)) (node (lf 16040452263) (lf 927841584031383576) (lf 16040452263) (lf 16040452263)) (node (lf 14027432133) (lf 9371765739143089799212) (lf 14027432133) (lf 14027432133)) (node (lf 1080994218402152652) (lf 74772361216008) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 401417) (lf 3408255) (lf 9445795916415010439224) (lf 401417)) (node (lf 93091568025198314593222676) (lf 6862945487022662680606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 1144009971320422446) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 140746079068220) (lf 16577880243) (lf 16577880243))) (node (node (lf 532505) (lf 1144021519413788718) (lf 532505) (lf 532505)) (node (lf 11658630518499585720364) (lf 9371783745845017919518) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389402717) (lf 927841586850152502) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 8560226073697495678984) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716705222823) (lf 774706000279355416) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412634141899923931268) (lf 819747499211669544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 9371900858127027437632) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1044916484390223892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 828759092620623920) (lf 9597689991)) (node (lf 106114751783081) (lf 1144016568389681176) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405666967695) (lf 864785694777147436) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090799) (lf 1153037512614084622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122309) (lf 116561319460888) (lf 1071971067906097212) (lf 46732801122309)) (node (lf 100617327796375) (lf 7379472335485979164702) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777863) (lf 1008911876090232884) (lf 1777863) (lf 1777863)) (node (lf 16443654356) (lf 6124958618387998687240) (lf 16443654356) (lf 16443654356))) (node (node (lf 94569275629700) (lf 927848738104918074) (lf 94569275629700) (lf 94569275629700)) (node (lf 34638576082975) (lf 7822338308443889827870) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089183) (lf 1144014369366933558) (lf 2089183) (lf 2089183)) (node (lf 1153061708850118878) (lf 9445471634152094990350) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6789194545579406164104) (lf 92362466721816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874311) (lf 1080976072029863976) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 9371873840927309676616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 792723698397610020) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 8560226095687728234544) (lf 79791760605869319544422404)) (node (lf 92487031301390908245950482) (lf 109959484866584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448841) (lf 1008900882853265452) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 1153044111160246308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 954870333990141982) (lf 1044949469739221054) (lf 12282159239)) (node (lf 66524816023605) (lf 783713204634501150) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288969) (lf 116556554731572) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 9445471630853560107016) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 127005875364007) (lf 1008916280780783688) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862583857) (lf 9371900839435329765406) (lf 70922862583857) (lf 70922862583857)) (node (lf 942187) (lf 954865383906115642) (lf 942187) (lf 942187)) (node (lf 141303419248833) (lf 1062927584633257998) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 33538393350181) (lf 918828887084204056) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 1144006672785539112) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461608) (lf 9371954907919625748556) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211577) (lf 90164114718756) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 792724797909237798) (lf 1597575)) (node (lf 61027123601455) (lf 109955995041816) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 1008900880973856812) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 131956428701792) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113811198828687) (lf 3506553) (lf 101159230996536) (lf 113811198828687)) (node (lf 33538930286629) (lf 123153356161048) (lf 33538930286629) (lf 33538930286629)) (node (lf 1745107) (lf 8265060175009817395246) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014928) (lf 127557509644348) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 4228112407) (lf 131954482970668) (lf 4228112407) (lf 4228112407)) (node (lf 12550824091) (lf 1080963976730689566) (lf 12550824091) (lf 12550824091)) (node (lf 1827019) (lf 1080969475899523126) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 936823494652952584) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727649128485) (lf 1144030866671910996) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 7527055300772736909352) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 7600977398250670227520) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 8707655917696434176020) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1613957) (lf 3359063) (lf 1062940778772791334) (lf 1613957)) (node (lf 1450033) (lf 100063611633688) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 8264979109117012951084) (lf 14832738501) (lf 14832738501)) (node (lf 1067481769849749676) (lf 1004417075240370184) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225023082331226120) (lf 3539327) (lf 127550328651836) (lf 1225023082331226120)) (node (lf 31339772698647) (lf 7600815249972386922526) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 954863182198259764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 1153037516237963332) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 16107724852) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 7822284265248361283614) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 1080980471015964726) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 9445669789237164769288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128105521160359) (lf 837756396002066456) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302198343) (lf 7600923341861002149928) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 9371954901322555981888) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 882786895388983316) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 882802288551755824) (lf 10134610055)) (node (lf 132503030833321) (lf 954868679756480536) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 1080976072298299436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 1153037513016737812) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645284720644) (lf 16107724824) (lf 1071984262045827132) (lf 10182981059645284720644)) (node (lf 1107986675685179542) (lf 8264916051025648255006) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2023635) (lf 131954817695796) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 8559928836122088685576) (lf 2023543) (lf 2023543))) (node (node (lf 125355869642884) (lf 107214866939962) (lf 125355869642884) (lf 125355869642884)) (node (lf 69823216672815) (lf 918821193724297246) (lf 69823216672815) (lf 69823216672815)) (node (lf 106390194929471084095537232) (lf 864793391090106426) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023841377) (lf 9002803819577788989454) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8560118009301034123400) (lf 918826688060915736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745221) (lf 927833890268758056) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 1080987069293789256) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 8707655926492527198244) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109960357789828) (lf 3211631) (lf 8781713125362212110384) (lf 109960357789828)) (node (lf 133602945163411) (lf 1008918473160097816) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 1144046258291195948) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363561) (lf 1044957720237375526) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410071) (lf 107212987924510) (lf 9445669822222513602628) (lf 3825410071)) (node (lf 35737953443865) (lf 837756396002246686) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 123153624596532) (lf 5973286937) (lf 5973286937)) (node (lf 70926621122649) (lf 8560036922513145774088) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1035923583082487942) (lf 954875284275494988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8657575997) (lf 9371954882630858309662) (lf 8657575997) (lf 8657575997)) (node (lf 1990885) (lf 1008908579434659898) (lf 1990885) (lf 1990885)) (node (lf 1157564758318907584) (lf 1098956382189109262) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1351139265865973805) (lf 131952938418200) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 119311039013001) (lf 6862972516317008347180) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992018976014504) (lf 1144026463994871884) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440955) (lf 1062939679261163556) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1409359877) (lf 3457357) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 61027123585039) (lf 123151745187864) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249052440094493458500) (lf 6863008545114027376684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13429720636300764741676) (lf 1144037459111116896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113261375897743) (lf 3375485) (lf 1062950674377441336) (lf 113261375897743)) (node (lf 64325255864357) (lf 16107143192) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 8265096203806836424750) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 129749620613180) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 122056462254222) (lf 900827139535339566) (lf 122056462254222) (lf 122056462254222)) (node (lf 68723839311931) (lf 7084387480700872769566) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 900819989085880374) (lf 1728667) (lf 1728667)) (node (lf 16846315707) (lf 1098953083654209544) (lf 16846315707) (lf 16846315707))) (node (node (lf 31339370061833) (lf 1144037463741677664) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 864783491727261736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 918839885153534016) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 801722101559345172) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1062940778772807718) (lf 1105927)) (node (lf 3288719401) (lf 900822184887795736) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9371783753541599313964) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 1153044109281198088) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10134659219) (lf 107214061027352) (lf 936856480001851452) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 756691606870229022) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 100063880069172) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 1099008065611399276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24741763391493) (lf 918841538581725238) (lf 24741763391493) (lf 24741763391493)) (node (lf 35738356211743) (lf 864777998195752990) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 1080987068085829686) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186634747998) (lf 9445795890026731372552) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104984289445) (lf 927828389891653656) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 864783495485456424) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 105561438748736) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 6494001601647080685604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1071953475719888944) (lf 13356032135)) (node (lf 1080961229026328744) (lf 105561438289944) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8781650092016033906830) (lf 927836089292013612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485231) (lf 90165524004900) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 13087244312) (lf 1099008059235991612) (lf 1237015)) (node (lf 31339772813337) (lf 9371720695450234617886) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630359) (lf 954875276826345524) (lf 1630359) (lf 1630359)) (node (lf 7986896951) (lf 6125057697579801018376) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811084653856798556166) (lf 927848738507571264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1080977170870419486) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 900822188109135930) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023611969) (lf 7674674275065304383502) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15772115117) (lf 92367298560024) (lf 15772115117) (lf 15772115117)) (node (lf 99135164195684672269221896) (lf 1080987067146305576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757233557544) (lf 109959485259848) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424565) (lf 6789203550022498926628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033287691) (lf 3342703) (lf 828760191998033970) (lf 5033287691)) (node (lf 133053390676114) (lf 1144026463994478616) (lf 133053390676114) (lf 133053390676114)) (node (lf 132506252353743) (lf 1008901980485484590) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363505) (lf 122607358148656) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84628054252196339615170568) (lf 918841537642201128) (lf 9445831971600308535400) (lf 84628054252196339615170568)) (node (lf 94298575369917379513745432) (lf 927828389891833886) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101272265) (lf 139654083887156) (lf 15101272265) (lf 15101272265)) (node (lf 70926621024313) (lf 8560081958509419560968) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 26940786663461) (lf 112163273277516) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657575985) (lf 86869741076510) (lf 8657575985) (lf 8657575985)) (node (lf 1892547) (lf 1144046259230720058) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 9003056021156922195982) (lf 3219847) (lf 3219847))) (node (node (lf 1417381) (lf 95661001654296) (lf 1417381) (lf 1417381)) (node (lf 7969930299079227113608) (lf 7600842279266732589100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 113258020143182) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 1044925280483262500) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8707800041680603316260) (lf 548869)) (node (lf 15906250925) (lf 954858784151683096) (lf 15906250925) (lf 15906250925)) (node (lf 1663051) (lf 783720901484331052) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 9371954912317672259668) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3309941) (lf 1098976173398392882) (lf 1171471)) (node (lf 64325255864371) (lf 113258019799064) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322191048) (lf 7379562416274619760686) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419347153) (lf 1153044111965552688) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671579283) (lf 107213659013160) (lf 10671579283) (lf 10671579283)) (node (lf 12886417590) (lf 86869740519454) (lf 12886417590) (lf 12886417590)) (node (lf 680011) (lf 7822257256844736544822) (lf 680011) (lf 680011)) (node (lf 113643749955258445145505848) (lf 9002812823478508863496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26940786663433) (lf 113262784872526) (lf 26940786663433) (lf 26940786663433)) (node (lf 17181450416) (lf 6715389554328785485864) (lf 17181450416) (lf 17181450416)) (node (lf 1876069) (lf 7600959383852160712768) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 738671706776043540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 828753595062485030) (lf 4630814725)) (node (lf 131403519221927) (lf 837769590141796376) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 8264961094718503436332) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 139646433460344) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 401423) (lf 3506557) (lf 1044936275599540280) (lf 401423)) (node (lf 64324987297813) (lf 6346436652957855711262) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974708232082422267924) (lf 131953073258542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 134155384815676) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509813785) (lf 131954482987054) (lf 6509813785) (lf 6509813785)) (node (lf 68723839311925) (lf 1080966175753977886) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 918834387595395126) (lf 1810525) (lf 1810525)) (node (lf 70926889558077) (lf 7674728314962298044424) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 101716168335525) (lf 139651063988344) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 92367298658344) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 8265096213702441074752) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 81368021696532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 9002812845468741419056) (lf 2617368583)) (node (lf 11215908654132681343016) (lf 131953878056984) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929432590) (lf 8265006130714777223212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538181550126) (lf 1062965520066510862) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 109964249595928) (lf 1153029265336860732) (lf 1220629)) (node (lf 135802102669491) (lf 6715389548831227346974) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 102262634922036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676543674628493180980) (lf 1153055659186454644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414891845003001860) (lf 107214598537270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 900806795214782494) (lf 34638576148527) (lf 34638576148527)) (node (lf 778271) (lf 131953610162230) (lf 778271) (lf 778271)) (node (lf 9445881521099734106334) (lf 738668408241160206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128105521225897) (lf 86869740339224) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120453701) (lf 900812292504485928) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 918844283200045128) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 8707610890496253411364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899151881) (lf 3342697) (lf 1062946276330946608) (lf 4899151881)) (node (lf 63225610018867) (lf 1008916274136809496) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436465225) (lf 9371900847131911159852) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017710) (lf 1062965521542905892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 1044942872669356094) (lf 12282159251)) (node (lf 66524279136281) (lf 7822203200455068467230) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 1008922871206674484) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 7674584199774221926408) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005338443943) (lf 107215269625920) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592313) (lf 1080980469405351966) (lf 4362592313) (lf 4362592313)) (node (lf 876645) (lf 918836586887086138) (lf 876645) (lf 876645)) (node (lf 141304358904033) (lf 882783596854083598) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15704998060) (lf 837764092583575576) (lf 15704998060) (lf 15704998060)) (node (lf 128106595147913) (lf 131952670638120) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 9371900864724097204300) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 828752495550857252) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 9003074047650059616292) (lf 1204357)) (node (lf 26941189316623) (lf 100059182432280) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772278987) (lf 900814488306352172) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 116556555026516) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3424633) (lf 8560226096787239862322) (lf 43433863667727)) (node (lf 29140480991253) (lf 116556554731544) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898653896) (lf 1080969475362652206) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314353) (lf 116011630624828) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1810581) (lf 927848737165393964) (lf 1810581) (lf 1810581)) (node (lf 34638710399027) (lf 7379517371482252951582) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810635) (lf 837769594571014198) (lf 1810635) (lf 1810635)) (node (lf 8389615731) (lf 9002839845076273135624) (lf 8389615731) (lf 8389615731))) (node (node (lf 57727112241161) (lf 131955624009812) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 774711502937882664) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 900825486644019264) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 747678906030800916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 882796790993616934) (lf 13221568645)) (node (lf 16040452239) (lf 954863182198259736) (lf 16040452239) (lf 16040452239)) (node (lf 14832771277) (lf 7379535393577343860780) (lf 14832771277) (lf 14832771277)) (node (lf 1080994218402152620) (lf 116007604027400) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 663561) (lf 3441023) (lf 9445831945212029468728) (lf 663561)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 1144009971320455214) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 140752454680636) (lf 16846315699) (lf 16846315699))) (node (node (lf 794649) (lf 113262784528436) (lf 794649) (lf 794649)) (node (lf 11658900736126696767532) (lf 7379562407478526738462) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6241820749) (lf 927841587118587958) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 8707800026287440527368) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121824393) (lf 783713199668314136) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 837761897721184296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1080987068756918336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 1062930883168141332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 7674674293757002055728) (lf 10134560903)) (node (lf 132503030849705) (lf 900825483422728216) (lf 132503030849705) (lf 132503030849705)) (node (lf 131405532717255) (lf 9371810775139363586092) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735783) (lf 116008409333780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182836929063844724740) (lf 123151745048600) (lf 1098992666072973372) (lf 10182836929063844724740)) (node (lf 828762948696850582) (lf 7527046288075924013086) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023641) (lf 131954280759348) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 6789041405042750504968) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 125355869667493) (lf 954870335869190202) (lf 125355869667493) (lf 125355869667493)) (node (lf 69823216705583) (lf 8265060166213724373022) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826975) (lf 1144014369366966326) (lf 1826975) (lf 1826975)) (node (lf 1148555360443678942) (lf 747675607495917582) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8560118009301034123428) (lf 819747494782369816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 918826691282436136) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 954873080219074632) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 792723698531827748) (lf 3326257) (lf 3326257)))) (node (node (node (lf 110512261111943) (lf 3309933) (lf 8707800048277673082928) (lf 110512261111943)) (node (lf 92487031319405306755432466) (lf 1144024264971190296) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223437) (lf 9371954890327439704108) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363565) (lf 1004399485067329574) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 819742003734659206) (lf 1008913529518686238) (lf 1099005860212703294) (lf 819742003734659206)) (node (lf 31339638497305) (lf 783713204902936606) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120967257) (lf 1144030862041055284) (lf 8120967257) (lf 8120967257)) (node (lf 70926621139049) (lf 6494001586253917896712) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 127005875298439) (lf 131954818703432) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222010417) (lf 1080987066475216926) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 9371900854828492554298) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291786976) (lf 1071934784022216718) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 59926672416805) (lf 927836086473162776) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 1144006672785571880) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 131955086524492) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277113) (lf 882795691481989156) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 792724798043455526) (lf 1597587)) (node (lf 61026184060943) (lf 112155286732824) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 131952938483756) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 131956428734560) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115988614) (lf 3539321) (lf 882806686598266936) (lf 95668115988614)) (node (lf 33538930286613) (lf 123153624596504) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 1080976072432517166) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014896) (lf 127558314950716) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 4228112399) (lf 107213927415852) (lf 4228112399) (lf 4228112399)) (node (lf 16845856947) (lf 819742001653530654) (lf 16845856947) (lf 16845856947)) (node (lf 2056415) (lf 864791192066850870) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 1044909887320457224) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833158153) (lf 131956429316192) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 8264925063722461151272) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 7822338327135587500096) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 9002803822876323872788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 1071947978161750054) (lf 11074183301)) (node (lf 35737416622125) (lf 100063880069144) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480325) (lf 1080966176693501996) (lf 15906480325) (lf 15906480325)) (node (lf 1080994217999302828) (lf 1044957718224109576) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1204243) (lf 107212987154456) (lf 129749620342844) (lf 1204243)) (node (lf 34638307680295) (lf 7822176178857304195102) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1008906378532012084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 1153044113307729988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 417827) (lf 13087211572) (lf 417827) (lf 417827)) (node (lf 35738356244511) (lf 8265006123018195828766) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 954863184614424630) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792886373586534460) (lf 8707908112678497615880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104447402121) (lf 864777994168942616) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 7822284270745919422504) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 131954281218112) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1098959680723992596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 936845484885508144) (lf 11208351879)) (node (lf 132504104607917) (lf 1008911876090232856) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191291231262545068174) (lf 918828890037256236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 1004393987374891044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408787) (lf 8053350424) (lf 1099005860212703292) (lf 14295408787)) (node (lf 1107986125593821334) (lf 1080958479172468766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 109959216431156) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 9002650693891923230728) (lf 8523817079) (lf 8523817079))) (node (node (lf 30239724216359) (lf 107214866972730) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672799) (lf 9371864810638310735902) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345474257) (lf 864793391358541882) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841345) (lf 801718803024461838) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8560118009301034107016) (lf 1008898681950502936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 9371873823335123632168) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 131954818089032) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277107) (lf 8781442902787499622436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 900812293645844612) (lf 3244399) (lf 9003074054247129382960) (lf 900812293645844612)) (node (lf 102266796662930) (lf 131955086163992) (lf 102266796662930) (lf 102266796662930)) (node (lf 132505178595533) (lf 94566322470956) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 96762593771568) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893641) (lf 1144021518340046878) (lf 9445831951809099235396) (lf 1677893641)) (node (lf 66524816023593) (lf 864777994169122846) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901657) (lf 1144037459110920244) (lf 8120901657) (lf 8120901657)) (node (lf 70926621122617) (lf 8707610875103090622472) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1035927981128999046) (lf 1008918479804039244) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362543153) (lf 131951999516702) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 9371954898024021098554) (lf 1876163) (lf 1876163)) (node (lf 1157564758318907584) (lf 1152999578522861582) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11879686309) (lf 94566053412888) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035209) (lf 7084333445201925619756) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 1080987069696442446) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 1071946878650122276) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 2483101701) (lf 3490125) (lf 8707655927592038826022) (lf 2483101701)) (node (lf 11879702695) (lf 16106553368) (lf 11879702695) (lf 11879702695)) (node (lf 12249124497688531386436) (lf 7379517379178834346028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110016824868412175078228012) (lf 1144037459111149664) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927837191354310790) (lf 3391869) (lf 1071957873766400056) (lf 927837191354310790)) (node (lf 64325255864341) (lf 139654083887128) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1080987067548958766) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 129757338239036) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 122056462221454) (lf 918841538044854318) (lf 122056462221454) (lf 122056462221454)) (node (lf 33539064504365) (lf 7379535385880762466334) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056395) (lf 900819989354315830) (lf 2056395) (lf 2056395)) (node (lf 16846250171) (lf 1152996279987961864) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728186064937) (lf 16107724920) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 927833887449972776) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 918839885421969472) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 9002812830075578630164) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 8560226090190170095654) (lf 1006706695)) (node (lf 4362477615) (lf 918836583665713176) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 7379562415175108132908) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538450182222) (lf 950340894765252622) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12013707411) (lf 13086654488) (lf 1044942872669356092) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 756691607138664478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 1144014369366392884) (lf 729111) (lf 729111)) (node (lf 66528305913909) (lf 1099008066416705644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29140078338053) (lf 927848737836482614) (lf 29140078338053) (lf 29140078338053)) (node (lf 69823350956087) (lf 9371810767442782191646) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 1008906380142968886) (lf 1810637) (lf 1810637)) (node (lf 115457138711704186634616894) (lf 9445831918823750402056) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168319113) (lf 954849988058529816) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165191) (lf 864783495753891880) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 1144019866925072448) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 747687702123823140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 1098975073886765104) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 1144019866924613656) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 9371873825534146887724) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 116009483075620) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080579607) (lf 139651063988248) (lf 1153051255569743932) (lf 2080579607)) (node (lf 66524279136309) (lf 783713200071098398) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023575) (lf 1008918473160097844) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 6493992579054663139336) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 927828392710619166) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564942040) (lf 900822188377571386) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889590881) (lf 8707691943194918322190) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15772115119) (lf 1144006672784883736) (lf 15772115119) (lf 15772115119)) (node (lf 99135754527527676485877768) (lf 1008898683561574440) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 1144024264971616328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506485) (lf 801730897652367396) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1417349) (lf 3482023) (lf 9002839868166017318962) (lf 1417349)) (node (lf 1089973376620322962) (lf 954876376337989656) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085556937) (lf 1144009971319865390) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 1044957720908464176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 927848736896958504) (lf 9445831973799331790956) (lf 3959676955)) (node (lf 94300641436780481776877608) (lf 954849988058710046) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778333) (lf 8322482228) (lf 778333) (lf 778333)) (node (lf 113643749955258445950943320) (lf 8707655911099364409352) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197695665) (lf 1144001175227400222) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 102262903865402) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 9445831922122285285390) (lf 3252619) (lf 3252619))) (node (node (lf 15906218149) (lf 837765192095219736) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 7822203208151649861676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 1144027563506466894) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 1062939679261179940) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 9445669804630327558180) (lf 155655)) (node (lf 15906218149) (lf 1008901980485435416) (lf 15906218149) (lf 15906218149)) (node (lf 5302231115) (lf 9371729710346070769708) (lf 5302231115) (lf 5302231115)) (node (lf 1958123) (lf 131955623395412) (lf 1958123) (lf 1958123))) (node (node (lf 3154370575) (lf 3252619) (lf 1153019369732145202) (lf 3154370575)) (node (lf 33538661834789) (lf 1008922871206674456) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360118984) (lf 7527136368864564609070) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347121) (lf 1098976173398679602) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550660251) (lf 1144021519011135528) (lf 12550660251) (lf 12550660251)) (node (lf 12416630952) (lf 1144001175226843166) (lf 12416630952) (lf 12416630952)) (node (lf 1007691) (lf 8264979114614571089974) (lf 1007691) (lf 1007691)) (node (lf 113643749955257345633878072) (lf 828737102253850632) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727649128487) (lf 113262784905294) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441873584) (lf 7084324435803647606824) (lf 140750441873584) (lf 140750441873584)) (node (lf 7315726437) (lf 7822320312737077985344) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 8707601874500905631764) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122437) (lf 3375445) (lf 7674674288259443916838) (lf 1122437)) (node (lf 131403519221903) (lf 864791188308672536) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980293) (lf 819749698234925100) (lf 13758980293) (lf 13758980293)) (node (lf 132507057823917) (lf 1004392885984198664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663567) (lf 3359103) (lf 1098979471933292600) (lf 663567)) (node (lf 93091568025198314593337380) (lf 6420223629252828135454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 131953073291310) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 140746078969916) (lf 16846332147) (lf 16846332147))) (node (node (lf 532511) (lf 107214061633582) (lf 532511) (lf 532511)) (node (lf 68723839311917) (lf 837756400163045406) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321749) (lf 918834387863830582) (lf 6510321749) (lf 6510321749)) (node (lf 70926889492541) (lf 9002893888271801679880) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 92919941079177) (lf 139651063988348) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 1144006672784982056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 954868682172563520) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 882786895388966932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 9445534703238575964208) (lf 2617434119)) (node (lf 106114751783085) (lf 102262634922008) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644899552838074382) (lf 1080969475228434476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735787) (lf 1071972719321268238) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801122323) (lf 112163272884248) (lf 1044949469739221052) (lf 46732801122323)) (node (lf 101717107859607) (lf 6862963501421172195358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 102262903357492) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 1153055659991761012) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88255274414894044026257412) (lf 1144021519950659638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148511) (lf 9371846796239801221150) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 1144046258962284598) (lf 1843423) (lf 1843423)) (node (lf 1153061709118619870) (lf 7674584203072756809742) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 128104984289417) (lf 1144001175226662936) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 9371846801737359360040) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 918844283468480584) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 9445480653445977653284) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4899282953) (lf 3178861) (lf 1098975073886781488) (lf 4899282953)) (node (lf 92484965266054652776169490) (lf 131954817695768) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223439) (lf 1080987067414741036) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 1062972118612672548) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 1098986069003108414) (lf 10671546503)) (node (lf 35737953542185) (lf 8264925058224903012382) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 131955623100468) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 8560027915313891016712) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005875314855) (lf 1144021520621748288) (lf 127005875314855) (lf 127005875314855)) (node (lf 70922862583865) (lf 954849990474891294) (lf 70922862583865) (lf 70922862583865)) (node (lf 942181) (lf 8265096210403906191418) (lf 942181) (lf 942181)) (node (lf 141304358904001) (lf 936826793187835918) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15704998062) (lf 864785690750451736) (lf 15704998062) (lf 15704998062)) (node (lf 128107132035269) (lf 1144046258022760488) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 1080987069562224716) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506487) (lf 7674674287159932289060) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 9445795905419894161444) (lf 1597573)) (node (lf 61026184060967) (lf 102258474123288) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053955576194228418) (lf 918828887084269612) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 68726792478797) (lf 1144030862041350228) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 3449251) (lf 9445795913116475555890) (lf 96217938911367)) (node (lf 64324987412517) (lf 1144030862041055256) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 864786794020339758) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 122608700391484) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14765211796) (lf 954870334929666092) (lf 14765211796) (lf 14765211796)) (node (lf 94905178124558541550665754) (lf 7822239229252087496734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 9371783759039157452854) (lf 2056413) (lf 2056413)) (node (lf 8389615675) (lf 74770951929864) (lf 8389615675) (lf 8389615675))) (node (node (lf 31339370061861) (lf 116561319755860) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 774711503206318120) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 900825486912454720) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 792714902304587796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3490133) (lf 936839987327369254) (lf 1220741)) (node (lf 131403384938639) (lf 1008906378532012056) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513101) (lf 7527109346167288709164) (lf 15906513101) (lf 15906513101)) (node (lf 8855504637150434525356) (lf 122604673794056) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5436219401) (lf 3473791) (lf 107756703432764) (lf 5436219401)) (node (lf 34638441930803) (lf 7379454321087469649950) (lf 34638441930803) (lf 34638441930803)) (node (lf 8117540287063797563540) (lf 837769590141796404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 140746078969918) (lf 2007157) (lf 2007157))) (node (node (lf 794689) (lf 116561319460916) (lf 794689) (lf 794689)) (node (lf 11658900736126696718380) (lf 7527136360068471586846) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8389369941) (lf 9371873831031705026614) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 8781587002582412951560) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289447) (lf 86864908501016) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 7379562412976084877352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1008911877701107776) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1098959680723976212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 9445561724836340236336) (lf 11208302727)) (node (lf 132504104607919) (lf 918839882200645656) (lf 132504104607919) (lf 132504104607919)) (node (lf 113813078204559) (lf 900814491527741484) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 1062965520469164052) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840614172431630340) (lf 123151745310744) (lf 1153035862406725692) (lf 83418980840614172431630340)) (node (lf 1107986675685277862) (lf 7600833264370896437278) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1777815) (lf 105561169854516) (lf 1777815) (lf 1777815)) (node (lf 134706416615636) (lf 639585917903945736) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026915284316102788) (lf 1008913531397734458) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823216705567) (lf 1080976071358775326) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 8265006138411358617658) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 792711603769704462) (lf 2105473) (lf 2105473))) (node (node (lf 8560081976655523119240) (lf 864783491727163416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 9371864816135868874792) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 954873080487510088) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162419) (lf 7674638258362913259556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261111941) (lf 3342701) (lf 8707908134668730171440) (lf 110512261111941)) (node (lf 102816619585683) (lf 927853678659469336) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223433) (lf 131952939040812) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107217) (lf 116009617293350) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910037) (lf 131954482855966) (lf 1153051255569743934) (lf 1677910037)) (node (lf 66524279119913) (lf 9371729702649489375262) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288921) (lf 131956428505140) (lf 6510288921) (lf 6510288921)) (node (lf 66528440295481) (lf 747672308961034248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 819750800968704134) (lf 1144024269602144328) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 4362575929) (lf 1008893186003435550) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 1080987068354265146) (lf 1892581) (lf 1892581)) (node (lf 141304291786944) (lf 1098956382189092878) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 59927477755949) (lf 954857684640038936) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 783720896652492844) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 131955086557260) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359035) (lf 936838887815741476) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 106662426886276) (lf 3375437) (lf 7231916401692590342182) (lf 106662426886276)) (node (lf 61027123585063) (lf 113254932578328) (lf 61027123585063) (lf 61027123585063)) (node (lf 59929625468997) (lf 94566053478444) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 1144046261780856928) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113260302033030) (lf 3187075) (lf 936849882932019256) (lf 113260302033030)) (node (lf 64325524332597) (lf 1144037459110920216) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990867) (lf 927837189072076846) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 129749620514876) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86441664369572064459407374) (lf 107213927448620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 137451504287898) (lf 819742001921966110) (lf 137451504287898) (lf 137451504287898)) (node (lf 1728715) (lf 9371810780636921724982) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 1062924286098374664) (lf 17114816747) (lf 17114816747))) (node (node (lf 57728185999397) (lf 123158389522528) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 1080959579355201576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 8265060184905422045248) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 9445525680646158417940) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1098969576328626214) (lf 13221666949)) (node (lf 3288719405) (lf 1144014369366392856) (lf 3288719405) (lf 3288719405)) (node (lf 15906611405) (lf 837764096744439852) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1062965519663857672) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 107213658325016) (lf 134148203724860) (lf 1543675923)) (node (lf 34638307581975) (lf 8264898036627138740254) (lf 34638307581975) (lf 34638307581975)) (node (lf 778329) (lf 131953609588788) (lf 778329) (lf 778329)) (node (lf 64329148440629) (lf 1062965524495695952) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351717) (lf 13087244340) (lf 1351717) (lf 1351717)) (node (lf 69823350956091) (lf 1080969474288910366) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843421) (lf 954863184882860086) (lf 1843421) (lf 1843421)) (node (lf 2089087) (lf 9003056017858387312648) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222821) (lf 900806791724777496) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 8265006128515753967656) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 131954281250880) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 1044931877553012784) (lf 13355835527)) (node (lf 132504104607913) (lf 131954280759320) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297806) (lf 9371864818334892130348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 950356289404665892) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295408773) (lf 8053612568) (lf 1153049056546455612) (lf 14295408773)) (node (lf 1515577) (lf 774706005379743774) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 109959484866612) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 666607515668217864) (lf 8121147447) (lf 8121147447))) (node (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 7822347315643144585246) (lf 69823216607263) (lf 69823216607263)) (node (lf 141302345441489) (lf 9371810782835944980538) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023808609) (lf 828740400788733966) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12550791341) (lf 131952669949976) (lf 12550791341) (lf 12550791341)) (node (lf 57729796874249) (lf 954855488033030184) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 131954818121800) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375413) (lf 9002803831672416895012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 109962438189190) (lf 3260783) (lf 9445795912016963928112) (lf 109962438189190)) (node (lf 133053390700723) (lf 112158239719448) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709085573321) (lf 1144008871808794668) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 116010288382000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410069) (lf 92363473453096) (lf 9445795929609149972560) (lf 3825410069)) (node (lf 66524816023577) (lf 900806791724957726) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272277) (lf 16107110452) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 792708305234821128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035927981531652230) (lf 131955087138892) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 70922862534705) (lf 131951999549470) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 131953878564922) (lf 1925351) (lf 1925351)) (node (lf 141303352131776) (lf 8707800029585975410702) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1450157) (lf 94566321848344) (lf 1450157) (lf 1450157)) (node (lf 128107668906121) (lf 7379481350381815316524) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 131955220742222) (lf 7449976939) (lf 7449976939)) (node (lf 3178813) (lf 1098968476816998436) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 4630585349) (lf 3359055) (lf 801731997298212902) (lf 4630585349)) (node (lf 11879702671) (lf 8053489688) (lf 11879702671) (lf 11879702671)) (node (lf 12249124504285802504266) (lf 7527091331768779194412) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429788191944442740780) (lf 16107143288) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 122889) (lf 3416479) (lf 1098979471933276216) (lf 122889)) (node (lf 33538661720085) (lf 8322482200) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 1008901982096457774) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 130856044576828) (lf 1990771) (lf 1990771))) (node (node (lf 999886538786652302) (lf 927848737299611694) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570860085) (lf 7527109338470707314718) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 9371846809433940754486) (lf 1663131) (lf 1663131)) (node (lf 1144052310303654074) (lf 882780298319216648) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 57727649128457) (lf 16107724924) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 1008898681950601256) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 9371864829330008408128) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 9445534687845413175316) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 8707908129171172032550) (lf 1543577607)) (node (lf 3288703017) (lf 927843783054671896) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 7527136367765052981292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538450182190) (lf 950349690858405902) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12013723795) (lf 107214597963800) (lf 1062957271447273532) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 9371702681051725103134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 864793387331960884) (lf 974919) (lf 974919)) (node (lf 68727329169461) (lf 1153051261139943532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88253503491431971867082756) (lf 954870335600754742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356146207) (lf 7822320294045380313118) (lf 35738356146207) (lf 35738356146207)) (node (lf 794719) (lf 1008906380411404342) (lf 794719) (lf 794719)) (node (lf 115457138711701987074490430) (lf 666610814203101198) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128105521160357) (lf 1008893184392282136) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503777927) (lf 9371810772940340330536) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 1144019866925105216) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 747687702258040868) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1153018270220517424) (lf 1122313)) (node (lf 1080969475564863656) (lf 918844280247222296) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 44535523156041) (lf 8265096202707324796972) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452463) (lf 90166329311268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691192343) (lf 107212987334686) (lf 1099009158747635772) (lf 3691192343)) (node (lf 35737953558553) (lf 7084333437505344225310) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 112158239719476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7986798647) (lf 738665109706276872) (lf 7986798647) (lf 7986798647))) (node (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592317) (lf 927828392979054622) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564942032) (lf 9371846811632964010042) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889590849) (lf 9002839848374808018958) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12483674284) (lf 783720896249823256) (lf 12483674284) (lf 12483674284)) (node (lf 99135754527527676485861384) (lf 1008898683830009896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 1080977173957427276) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522869) (lf 9002812838871671652388) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1679493) (lf 3359091) (lf 97860696113202) (lf 1679493)) (node (lf 33538930286643) (lf 1008919572671741976) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178579145) (lf 7822239238048180518958) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 1062965522348212272) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 954870334661230632) (lf 1302683) (lf 1302683)) (node (lf 94300641405253634983526424) (lf 1008893184392462366) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 761931) (lf 139646433427508) (lf 761931) (lf 761931)) (node (lf 113643749955258445950943288) (lf 9002803816279254106120) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 22542605918217) (lf 954876383787122766) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953518256) (lf 1144001175227432990) (lf 12953518256) (lf 12953518256)) (node (lf 1925315) (lf 1144016568390189114) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 6493992585651732906004) (lf 3285391) (lf 3285391))) (node (node (lf 1941677) (lf 864786790262095896) (lf 1941677) (lf 1941677)) (node (lf 8560262138234951729288) (lf 8264925065921484406828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1080987070099095636) (lf 15906726091) (lf 15906726091)) (node (lf 3162431) (lf 1153011673150767140) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p31393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e02d8174a25f00dc897519380763b947899145050e0a847818f310582463e3549100a2a31f2c42fc88710bd30262fd862c8213042400b45ff8d3e17fa17dc12105f51e2e45488888bff1a842ff477b845201540f1857702ed1de61098244807707ec01d81d38b3e1e62067c6010c5900ee8a881fb0ef23c2c3bd878b0076033c79581d302c23c8460482af1e0645ec79886f7182d45460fd877b0f1600ec06791511de206a40f186010c0e463a3bcc1fb0ef145f63548f308ef31e2c0df80cf0ef21dec01d8c1522fa1a5a3bcc78b037e3cac0d28ef10b6a04cc3bd8179019e3be41968ed1008a08340ad87b90ef21f1c79091919e260d74122432d8c0e08b419651518ef600ec0678ef922a22fba8c7c69718291dee0678ef9174a16943bd8f2ca31b082409982b102b2055c2db80451e5e08b4768518b8c12148a5d2c1e90f3122161c687a3886a0eba218c38b0b2612741cd442588621094291478b80622e923c1c78b0f451b1636280d10f0622128c4c6c5082246228c1c59f02a12e9678991811e6200ec8c181510b3e169479583fd1e5a1ca45d28cd70ba633f28c4c49b093a0ebc7925185871a0eba8acc05502e5454e44c87c890df445c79741358aee079a01dc1fb10c207ec7988f1305463b64881813500760c2c0f24785817a45921b6c78510dd05b644b87b8826b033c77c8133026a3bc47819185034a3c2c8a981491e260a5414b836d1db23cc405e91650d52076c0eb8315062605b28a9c1331de246140d28f0b22b23b6401a81530b52454a8c3c1e922e100ee01d918583f645c28c1c0390b5605428c0c5a9006205428bfc5bd0bd500ee0fd803aa2c7056c0228ed0807700c401d8f0302a616a4798828b1e251df63be87bc8ff315b43c28858865b07ec0f1403b819e3be48b18ed9006a00ec88181530b4a16a47968f3122fe1dec196820903c51dee0f78f12865b05e412287c90ef61fe47898729065945fe0678ef91e260d7479045ff8d923cc21dfc62b0bfa17fc291403ba2c63b6405e80cf1df207f47898f2d0076459413a8f31052e1ca478583011e420d746aa403b83fa3c4c0a481e9017a00d40bc80cf1df20c5418981d703b63c841ae83bf0b021aa400b8f3100760a5c78581a5037e3bc4795820b0b6a056c48cc24509531ee444b87c6877f033c77c8f131e420d74796910102da3cc414b87291e1606941808ef1041632420b6d1011e4202f401a8e311c660efc0b683910a4612a4367416d8b06005c0b68583002e1ba407582d2877f440405e8035019e3be47188e33034a0c0416182c51de2036410584a71232137c2c183bf002d458e8b19159a2b21e628bec03122d945ee2d486a902a645e60068278a2c7052478982a322ab3cc48a7c6a90d91033e10091631e16455476c80cf053a453a067c0cf22e7068c8b95177801605cc8bac57703c545ce10091718062052a8a7c8611e612fd608183169703082410b914e90c316a43cc40cf819e3cc42d482010f3300c40a9477f8efe09341278b868eff2fd412b8b80819f3bc4067820122c63c2c1588f2085ff0e3401c85ab0755033e7789155019e06ec79585b50402458c78586f70b1205e417f87ed0efe21842ea42ff85fe3c2a067d1551db208048b18f0b22c23c942c98023093a45c479586f70b6a062c06787958f721de442d85d4819f3c2c0c585b502663b6420180070baa21743bd8795220a033a3c1c7830f3145c6100916f8b3e053217fd10505fd45b62d28152a2d71eec44c87d0a2ab080401a91030296458c785915503c609341258f2106ca33328b4c4cf05a5459e27c84b18a7612c2404c88710114596354827aa2c700c40db814aa2c300e42d5814ea2bf21ac8aec8870f61456e2c88021028d455e30581e4a2ab455476c91571e1606dc0a691598b523cc41518f12a2af0a547895155806a052c0a981b70b523c2c8a9cf31052e3c4a42ac77d10aa15b28a8c20f229f3cbc8a6c60703c518d629984f70ab518c631885710c69452e35486cca28b3b94789829f1db137268a28dc308c637224e6c2f505c20bdc4e651498ea21d7c6dc51478202040c13d514588d611946ef514385420a9476b513f8de244fa8a0c0410b6a056a89fc7231c3d44e6225809a902b166c3634789a2722d0a3c3c89111261e1c3c488150f420f7426080faa27b224489dc87d102944e655c85d316e917ce34585f18be615bc2f851378a8e124c27b84de9dcf061c0bd8ee6a243151c239840908a90fae2a4912087c30fac1f084dea26b181c33351338c12078a898c71d0e36160a201c5b502b90ff620184cb07f944be1c684ab0b4e0eba896c5ab02a544ae10480872255180e30286030a4544ae4d6808b137544a60808016a24f211c2edc89f105117662ed85630bb1449644f88468837101c20d51238a920ed4204847108a944861da8458a23f0ed42a3847708a9447638c8748a237151c23e85350ab144662048438a22f181c0f3511583be078c08186090c16148a889c0e3020a047a888c22f02ed443e0838118a21b098c15e510b81be032407d510989ea0b9438044fd89fa04bc0938b6e89fb2ce40948dae896f123c25b84fd0945441e07f81189a2b44248838d1505b6333a884ca5914660b6450f510785d20b7c65c51059db203dc78551038ae200d40a95101817a09e287fc1310285) (ReplayFast.packedGroup 6 0x3b4410f9163180e181c5df514595822b6c1108bbf8e723cba3fbc135065e3c4c05a803b1dca38c471981e903e23cb43008313062a078c360824f0c610cbe78981ab05823bc479080b5055a04d401d8ee5026238c4719919b1db245140108313062a1fdc19781e903e22e0479686c10c02078c110821f1e5e2efc76885b70c5e01142cc815f1e561ee40c09165912e1eb40a2432f865e1eb444b87b900763b9409891651e5606042da815903ee2e023fbc03b1dca16343fb432f80763b9476c8021065d466e09a919b040a46ea197c32f0fed46ee8cd80b51c6238cc18983150d8246de0178082a3373cb40d580b5058604d478981f700763b940f88f211c66443c1af8ac90242279a8bec11506b11fde8b28f2a835700ec77287f71e5a06ac8aac1f11e2506ae09a81f70fee3cb40d591931e623c4c8aa872918311fde05a917d02061fda8c9c6a904f145f60d586ad04f11fde7188e330d821fda405c8431015458e10f81e28fef04d410287f6a2ab00ec77282a122fa09e25f7c16d0f592efe7978f2100763b9471986830d0e093c1268f2b1e6644740c083610e722efa197c03b1dca163409881470286464c19747f7835609e4362c5730afa18ca0d5c00d018206ac78981e9016a00ec7728e311c6607c4796831501061b0621484370a4506ae05e803b228a04d418283070356092c1288f211de22e045f7432f83023bc2068c5a10d9102d68db813500763b94068835b06fa3c847898f330d823cac0e280b505860b141608ef1229e3cc4150832e87c3166c364432f80763b940988e311c661654392832f0ff61fdc44388970f6221c40a39155004a17c41f08f24816b3c4c01d8ee504ee09d434f86a9016a030405e8f311db245142ca87250042466c36246c1826a03441be8f331e2646dc01d916304ee09d435480bd1e623b648a286f10d81458e01d8ee50b1a3c848db82ad05823bc42da818122c61eb444b91baa2c700ec77281310282458c0a151bb80763b9409891bc81a346dc01d8ee502620c1415682c11e423bc4068916323763cac2c685b50302050c3d68897237b1ee40ac8209042e21ba8ddc13522cb0714184516380763b940108ed9017a459478982a11e61034618282c11de23c8416282c3055a46dc09a803b1dca04c47188e3301a209ec8b285730b021ab4798859522c6051c0a08019004a00840c08f251db23cac1f0810d02160eac8dcc4270a45458e2be803b1dca04c43d688970f72458c79585b50302056410481e6a2c71eb444b88710af215cc0e285eb22ab19dc341868d1e5e3cb479985b70bee085c1d7c7390c7d034618282c11de23c8416282c3055a46dc09a803b1dca04c40068015016a02f41398ed900420ebc79891630d9e126c068879710f21ecc8aa8146a2c700ec77281310ae216142cd81471e561eb42da8181112e1ee48b143af80763b9401081310b2a051c3d687b3112e21e43dc879701a2126c24e8f25075e15c42ce8f2b0b6a06048b143af80763b940988e311c660ebc1d683e11e5616d40c0815901022e028dbc135236b3c4c8d9c03b1dca07c47968601110546c6022815ea33700540068e311c66126c24e8f2503ee220c8ab85710c120ebc2198522a2c7079c01d8ee50262082410f9162910707dc0f246c38772005a360c69f0afa15cc01d8ee50262165401081470f6621e444186c10d861c94394849d1e663cb47928687086a18aa212c38b093a0e6209acef900763b9409a817b1de205e41608306826b3be42128135233608248d8519b858200ec77291b3236a05dc2e28f2f1e263c840f58213233546d6160801104f146ce1608e330af205dc02c80551da20c4c8c98f21023e084408a8adc826b3be421282c1026a46c601d8ee51e423c4c0f5919ba3360d748c44135841204d40bb801104fa15f40f34135841204d2212cef91de210941058f20884b3be421288970f5a3c4c8cdc03b1dca04c40f5919d1e621aa48cd8f2d0b2205040a19145004a3c948d7c5a709561b328cdc6a9233600ec77281311c6238cc2d087a3027e050c8a285970b1a44047928f2b058a0e3401b84ab07c20eb23d1c5a100763b9400c802500423c9476c838d09561e8a8cec1310b2a0a840a044259de23be48ce8424a35317dc30c519d8f7200ec7728131055a46740ab85631e4200048d481430f5e22643e49190a35300ec8d58ee4884b3be401d8ee5084a09e43548f31235600ec772859502623c84789835d0542467e0a091898f5e226430ec7c90489109677c803b1dca04c40068015016a030405e8ed90042467c8d482770ae615f434f86ad0d523cc42ca82a5028a1ec43d9888710f221ac3cb8883235a3c4c01d8ee5054a16542128f2d0e52462430e442580763b9415280211c6238cc068849b093a3c9421283aea35b07a40f251a980763b948d491ab83d63c4a8d4c30b00763b9476c802102623c84789914506ba469c09f519f80763b9405e8ed900421ee47788ef9026215942b4815b008a3b448cf830b1e423c4c8a281eb06ba05148d3c7b1234b221c8d1c7fb0655467e8cf91a31e59467e2fa919f03cd468e2fa91a183fe07928cfc5f7045a3cba8cec03b1dca04c415682c11de205ec0ac519b858602fc13c514f8b36453a8ccc4f909bd17b62cd85eca32f19ac2f6515580763b942c2859522a9465679284ab0da1)) (q (ReplayFast.packedGroup 6 0xb6c15e4ef98a9a03a408c47e9900a1fa21d7c325075d17fe2ff88289de318040f14ed9908a38ce45488a69c63150c36e833d0e792e06083854d221e0c5c07180e904f123de2a186dd06aa1cf2443c1dd0b0521de0b582d490b31b7419e87aa90570ed42004801913e22723ffc82b0e5e223c45042a984c60aa23f5c3df0fab20a43e9c89f10211f46447882a8f9f03a488747ab8a861c2c3aa83af0e7a18d644e85ff913e22aa2e4d1251139161642687aa8acf212c4268892875f1d541aec70b0e5d0bee2a38634828700940a142af89f214ec257426d8a720e74257426984564532133c5c90b8e137a09ac7190dce1d1a067c5890de21752060d1930d5200542c1405b8b92016a003c57d018209ea001c03b1dca033c77c91ab04ce033c77c803b1dca000c7958193231a1ebc44c87c91e4208248c8400384ce00ec772813105f6000c2c2859d028e0094792400384ce0bec13480071db20abc05a8f0300763b94098835d04da000c09a814686bb02d42ff8f02855f033c77c82671e423c4c1ae8269234a1f4a003c26705f6001c77882af1e1606cc2e182691e42082405a8f0300763b9409880210172456c0a38f2d0ac615942b3826d0faa21e42f588770cfe19ac79983af1e5d0bee1338f21019e3be4789835d04d2469a157cf21019e3be4789835d04ce09a410480b51e0600ec77282af031e0bec5c047a191260d6642687a085f71eb43d7889711321ffc3f582fb06b11ee61b5824484cf02d4781803b110e3b92003c0cf1df200ec772817b016a3c0c79082b504d20824098918d0f5a225c3dc87cf02ae001c133456b8b3217aa201c5630aca18fa135c59b0bd509a679080b51c623c0a067cf21041202d4781803b1dca04c40678f31051e165435082690616087c10e82211da23bc47978045056a16dc0af87b90f76225c44c87ad0fa209ac00191b5028d09a605a8f03019e3cc4350803b1dca0a3c79082090262087c10e82211da23bc479782b5008a16dc134916b02bd033e01d8ee50ad6100c2c285910b1a3cb4795868303f2033a3d1c1e90c5915ae05a8f031e4238c4104803b1dca04c410e8ef10ad202d47818f21056a087c768804502be1eec44c87d10ad61e8a201c4031002088479748018b6e087477847a3910e09a2201cf21041202d4781803b1dca04c41108f2f0806216440187bf11ed100e3d18f2d1e4202d4781840311321ebc3e888011c630c34789480180763b948aa80b51e063c8410e8ef1056a00ec7728801110f0a1c78948018262099c001814688073c84104887310021eec790803b1dca100c795859b0d1a221c78581ab23363bc2443c68d0b3607142f587b18af21b22201c03b1dca04c47898403000a0094010856d1e4a3b6434f91ae8f471e8c3d88f2b08063c4a400c63f0e723cca3dec7bd0e72221c43a863e88073c8405a8f0300763b940988287043e08747688ef1008a0ad40c0840317de05123d8c7a31e42082405a8f0300763b9409886831e260c341438e31043e08747688ef1008a0ad40af87b90f7a225c44387ad100207a40a287b102f2097a718c0b51e0600ec77282871e42082409881470f5a225c3dc88f7843a3bc410f82b523623b4231cc57d0d910b2e1568302826b165479885850b2e465205acf21016a3c2c09a8ef906c60b2c8a2803b1dca063c098863904121ff4796859103da467a3fec601234118e605a8f0b026a3be41b187fd0596451405a8f0b00763b9409a8ef9031e077c0f4863890df454c3d747fd859604d477c821310dd0b2e05a8f0b00763b9409a8ef906163c841b18f13052607ac8d382ca83570ac42db81aa8ff7170c8ce4639a31202d4785803b1dca04d477c818f23190b2e05a8f0b00763b9409a8ef9031e0a4c5c041358c720b2c01d8ee51c6238cc0818f1303e23cb418a86c1059607dc05a8f0b00763b940988f1301060a4c0f8801900663cb479286010b2e078c10e81351de21ee40be9164859702d4785803b1dca23dc16547b186b645f2165c6390ffa44141ad830b1e4207dc05a8f0b00763b9471981031e260cac3fd88870f6246340be81971de23cac1658bbf1da2047c08a8ac28ffb441431c91b302f20d6c18587fd231a1ec444391a31e251ff605a8f0b00761ff477251b3a20a07dc8d980b51e1600ec77287fd170546ce05a8f0b00763b940be81971de23cac2e1817102ea093c00882790ae617aa8c6cb811e251ff614c829b0ffa3b62882c03b1dca3c840fb80b51e160d9460588f785263c4a31cc1f7016a3c2c8a2863902f23c4c8d98b810f5a225c3dc88f6974f181c0f04639a31a18e25ced1470a4518e60fb80b51e1618e447bc13503bd18e60fb9157228a02d401d8ee50f76226442989cb220a02f43c2827b1e6215f434f86ad0d5616540f088f700763b940988e33043a087c1108ef11e5e115c2db8b9d0e9a15b431c8ba6a31b07dc05a8f0b00763b940be918d1de1467602a8176a337170c0d785eaa31b08740ef5145816a3c2c01d8ee505320a6c76c87851e612efe11185c3035e45625c0c03b1dca04c40a0919d027e164479887a31e591ff68c78f308fef21e43fe432f817a09d20d5c13102fa085c0ac413580763b9410e8ef11e4205f48c640b5826a07dc0d582c11de23c845c087f71c6602d41618135065e443c1be8f33058a0c543a39145022a) (ReplayFast.packedGroup 6 0x223a914c583244f103432484528e3b1c748b152258bee161c2eb861b2447219442e52158daa1c2c41b883b115a22844499214a4431c2c36a873aa43f0c5429148f791ee46bc781521d906a176c24f521b820e047a90cc02900e51f562bc86c687bf0f7c301c7d5093d11463018451081d472617291c8a42f0ecc22040eb8baa20fc42e40e581d6039290ac73b0dfa1cac31b92138b9a183434b52118e161caa907d127093d10fe8cf843ea41b0e5425084192417206c41652098fc244328d4c5270d7a46a2903c0e3002d481636a92038e161cf2900c5a7075547fe20484528da30ecc22246cb8da215cc36551fd8a6e156a8efc407088147462c690fea37f149c3ae86b92353154c89384a2a2cb038c06151418faa0f6a420c833104d00260048840a25b1c4c39e511d8dce1d1a885c59d07554426203843e9dcf058416648a98b3a0e9a44fc029005a12ba44cc0eb112f014426f488f8a661562072c0e5002d223629591d08f0f13cc3c348818dba46fa43fc031225921f6274910a90f70a8c8ef487988f245920a1c597028521c62c391a890d30614773484d844e44e2402c18d2281055e099815682b704cc0ad415f8266057a0acc13302b10e5e1c5839687330e2c1cc439b87160e6a252c48f094905060988140828f04c40a344418a821102251c48f0945127e247849e8aa714fc2a9473d8a861cf208bc545022d1cee2a1873a8e83150c3a044478a82111a222c541088910fe2a0843e8887150422141458262051209fc131027d1f7e40287de8a132134284483b909a20ea41fc899107d201e44c88068f5f22643d74865913221a240dc87d10351f1643e87c48f2321f43c847c190fa1f0241bc88f106d215e447888c8fb7223c3ed4851913e214241cc89f1071206644f88188fb3227c3ec47c3913e1f0a351c8a90d4520f6454883c8fdf22a43f74803900621ea421c80310c92036401880c8f1b210c3c647ed90f21fb23cbc8790f2d15b644b856c90a7225c43846a390fe1a8a428c8810d4515b6428856c9083215c2b6483f90a615b2284c8410a1120f641e8508907320fc28444c59072131241bc837098920ee41d84c4906b20d4262415d8b6a04cc0ae44ad89f214e4256473f8a861cfa781c6d722110abe24982ae8863008c2184ee58a9644721d3c38d074d0eb61c683ac81871264061455f8a8e157a2adc5470ab515662a38558896b124c25a44af892612ba259c4930965103e1c8840e87530e341d443ab871a0eaa22ac54908a915862a3856087830e3c1e044578a92115a229c54908a511662a4845888b7152422d474d8a961d323a2c54b0e891d262a58748807700ec77240b5816a3c0a08ec54d023904662a681188e8f152c3a3474b8a961d2a8ebc4fb23ad446e27d911aa227153488951fb8a6e15762a384fb0ab947e629b854709f6120c2ad411f8a9a047a883c54d220d47de287810ea3eb0ecc8f9c39507b547c600880d8a3df041c08dc54d023547b68d787009723152c5c851eb804e01c28f4c5790bd5479e295870b0daa47428f2c6bb1815478e2df85eea3c315241da84dea3bf0a741528fe2a3bb0f9426f51d78a8e475a8edc8a5103b213440e51d9905e22923e9c3b308360f6c3e988189053055481c479d9052130c44f879d01f5475e29a847d0ab54746276875d23a14756167872ea3a714d42398438a3a3227439751cf91161bf2409c88f1025229e4548543114e1cf28e6c7130a860d2436e873ca3970b8c8e4c6d70e09471e40f880e8943123c25051c58a8e15723c0c3b307b9002600488430f0104d62a58134a2cb0ed48b2482f909a20ba3c9c8050f25207e454881ea38716f433151bf86a646fa62cc46718b112b624984ac84db124c13651c18ba613c403383b308ca0f728dfc155057d46f623c83ea913b1c04167c2cf113946ee8b38700a36b19543bb42cf913e222a166c2cd09ba0b3a8d9c70f0d76469e18f872ea323464437e519b8a1e144418b49c9891e1ae425147cf8a9a1f3a3bfc77f1391459e2ed888a8eff15343bf8b9181d2441a5c7c2eb171b1af43804b8b8926459a5c4c2bd154b0c3c3f187f1913e1fc23bfc77f13932a9409089c8970f123c1ca849e970b1c2c47b4b83804e020a3c5c78b05791f8645487e08eff2e1c2a6877f1722455426791b3171214dc3b4855c8eff46cc5c48b871392469c1ad8b8d170a1b5c5c19109111222a4453919b06a62e2c3b5877f07092e0e5c78b83171946ce09689c897071aec5c151b18cb646aa3c5c78b0fc146be7198888906722a441984c4a3571b843728582a34f1d3c5c691a71712151c29b855d099e27245c78751172245540908aa4a34f2e343ae8b8ea34b152c8aa84dd0e8d12c624984b0a347151c24184fb0ab14686062810e970f2e1c09589c8a33f22bc412c87d1049467635d8700a21b1b5c16e910ca337150c5c686d70e7a1c2c5c74887a262221a8cbc0ff1df1465624b8522910f0c5c1388886a32312fc1ee510f8a9a443a8c6c4d709ba443a8bec2a11fc145ae15e87e5911e1f923cfc88f0f3d45963298452a2b7152c3a38521023145562a59106a2a71c5c38a8582a28b152c38c874c895b0e7425651258b3218b2882c4930959212e426884a80f3152c32a874a80ef01dc00580789e6316f42cc91968cbf196c32f85829e5f1c3c18d872e9e17))) (q (q (ReplayFast.packedGroup 6 0x49a43a392d78d56440296ace110a4e3872969c75719420d4c69f52d18e9e040c1c28251049600bc06c80bd259f44cc18b52cd99e61d5c68052cb9442048458252b5a56a287a66cc7510d72336451152c98652185486d4f53954204845be4ed59ea602ac76a52c782422dfa962ca95258704845b852c1953604845bb52bf872a495a95ec47b0abd4aee0908b68a57307fc77852b7953e4ab60908b7aa54b0a1c84852a382422d9a950d2a111670b5c922832f1b9a4ab42748d0b01fe22ca6e6c6cb1b99342e956852f0d7e48e441387d11c6622848d38d7f1a162e1459352a1943e048495080ff16054a8650f81211af22c0a459c2d7248a0cbc36588b31b9b2a2c35f8dcc91674ab4274852f0d7e48e441387d11c6622848d38d7f1a162e146bc8b268fd31fa4459524599fa4aa454f4ceba54a33aa845c48f09ce4a346808d4d1546360436b80df1e06098c564888911263a1c84585270a5a20cc1ac8e1d1be649148eb83c91bb94a3627386d515921c04293852d1112222c4498e330bb60d6439e84a5251a331c1a48cbaa51b38cc2a1848f25364a348e6924501be356c41983c91ab94a362a18d0d1a7e349c1a791d7162e347408c80db251a03ea94ec4e723eb1ae4705c52f159137466e88a19256633026e8c0c505ae1f5c52088f7164235e608c8d6d81c633b601780d88faf0aa48e68e330fad32f665e8ced151e34e46b686bb1e060aa43ef8894997b139c35c852f1592128c36b87d1197a343c45091b29acb20bc3ee4d2f8e9e2a345108aa3149228d43ab8263152a2a6c845855f23461204535839514f134a627a874f0ea21d747058d391ada38148d182a91ba21f7403283592489347e6a38d412346157c68f845d090211ec0328d2923ea34ba695c4f50e9e0b5c3ab8d2b094614b49508d731af23594872c4810abd356e6b991d71ac934ae2a186d701be123c27a88271062176c3f088330f06222c43e8703079a34946b98d7923463572692c3492219336627a874f0a5e1d443ae84a319f632f467a88312346037c3c18cd900ca03ea68dc4e90e9e48e4416883122761f7c3c18d1b10fa0aa46bf87531aee35c48d180651ab50aa618f82a89a3713a43a78d4b0ea6350c69e91a30abe346c22e848108f6019469291f51a5537369518a1e9ad301940968ddb0aba386269ac74f1ad234d47068e0f04c6037c3a983490dba0af47038e010fce468c1ac8dcd09e64a72379d2b721ca1bcc35e86bb1a6d4ade6e792990d7228826e7c6bd0d762a32379d0e50de61af435d8e11069235aa379c0df0de61d3c87286bd0d7638446b58757221a380c70487e723460d646e7929d80ca4912872c6f10de61d3c94c86b91a021d5c6798cf92346157c94e8cd69e3f3c7c0e490e4a56b048458151f78a4247da92ec3cd24b948763a78a1f19fa32e467f84e901be14bc2a186dd0ea633dc67891a319aa157c247848108f6337c671839507664872959cf03256346bc8e652ab9ad24aac545529b946a2a7c5518a490dae139c35e929aa553352471292a91af94a8e9518a46a55f22748d952ad9ad24aae69a8e0f255347341a480df04c645ae36e916aa54f02ac83c52a5951a34dc7088e0d1ad6037c36b91cd0692098c8b5d16b11594a8e5508a3325430d241319088a53f292c3a88a46a53b117424080650fd6338294dd1ed23994a666748ced0ea233aa94bc3b508f21002934c10324d14a561d180d7055d4a0e94183f8914f229c422529385ca2b12948c6b90e014a3e049845aa51b0f24419528b88f6195c34d52898cae11d422b5287809e47aa942c279001a020a941c02d23094a061c8852298171aec605527f8ea631da93ec30104ae0e0293dc6551dc949e61e38702a4ef194c22952758996114a939c6530e9549c626e811e82d305a400b526fa2a61d12936c6d50e0149ae12581610399469e38791a6a4d31c6418b52678a7a148a932d1530e8d498e0a39261901a1eda32ec74f24b5196632e86590b05497e2d183aaa4bb1b5c16e8702a4b714dc8e252598112485a905c49f2416108292bc52d0836482c24f48b1903a22c292ac49f22cf459c37e52538e1e20f2928c6dd249f20dc456524d8b4e0e9a925c6a70d91492616e8700a47f0ed4229523d80660ea2901c0330b4e0eb28f2c3b32211472e0478016a223015488851918ba6472a88cc53d2252043a626c4752231312e03385d32321312636e9202988f16ac8c24c458a16043a621c4d30a4531061c984a0987f013c0e64c3d89b2116a605c2f10e011f562b787d48fd70e5429687eb09412b268dd84a293cf279c0968121188a2b2429b80ff181611749244c0b93ce04b4622853718161384279855b187a120c6234c0b93ce048456480ff025a311429b8c4b188e47e461e8c49247a310c17d84f7090211ec8e291e5187e31043a787650766101c62686d518160bc43808889103e48fc220523d93ce01940968c4518920484564852f0d7248f4924c55b248f133c08c524581be0b6c07d524380660eaa920d1d90e5548fe042811aa47b120423d8c3f18820e541d99141093d48ee26e81188bf314dc27d855a801317e40044507883e141c39552398a5e032435f84a2a46f059c37485caa46b00b403952338dce1d32918c04b00e548be38c8746a35313bc06491a8a45b130c380522b887200cc1d6488f89ee) (ReplayFast.packedGroup 6 0xf221d8c3110a9e1b2c1808a05065e031416b84a119d6139c65783b11a1a331c6c08a4901be1af42a18ac9079214b46ad8d5c876332bc273848f094a340465d8a210a86473406f88ab115a176c42b879f106e1c1407d83b10b9a017c1e68cd723ae13ec67083ff0a5a3102657c6d70daa3532252d29b0d7a139c56487010a02222444587e11c66176c2528393211603fc6578d4d16fe098c06f8347057932be39e91cd069e2c5a250ca05018a0c0416b8cbd0daa4a742508caf09ea28b450c86bb0fad32be16b80c5197a1b5494e870b195e1aec38087d7111238cc39e834f1af22c3a657c2d7018a32f436a929d196628640908d791ee51f8e35d92ae89430b5c06286d5253a1c2c50283011a0a33045208dd10d7603fc47b8b2086231b2c1808a05065e031416b9321062203fc3f184a1195e1b5c7058cbd23ea37463858a0519821aec6e84e0ba64232bc36b8ceb198e360493c8d7289430c040628a05065e1b2c3f182d7062203fc9908e0b19d612846798e1d0d7a1c4c94644a1891e14fc29392ef0dae4b6c97586bd01be34043898349239a229c45588ad08ba176c42b879f106e128438280fb079a0e4c2e6805f07fa335a705c301018a281419786cb0fc64c8416b8cbd0daa382c29592e525aa32cc971c6bb063e479a96ac2d7018a0c04502832f0d961f8c9908cbd0daa382c29592e50e1e0c4407f8dd10d7604b450c4e0b8daa382c8e688ad10ae1c04966c6bb0d723392705d3191c1634c23f1c2d7254a1f8c3a8875d25c635023f1d2a526424b3496a8d3f152a387470180df1a4a1af43f18d2b0bb6149425152d58eae04b455152a5a54a36043ab8d7286234b5418892a5165229240928d72a54b1d443ae8d7486230c4495287510eba3502952ca351a9a4a9469f4311a5c64b341888757154604945bf4311952a38745b880df06920c42971d3210ea21d7467a8e05152e1aec1548d6524714b5697d92e30dae4b52971d2e325e235ac66086bb261d4b5697d932125aa3dcc67592f116e13dce65e8f7306924be297dd321264a32f498192fb0a5614bc97e532599d634fc978c52725e14b56070834725f6140499288ad0e7a32f496a5325a642215c3f28701221a4c9435c852b25f94c96675852719e54c0e36a9303195d03b605d80eca3e3002c8f85323806a4c7e2d481529af303fc6bc531d952e04845b952a589da1b5409292a4995f343c36a8caea61f13b436b92db261e4c7c98e8a40a63f47341a488ad263e1f944de80e11a494c3e9878b6aa63334c435e8cb4a6070d3c95252e3a5c64c646838a431ace330c5918d750d7a4c0c47b532189da4c621e4c48f0792209c41885db10661e0c44580fb079a1c0a188c0fd0e26443413187e30fe20c42952caf116222c3c93c8b18995f32bc6838d051a1e49e635e917ca41b1b5c95244b7880e48321e4c48f096e12941e480fb0f361e0c419889524f10f261e483d510662224381531f81be04948868b6b0fca22b48e6531d824a2c8276cced90aa54c6e07080df13854c6627384f5150d17062e085bf09bd4c5e29384a289df2a2c2778e00a62b2be4989c12114294c46509812115ed4c36548812116d92c5658a812114654c0e2808ac8a54b1b549818b18a2fb1d5c96d5011a0224a948be9086a54b0a2c1478ff8a023404495290e2914f229c2a952ff8b4a4bfa985ca2f02422c42982cb230242290a97fc20702a54bce57f92e18242286a96eca19024a2bf296dc52715914b460908a18a577139c763c6bd0a5a2b2263fcec10e523b1a502c02f01b202ec88780bd25c24b4408180c506020b5c18b851525fe0e1450281d718fd3dce2978f729ea747641ae4c7f870a31fc7a992b72576270c96e876b16e94aee36581211516287c51989f50d7e0d5419490b698ff0e1463f930525763dcc97992daa60b4c14986930126161dac97d92fd06aa4c3e0928a8ea61b2bf44de8b6b161e2b4435d83291e060b3c1ae4c7f870a31fc295852f25fa1dac5b2930b82422a2263fcc7f25774aec5464c7f8a4e4b6c63f8b70a5b7048454a8c7f8ed64b02502c6cb005e036424c8011021a031488a8081012a31fc96d930b140a14b453c812116a528165028b68a61714bc2988a0516954b6e95b8de38a5e14c46f14c7f8d964b6c3b58c7f26114a8e9518a8aa6132dd4983c121153131fe63f93059ee6139c981812125d54c0e09092e69ee73dcc36a86d716313dce27392e515921af45824c7f96ca28165028121151d281663f81211432373c50280871ee54c060908a2c98ff0d541ab8c7ea5ff09441259132a5f74bc469c92fd09da4bea97eca871c0a380c6728d3116c61c2c35d88f6a5f74bec546812516d14bee97c8125151e28646e791eca5f32bf45b592f78d7647b638591ed0e794bd65168125161d34e636a86d71a714bc627392f125e64b9436a86d725ce049458c52f389ce4bbc36b8ac925d61af40928b04a5e3139c9718ac925ca1af467952ef89ce32ec6a686bd0daa2b22976c84b0aa5159e38085670aa54bae56492e525d31af451052e78daa1b5c51b52e38daa1b5c6a052dba5be4b6c9718a95152e2a1c36a84e725cb1ae456452e389da04a44de89c5137211b48df52e1a4d202f467652dfa5ba270c0948a92a5bb04b40908b6ea5b713d4096812116222bfc5b18b710dae1aec56452d98e32)) (q (ReplayFast.packedGroup 6 0x1c04444888b1c6620cc2ed8b8514961da42af855d14761b7c1d98473147d1f6e35e84e7091e1d3c2ae8a4514764af48728a3f0dbe0ecc42043c98d7a139c36b80c901be394494e83c90e9e15740908b1c8e672ca40908a488dbf14bc91c849f14760e5451e42a781960c4401b8a050a6e1b4418082a715fa2c8413186cb16d21aec15dc31f021e42140808274854f0c4401b85370da20c0416b82a70e9e1da4675810f020209d415d92d10a13098c1a3831f20fd0a9e9688537006e1b4415382bb82422902153c5370622038406586d705ae098c07e8347057a1f9c2c281170242022453e92bd1511032e01b8a0525460c0401b83110196281495a40cb940a14dc36882d70d96002427480cb054e1afc95b42a78a6e471426682d70da2281400480c91f720a9c3a38521021d0a9e00480c90a6e346c95b40cb8ed2285a063cf9d00f709d4080810e8013123c98d88d711aa291c4e18a9f04c603f41a385450a5e1afc387831f061e1fcc3fa87ef0fb61f942c2850911360aa415382bb057a045c39980cb018e1b6c36f807b008a1644004431186020c4401b8a051629285e3a78d0b25510c461808037140a0c4458783012601281629b89fb81fe043a188c0370a6e1b44180831115e2048450646d18206043a252c52d072a482a188c03706021b2c18884a5024228d2252c301094a048451244a58d7a0c0418f8121094a1b4412b8a308da30c7c29b8301021e41740808275210a02ac1468f1b037a3fda252c6bd1f5d0c4635e8b17161226c418f80c91f5d00de01b84a50622281418093210da227ec50b8b1715e22c244d88b110a5e1d7491c91d92365285e1808a050622129436889fb264203149858a17024a283250bc5270d7a128c3e888a1142e049451a4a178a4e1d748d98125144927ee97a8d308da30c4499084a50d960c04502832f018a0b5c36b86d1142e27ec96e8cb3024a2a32659c75d0a561f8c0928a4093f733947018d670e621aec4fd4a178dae0b5c50b929d0eba4b8416b86d70d7214bc25188310fbe4a743ae82a92609285e6598cf31ae61af450b4cb3996604945104cb38a4e038435e84a3104e1f840928a49195f0d1c88646d18dae4c8451586d116e22c3609689c494572da457e8b63164222ce3ae852b0fc51b4636b852f0d724a74251875d10622c8c57f87df055100de368831111661aec01b87690a6e4714270855d094a1b2c8f88301140a0cbc0629219145632bc58489b1161a0c7c0328f1a995f1aec16b86d7195e2c744d98b2101be0f240328e38945704842a286d1062222cc35d80370ed214dc8e284e1140a03141808cb3145a2894247852f0e1e03f42518827107a28c495e90e51456101c5144cb38a8a03848f88537006e1da42ae92190da20c4445986bb238a138425286cb0602281419780c519663c141318a4504ae4af477f8097014a3b52659c6d70d7632bc5208a3b091e14bc25188270bb620cc445925c995f0c7c131908491671b4401b87690a6e157425283110d9647c41808a05065e48644598121149228d46e78a1784c627ee1a3908891672c5c5948b45138a2da413180650d7a3c12368c4a5259622cc01b87690a6e471426586d122420e1412891b68da300dc3b48537238a13343a58caf0c6e13842af845d0aba129418880c5070a095c5808ce70a5e1ae42518121104e207c5098a1713f644ac3684caf806e1da4620c24b07092c9e5808a3782422872459c0370ed214dc8e284cd0abe12948f8874b0896025a3eec6d725391cc66b382631a610f3694e87e31acd0c4601b830106220f3458a4311940a0c4452384a50de704845934311806e0c4413183cd256912de30a873086230c443658301140a0cbc06284a5256a4a8c16b852f0d7e0aa43ee882f2112128c1a384e9138512961e68036894335941544311806e2a7c1888e19024a2dec1e6cd6d22a90c4601b85370ed2471426684cf22b64ada01bca05018a0c0416b8037062235f49228e251c1a352454f8cfd04c60d243a784e90dba037c15e87e706b203ec6b48037060228141888a9f0a6e04b470c4311865e031416b8311094212941e68cb911661afc68d87530a6e34f2252cce9255634d43a985371c0112866e68a1e879b14bc18880c509d20f3435f92a10e9e1d4c3918cf719e214dc2af91f921ca4af422e8cd519be12dc67143cd89d214bc18880c505ae128c4138e33079a22cc8e68cc4879b14bc27484a310621f7c3a983b10a6e346c90e43b199e20aa46b843118d960cbc67f8d7f1c1e352c18f82630d7e421201bca05018a0c0416b83110a9e14dc1d8874f0de6471427080370ea2128429783cd094628dc416913b1a3d12863a892991a522a3a1e6c7510a6e1d3c8e284fb09c214bc66c84a310621f7c3c182a91abe4a7c032887c806f0c4429b83b10e9e471427d84e10602281406286f30d960cbc16b8caf079a00dc7088aa31a9a34046ee80df04c63a1c1e44037862214dc1d8874f0abe11748e284fb09c20c0450280c50de600dc69b8d451a3a439495e8d27257e34b201bc301140a1b2c18883b10a6e0314379803705ae1d3c8e284e109f60f3465791f1065e128494c8e0904c6095c822921901563c1201bc5370e9e471427d832f1a5e2a6c01b90e5075112862a182d701be34ac1e48cd6879b32bc6868d81149235746b580df0a86) (ReplayFast.packedGroup 6 0x2852082c107062d02fe26784db07fd002613a83b1020a0024063932106020b5c29f80bf0e9e149c35e88310dae1c04444888b1c66200436f88c1149229143b38a4b25ee2e141ae835313660ca44fe80ff13ca023c08d46df8a4e1d3c36b87e30dbe1d9c54d48318e9e289451a88310fc51f8609489b2817f0ec400480bf0eba2a6c12b83848fbf441c26e8078817f0c041d88009018e4c84082853f0d961af405f86d70fbe289205fc5270d7a0c0416b870111121f8441d8a351966210405f909090770b5c3f1883b070a09444f24a29816241e229fc53f006e0c041c286d104a2092c29e919b03c6020c2be917890771d7419490e28a7f0ec4082852700121af40639321006e0c0416b86d10a1e14f429f874f0aa6212442b87010dae20c69738767146114fe3a785270d7a123c41886d70e02222c2ed853f093d20c62368a288a7f1d3c38088930a7e04a43fac46d137114fe1c9845d0a7e441c0718b81099e036c26d80e70b0220ec00b83c5004e0fec2368a5e8dbf4b9c36f46cd8afa1b323efc6cb146a1d7418f90e28e0b1b548be43cda39a1fa469241058762041429580090eba1aec36580c7264200dc18082d7079a4bd436b87011112224c719884b0aa6117438286d10a1a14f409689bd14e22e142308469151e29f45448a63076a49da382d2f50dae14ac3ae93211456049438243cd8a561d7407f910701c6046c08784dd01ce0f340968705945a290436b87e2879b14ac3ae86bb233609e42be8581002e009c018807d22c6078c3bd8093045a073c8a285cd1a721c14449884b0aa631641948f1b1f5e479c07a8a8e820b0ec40968a8c8013002413a8a8a81c704140718118801300dc063800904ea2a7c35f86cb0da2143c29e92df14ee2a7c46c910f19aa2e0407385730afa005c03e87f513e909d609683b080130ec418083cd0d9604b435f82d7146609d400447318ea62a8213ac0ff148e0c7c51982630232038c13a9084879b0ec40968a9e8763031c01b8301079a0b5c69e8a9325be380427480c9132e1b2c70c86bf247220c43ef83b1221e33547d780e7065231a403e8016879b031c01b830126420f344c58cdf0d96380c35d8731221e335436880e7233609e429e85730afa378400b807d18be1fd631992c88e63380c35d80ff1a621b5c6b38cbb0e62359c07f8d310fea04641a4834509ba381464d80791bfd337e06383cd150e04845b14585a4c20e5a1e6c301018e0f34985858501921b2c35e80371f5e031c1e682d70dae4b0c194929d018e335c66cc12115a5335e3a7825107090f362c280c90d7a031c01b8301079a1b2c69f8cd71a0e0c7c7d74cd79a7e25048878cd51f5e039c194801700fa30921e6ccd70dae161406486bd018e4c8401b830105ae1b2c66c8251036e3e247d783cd050e041c66a8f9d023609e42be916299b30b5c35e83cd070a1d3c56485250da10f366b980ff021e14bc1e6850f0e9e46949524cd78b0a032435e803706020c2c13186cb1f3a02fe13a80bf020a046265ec10522c932e654a88d781fa0c7c38788d68b0b031c35e8cbd14860c045178cb9198a26fc1a38585010e0294503824b0d96419a662c0ff023532e636583010d7a32f40638a2f148602142c289bf26421b5c88384dd19720b5c3fa8349068a2a5c5038a950a5e1f8c3a7807915211fd6883908901c609d22c2c3470b09023e04787e7a20e01f4903458581c21fd407e87e70b0a045a65ec0c7060228bc99080370da21b2c292853d197a09440eb807d140e331466c8cd70096014c88789bf06a2419c0558f2299af00dc06386cb0206335c043811b137d336606380370d96331450388d1002e33544df8095010e335e76a8f41037a0a7c7a44cd581c6443a662d05d014a02c40558a911ede433478d804b00e611e404c4cbd94e62a541808a2f0dae0b5c4f883290c2a436c3188257197a33063a78384997b1c04167873499770b5c3a7810f0a4a1f8c7014cb9945e098c5214cb3946a098c5244caf8e3246343a34b0f88961222221c40708852bee3ab89c695e314743a44aa5878e127a50bc0e7240d21064208a4891af098c1a38aa50fe9235627384f114c51fbe3b48733238a1f6e26684cf22b51cce288850f24761d1a1e4c6550d290c4629a90e4857744ec26242a789f6120c2b040cb8126046a063c03705ae281418880cb0dae0a9c27383c9018e1ccc01b8a050622032c15383c9018e0aec36585370aba104491e931109ce0e543ed86b9160a28841a390e91f661bc407a8f1e8fb70e542af845d24ae439c1a38b01257a2bea15dc3c909ce1b5c50282d705761cce3a787690ed64b2c35c8701111238cc8e68cfa8577281429b82bb0a6e048450a90e514390aee57c90e51601031e18080370622032c15383c90a6e1b4435e82630576032436580c685771af41e484e70dae281429b86d105ae1b2c39987ef0a5a1f6c1ca849f104e1f8415d8841938a1fd60708cae8577098c36882ba8fdf14dc2af82630d7a139c2478a050da21fbc15d86d7138a29e42a280e1068e11cc8868a850fce0ecc41d47338e9e1da4399852f25351fbe2ae8a5f21ca299a3edc2630d7a1b5c29b86d10a5a1ccc2ae82bb14d51cce273874f0ed21b7e3f1929a8793281429b86d105ae1b2c1e48af30242283a1e4c4e7091e1b5c35e8733079226cc2a280e10fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x132c2ad40e7824e26aa05dc0e70176005a58cc331066e2c62705c127025e26fa6adc39322c928d636a8a348e0b13b438244518a1a11423f5c4e50fd51c0e27a870283f318040fc46a3867a382a14ec29d1ab513be99084ee89231244351487d85b621f2848c52721211cb6385872ca47706b49434d0d8b8a3432076c04d01d934963038d2498f700ac63d48d589ea235291cc4e9247121e62a58878828704c40a1473589ee1cd290ec6d50e79482e3b38380a333124c8cc52078d7246ee8dd849ea40b124c29d91d988a2148a44ec6d5113a0d72381c6d705ca1c0a8a9c38d0b0215d429d9152932326443b0875d12c526464b28763134524de8e9899e925f264449786b9126d264635e86bb13211ffe35f87ff0945474e4bb8615122547262c085750d9d46fe45588010e5546de09088daa3630e341c891d2a34b0484462517d8242234a8bcc1610461459627b85332209456e1c685810aea13dc29991538d924412896c71f0a4544462ba857f0c5a4436040862a9df706e40a74ef3825204844684ceb894e137a434cceb1df621a47e181911de543a607f8522a1cf0e441c792769df733ac77d8fd102fe406a872c1bb22dd12be29d84ae83f307e43174d3592b20e544ae496f92fa25bc1ca89928bfb34d431585fd0e89424627185529c6314bc92084a28e6b14cc257472d8eaa38c2280c72d0a021cd2845c089010e2fea7cbc4ed237d34e63038d389d0313d495891c89ccf002c0414e599f2e39640f581f11d01396672c81ef1ccd221601985a3110942260908a549cd739ac75681eb1d0941fe328864b0b05419609689c0813b15242a6800b0139413e2a4854d010e411e0458b5e9d0f3a1c5f64ffd9c26387c3a98e209f673b0475681f11cd5201609988049f3338bc730817f1ce138a65f781449c4f389c7144f979d3a39ec0f68e609ee7170c0b84f498b3e07047a0c02b029d3bb60da8eec9e47214c42d4f1f86860cdc58f4e63838e1a3c12f4e359c461d6c70a4e279c4e38d40c88e629c4f064c713456b8b8619fc2b54e7d87ea01d2714ce591c52066473e4f0596660e545964d579aae2cf2681c34f1a053bb62e1804f02e9389e0cf8e269dab36c40948b3a9d7b01540b74c8981123222752c5f70c3539ce3a88c9e9cdb013c0b74c7f98fe3a9475687231d3931fe63f87270e4a3af272ace6d1daa39540c98e729dab061c0bd8e629cdb396473e81811cd93a1e74387530ea22f72743cbe90eae2f7a728cbdd0ea62faa71ccbef1b012c261a1833d066e2c22705c35506922c6a700c0411af1355e1a38d569bbb0ac40ac4dd18ec61d7c70e4dcd8b5e175a6c0c045043235e26bfc5f70e4e18626bec461114d214642888349af316dc0ad4d6d808a16d40ad4d6b8eae38526b4c15b1acf175c42187be9acb012c04b4d5f9abe2adc09689a89abf04a409089d49abb17148ac4d5b852a0a647fb4d4d8452078a6a5c01d21fd35268af861a9a7308b40f145638ac615a430d4d379a6e3e6414f8fda9a6f0a241438f829a6b17ec315464f8c9e0eec2294d2f8a72102423a8625074a10e2696c751240934ae1f7859d005a0eb2252c4e5094934a6016859d07de0eaa693cd2715260b6c69e4d2785ba0bc45174a2b8daa28aa692c22103c522de09688b699d733ac0c98187033e3b6a675cceb033206047764ceb99d63b7268fc0f500d534760c081871f95346e68d8d1d1ffa07bc7f54d1d83d607b485a4d1b9f9a41940f890509a1b08ac0b84d0ba60a1f8609687e09a0b00241834cfb811e0c1a678d047209e0a14141828120f23e5c9918fd899d706347dd4c7b8372052a45ec5a5029920c62e291108e3b14cc27b91c48b7f16fc375411b820e0c5c38e811a811f023c63d89af117a3164004464d8c9a1b963a4874b0dca454a326c6470c9a46ac932408f906204b40474ce98daa44b2672c5290aa5338e2ba85810d913386242869d08961a5266fc511248e12ca66ec035007212ba65dc57b0afe199a659c53b2209326e044844098f720c4094808e926713e494b47a98a761b423d3c5df0ca21a6a282c7a9104a1e9c2a28089076620dc28284409063002427b8533238a1dac50e8933106204845804831940a1aae071883081a31aa4068427784ee1ab4355874698b3038c0638831a20e035c4184a8f8d92169c2574a638bce100251ac7510e1628ae38091af0e7509b627c826c811f286c0048a2b011d28ce3b38384945b0d4c21f4a2b82422bfc01787418a7627ea21fc63b0766101c21f874092630c8467944c588822094262408f943624c40474a29806e16640e7493192622896071801701ce441a4fec0e3023a20c6073801684eb46ac3a540c78a76441c07184cf01ce12bc0198016806f00c497f4009818e002413a8831006e023e0908afe806f00240638831006e09d46788ce5060232d4679808f13fa33d2511c70f0e5d27f607f8cef021e1d9c399408f8a5e1ae436b89310ea21c2c78188f71112222c57f8e33100203fc39e872b06a6046c63d83b1011e337430a8c129083454c41dc74723621d22418c12d04e91b7e2eb853f90861eda1d8c0ff0a7a043a13ac6cb0012031c01b830105ae287c50d8a19141a288499085270dae1d7435c87011112222c4498e330bb62004425849f0aa6287412b8a290ece288c38591cd0e56283c20a86d10a7a) (ReplayFast.packedGroup 6 0x124247bc53b17164bc241ec83d19722a5c47b8a9499731d9c77286550ca6281c04d835122563dd247bca1b055a349c36b835525ee1ea4990483d907a0b9436b8cf31d8e1ea4701483d85ca040c1568411107a1d9c91784d30c8e14ec68286cb259a42b241ec83d0e1623dc3d492cc907b0b9436b8cf51d8e1ea470245cf877a116a248c121148632e450d42af88d2346424882af162112fe29d8522855f26fc57f82f1055e2c8c9958b730daa3b1c3d48b62855f2dc457f82f109ea14c435d831f23661f8c44e889b114a1b4c25f8b73103e20bc3b392390e962d8c31b8653055e2d645a0845f221112462348121145e2a5429885451a32286c2488a970ece1b9c995874b0e8e01e452186530e12281c07e91b314fe0d2c44d84071d5e20f2248ca1b0d7614c446788cd1a321b5438592fb1486040c99792ed05ae0bbc4ea825723761b2c54385cf0bce49244f890b704fe0a5471889c91f6a3e547db86130c1e209c1ab82451c6612443e5873b0b5e215285bd0b706ae075c5035249865218547d790db006e0a722e7ca1b05de14c497d8a430e161b5435d841114ca49541ca85cd0b9e127c41387d11c662284696873b24220d74395835705260a54306860f267546ee93e825708224cbc29d924923764cdc03e9338a3772994235870b0daa286c35d8531082227c45c183290c2a46ec1ae92db1e2e22941ea881d08414cbe278932124922992976d2fb14861b5435d92f7113a0d5c1948a0703ae27c2932c1391fed2a3e1788ec689632a3c25843a1822a3df2157c4f917160abc1d0915324c949265c582af07424cba3f8c6b909491726048801688d314a427685c90dae04a409689af05ba1fc44db84690aa6212442b87010d7627123f8c4ed24921c043f886af171626f22e4cd190b9204a409689b1138a13b429489b708d2154c424881310ae211c40089af25da271c36a9333137a104435d850723661c0437e8c4b135626cc16b85cd1352095499b933d83aa009c61f533b8c6e1a5c242843b0c82214c3e382451f2a3dfc2d492f4a67330fc2f1932f248612d299bc53b05fe052499784b4987f30fc0ea5335809e01ca999c4ed0a521af490745c9825204b44d889c5135e4bb44e384ed0d764ccc4de8b8b055e0e844d78529265e11b44d985530b92469a999c52908da1aec36a84ed0aa63e5c42388491002215c1ae82950fe14bb627685290ece1b9c995874b138a26cc32986bb234e4bb44dd5265a4ca1b22976c8a508c24bb297dc6bb25f6469a998c6bb02720ca47fb52658dc615e43b39264a65f040c97a532d876e172a995c76702694c6638793188c47188c2c15169899a45a261fcc3f00e5191e2a587670e323b9429186470ca6103a992c08526494c9e28787670e920e1432a8255229933a61a78ce8a64b05a41185319864212da988c6b90a0d484635c861524214c3e1278384a53304a409689b0883f185420f524788f24a6268cd061232e4c4468c8a911a76374c27a82e50dae491c6778ec71bfe035c9955247a32e34ec36b8e150a62491c6ff87a91ade1f8c6774d19a61e267c68c930f26321aac704530fa64e465c99286d709da4bbc9875327a63234648cb8d3301ae4c9a994c6d51a8d4c9e8cb894301754c6668c80ff021e14ec0968a889a3313b42948d192632483a68cd1971a321b5c53382e51d8e334a68cc49b09da14a468c86b91a894c469888a91264e37fc94a93292657265405d5329932a031a993d1971a761b5c1728ec719dd4c469889325025a2a6a992c6bb263704b450e53198d721af467c40bb8176441a988d19725de13b498886d7261d4c460968a30a61f49243805305899a48ba924c8931096492268ccd33241e3462924c46d19c943ce36b92488dff0e5487944139002176c29884e70d72127c20986fea41f11a41ca920f0aa541868309064a60716a43645065a0ca2db2980c45708b60ed424652fd86ae282297dc89b069e38cc6964bc380ca2f0a97cc2f905e22e82673c6b90d76339a209c4130e55141e40088190a62185428352f5a4961b241388316a5e30bfc25a52efa5de0b941788cb6a5df287416e8a30a0c304a49864d0f953a41845444b1986760cd46874b0996122c6459552e7864a1aec39752e580160252415c4fb08ee20aa970c24304821dfa96ec0d501ae005a92ac4f10a5a0e5435e9254a5b71bf496ac2cf0e554b265268121165933b6676810e99934b2435d86b919914b2666886bd1b514ac659d812114b54abe0908b30a55707942b88152a553295c952c121166d4a8e2b885770bdd46ee33f803703a9418636a91ba86e30dc41b4835f1f23414c82e849d1f1d0dc61ba837120ce3e4424e906086eb3e94857849d216d0dbe85a90af082a42c21b2d2a306de0d941ba9050a5474a8c825837121254a8e1b4835f20912c6619a8b18a54310041fd859d23094a7e025929b804e01d28dad22f236a45125c6c127025e2d8a3f8c4e717191c1e45587f1061d1bfe247852d1071180e2788531072a1ae41ecc60307b112ee37f84bb0e0d4a6632b923e8f571b5429886bb064a1eaa946d19f0885494e07e9252a50f075c04151bb89e214b41ca86bd2375497619b831b24b91b362b886cca4f31b9c3708278a4bb1b5429686b90f55495e27d84770ab5491e2988395240d3b1e27a80c91d8d491609389c4a483)) (q (ReplayFast.packedGroup 6 0x7e62d081f89eeb0fd42f84f61806a45b27acc0bd04f5103629d84b5171610349214e31811a33d438e876b1c613d4635286c90ade1baa763c16f02e2016413349db8242276a757d0db1d5e41d2761c3cd15453abe0f5900c9c63048454d4d27824227da687c5a7248533d604682be99370ee48cc4c3f83d6403a27fd0ed022a3dea210c60103c9107620e84ff084129fe3b49305238927261f4933487cf0fa461f426587ce442a046c26501192136125837e903b139c4e4460f8242277225cc10b0a450e861288388857b16642f485770c55099630782bd19ce2074307835b0222099425c82bd05ae14dc53f855f238a15742668c9b070a1d2c878884d0741326e0908a1d1a1e299a53fc81d0c1e0d6c0888265057a29fc16b80c50a621da40908a89153a1b549754893806a036215ec35b0222099429b876b0c1e4af425c82bd022247c487880970741207664d802f1125184e30a8c608c1f12e41ad811104ca14dc38e82fb22ca1da43b5845d0726184c16b837d19ea183c0908a1d153a1aec69383011039349e4eb81d714120d5c11d90668c270d6c088826509721c743b5876919ea349c1bf82510c25349e0908a1d153a1aec693481d94620d54234881d09e2495c5334d2786fe429c12392fc897312e43654c9b83ee0dfa25cc411225e0d6c088826501aa13dc38e91530ed21dac25c837d1936040c67a8121153a4b74693830713ae4bd42d4859b03ae28241ab823b010e3f348318f510302015480a4d27943a0b5c180919314620c5c1aa924b08d2166c2788a67077201b41ff4c9b86b60444132871d0ed61da430746398ae218e225cc35b0222099417d845d0e3a1dac3b484f722a633d43078121143a2a7496e84b905de0dfc12889d689730d6c08882650a6e28746938a3106aa2e1423488af097213c44128a6724ae2a042038c9a9a4f040c1bf92f50402091c128859b1412275c1ab8087214a3f947ac818100aa409267ac0d7112710440414613a5f2275c1778a1c8987012c03840f78e16130a046c08d112603dc29b810f0a42002436883070c2632e63b4911c81ef023429b86d101ee183c586c769070529fe27384f5151129f636b932894c304844f942af9a4e0abc50d48cf82422a1a466c1f7010522c62d380332309224e046871d0ed21ea4309481d8a622a0454e841b116234b2323c5310842476c395461381ee183e2988121148a287497d8a9c811b0d6c088808c8a031b9c3a544c3a37e34b2260c2050c61111e26485228887152c8ab85230e2e0792206c5a10b4612d21acca1b063e290a157c2e5196903de1ad811104ca47e43b5871d0a6e157c22e86d1257a1b2c15e8fb901ee002403b8f3d01ea0abc12a92a6855f1b2c46a85310222104404184470016229404b882f1efa022415740f7857a0e2412a80f6857b1aec35c92d081ef1b2c46a85311d863ee485680f7088e226c452881d105e0abc20382bd083e279215ec54524a50abe53e8b8714c1099668c82af011a09945868359081a04b415684ed057a26bc4e382dd0d7611a48f38353065226b40eb89aa881b13b4294812d136626bc36b82dd0fc50d662768529025a26c41ac932b138e1b542368553108e21244008857135e1aec380850105ae29fc4d5435989da14a44d9846d0aa6211c40091b3135d09964df826516e20b9436b84f5018a1044298929d16c6124c29d8aff0d761f8c7818b231112222c08186471c6620045b98d2d0a0233d2132cb71162226fc1328aff26562dcc38586d50a6213d417886bb1d8e2e643808a3516c6183430a8ad304aa224c1ac8889103e035406b863726562dcc08184f511da03141bf830125ba039455b806301f6130420684431682130c5ac84070c7611049928ae6898715241de919908f248fc162851d062d110e2e98786881b23b422e846308d61a5c5ac8b410bba15241da923f081a17848cc86e30b0509964df80c516462bfc29884f505e21f8c8d986d309861b5444d88a516e6207c1ac876701f61d2c04f80ad0c6e194c2218b58811b04a40468d1904ca0afe0908a94857b1d9c96c426581c21b5c1568531024223344678e3119722a5c1aa8b850e1622ac456880110ae1f9450d8d270d764bdc28084bb057a0afc39584f113e209942da86130c1e09542b6885b0bae05e40c38307209538c652188d714350236094808c97334b543804a7f84aa0dfa223c447141e4c644f044478d7646cc28089e482d32e644828168811b15141578d19024228bc7188a970ece4cac3738a4300f21d2c3a38a9501fa281c31b86530e1214c41a58a7f1d5e101c04688390f4a208408b84c1088d38c654a8a1b1c62290c7b08a1b0daa03142088f7505ae4aec54380d7250d3dd6127837e9ec31aec38586d5140e0d5c043921d115622b440088570a0227c412a837f05ae0c0425d870113aa17342e984e1047629947a8809b012a012c94b4e3194362a54702c53125f5140630a83290a0120f62d48150892312441a78357190512466ba834b194511a636a92f6855f346423482af09222dc44df883d02060b9415684111c0a2dcc3b38ee5245e195432984d315ce2d6404d8647011614ec6828f609c0b14c441e87a916c61ae47818889111638cc4008d2d242233d61a98ad319e7075c573483d96e22c8c17284f50dae14c43f18afe89230abc2348d19107a) (ReplayFast.packedGroup 6 0x3c741ea90c4a6c7003c0415361802202629afcdb51c261d6c710535da6ba36e43ab8daca6bb1d643b18e168f4b03f43878117080e1e9295dc6d525754d6e5be875316f54d663ae93589c4f3b1c0b885c31c4d4d6635d91ba83ab07540e6804f02ed4d5e083922f1dca137469c811ea3b31d743a88e1699a700ac8c14ba19742174c669411781fa03841a38116873f14f41cf4c078b1620141cb88070f752ff62cb87af100e2ff40a24c01a3b249c25f8c7ef180e30043b5831117e137760c18ddca6ab18240f24fe99fd23f7c842829320f93fa67f48ff70502427a7f4c27f050e3fa29a9c54d01fe4a029a8c7690e3946be29b86aaa283114c22b83bd01293e8e022820d02b528361ad8a0d1a29078630481e09f4333ec18246ab81fe335436886ab19d93e0e09a86e703ce18243a24c058b3217ba5fec0c907312fee1ea839697f33e847d182a11f052fc65fc853717e22ff45fbc71d0ed62fce09589e697e3301427a86b917e2279c3b582a7257a157c5fb8bfb08ba0e547e68065076645025f8cc050ea21ae4273812724ba2b045f987cf235e2fc29a4c60b03c522ce27688b2a35f42dc8d7872c9c4b040c04092ce9a0b4d243b08e24963334141824b0996322c22228c51f08a14c5e2719316a66f138c99b534f8c16079a90ac543242914162328504945b1b7451652d38ea24b4a1efc4e507bd1f4e22f87d2987b30f43a5534d80ee000a712cdbb0eb638929a5c0bd11254b6698f92d902a531f60328bc4867f0cfc1a18c7ca69336f43a98dbaa68f004c1c7809508a932c66588a1105ba289a9a2c2eb05ee2852992d325110d17762f085dca68700c46ad5341899e0b5299fc54b222a45342699144a67714ac8d945dd8bba160a940c4952501355618e8d5486bb14ac1ae50f38812115a781cf0321e6284299cc6bd21e54cde293849ea4931024924845aa33b0bac8ce533589f20fe2999c5e707f110fe2498549081211d4327843ea65f152420484750c9e3134312862123294a26204928882cb05940e65329885e10a4229532582d608c298cc80710b9489e2048471247d34be2a4864f232910fe697843e873f11d4204864f0a920ed491391950c4a0e7c62651958b0644c48ca52738dce49ca93bc40908ea49da988cf2b200605fc81e5167a2ce128a982c35719150bbe98289cf05de2842982c2f105f22e6a97ec01d0b22051297dc59102814be640187be979302345e449cb806a052a17ac2eb05ea0bdc4e54b1986862c6252fc08d14bd4bde0c28e00a5eb4b745c543db8766117c1ed52f18d7643ca976c8ad10ae1bf2929c2ef24a5481e69685ff10391ffe29787fe97331b5438592070ace10545cc52eb8096005a948c4e7252146462789190a5d300740a252db885648f264bc089192d3cbe35c8f2ea5b30e9425a52d18a6a12042ad52cd818a4a72953c05501293d861ca8f6123c94a5e8788653250711ec286850f08a613643a25259947e117c51d51e588be479292bc1610dce0b4a92ac0c5103b14bc40e52538ba612ea90cd1f1243149262688522a483370c2e98bcaa45b14d4239924123fd4846239855a9f734a547dc92dca37f1b2c28e850f24960e942d08438a37714ac2b3c4ed0acd44260e285f0a04b1d94188441d897a1072506c2e105d60bdc5064d0386aa340a7b0d0251ec13f361ca8f6189ce14b424f4e498e7a148a702c24317b5356e0fd8082989707a40414a038dce45121d3c5a3074d20e60aa8ca090330e5486144b78a620c9c25b4413810e0224501408d811a104c7e6481189f611dc2ac4413824e104a39ec60b081d1316231841a887f44c4291441d90ae48b2209c12114ae47e40908a5b082628e421f81d7024233e452e8a4d08d6279c30a841d104222ac5c28a270c8e294426287f114a5131667c8a5d098a2932323c46b080e4962262c46b13ce1074408888b0c2a1c2c36a84f10a62284435d8329113a4b6c625864705ae17344e78393221209340b087351ec2073221fc121149a11ac2788413147214dc2a2811113fe021c21f8a5d0eca43c409a8a510136289c20383b31c921b5c07084c4887f0484526846b09e214c436a870b06ae10fc39e8a51115611ec2ed82fb1072294a20ec8190c2a141c988841d0d5e356c5294413a3f2048429b8a4d08d6381452e876521e2294420380890766110441084131c631c745294e05824238145084cf98eca49ea673ce3119ce33e28ccc4fb076a11dc1fd46c3871e1b0a658c2f105ca32c2896c477076a13ec941882aa23b1b9c03c510b8eca01e2884c24d08f6195c34b50f18eca4af241cc6b9170d1e9641c87a4a1db1d948d147ff81921ffa85bc6d705c21c02853c5990bd142962989318a1131ae4397506386860cfc651416382c6073a640c53b0d950cee19f833b19014096412882ca02b133c8a94fe58ade1ec27e6c08d211204440918e0a9f73039464d4fb7a13e0a7c7f44d379a6e3f8c83d828d1f4138c667386bd1c11099e133817499eb16042bf83912259311e2ba857b0bd11fae033846b0ba61faa564c4e71591104e2a280fd0e1e104a542c04b012902360468e31150a33d21d0c009074100e601c8c469f6b03143684f9587520e9c17f802d0b3a0752542c1210a6e2a6c546876b23f24af4273852d0abe29ac542845d072a101c04483b3088220842ed92e9093d))) (q (q (ReplayFast.packedGroup 6 0x4e649da825724161d3c9db812115a61f6c619877f1582152c6099155232e13546128ec704ee407a9dbccaf19b14ed69c589e727670d2c3a78386a76304b49c844a18d7e032491c82db0941482e1a593b10ec21d744f3920b18dd4ec6633834b2716279c905c24f24154ebe07389e6a75b0e543e9501f82aa407a9d5c4990926146c676539d8052036221fc539087d4e66637875d18cd407e1318345203d4e5e23c923ea72327c44fb875d13e949ce4f180e1135515e62bc85ee86970d2c9cb8306958f00bc087434ba732279c9c8854f06962b04563927327394e9e3f79394a4e74e644f393910a9e0d2c5608ac724e6465c9d452738ea249cc63987ef02422b52939c7512412465c9d34ac793ea27dc3a889f3241227e21a5d3912732279c3a78209158e27d44f089f70ea227cc4fc932b0fde14044f289ab0ca60c7c1a5809b21163d8a563d39d158e465c090874f15b22b3c3a88ad524e62b6a9d2c50f19714e8e22e938c958f4e449cc89e7273a465c045843b04124e5c3bf874f01364e949d18cb90a1e4ea40908ac3158e2b54031831f234601dc76753a982422b629d3c12115b54e963a78135274704849d0cadb0ea22b629cec121232e2b5a9cac12115ad4e463a7927f0dce1d1c2909395272227c40908ef915a54e5663589f71df24e529ccd39706b60c229cbd3970602279c9ce919727314e6e9cd87550eb231d29ced3970602279c9ce939f825627d29cec75f024627da9cdcc770ebe31e29cccad70ebe2b629cbd3970e9e1c7458c5397a72e31a4635875f13ce319c12b8cc0a72f4e449c95395824a2b629c9c12d13ed4e463ae938f825a27d293fd27f271e31b43a88c6aa71f1d743ab8c78a4ff31a493f8c74a71b14dc2af538b8ec21d7c63453898e3a00229c3c5990cd618b29c2d141013509966468c9d0ec2329a07cc42b04c901ae2ce9242803703e400d806a84cf137c1648266a37300cc8dc80829acf214c3204425831a16d41ea858f1ace2012011c02308494e0e02680709ad306042da80451ad12e2e1f480728b2b0f540cc801d0b220e5c405886d0f6a218c2ca85d70bb215a435d8616875700cc1d58b8b23092ff642e886317fa1e3403553818b6a1e5277dc02b1df54dfe1e18072a6fb04ac53d537b8ede496a95fc223254d49862cb8399243f49840a151ed804e01ca6a3c12b1435351650b84de888b0ecc2328444883f101c20f4d438d721b548f647918f2202ca69dc04b23d5344e3a7871c987b0c4c90f4af195e230f2589c4f10d724afa518c39507b518165898d13025628c2207c605081d34ce38e86cb2159342616b83829627250c5898121146132de9a8876916320e1a4a1ca31128604b469d4943928646bc6848a311a8613d43f78a7d1a8e351465b92ef0ea21f8c2978c591a652fee2c58bfa8f2b1e540ad439d8a720e7421c52498a9214f492452cd81261d3428e852108b6136c08f52098ece44728e0c055045205ba703cdb50eba36da564c6bd05e22b22652d2e91c0d2e2636b92cc8fe7125c13d4503a27a470220ec23d19490c3e38786bb064a0bac13186d7061e140c97387e3113612f4904430f8dae0c3c5c4841d0fe54b8697089e7047e2ee29bcd2e91605381e7038b04926b24bc49a52e9a5d22dec35f8b66a5d31aec35e8b689a6b34d44ab4e078d722bf2673c0ff11c644a2664cda7072a3632601d2411bd9263e6648dbb1b4e1afc66743c187c601441e045958b2a4ba249ac98f126a1afc4d14bff99ce387c67b86bf1c0d2fc6348825c95832ffc4ef8c03025604844f38bf115812e9e09a81e1174e1d1283dd0a11ff205f481c4fb7811a324a5fccbf90df61bd486a4bf9a1c61bdc86b487b97f221ec7db4fdb85423f6a145c28b1fd10a3e147828505363f72147cfe3051e41ea1efc39507bd4dde01481c309854dd61078640a6e700bc05d52118a6a48429b8c76b054d4dbe3b58310a6db4d84676470784c61c1c8e6536b836a01d29b4c6d7116549c6938874ca6bf18942c1535d8452170c8ac43ad8b3a0eb26bfc41507a20e5a14fc021053e35fa02cc4cf058e01628eed35d26bd35fe2c88d7e80b70fdc8ee405980b605d402c84de9aff07c46bf8f9da2be051a4c8c99112be26643af89969c730fbc5d64c91992238e464f875f191538e63b0875d191d32466548ca10ec63242148ce3902890a26144936926d60a841438f9c85134db41448ff705223f72144c28905463f7a9b6cf811f0a0a2c7c4536ba6d23e6c1478faea6d30a9414f828d21094d9e3ab8aa2a58b4d9c98e875125894d9e0948afb825a2bea7d3d367004200947d353679f0a008c7f64fe185923bb25f5c3f700ed0fc61f885f097af1654152802102892f4e2c68144975b16742f7487d89f615623cdc9d91fc22f740958bbb0a6e1e6c5e98be3106f1dac95e479b8f364d9c5e2479b93b204ac5dd8fe117ba048455d87ef17d6465c5d586dd01be150c279806507664da441988370f3622b45d68bd710fa2e8a5d6c9d902562eec0908abb232e2eac7f08bdd0fde2fac48191af0e3a2eb43a791cca6d327640958bbb1fc22f742478bd70e3a1dac5f153679fc22f748fc8be29fc304b44ec4f9f8ed61582073c12b01cd02e605c80cc9c17382c4da812914a93e2e9b38f9f1f160a247f04f9f853e0a1c7cf53679ff23ec41469086a6cb) (ReplayFast.packedGroup 6 0x23124c3c8c3025e230c4c2c12b11a1260e03883fa930313e48a9497f8d7225724b4c73526464592461c8c312c11cbe3978801239d230e185896912fe230c29b8547001e12540098ce719e9230e09088c292ff252c4af4971871a0e3c4b84969929625a44af497189f6120c99949698eca230c007801312d20484471925b099a133c03c8099023d25a60908ce692b708bc04c494b825a230a4a1d197128524f6271920e925b04b446d491f9fd2247c7ed828e923f3fa414b828e921b1c4c38789a691fb026408e48c981be49448e648b3871a0e44425c53d08711c1638c86d38a8e14dc081928082a305444ad812b11911b261ca8f288d7b13a419287fe88331ca420c4151930e261435e89810eba054436482d7109625fc35c88fd018a1c1494e89890da61c64459874691fb1b2416b884b130a25fc35e898102a2040c087853d12e223a44c49327130523a635c852b0eba13b45cc484b8d7a26040a891531192133c092910f11d11b264c1857f06fe093c12a81e28d7b05444c2838d0b0215d429b8a7f0da2262406286c90daa1d448b2897f253a0b5c4c184bb8ed60e0a0a8c92d129605444bf85810aea1af449e86c9130a0e348b2898109da261c18f86bb0eba4cec29588a51142212c42b855308ba12ec47e82f1119123f64c2875d23ce42b44c488b38ece260a25dc985071a0e3c16b8301097623f42e685d3266a25a235ecce3130a0b7436b838d22ca2604459898682a300542c0827b12962614007857b0aea004c24d86bd2392308449e82dd04c641f400488fd02ea05448108fdf02aa05ec09c891f208a091c4864c219296261c18f870f130a139c2bf88c90ffe1d444c189892412079a60fc1c119a5145628c851509bd30762fb85910c32457c6a54c198c023532607c089193130365bc80891bf1191665183331ae9190e32185690c892b6656c8d051c350cd619a8d7a95b337446df875d1b652b3e29a85588c47189c3114acb8b120f540114ac5a15609fc8474a2d83ea3bea41ec1bd107927de29b8836922f3bdc485c0a51d9d2426733809888830ecc1ca840707b6471c22042bb87660aec1ed44698ea211a2457c6bf262d226644c87570eba32b244cccab0ea632a2412c7511a851fe609985b70ff11fa676f81851f791b7696781e30afa09e22a0c3490dba15048e647a5915e20948f242e185be0b844fa46f59132227c03845458a46108c04142d18a8a30a469382d08a8b27dc2a293a88a831fa42a0465d8eca4a5a2a2cc1913ee2fcc9c98c6b18ea27dc06f8917022e1fbc63c83cd235e30e22a0c0df04c63c2a168d19715b109c6371827105a10f6624182fa82cf0f640b389e88a0b024c8f7416782ce2fca27fc22719890f660b391f913ce04ac4f9416782ce0f643f791d7022e465c27f8c55183e27ac4858c5701be46bc61783cd181d13fe1ec91f918e2465c3f781170a621814637891314fa27cc17291af09ea30d43f18c1487b30f648fc8ad487b3475c090854f022e27ac04689f482cf059c4f4427788f63e7a0b3cc4f1212045c0908acb0fde465c8d78c51183a30b406f83cd1819045e0b3811704ee27e43a889f684ef04840b3811727421d3c13b834b8a6e471417cc4cf220d059e08b939b18de09dc3a782a7189e09dc2a7874f069615144f3939115824dbc62a811718ee11ac17c84cf221e30dc3898537232e4af46138a2d18b5045e08b89e70256045c4f389f50ebe27da08bc4ff02ce09dc3f7854f0cba1bd408b86551582026c1ec87a50cba13fc08b865504ee1fbc0b3874f054e1bd42a78ac101360f648458637069611947ad8121090219bc38e89ef24fe3d721ecc27706962b3c4d58465011601947ad8ecd09022e0a08bc65d0dea0f6427f82770fde1d3c280811715b22b3c56289ab0a820ecc36b80df09e209dc3a7871d26de2b44566848f0d7220cc4138fcc822f1d3c2808ee507b2197437a84f104ee1fbc3d280890242278c4f292730dae141408b47a5824227b232ec65d09fd1bd613b87ef0e9e13fc1538acb024227a232ec653250515168138ad689ff09dc3f78a6115a9059e0b383d984ee4e9c4fa42f98cba09da0b3c2770e9e496c27f87a507b209dc1a584cd099e27cc17282f90c0a1dfc65c925705a61c5c0b3866689ff1e9413b87ef07b22b5437a86fb0e9e1c749d9834b0cc2151430286e71972143c8e2855f04b6133c22582d3035e1b2c27f454587b215123d2c3d90e9e1404302854585ca27ca1ecd3b304ee1d3c12b877f0e3a0a9c9b785450df61bd417187a50a0243c46148c23183a307c1ec8c208f4b4ecc12b877f0a8a0b8c13b87ef0e9e19f42af93a52099151613b936f0e9e0a9c2a7824f1582095c3bf87ef15ae313c62a8067010e11ac2a2867d0ca6026c03b8ed08a8b09dc3a7871d18c6123c3f78ad70a8a31d49b78de318aa3b9428090f1186e309c3d28c5aa09b41344f1528384ee1d3c878d28321e10f6629883d8a09b0484826527f93ee27d44f489eb13da1c8c7b04cdd99ba4c7a826cad7252626aa813c12113e90f66272839508be0ecc1ec4fe7843e077a0c1c183209a409c0bd8fe6830749fc7e781831f8149fe0be818f203109de13b927ea723093c1c3538b8252482e09689aa97f7457c0a1427784ee4e4c5fd501f89361b2a5fdc27718d51f6e00f8bfa84ef4e449d8938b13ce)) (q (ReplayFast.packedGroup 6 0x11bc6e144bf892612fa4a9c0130129253e56c829d0eae1d446d8494d89ca2e1a495ce2112531d5470f49278a1a114a492c9250eb21d5467e49259a021d7c67f487b872a3832227c54909a2113c291429d95b21d6c3ac87551c310a5e43d8297053a3e1414d8fae851f363c1ca8da885170a2c1478fe8924713c4234491f80220252145c28b123d0a5e43d829d05260a5c7c449218286236485f48f1879e161245dc087192d183630688ba915714ac2768ed912351cae35c8fcc8c1b01e41c78391124a11ec22986370cba24ac2ba82fb124e24a449086d50ea21c2c48d84e70d7214bc45588ad0bb6200442b849f0e561bf430685cd11f644b447848bb924604b445d494b92c208f449249498d0613024a3c44b00aa256a438c5870b5e21c491185d6928b19f4587405989ba0162187c75f061d250600f8c068b0b00942c2441f8a62107a49fc02524c124f63738ba69277163c6bf493985ba4da2497c52912790e6e2cb839a923b17ec9c3459383922faa011c5930045246e3a89220921b1a941f0477987221de2228c51708a120f6015883c920308048724207840e22f247ed0e700f123ee8d8807891f308a48ac85771a9923d63a8921491e742dc78148ef89ce459a29cc53925b123ae27a8c0a91c71d7c8ce40f78ea203da46fc75f25cd21de27393388ef34d1c03c435d8ea60d7217ac6e910ed0bbe17a82ee8e770d0c681439b804a0e6a222c73b233e11120b5c16b05a51b7e1b58778827f163401086df027d237629e853b230916162cb8585028508be1178d5c91b3164487f48d191a223647e78187200523660c0817b20d5234681e901903263f0208cc54d0a46135408c48cb8b22352a20fc463083d231e12284a902b102ee07f803501c6153408c84cf01b202ec29d8575071a4a04925910491872d8c5b886b916dd230659d8b330d722ce245bc57323d11d0e33092cc897719840498af1259a1d0c9384387870e1d743ab89a6870f26643a8899a82a323744cc407982a201e4779430d811a25d203cc38702a201e409088c082a3236403c88b7118213d40a8894f097603fc29b830d12920bdc77c895522b624e43af894d0dae46848fa48bf892a33d2186c4bb00f2054445b894f0a6e03fc2a68495061922de0a884bb11b20e1c4688999232e443c4a084cf0dae0b948a9898b116e031494e874f0ea232bc4cd48b789761604368850f1701149635c8a3488c3036436843b18ea2259a0a8c4bb11be01e4471910f099e454c8f787cf0762004c04c800f00e6153c46c81510af615d4230824b049e088c12385ef116e230c2458467029e4c42230cb1906fd0ec646c83b1130224ba1d8c9810a4a23640a8800f232e04b446d88cb117e14ac36b83b1118e11842b382d7119a0dfa1d8c8db076203142338f9691c704b446048e1899e443a46fc12f12951cfe31d83410e7d1b4e8c691448a4b23643ae807912aa23643ab875d134e1d3c65744bb91b212ec03c88e102a223b445a88f30a561d7427684670aa6212442b86d319c6237c0628f970a4a23aa369c75d0a761b4a46fc8ed11e61d7445a838d096a1b4e47591a911bd149608188f3072212548a9853b0992148c38c88f50daa149225dc8f322b6236425d88e300f2238447586b90a5e1d7c369871911ea1b544779291111620041d788de91df0bac46f44bb80f2238446c915b0a6e23ac3688a7f11e6139c06288f50daa1d448fa88ef05ae12ea478c91d072a246a473c0651461239638c854b07221254081926691b301e44a988d9070f456c0818537002a33b203cc079070e23664cb812d11b10e1e03c88d900f20e1c47848dd8d72262a17cc75112f901e603c81510b0215ec2ba801305f2044446e88e50a6e23f48ad876b26de157c363809708ba4d8c12a83a10bde239a474c2550105239e47388e9234a174c8db86b920e202947bd48e98242232a473c8f911fe23ec589890491cb3bcc17c48dda2fa0be2461c96d0ba6240227fc98d0d72267a17cc4ff05f201e447988b5025a23b49b788e7116a0e3400785810aea004c47e915b11ca01cc47586c7072a019435c8f26914f04b447645259816237a27fc2f900f20544009838709fe093c04c8cc489ff28cc8cb80ff0a9a0c2c24a8cf5121a149429d853d26420dfc1c282d70e9e13fc36a88a7128a26644bd83491af9229e453894113160d246a148a7914e0d2449f88e91275229e36a8d43114e11844b944ff934e251c4cd88dd12fa264c36b82e508c21ae48dd438780f203fc2a6830b092a14dc186c7ef19e90be603c830b092a0be42a3853711de1fbc46142f991de01e400982f922a63314186800912e20dfa186c0791306455426e9197061a1d2c65d84ff060e0e1a186c5750af617ac4c1911122aa0c2c00a8581232e09f41c6800f00261d3c03880bf091622cc6e4898721d6423418690c6930f34649204983a32e260c18380790eda0e0a4c1c2f922a601e43b68009002633141c3897184960262469c8d31e5d1cbe35c872e91fb0e34007838f002613ec4b884831305234e1679290918703fc67a407980f2230c09588d280f3230c0a88013130e262403c80970eca16042ba915b0d8e04ac46d88d9119622d43af86b901123df203cc7650026496c26684cf00f223f24c4c5370b020c2c2bf871f26a604ac09388b491e3048447848c58256) (q (ReplayFast.packedGroup 6 0x17f404692de8bfb048453942bd8e3a47ec92d84cd1f82437431882bd0bfa300c1d085a50f11300e31882bd0742300a801c9b9137a0e544db4fe9968a0e545b44fdf9b2e02346d74cc999923f6e093812b13813f3609589b899932e9c1a7c71d199247ec91e834e9993354438e91fb247a43140468cc89aa30484527434f9e0a431219acd51069e0cd46dc4d51966e2de419b8b24869f0d0c1a78d509f3f3f34986871d1f3e3f6c59b8b7916ee2dd4592925d16c93f6e0468db502462a62656c0a51ee11e2686b80770f1235746564c039806435a7e6d30d1f824374260905f0c621c741d091fb247a0af403b90d71e3a1e246019365033e2f160468bc49f831c748fd923d218a184c1d081f700ee3ebe82f8f9d81563c72309cf9f0c260e547ce8dd69f3f29d40908b4e9f3b1854309839502cd3e560f3934f23151ba63748e1498cf161c9c046e98dd2319a16ac2d521713e26304871e8e5f1b54385872e9e0b3c145974ee7977218147738c8c99b7336c8ab46e98c2a379a0b5c6e902d531261a98c489efb2a6c30a8a749ef71afc6e78a9e9ebb3fcc14090829eb736dc30a8d98894b18542524f5384762f6a607c087181d3cbe0328063175d22060328f2a8fcb22b43f288809a0f0d341a98d068a07140c9294f298ed61c72793c08b080d3c8e23d82fa95bb1b2c871433f867e2c1c1a08adc9c13418c7048b72829305240ea4c39a1c230e47b84f0b82b64be431f4f039f2a42a276cc75f1c293b4653884389d9b019403389dc9d770d043d548d38a5e234a20ec41d1b6935a62db9374994b32949bc4c83a2b646ba173c35b05cd31c62c38ea491571d744554bfd8a5e35a2285c50b27552096273882480b3135402c493b871e320a289c01d18e1007e00f893a81f300cc07c44518a261142469c75f11a52c7e0108bfc8c8b2c7c3224d698ebe3cba589c58d1ad1117e22f8b128fff13a43ff4ac981922b22758c5af24490c3e198830e9cfb1ba473e46c38d86100273ec4d90dc648a2727c43d196b08644bd47a590fe25a239fc63b0f4a1cfa203c4071c9d320e2ba8581190520ee1c783910e2509d613a883a85d30ba465a4e4f88be485a71ac22b0cd11bd624986f49c1b01dc78e44b3874612ca220c4e508be1102705c377212538261a0834315cd37e619e83371a0d320e2488391251e01e258fc341066e320a58ecb1d072a2c7a616c5351859379623991fe9bc73d4c2514de19c6a1d843aa8e16903f0ecc22f881f23bd33f65b7876116f507562b785e303a90d8e85c836321411d0e3a180e300f233f23a1c7430126137408e4ddda45e137490d4dd1884610b429142d994360b645174dcba4b228f232fc66100f2197a32cc659013536fe82490510562404a6cac63b08c64a3448d4acfa45e133456746138c2638226b0c46b00053486980848899b7147428f8316969704844f74a718c424d7a426c295054649b2389c45b00f11c1e004884c81fb0d3c07e87130e0d25ce4b98de1025a29c24b9c9731b961da46ca812b14e125ce6e5874f1b7e2d2c4b98de5232e46bc5388d2119b63582600c7191801336e2a08cda9b9736fc1a58b4a9b7f04845384d7f80120dfa383c31f0e0d3006083854d245e30047724d7da43e0e6a6bdc0312305357678e8ff90332435a173c2f305de0ba417389d8999f0bbc68a42f385de287c1798cce9a8701e42a492808dd73dfc1518fd68d4b1a9437545798ae615e22c4c5890de21e52693c38f0722114c03c4d05837e45ba681c45319ff34e432b934908a92536296894c8923195c03c907e85ab33fc2488ae7069a2dca139c27305a93406015916c99ff12445914cfda39627f2327c4090c9d33d601581a70295337666e91048bdf17042f74ce7835245ba671c02b0295334e0328aae997747ec2434cb98e3a0362656c08d0f352e565ca8ab706ae2f82655c46d17952afe8cb8d5e8c1f183c55f4c9984a20c1a37ec76f0abd13ae4248857108e176c275933707aa1bf264bc4730a6a157a63cc52f0e161d5417b86d50d7247549484ba79c162e9c096812116692e9e0958e0a85c32e9c1708c269803134c6004bab8eee3b925d4c22d0096112c04c49cd9752273c4e689d897532eac5d482e517752eae16f89cd17551d1e3a6867b0e8d31d66e58089168d31c62c6819921fd21066f587551bd1199e03c86671082198a635d2750ab513be277932109c613a45494c5b927227d213ac7150e2e197c13a4c558d764b7a628cf1b1e3a1c8c78b4c2f9c26181446b8b6c8a2b30bc77740ed81da145216dc2db0551313e180926a988b161c2fb85d51e4618fa3cac0450b6a08343ca4c2f985e40c261cc831207130be0cc8fbc8fe712643f94c2d88e610249154c298b223e7430d4c218452077a605d1d70ed9301e6dc8db70ea236d25c3c20f170d24a63ac892897d7393c75d849d1d612e9e17b82e113c528c60c38a309747082c6ee4b998b5e16240ce86f70ba92e1e2db815895b34c642eb4893892612644494a318b6a3e8a4c4c58d030226224cdc51b1889264e1e18076931316d42eb494f841e4bda14ec94f053a34146d7494187aa25024c3c6bf0d76318a4c1c027009e06d473e498187ea4a6a24ac027092a12649754447898e111a4bec17f12f716dc6c08971a5f219024adc69109190bce1798ba28ccb15bc2b8866492ab) (ReplayFast.packedGroup 6 0x211442485d70bb2215c2b485b10b6618644198f97252203c405b8299019900fe86e905f1ff207b401f90cf00d61a740a3c46d12a901ae69490c5082a11bc2c2403f8a9e123424290dd004e417c7fc843b00d600fc3998f7080d707b46948675218a43840a185f70f5a214c6b49039009e4daa02cc0a3219d006e9a1801a808707a40e9403f99c2123200dcf1d0416006c1a2403d815e433a00dcff91e3a43747548ead00b207a400d81791aba05fc0ca90392142170c10e81df222a05c4160919a803743747fc805903d2349487085911e3a153c00d83c3007e433c466802f00663ec4862804321ae02fc6e68b1f007a01047b89039220e4afa021cd2521c21a3c244843b0086096c12e81c50705010e2fb8209043e08747b8897d207100fe0f4845d007e028c7b8403f9a4a458c10f860b247e242200dd0dd1a4a43842fb8591003a04c42a78ea71d56006c86788cd091a121401780330d1e10ec7d890c521ae0e2c46f83d50b5e216c42e8b1f0ada214c3d78807007e010c31e92fd17ae0e6436c8711051a138c428401b9a4a21b403590dd08ba105400f8bc11b862034349878f119a006c0178fb080b33fe42a78147219e0164414825e80b33fe478e8ea91d5a05e46ae817f032a1a3c81c90a1091212345df85c307e201641da84df059222dc76385bf044a2bc212fd0c5219e164478e854f02861ed43db878d1086237c24683c3119a01f4017877f1f62006c86b8dcd21c2251412f401b835e071481c90a10082006a46fc68f0cfa435c87083d51b99051e0a3886da18a20a601988cc828f3fe42c88f1d003a0f4420a801f0b0a202c0bc8d5d02fe065443687b52072428475281470b86438433b82251ee60b0413590108fbf14ec367478983d221fa101c5a504063bea318c1e918f516ee3378b0e88930f3c1cb434d83d218c215ec5a3248501ae1eb83d121ae01ac86242118c0218ba0aec2b102b9082e10582bd0422040c29b82d9958e4a1a108c20b0a6e084416f425f813e3dc2108c2bd0416084412f81f720be14dc8d1834c84bf0b6431890dd126e112412f92e120bd11268d78fc085b3075c16c825b20be0d3e1c292e085b307dc82f91fb0699084610582bd069e112416c85bb049a417c32289e70f1243740ee8b830c660934514822904211e260f68ff900624a1a309c47b012d112616c853705bf3aa4756911485b314dc8d182d905be1c741d08612869f082c15e844918820b7c16c834e89771c6472444498416112425d8645a7120e2225dc2bd04160b646644449857a082c16c8537097616ec22485bb057a082c25d82d90c271c7491e8b6b218916ee15e82df041512ee16c91fb04a21c7491e90c50c62184c86e44499022026c0438f7086731c643a4922f089213342ac42df85b20b7a174ca5f136d0b7e8fd8b1c85b3238492d420b84160af43e782d8859f0b3c46f42d985be0b641c1838504ae0c1a16cc2d91b5e344452a82e520310b7e10582bd0f9e082c16f82e905b30b6480c42e99b5a0b7e3c49197070632641c242d985b20b7c17440498b7601240ad420b857a0ccc5d3930f0415084682f8f7101423c74013928684170ce482f820b04223f7c11e84ba84232b9c11e8b3484170ce42fe905f15ce08ec55b927d15ce417c85c82110416084c61c43398672093c5d343398672095c12a85fd15a62adc57f89bf0272018c7fc8ce31e3912ee649808d193d0cee7028dac867342e419c833b026a38249828db286770cec7ef433995ce2cd47048339026a2c42199c5fd16d90af615e834b06650d16055905e86670af48cb84bb068a0ccc3228d0721711cce052905e8c8b4c3c32244bb857a0ccc1a2919709760e1425d825503bd0d1615e9197057a0ccc3ef82bd06661ccc1a2882920be0da485c48298e660d146628a07025620a412981de905328bc75e882913a90d166458d4f1a220d1485c473381fe1ccc0878385005e23a26bac1e904bd2f269b290d686670af41a58e1b057a2f241998dad1ade385c19b90b89a8304ac5484d079bf235d41988d408c8b353c6888a551b66150466544bba17219146f58d0719150cce5e480ff097636b46b783331939281e645812b140d386e24490cf1bce118c6fa4deb9aea35041a28ca297931e2416ac1f707090af615e82d51791297e52f8a6899a7293403389ce991332244db8067135132260318cd2810f37ac0438c889bd72cc40458ade99f737ac0468e1a97932e9c8fc871d247a431458e8b6ba07a3c1258ec71d247a43140938ae18256400a199c33321710d3605280ab1ee24a7c78e42d599f60af416a8537257a0d349878f9e869b47ec92d84f7247a431429b855f257a2dac58e930f01363dc4052905f04ae1a3c03b90b921ae4d941a68ae085ab33ec15e82d5049e417c05880a50156433c7b88f1d0096009c04b847924611e6e5e4879a99f70af48228cfa9f3f026c7b8812122563e7a822c65d0a6e496c266855f2216026c7b880a520be19f43a54cfb857a17f44df8b7116462d345b7853109ea411458882e50dae42843f18cfaa08b1404904865315ce2d6404d808b1ee140f60909020963b2c745905021949e023452c5019860a42827cfca01011a282a5b5cb5516d60e545a34c03800e148a35fc6bf21c50af67cf8cc918060af45b64c0399923e7c15e85fc8f1318c437490dc8bfb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c41f81ff89361adc34f881521c506ae01e801b1d523ab410f9163269215dc2be857f02ae06ac0e2825b0d1e14f476841ab9d5a3aa40ab821f269206ac4254157843e055a0d5c21f0d1e0e0c12e4059a1ba011c7fc85911e3a07a4870803d003610447548ead043a016486b8d5d02ae065678e820b2189016602381e9007a08740f185770ae22efc0d78f710bd61a3c02c415788664452023d0e121ba00f400d8411008e435c638886b1012055c0ca8f1d037228b40fa85a90b56438c862843113963ec20cac15721c2006c2088c7110d62024433816d0fb643140ca9039100a085c85c4195807a068c100916082af438400d841118e221ac8ae8ff90a263c7442f886702da055c81c8181131236040a183c31ee24314025923482af3fe42898f1d247600f20a7c1f703c5011e02389010079011e86e90e1007a006c0238f1d1ff216442fb84111d523ab40fb853d222a082410f821d1ee240e42db8109219e3a9421e8d6710cd04260e3868f1ee9011e7fc90e10b2200f40fb8047207205fc6a5877f0f5a07140b690a1035642e2023c03d03ee006c0d7821d0efe077c7b9819521420b04712403d8036417c7d78047041a433c01e8109005616940ab90d703fe07a40a78179034e40e41088435218908462da858b079e175c42d816d146234e47b841ff8212011c7d78207037a0b7a0abc157021300f410690cf008e006c7fc810921ae07fc0f482691a7210d495c90391ee2431410483cf162507fe7fc905f0212435c0c9820d219e011c00d8411042104267fc8047007a04240f4891c8213006c7d78047007a417c084903902f619ac2de8411086a43142c283c3214d042633585bd0b3217ec0da8f31045e448c333403d841a433c0238faf0036349c01e81e91a0207a4870905f08223ab47fc8435218a00942cb810921ae064c02dc3cf00b60e5a084c43708521ff430092b9004e16640ff8231009604248ca91250bbe130a0ffc5992572013c77680cd03fd00f601e80471f5e00ac97f403d841a433c023905f003610447fc803d21ae064c108c43511e2431201ecff9041a433c82f803d044907fe01387fd02124c9201ed05f008e3ebc108903902f607fc3bf81c9007908461068d27008e3ebc00d8ea91d5a06d477685c30b32009c94f80e507ca0fdc2f584df0c421b8c2ee420d8422011a066c1b526b9011e02390cf20be033410680a9065a3dc2106c267008e1a74867905f21ba435c0668faf21c2349c2fb820d03d233d481c8187041e00fc7b882b1037a0d3a158d0a10056417c0258389002e42e41b182b10c0a3b9c13792aa841b437487085f7008e099c867905f21ae3ebc066801b08220834638886710a60b2481c81871ad2119475842c98056069c261404784ce03347d7801b21ba435c2c3905f005610447548ead085a10ac8628047059207a41348d39229a181c81c8f7103ca061c518879502061eec2a288070e360c54166883d037a272c87184311f610b3685c9039210e0ad485082cd17f218142d484908593417c1649039030e07ec16f81bd0efd0b7e0fd803c808f431486e90d720be00ac7538eab21c21a541649039008e07a416f833d037a052a19ed0e120be40e410790d7030e00ac11890a120be3aa4756804b071242e41b18961056244a400b86051dce15141379354808f083c0c381330b5e17dc1c585871d6231c41e983c710ce21ac1b6816d10a615b442f87cd170e056c31f86db0e221754122833d008e493c90e42c98056013c0d38070858f07a40a54267819a055e60f8fae819b417c0ab80cc84bf05ec0f685911d4a083c433886b02da45746bc800111b1083611290ce82af437482f8ff903da16447d7801b082210ac862802502ae435c0c988d91afa1edc24d836d1086158c30f85d50d722b720abcff9004a437482f81ed0b2217344c1903902f623642c28d7d0f5a1edc272816d06da3a94870845d00be3a9c7558ba91ee208340228fa30092055c2dc83dd101e20cc15b90b8842310bc00d420ba6ca1f6c02dd3191b9900f682f83630702279a00dc20b0036016c01e41d38b1a16d44c4885b10ba05b43d7815b031f000487f405b804e07fc041403d806e00f201fc43d12f500f67fc805b21ae16346ae803f219e3c7401e8205031e0ff40198082831f0f5c0a382bd0ce2431487085af0bae2174403846d0fb5016e4a4803c807f00f434484c0807b00dc78e905f007a3c7482f8ff9032200742a7803f21ae163402d83c3031e144c0a281e901064d8c95c86010842003401781031f623e2c14c8bd72142438c8c985a10d520b04162862f110e1244996418f8b1a06443db8843014237347b885bb21c1016e7fc858d1e3a417c0c8848d0cde438415e90c526ca373442d885d02da1ebc0a180a103d23dc460c894f207100fe7fc905f0b321a0401f81e9042100fe07c90c50b2e153c0c88d4b0f5a05b40508f710b7643844a7903904524ae200dc01b007e009c466403f8036016c01f406ba70601d41f183f304cd016e0138d5a807f417c00d8ea91d5a3fe401f8179031e064c0bd90a121ae40e40278eed1fc20b1c02d929a807f437482f8ff90036082c01f806b03a508960548f7083a7417c066c0b1219d02de20a858480d70f0c0f685911d4e3aac22e83e907ea431486b8025028624fc3d987b709c642443cb836d1086) (ReplayFast.packedGroup 6 0x42217ec01b00321a5402c82b083ff07fc2db81690286236485780010dbe12a46bc41698bee1eb43db87af10a60db43e4816883ff40b40ff902a856303e403e81e905fa050c15887b706da007a17ec20b1e210ac62c885f703d2050c20b87ad0f6e1ebc0b6885306da1f2430c872305620b7e2db820f170e091442c863e856301f4777820b87ea48c202cc695045201549ae87fb0366016200cc01b00320b7c10584111f96416482d85f705fa07a473b8e7b068a0ac41ccc53d22290ac682c85f704520ac48094345868a41521b1c2c90423020408b420b85be082c16f801b00320204108811685bf006c00c8423085a02ac2088fcb20b2416c2fb82fd05be080a1a7c38f0e250b7e0f490590bee39dc73d813b05be404a17ec5911a92232a112c22503550b7e1589114827730846a6816f020e462a00fc5911d49006600d801f02760062108c1ed05f9006600c8fcb20b641642c8801d20ae020c01780331f1e414c1ea8dcd10ba1ebc4038bd70732407c82e4019822e1a54164821103563fcc7f885870106006401780331f0a3fb41ea8dcd10b621740b68807129e2b2c1cc81571fee126c3668d4c8423045c0f690d1042216340f6801d010600bc0198fad217e0f546e6885d163e1ebc403804117a60e640ab82990936090411b88f90452426c0048c8c82df08a4953413b8036007c0f480ab1f96416482d90570b22307446587230f6e41744218dcd07860f546879052808f465c0b7401f8036011c34c813b003e045c72c82df20aa416473b905b0bee0ac488a85370aa21ba216fc01b008e04ec00f82df05fb02bc86442df8036045c0f6820b815e3fba00fc69903d2082c82a8fcb20b2416c46585f70b2230742db87ad0f6a1edc391885310160db482e801f1d4a166c8298033230a223c23684630c7a1d44709420b85be253c3dd87af015e3fbc46590c88277006c0238699041641547e5905920260bf40f4813b06890bf682d9055119630743d987b50e461fb4405905d003e166c8298033230a44bc4478f8f05fa0d160518f4e85fb4d7411487fb03660ab47c190491bc2476414c82fc8417011c105833d815e02847b342df815e432a105c047041602bc817420b845201543fd91970129011e00d80470156082c08b905920b617dc73b8e7b0562077c88a8ee50a6e0b361c2829c859343640f68ff4856316dc1048e010f7a346a133c5b712e23802117d13126a908460508f6a841703e40f480ab1f96414c82c905b003a24842c8838b0bee1edc3fc836d0d3e0f8410641958f761efc0b6886510061f1c0b4c6190c7e1d5412240478036011c08b81570276080c0d58225022d04ee02a813a82af055c7de413b984208a43bd87cf0129011e023813b041608440f4801b0b8605a47e5905920b63074391826b20b905a62e181e901423d141358194827705a409d4203813e3d3a0b4c16901563f2a0b4c047040603e40f4801d12421edc1b6801b0b8606cc11480550ff602647c1838102d2414c2cb820d0b36477423b85e882d307a400d8109045e05a484d422f983a42740b4c3771b6d04268a4841c808f006c0848117045e3f2c7f98ff51f7a170c02388f91e8a08540b48d1b0e720ac20b4c5c31ee605cc8bb8b93002218540b440479f96011c0d5422f8036042408b815704ce23e411742b18106002c0ba911d17da18545e7422581420892133c01b022e011c117c09f044b3d3c0f68f6a82af404c0f69032808f06cc114877b008e2422084c1090416055a108d01301423d320ffc14310de1b7a0abc1ff03d2055c00d420da0b2416c82e85f70e4618620cacf6b032a1c8c7b7415781f2055c0a187af0f92027c7a78f6d0dbe3d8a105d35d0405042608482038156404a084c109027507fe7e581ab81423d120cacf6d183a3daa0abd05301423d9209dc09f01563d3a084c1b3003608a402a87fb00b30264023cf8308f60e0414e403d815a433a00dc01b007a00fe1108607029d006e01e801b21c200fc08482031e3a011c86b8059207206342d78f1d082210d486293650b162b643ed4109807e006c7fc804721ae016481c842f086a042486790c510160f3c431898882131634208842f086a433c86280250891016601f803d043a4ae2023c03d007e1a0c02386012249011e01f8205007900fe870803d0036011c01f81e918f607a486e85f708223aa47568ff90262164429e91150412087c10e8f71207201142db805921ae06049c081571af243143dd838b10ca201c41f861707361ac424d8adc80b33fe4013853d03d23aa47569115043a40e42db821f1ee2011485c82090b2217dc2088ea71d56071c02c813b20f604242c99383219e170421e864110ea21cc3be880910ca057c30b82b705720ad40ca8e3921890656098838b07360e5c41f84e50d660f14386885080b301142c885f7082235e43dd805902ae431202cc8070b6e04c41c58025073620fc0ff8290807f011c0f490e1007e3c7486e85f7007a006c20891732072016486b8587031a06540abcea91d5a055a02cd0e5007900fe78e804703d2438486e85f7007a006c2088ea91d5a3fe42c88059207205fc01f90d7032a055e2158157219e393c7b8403fa1c216dc0bf90dd008e00742c881e90bee006c0d58f7104320a446c087bb04164314215803f219d082e40390dd0b2204c42fb84110716)) (q (ReplayFast.packedGroup 6 0x416482d85910b5e042482980cd10ba033c6e6905d0786343a066d0590b221ebc43288d9041a00848978f8e816f009c2c880b720a634a40ca9057078621c46e6872310ba41743d7912f11b200847c740478032001477b802720b2416c2fb8fcb019a011c7a780f90d2a415c0a1804f202608644bd81d302d310ec1e18486828716445c5807320a60f0c1f140f981f2260c82983c7202503362c884110856186c5fd9052808f00640028ef70096009c82c905b1f9616445c5905302861edc421923107860fd46e69056800b006400d80471a4e1a640028169031e0b241058e5d1fde0844066420b831e0b2400d8019008e1a6400281691a4e07b474c820b042307a4013804b0a7a44a468d873906d607fc6dc8e2317ce083e32291d91c4107fe7728442831f006c108800482d3063c10840058036006400281e905bd00160238005003d03360548f44803f02c47f740058036011c00c8005003e033486580a91ed9033600d8019008e001400f80cd041602c42c883e5205e3d9c2db804502d2050c46c90bb004234a40ff40cd803e0334105d0c901523daa066c0cd1a52009c0588591009e431c7b38215048a425c0d88070819b009c066820b041e08547b481091ec9083e2c8836d05f9082e2c890c721763d9c2d78143042a05a2066c04f036a01c200fc0270d32349c1e2804b003e436486580cd206a02dc8608d2921a606541e183ed03a608245428099142e48fc8f0918d269d06560139230816f0fa405b40cda19608a49c68195036242741c4825e803f009c6938699019a007c694820f0416434481983e903a5083e10780b1205d082e2c885f71a520f4c025816911b2000401081ff0416084c04b843b0c8221d4429877d0f8e35e436f902a8427024c9b98dc91f1a3eac1e181d28417082c64a41ffa18e40bc7d49381225e1bc4866401f803e04fe05890c8803f007c09f902d041e07fa105d38d041504fe2c88143082a0ac481740cd8d32349c9c6826504264e3411480cd0362065485840cd82de4e34066804b07120fcc1bb85af004e4dcc84980731f4a0f0c14c813e86ef42641bb85511b590fce863909706c71bec1bb8db484cb08a45cb840304c9097e1bb8d9908da36b2002c04700323c4c00280a91d9d001600c801b008e3c4c78b8f19000a3bbc08b8d2702de01543f3420b88da32720caccab1ea62e5a084c3cf016d00162c885f7026216dc107825f02d2105446c81411e22000400280211af23b5c3dd912f10ca20fc78d86b50c31011e00d804706c6006c023801902120fcc76f81951cb207a472e839904123fcc2158fed0b1e0e2c2fb8e5f1cb610b421184110276346c7de8739041604cc2db863f1fe221d44398c450efa215443286f90dda1bc45c380490c2e0ad415b84178e4221421f9ce5903d210b421181ed1d323c5c013839907e60d3c1188983009e1a548948d1b0a8a1ce41b593550e3236e45f3840383620e021f9ce5903d207b474c8027085642fc2168423082204ec0ab820b21a20f9c1f4c3c324610f9e2cb8025072e4c644c4420b804e082a1eec47f2461042600d8211008d007e00f886710d605b48ae814311b240b40008059841e35e2023c109008e02947b64047803600640848f19004e0b2408b8ff5008e40d491883c307ea0fa486990c107ba2622023c059008d042600d801902120b7e08b8083004e063e76f81ed1e2d0426084818f032b02947a2418f82123fcc2fb81e9003606540238fbd0b6e083c7f587390dbe063c31f41958032042476f807d04161a520c7c8030f9904260f4801b003204240c78695032a0e841f283d30b2205a416f43e5841e08547a642df8286242c16f83e9247a1c7424643d38b5e16dc818419583d2063c0ca83a1814a3daa122c5af0df60ddc2ea91510489065603e81e90b220654104836d02860b7c4e4890a86db1ebc0b487c90b5e1b7c85941958b2201f40f4819502862364010836d042a3b3c7b28f3f009e0fa41c692dd24790db65cb82df121606c41f341958bee1eb43db885306da210c30c8195042a3da42d78dcd0baa0f0c3a88487087618f20cac7af0f922e5c0b482450b5e0ddc78a81b12131063e07c818f032a0e847b590bf078f36045f781428743083c2db80f90b2205a417ec14305bf02947b24195a05a3d340a182150f5e1f241bd8244831f03e44c18f1102861ebc3e486df1e1d04260f4801b0032042478b819505be40cc10790b50e721b7c3e587c722ba1df44298d790806063a16fc1e9045205bc4c190d10b1a0f1c29b810d091a3eb41e183e90042373429f8920832b006478b804b03d2006c34a805901f2260481990bf0392083c0a1909b0f5e0ddc30e41098036006403e81e90bee164417e8047021208240ff839305be16dc0b488d9000206546bc41ff8b2207fa084c0470b2201f40f481090a7614dc086848d07860f4c1f2820f172e0e8413243e5a0620b7c1f1cdcd07bb14fc0a143d38b2203e41fa8fa71dde2484158c5b7041e05a2084c04700fa0ac408482df041e2e5c0e783c715090b7e8168eef07d248c2084c5910bee0f140f481430f5a1edc3d7816d10a60db43e4801f0c32105c39182df1ce23bbc54280ff02123e52023c22902de01541e3850f0a7614dc02383a123ba3e0c3a285c702ed0f1e07f810f070a252c9b943c5892a38b2084cc01070a) (ReplayFast.packedGroup 6 0x6c0df82b705720e1411c819f048608ec4b08c8d04ea16ac2d49165061206aa15bc1bf070a067c9708243047601f452b8c8d04560064038804d220e4a920dfd3430c0e0ae415b817905920824115822d0cc206fc0f281e923f6121c6e490c7205e3d9c85887b9095228c2164c6450c0e14dc0f3841d18020b2411e92a8859332343af8ca685730e140cd42b78b7a181c1c2819b056a198433385e5090e4e3215ac5370c0e16f489a81e702061c642a58339188648ba12fc01f048b089400d42398b3e45fa112c385041508562a68d44823f285c08f401f800a006c00f82150caa0e140408117062208dc6484215803e006c1c283110539083663f904f1c85075607f8cec803f4d0c00f41c1a27203fc29b936c837f08b40eb8117044a0b7a00fc01b003e00120acc1030975007e1c2801e816f4b1496f40a9867a02da00fc1590612007c29b91a302b201dc2a386070152195432981e7081e04d438c81031a1a148c00c89cd1d1102a600f853723461c740ac80770c6e03e434e804908f606fc35780a917622ed45d78bbb1ec22eca0dfc537037e0a5c145810b017a07520dfc9251735056600f85370c0e056432a865303ce103c38c8103088e47120acc01f0382007c0ac81790a6e468c07c869d08f606fc0e78027246201cc5c1801103d2085423d81bf081e03e40bc85370a8e0c14156820d0a46040c38e911704120dec4c790d5206e16d446342159d2639bc72085891d45083629b852103ab1c7467641bf8c0e171471a41598a6e468c99e80f98cea4e3200fc60713220a7432a81e71922007c0ac80f8835332bc5d3401f835208e400f41a9847608320acc29d0c0e19540f3829d026a0c1207cc1350caa07543264005848a03e400d80050352415c0ac81be83ff44fc82e81c1a4b613dc36541bfa0b244fc8c0905c82b3415c82c81bf0c8a056410541bfa0b205cc0acd13f20ba16a40ac93028337066c12f8e130ec2387a0d4c245037e06a48fd85f0835303e400281a92026070477b81bf0c8a05e429b824520b2416c2fb801b03fe1cdc10541ff808239dc73d8109041207ec88a41bf81f20914002801b1af606fc1c4904906f2066a0e9c1ff03a5084e365905c841f007c106cbb7003e2ef43ae8bba821316dc78540f98036001407c8245021208520d2c0310102052a084c385041e446c10981a500ee04220d2c1a5037a083c47d911b042614f410591c5041a0dec2d48d8b14ae36dc032813a842706fc2f8911b042508561c480f900360014122821484bf1d8c76c4215842a097c040820b056a16ac2d4896917fe435484f86fb0a02345215ac20b042a097c88d8081022e0994970853d0e3a47141bd84cd041a36dc52b8d8b0e8a069c03287150d8e04ea158c4d30a321d1212fc08104be045a132c24112c1097e120819a848b03e40028695042b167c0408798842747742808302842347c40384109833e0c24084420f86f6066a106c4cb099a172c937420b980e24a4495875f1c4507fe42087610eb637ca0e9cd9d1b3e1d4c6cb414382862a7a0dad1fb00ed06ae5ff86cb21aa0d8c84f419f97ca2ee43af8be28337381c6d64195830e3bba0c7c899194639cc65041739ffa47646b58e2282b3492c3708744803f007c5ee876117d1055e7518e8d093a39320a1c731152504ee78b87231e3504260848f1503364262084c19f033a3c1a07cd3430009033e055890a81530dac705401f8ebe1d8c5ef4005800a05e400f810901f2033c8098d1d20ae02a482a81791a7604c60538f4e815339dc73d8081015103e600f80f920aa1a640848b8303d2009c82c905b0bee3f2c2c881311cee39ec0028179019e404c68e817d0b6e415c8248d290b264e0c82985c10716009420a8c290c36219c435856d10120e6c1cb86b7078617b482e40f98212007c0028179019e404c68e80f920ad033e0678109803e3bdc00f8fcb000a05fc809819920ae05e49ae820281530e644c0804b0461011e0f690d0803f00140bc8047021204ec7de8d1d1fe2007c7a280f901523fba00fc04b1302007a09dc0cf008d04260028179032605ec06680cf1e9a40c407c80a9205d03e61fa807680d7013c013806a819f013c002817923d503360138179098502de76780a91e2501260248edf033e3fc2024c19303223c52023c047009206ac76f4049808e00140c8890a808f001400c8179045205bc8e0805502e603a42bb910f03cd00663f4819102f63bba002c01b0032001482c905b1dee17dc02381e91706012434c9055016e3d3c879843d1c9e2f440ab81b120920e0468d83671b4502de02486991a4e07a45c1802720b2416c7e585910bee39dc73d804b0a7a0e648948209045207fc68d90130e7216dc31f8be71c4621d442f877d02b236fc10781c92292175482b404983d22e0c208802720b2416c73b8e7b0856108c216839920a6082405b80491e9e0d3c1188983009e415c00b91291a36444c2d781ff0e72388c6068c4508e64762024cfcb004a0e2c10481e920b216442fb81311cee39ec73a8e790276404c68d85b70e7218fc43a887322ba1df4404885510ca05140248159072e0e6c30b82b5056e0ae427286b7082d02de013869513060f741184047800a006c00c8ef7022e011c34c90550102416482d85f71f9602dc7a78e4f2026033482b8d29036a414c20a8bca819b))) (q (q (ReplayFast.packedGroup 6 0xb74234436f890223ec1b6c66d1a4d0dae85291db083d0d9e29693ac86c711ec16642cf8e161b5416788e2869f04ac4e243458a6225ca19ec4e70d7214bc6f14339967a02346cf42fda04226d2176c55b09b6249a16fc12b24890b3629b9107099e156a164c52f21110ae659c82b78242296215aca5d02422cf2141c12b024e26a213ac12b024e270a11cc23908b1097e0908aac848b091476942479b1a11ac6cd42459d960604764424398f22cfa11cc457099614342ad422b80c6019c534422598fa2762111cecd178d084629786b909ce227200dc005003503ae35080ea82fb02740be41738ade05ca101c0a71d9d05ce2bb8632803f3b7c76b828d1e0100160b980050406007c32a92b88407066c0b9803f070905f68638f1307aa42ea0b9c005003e3b943fe401f82e60b340028601003d00a6014821082f705ec8098d1d20ad00660be8019202501260248fcb1dee066482b40a981520d1477b40cf922e033c101420d8b0e011437d82192701070605690c8835316f42259134833f164c9c185c083273a1c728875d0ea22f82084c739042e04220bec01904723f2a0a1c03f028505de09489c082b31aa48a3810e80af3b940b940058352015c0408005003600fc0b981439dca05da02bc143000a006c0b980570352052c128803f0275052e0fb825a8287001400d817300ae06a4123936304ea15c401f8ee503c9015e002819b0035001602b8005028611fc0d4817d049e095c040853d003609a40f1934903be23e42b8857d073a3b94363818f041a445474f8e4104363a2a02bc005028611fc0d4817d049e006c040853d1a4a078c9a481df00ae1a4c2b8857d073a10e477286c707de063c106822502b2028c7209114828700140d4817d04ae052c127808103be050c71282c10705052e0d4803f035205f412b800500fe02040a581a9000a05f412782570102064c349842b00ee104411281c1073239c47308e8f033e3a520e0ce6f1cba3a34749819f87aa0f9a0c9c24f04ae1a3c03b808100fe14f40f1934903be44cc02b85f50872040c1d684bf1ce23e647508e911c9e390a0bec1a9007e0014040801b035205f423f88b30d2617842f3825904ea0a720bec1a90382093400280810276064a05bc0b7033e42640be8ff08383001404081a904b20704349847500f201fc115822313fa2e9a115c00500ee02040e0807f0456052c07c422b841e006a0e0c01b000a020429e81a90382093414e854b05624452112ce2f1c5a0e620e0c01b0382167414e91e30e95070600281a90d1e006c29e84390a3a0702109cbc100ca274a0acc159205d027604e90bd07ae3c4204ec3cf07a23c52002c005007e0272100c1ff1fba0a0c7c241ff85020a647cd419f833e02da0f0c2ef05ce0bb452c419f831606047f1409d813a00c40028201010505c61008031049a052a07cc0f90a29056e25f86ce828745d40b8413b9dca07843a440f981f206040c68ede823722ec57640f99fe23c540bf9030816f40c47de81972045027600d800501f207dc466802f004e00cc0ad8257049e45dc04e90d921a23fcc7d68f17217e40cc1e9818d0b1a0f540208b1f0bad027600281f70036056c12781df1dca44cc9a480f90d26233404e801b1dca00144668033004e046c24280bf016d046e22d84db016f047405b409d8206093c0198027005e003473381171212025404e8479232e046c25f919302861c8c30a813b218643541ea819e8287050c70e8e031c324b4c1ba4143825a4d9c0a1415b83ee056c14e81aba4f605de9aa874882b703e4466802703ee399c0a782590aee0a7449e8177060a074202bd3491fce06ac029805708a6443c04d40f981f23fcc34790c921b207dc4668e67004e3c5c0ad8257049e45dc0a781df269240cc2fa81ab02fe393c7b5415b9e2e1a3c864815b043e028c7b541d38a1a043a0e0c749053903e634781f7119a399c01380f904ae093c8bb81df26923b940d5818f03a605640e08f6d01463c620e9d02f1dde028c7a641c1842e08647b141ab8132025422984db221d03e64668033004e07dc08b80f90d1e056c104821f043a09343a481d30c2218541b781ab038210547f690c11e223d9421e897c8383432c0018fef0e7205fc5f6415b8d1e349c0a785710dca0a7207cc0f90e321c5c4414159a19608647b340f98c12007e0a7824f0539001607c81a9003e006c002815b20b2056429b8e771cf6181c15a86610382020403f81e502062b3c38c8544838314dc65d90550ab213ec6e4415b81f209120acc1ff20ad03e6002815b035203e434e847b0902007c32a8e771cf614dc0ac911682b706a407c869d0902120c00f905720b2001400d81c102b60bfc829871d04261bc4391822510f637c20adc20920b2161c7e5822b045a1c7491e90131e9e414c68e85b5008a2c4c012815b07aa1eec77b87af170607a487f41c188f60702112c6f10e46376a0e0d0590e3a07047a7822520ba1b343ea866881f3001407c81a9803606a415c423982fe3bda112c6f10e4632a40458dfa8353001400d81a9070a195414e41a9870a00140c981a9222d067e6e08dc50eba371a0c9c29d003505ee0c9817b030e3fc20c9cfbd032640c200fc0050036007c0cf8225037e0e14040807f022e090452b81210e862cda0dfc081229906ae81784152059067e12f801f000a) (ReplayFast.packedGroup 6 0x2d52070cb190e3a1d3c9a8805d05ae03844d989c5138e086c7d040e196321c743a793510a9e0174070808d060e023c1a48ec314910d2646b8a3d1496475c1ba84f114750cce1a48b6d02420cca1a4c12d06670174183808f065e04a44d9893913890cbe1998a4280f70cbc03d4333952a26fc51788d715250b6e18f87fe85ab16cc86b4277818a0b6a128c5b3210d08ee18f86be84370d241e684bd08d103763938f3880bb075c02e40bb89ce149202ec05d01ba0b5c10d87cf020e1fbc8c6910f099e13548d78c830a6e07dc087925b0aea15ec007860d01761dac2f58251120a240c48388ff104a0d4c302421b80ba037404081f7043608ec130c9db157908ee29b8103021e031453f82d70476183c0908abb154e2ac413785b9156a2acc27b8277157108ee29b8a7f13ba26a42a789d90666274a10dc05d0102153c10d826104762dec5b4871d0e9e1dac1bc423b80ba14dc10d80810206043c06281210475098602e853714fe086c0408103021e031411d92c705ae0e143a7812116f62c1495d8b528477153c19e8a79153e1d3c8fd871d14d61fac546421b80ba14dc0818a7f021e037416a8261070a1d3c3b585c308ae0484574806305ae08ec1be82fb08ba2c0427a86bb0b9611a451a889104361e421becafd0d9600a49748efe86ab023450043338ea2023216ac05d0a6e040c08780c514fe037416b849b04c20e1436580290e9e0b54137806302423294575823b1dfd0b560908b7d03b62c1a137c6d50ea24a72130c05d0102153c1c2874f0ed60f9a0d0c4851541063e8d5922e80bb17b40eb80dd1abe179402e853d031e068429d826f026a0b545b78b7316e21d4413042d5831e179402e853d024206865498a950c160682137c05d0a7a14ec2f2874f03420484130cb6f16e22d8c57f81db80c603220d0ca93137e0234539418f80ba14f42f280dd031e17ec0fb8cc0831f179402e919b04c2068416a853b05ae1d3c1be818f15ce2dcc1c08b70831f14f429d818f19f60d5c30483551a7a209469841a180ba14f42f281a103b60e120d0c74f0ece0cca0c9c1930bf501762f280dd05ae171c2ec805d03422f845ca8bdf17ba09bc5cf41a18b8e176402e85e505ae12ec5738b6f15fe2dcc5b884f50ea2018c11d86bb08d2172c0648a3511222d8c31b863b042e1f045b68b59034217342e98b41237a2a1449944bb8242171a226c7a10b9509be27a846880bb040c06e854b0e3249a43738a031a860b0c13782c119da0204368850b1f7212fc90292dd097601dc226805c831f327c0c78fb684a309444348e552706225c03845c78bca176454a89bf1526171c305c74f0ea204d454b46099bd2023470c45fb8f362ada1c0c381162117962f285eda32e17622f2c12d0bc2176416b8129138626bc2f289c70daa4d6404087f48bcb4cac4e045e1825227120edc1db029d0e0636582d707020d4c11d8ca520cd177668c8a748bb3037418345cb8daa23aa2e2c6d50e161d4435c92d525210d56070835522d62e121c0c0e10fca2e12128ce6d1c4d037606e80091a26002406e84f722a609440478301271246bc65b80810ed6075c984860505ae17142a7838109ea04842e5846906a62ba22e5c54f06f117162a784850b8704845bc40dd99ae037400483518a76443c80a86aa81bb4b7c180808f01ba0b5c1a885c305ae0c0404780dd06a204b427689c51362271c234835303ae26b21a8c129011a0d442e245c3937e2dcc5b88b1109ea11a41a98cf286a313d41a8931d06ea02046914351811a02046f440dd8b86419496f81d7011e0c0416b81290b8e037427a808d24d209840408de91926348c36b92f106a21e2a2e3c08d0b8b020453945c384a228ca13cc279051517065d08cf68b7f4ae421c44c195f64d6a201c4030da5032617880c887bf130454c41e18a5a0f7a0d8c17903c101ae0d8806a88a3126c7bd4293941a1142108c7510421050e0fb8142835308b40d441ff852607fa2c3c5871b990af621a82bc8b771dfc12b89e68b73022c6ca45b5812601e48e54005800a417a2d9c74f000916c636a873e8b3b04b40978a5a8b1304ac54a44b389f212ca2bbca1f14261fc450c456d82422cba2b4c1271f99158e3af808c8aa304ac4db44e5903e205a246c48d14210d9e27283668a7f14c416745198daa1f8a28ac47b2719144e279806508d647ca280cb7516ee1d445bc44df8ebe2712261c4c315421d7c55144c38eb21d5454f43f396120fca260ca9b0ea22a72028c05122410d162978344819313d429780c88953037c27a80fb0f4223ca19ec45b153d09b644f826d067a01ca064c0c924721e7456444958c2a2d3a1d6c3ad14ed0cf60268051226d0b26883804d23d903c6247852f04221ae419e82c90e5e03c444d88a5106620bc552448d82422bd2243c543119112164e3808d14f5116e4e2808d14f1115e0908b7488a332c468a444996720bc457a443d82422ce219cc3391b79107e0908a5c883b2ab409089ce882f354459743f387e6355c68b43f38e760fca207c8010591100e69c91ee87e71a8c58543ed948a0c3c54c42ab8fb20aaa1f3c38115310f9609389c087c704ac4d943dd824e0f5e09589ae878f18ec54043c5825628721d6c12316a10e064e0808d14e90dee07f87190da604642288cc486f32ddc0468dee86ef120417d437586aa)) (q (ReplayFast.packedGroup 6 0x1b54903826f11de0b5c2e9837f0efe16ec1258ac106ae0d4c4a18ad480d3031c170821b05a2035c062881d105a44ec13b80e713ce059c034853718e64dbc41b89f918ae239c62e40d7818e14dc08780ff06be2b5406380e713ce059c29b810f01fe26ac03282e101ae086c1e1811726de1dac91e8b830d922b321afc0c701ce279c1708117011a04844f5936f13e50b864fa939505c20d24063891505a203fc77c91af13ea309c61b84a1182d0b86063806918ee045c4fa8c17204e2b5c07f8ef91906309c2a08c3684ef031c0b384f109e627d2073c0e7273d08ee07185b51989039e03480e705ee08ec13b8c3b0246040c063821b00d214dc168811715b61f3c0878b89185509de11d80e7018e086c034853705a2048c5fe8adb114a03fc4179255021d08ee07382f7018e0b4410d8c7906be2092073c0c705a2086c29784e701ce0b3c4f040e793f201a6063806913ce039c29b840301fe2e4408782e1018a4e7c1688117043620743ee87d1183622845fe4069818e14dc9a887ef0ed229fc0348ac302422782034c34902ce0b4408b89870d9608ec4f28c3701920bc40348d3327121dfa063c3791866244408b89f105a20df46128c6909ea304c25086bb11ae4bc41a48ad31116031c3ec827686fb27c48cb8cd886f327c41bc8c6d0242100c569437998d21b541688c1318d2045c475888b0bb648e41a4835119b10c3e35c92b284370d2406bc0d726a2035c1bc82d113ce2fcc4d58403172227944f1830f13c1035e1bc80d704362fdc639421b86f2086c56a8f29275d086e1bc80d709ee0b4408b8bf712264dec8d79197128630d4977821b1829035e4d589f309ee14cc07f92d1021e035c0414379824e279c7948a6086b30bec215873486930de41ac834918be14dc07f810f121e4dca1bcc34918be0de4632890f022e279c29b816718c60f0c2788b4b15a246bc07f9197186227bc0878c23239a031406f82e51d0222b42e9879f18c21dfc07d876b26de16ec00483d51e050de61a48c5f06f2279c3f78b4b15a10de616883791862049c5688b9118c6308c1878c1086f3100c1acc12715a10d2609689ee865f40fc0bf8f3485bb087c12d42db83be07949aa865b24650afe43f8cdc8443088410f883a852b270c90389bc84ff177454c41ff9a6e07fc14a827f1f0109861e38a08828f051c13042bb92a61962115c4f50455098e0bc8063269909866e9846b1bcd09566778dff04da35ba115c2f108d1085635d82dd0fad076e913923080bb07dc02e837e83273b14759849d1ca503f636a86b925da34b2070c46d0a52159a03dc5290a4e25ca02ec07b01fa002429d80ff01c20954519854d00ba22fc9b9810e81fb076c03dc22b01c2017403d838104c20c040c980fd165227145b88b170982098a0c9c76b271103f609482be80f7038412a8379045601ec18080e105b603f4040819281fb153c6af407b81c2017416b83070012023c07e807b042a3ca45b78b7316462c443a8821a842b153c1be8d0a80f714ec3b3935100f60aec5918b11063e16cc10a42bb9a160c7c2d98215253103f615d83070012038402e832f1e52048407e432f85ae1f84092834885770c1c0049351011e01740948121065d03f65218a97145e0d6450d85b301f908ae11592b7070208ac0bc80e1079a2dfc2a186d507e21d3c2608b710a6e20dc9b8936f238a1c745af8b45191227145a984e116d21fac7f4848f01de0aea1f8c6d501c227140408b0516a62a3c5b4812d1e522dc21e6c0e104aa330411580810252048422d438181c20b6e12a8a3284570b6c0708255010233041c082d7079a4ad418f822b13862dbc136876b0e3a2d9a115c1790bfa4dc43b581b504550f365198179079a0fc41bc8afe87e30c7c1f893710ed606d46448f1c87e326fc5a68b7309ea14c428c43cd82f202342fe876b036a3ebc18f9314845708ac78e438185ae28cc1bec12d0693153c96f8129135e4b8c4e342db8692038412a805d010228cc16d86f30ea2048459542db825a0b6c1bcc76b07090d26070805d069214dc41b93710ed64dbc51f8a3b1b96291c38e8a3d0766174c3018a408693017468542db9ae22c8c0468d6284c72c142a08b7e842b098c18f908681c303848cb8b1900fa142c88384cf09b613748a9821483b7465c18340e1a6124b04830853701c20c0402e82db03b61d3c38e91c50abe47ec0da8bff0d960fc41a4837900c62f0a1bccf371e360c7c2e041db85b64184070830100ba0b5c0ed935106920de40908ab886f313dc27a812116021aec5bc86d50fc614c45a791d724222d0c2818b5a8693048459241db80ba038418082db03b604845b2826d1601076e0908b2115e6076c55542dba0c214dc070830100ba0b6c3a7871d238a157c8fd8a1d17fe275c52286cb07e2299c18f85d321a90cce38e89bc85b741842a7808107cd0aa6154812d25850aa62f08a9484db1c3c16d40e181c22c540708b1900ba09b415492ad00ba4d4438e874f0de60ccc5be85411f410cce29d805d060e023c03d850885531c743a79351153e291c4e18aa101fa3e82136d2df01c3181458c853b00ba0ccc9a8871d0e9e038406f81211f4201ec1368b29079a2dfa136cfa101be1c743a7935109ee1b5c16b88eb0d76222c3ec8801164a098c18f83cd055246cc84280c501ea14c47a88f0104da) (q (ReplayFast.packedGroup 6 0x3fc4023905686a30d440f581f120dd0d4680481ef1fa10c360b98c0485f301748b842ef9fee40340f78fd685cf1bac7e542e180ba077a168cf431ebe0a847ab42cf86520c8c5de42bb85de0b9c5dd427780fe09960078a24847b1fcc601423588a22a2a116d2f3044304a410dc12d135d080624a8b7682b715c42be815a83ff07fc23184671bcd07fe6fa846d1bbd075e65e85b483ab424489388ae82a314ac27682ce8103020403440b383fe0802041c00f263633bc51b8b0126e6281203ccb27263633bc3f783c51999005e0eb8068802b003c00b40138b6642e2007c013001e456c03c898512bd004e03c8013001e456c00a80b3061901e62a782d1002b003c8a984cf0a7615fc2c0835122aa1c7c9a940138e9e004c38e800e8027004c4968998802701e41c780130eba020c4c88995070e017400a4083a2b6003a009c99d002601743a78079071e08b44cb8753134a005693b93628027003c8ad8990801f054400a800f00261d7c4ce4013802a267a007c01506ba01e404181d5001e004c29b881100e615d42bd80150bd205442c086c7071a43ec79e90f507aa23120eac08300f2075410d847b06d9086e0ea82210aea15fc88641d5810601e400a81d5188e11dc10d82cd0ef1075600a808311f615d403c912d12da020c47d801502a20d6c3b789770e0a08d40a88951063616042ba86c7071a26341ae8818802b01e4041847b1a4e195c3bc80150a6e075211ac12b11b50886110936282a305444b2805d046a0886041857f0aea23ec110862c846b05441bc896482a3054411a808300ba15fc2ba862d11f64d8a11ac15101061dac11a415182a225fc4b14235810608b628a807884430dbc1884151810601e41c6839102a2088423d8d270cae08b429a85be845b01e4041847b1a4e195c2bf895900ba078a110c151044208b41bc8958845b020c03c857f0aea14d447d84730c5a017437e4221810601e41c78221057623ec8908093257108861108151010616042ba86c70afe2564315805d0ed2474c87e422182a2020c3a7822112ee0dcc041422180f21974116936f05f225e20a8c08300f20e441c781510442197423d822d00ba340a116c3b112c508864b0805d08224d8a10dc08300f20e4423b911f045a349a0a8c41102a20de44b04151810601e432e847b1a4e18dc0a8821b0ed6258c4ae896712ae246c2ff872a8437054403c808308f610442c085750d8e0e342bf90f521f2105487e863300ba34d20a8d1f9010701e41c880831322054410d822112ca258c4ae89590d7224bc4ab823d10f24e5c3b88637046908f6041822112c108d610d8151010626442c085750d8e01e41c690f5046a43e4455847912dd08d62368150844304bc0a8421b8442086c306808100d208dc03c822108ea22cc49a82e0844324d40418777132216042ba86c7010201a41329079044209720a8c995010608f429e899702a2257c03c838d0102086c62680690c1a08d4170423d810626444c5899702a2257c2c085750d8e01e41c68391061a25d44ca893b0c1a08f4170827706be1dc443c88fd12d6256c1ca906886bf01e41c690f5082a0e5487c847912d50b8604189910b0215d4363835f05c241e21afc7710d0a23f213bc083132216042ba86c721fa41d43b8869111f9020e0418379016709dc4ca408380ba15fc2ba80830c5a0df41af8069078e1db405991d3073d02ce2bf85750c5a160436380791166117423880b307010d7627f899c816726844ce898d12da1b5445584ff212213ac31b8847109e20ec4008793010a0d740f780b2878f01742bf8575010618b41be835f00d20de445988e508ba26744c6895121221c3c190840f108d0e7e2c085750d8e0e0649a90fc86fb267c041c05d001e020c13bc07908ea14f469388b304ee19b41c2437980ba4d8a1afc05d00d2003c1bc837d1346267c3ab835f01050df602e8079001e0e3c3ae8753133a269493b808286f301e41c8838f132e262c4cc8151132a0e1c43c927711fa25ac4ba845d09490c364cb830d11d90aee03c8581071e15d46f291210cbe0aea1b9cc9700f10d7e03c838f24ee269a1a4c1f11fb10b8634486711a4d0b4677988a7116909de03c838d071e31343389328843701e423a86571a4d031e1b985b280d3031c034821b025a27e210dc21b232e09dc03482d105c204b44f18c5b13c90b86201821a84ef01a409689e082d700c4430853911ed035e07f80cb00f23162063c069025a031c45c80d7069231644d540d781ae279c097806882cf1b545c7411782d6221a06bc0c701ae465c905806881af0b4406b88451c660b8408b8c4904ee277c4f9824f02ce27d206bc069025a045c034909106be035c081806908da119c45c89e913d627b41cf89f286bf01a41af812d13c90d7e1708069022e04b48e688ad10ae27d443b89e085c301a409689e281cf1b542ed888b01cd059e36a884910ae039e1bf82d72521035e034812d01ae059c03440d781ce035c1ad806909c6149c24d811701fe3be413b89e308de154c424885723221dfc2dd8d7e84ef04b4034421ba71601a20b3c1291355039e9c7806881af31bc168873700d2153c3b680c715aa035c0628d0904dd035e4a180690a9e045c68c8c530a7a1b4461a89391829031e0948069822e031c16880e713ce059c170821b0d7214bc06b80c500d2) (ReplayFast.packedGroup 6 0x195c10f81d905a60bb41f9807d002a039413942ed87760bb21f9c40f06de178c34b42ed8bbe48da169c017043e08a4048865707e6133423d80e708ae0174184916905da0b4a266c47b0d2e01f429b91f906f2156c2bc810f1eb213322e1c3bb1759170628692bc87e7017400b865d01260fcc10f809100ba0c0c23d91eb199e3c2482580af214516f632b922d268507f621081fc8b77015400a45b98c7203ea266c4cd2681045e2de8116857706f428541b183620aea2c5c59b0bdd01468f6804b00a1160e25386ca8b031534874457f86fa45122bdcb8d166604a46d24495843e33121f6c0cb025a01e21f2c75f1a790dee097812d14210cc630391ac84ff01740f2838882ef16cc754405b8b16016a03cc27f00ba295c03c85370af501e603c827f010101e613f805d14ae2a6c1f289c102ee2a745c8837b0c0a0fb403c427f84fe295c24a83e5138205dc54e8b91080609dc3028a45069a3df419890b484ff12541f289c102ee2a743f785b304ee09fa24ac3e5138205dc54e849515360c842018a448af704bc06544959536017452b832501050f9609480cb07ca12543028a9b00ba05dc54e8769026a29141908a9926a22a2458686b9060201e4365918724ca275a24aca9902ee2a7409480cb07ca2a6c29b8a7f148a235c04143e5824e295a0bbc17714ae0f9424a82110195125624a817795361cdc064857b04ee05da2bdc73701921d4c2a7827e892b04bc52b41e983d21252186c1e90d8905ae0f4816a85bb07a418642db83d20b7215fc1e905b505260f482be80d30524034405d80ba01a20b9c1e902e515d60f486dc880707a4201413b83d204ea2b3c1e91ccd15160f48f40835707a40d5453983d2336a293c1e90dd10e660f48398845f07a4117452583d21e9228cc1e91de1142e0f48ce28a1307a4682450583d233fa280c1e91a0513fe0f4896889d707a443044e383d2339a26ec1e911f113560f492e0884307a4210440f881e01a2260c1e9139512f60f48908897707a42a244b983d246e2252c1e917e1128e0f49356891307a49aa448783d24d22226c1e9263d110e0f4933e87e307a422143e783d24aaa1efc1e91e910dd60f48e6286d707a48b7435f83d245321aec1e91a490d660f48d38869707a4678430f83d222f2178c1e925090b260f48b82855b07a43bd426983d2458a131c1e904d109860f4915684bb07a48bd425b83d244ca0a9c1e902a507ee0fd8068840b0814034407d80fa01a20fec1fd00d107d60fa806883ef07dc03441d983b201a20a6c1e9029909660f4825884a707a412d41df83d2077a125c1e904b909261298068844f092403442158c5201a20f1c1e90c6503ee0f481e281cf189c03440df83d24452064c0cb01920f7c06f81210a01037e3a7834a8193032c07380c91532270454e8a9b128628141f88a45018a037a064c05d00d2032407d8e1f16ea38846f683f112860d746bb40fb80ba0324034821116ee08045bc8b4f01f614c402e80690b8a2d9417d845d0106172c35d8507111508461c78a048193475c0648dd51686375c6ec8943140a0fc40628d5901bf085404140c9a3ae0194064845d08e6089c1308b7716f22d6c06f80fb85e2020a06fc6d50a6e017403480df16ca4a7410880c506421b4459240df80ca13cc06f86050e1614dc02e84f706b20afc06280830b961aec281878714562ae42e6863b189e2ba206fc53701be0b941258b6506b20314041844d01f509862798065232e250c5028a7d01be0b94062842b01f61e0c44a87010d5e45945ff422789e601740348e1f16ea38846fb83f112860b241d98d77064238ac24340c98a6e156c26780c9220e2dd2064c53700ca156c267822705f6441c5b280c90105092e172830f094a1f72113d10716ed039e09080cb0a6e098c2ad84fb09c2132c17d811100ba01a454c83e7153a2a6c5448a670496098429786b906be48b489086d1044e031407384a284c7048454d811101964c1c090826307ce11cc1258a9c84c32a24522852f0d720c8467486351445092e36a870b09e2020c35d83750c0a2a040448503088a275c130824b06020dfa131c0cb07ce11f453340cb8972032c4a1930c84ab16cc85040cb84aa12e4065930d01ae1414887823b04ee1c1c54884cf09b6009c019848903fe2f6c1fd826281970ab470a8d6f010630bc70a84b900ba01a419085b304aa03fc06582771bea0dac6f3425581062a4498682ad0972017407f825519aa1b7212ac4b900ba01a470a83290b6611a412a44b99a8236b2252cfb51649011e2178046894340ac78790af2166109485a449d87fa11fc3bb41e583ca0022155d2f10d760aac44541e583d205ac88181e4892b3e4c7d6806903d645c47c344858b66437223bc10d097111d68648fef03da415208bc60706dd003e007811688d3003c62c4467801e17220c7c00f031d08be007822e88b7003c4fe411f801e047a22bc00f1cf911460078ed0887f003c5384415801e1932207c00f0c450fc600791ae879b003c50b43c7801e4bd21e2c00f265d0ec60079194873f003c6974391801e10fa1c7c00f26e50e3600792dc81cb003c0724387801e44621c0c00f110d0df600791aa86f3003c8944373801e44c21b7c00f0b050db63a7808c84c3098454e435fa45a19946048c2c86bb473431a90a486a334747de404786a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1720aec18b02b908ae29c805c83971ab414a41a98cea06a20d5c2c525ad067e354836e83130b9425441858392067a091c6550355044e1ca8817104e10644a640a188c60e541b380a109ca106a07bc82d10360e5429684c481e703cc10882de81e703cc10880510a9e044c0938737025606244dc8ebb135d03ce09380ef042214dc8d1875501e6089c07b832507ad03de3aa905f1f3a1d5482f91ed009632b2079c3270482417c1268c891c1903be3a780ef01ee048c38580f3002e12dc193861511461f1412081f2824702ec07b821101de1d3c02891f9020614dc087802f250e049c5bd8aed16be16c45a24113842209d2079c21101de01442a780f30e6e0d0c1a0818915da2bac0c2833e81ef0844077874f0a9e09d404680f3066e0f8a079c54f0e9e03bc13a808d069e1eac1ee40ef8422014407789730e9e03cc5a989b90e161af457c40f380a203bc4b9874f0a9e0d0c1d69345104a048c19e40ef87b201443a7821101de14cc0798f1f02060b62077c73701de0d04079c3ad01e62d4c4dc822b15f103ce1d693450a9e0d0c09182e9067a248c50a40ef8a9e06240918ae280a312041668050815f321403289fe80a303bc18880512242132c968405180a2195c9164051890203cc02884090a6a4e14972891f0cf619b433985bb189a02bc0408789039d03ce204848109f6448c1da924703962a1420040f18ea21b54385854309e603c2077d0250902099c16580af049a0adc07b80ef06ee47e40408241064e4154079811308ca090c5a3411396c231e45ab40f3859e26ea077c0f705964dbc15b8267015e0934598848126de26d427a9025167a0bec8fc8b3311822cb4247852f076623d407980ef04dd03de81282cb09024dbc15b82b504ce02bc12682d10e161b54093812105f647e45288a53149a235404483b3091e14bc35c844511ea18dc08980f7242603f2168c127204a4dbc20f42b58ebe1d4415a42b7a6de0adc59c812b13850ade9b78275056d0b3e23289b685970b7c9b792b08237046c45d9046834b44ac20989ac815f06949b7830904ce12049b78081059a4b4427d807709ee0b2c057821f059d02be05786cb07ba0c8c1688f070146425a167c4fb09ee0d94165c0af0d9601dc4c782a11e19099e133808085433cbc6694295862a3e22139c2731cae39940f78e5c84e709cc0f581f11cfd09ce74c81ed1ced099e2a38399098e4b4206ecc5104ce037479e42678e4a1ca479d42259b3e11ac6c8421392e611ac6c341db9b3a11ac6c741cd890e0d7c8a041cba44e19cc88d40bb81760d8c048847b0a6e072c28f891f05f633b20e5c54708f6024429b81cb03ee151c23d8091017614dc0e5808106c62a149a1816f22824af433981cf10d20a0a0e5c48701be134428040bb8176132c23d91fc817711ec22a850d0ab611ec22c8637012244841b1865d0a9e13dc0e58189017609d20e5c47b03961d3c27b84550a1a02449a7912106c619742a786d1018a07340ecc12b034107361a0812705be04ac14a41cb88f6170422a40bb85ee048c5778aed01762b920c4c9ad1416130c1aa418589ea14fa0c1c0671ac1024623d8657012208e2049c09320d903060af818508d6049c55840af83620bca04ec09d015e062476e40af83da07bc76f409d9dfa3ba40f58f16812707c47e7409188f608a410f85bd013a27dc04881790612060a048c657043e16f40e685370122076c060809d08f6000c0498229015e177c2f181cb045e0764227845304c20e0418241d98a6e147c63540af8a6e11ec95191ad020602bc8ff85c3078902be05782128183151c9cb91990a2e147428f84b8815f11ec32e854f1912088c16e86991a361d3c1a1808d1775024604e853708f6195c10f81cd0b7a024c11480910a9e1a5c94588d10c0210843a7810305da03040e7882b00063224109808d0449027629b847b0cae087c0e685bd012608a404880af0d2e4a2c30084210ed6040c17681cf10d220ac06081e30b46057c0c2846b013a0c9c5e64185955e048c4e8415f975e11ac5d840c1881218941cf40af839a195c0ed815f018207ac0f68273015e3c5a060c15f03b211ec1698657043e07340ed847b08761a643b5818501823bf40c4c1f11ded061682d81f120e503060bf801d0412380413387bb0bea15942fb87af235a41640a28103059e0a8414385df0bc641d482183810181057e32b821f0b7a07340ed81d9041210ec0c28edd1faa01042db85150ed619fc7e985f70c82099c43a817903121df47e482cb02bd061632b85bd039a076c0ec820908760eec76f8feb1fea06144a782670f7e17dc4018ff30c8619fc39c8ff883b7009c0ed82c8877707bc13980af1dd109ce23d82d283b307342de821f045211ec0ec827307763ef47dd81ef05a63f121ddc47b0776404c0f882d320390eee23d81eb03da40cc169c67f271909ce80d8fc303d640c20ecc53708f6195c10f81cd0b7a024c11480910a9e173434b928b08421d3c08182ed039e21a441582d304e607641e78bc5155d0bb630082ed246a168c91381e285db040c29b83c505910b4e2e681cf10d220ac13981d907260f3c1e28bc084e73b6c0578fba83b3076415e901683b307ac15e902c839b076416985bd043e08a402e8305039607342f3807d2461076616981d9043e195c23d82ed07e61b8c048822908f6) (ReplayFast.packedGroup 6 0x10d4208805d058608b415483290eda4b7c33f866d0d7643547fb90cd21be430c09e813900b50b0e3fe80d124d2153c3b580c885830b042b8853d0da246b2160c03100ba0bdc2d488f7058d06ae0b984370da21ff20acc53d0b7d034601b8007800e1aa40e6805d01a239641398159228e0b0405e8785231e0434017831506fe0b0c00a8e4905ce06ac1de8cea8583001c35491471902043a0acc1cd00ba001c06882731cb2056403f805d073208ec29e80bd0f0a463c0858015062a0dfc16182c123e237440d58301094e0bec64d86f51abe162c434400780ba001c177831302e614f4676805d000e0bbc0b9853d017a043a189c00702e614f402e849305de0c4c88284c9065f1ff418a86c0862710d40b942ef86261082173d147021e02f4676428f851e3aba003c05d039a001c1738767049a0d9c177853d0a4e04b47be42ef85de11a483042e780ba0734003828f04e639640e582e706b60bba173c05d039a0a3c29b853d021a1db41648067013a02ac17381f1054a3e3a003c05d039a3abc72c80070ece09341b18367047a100c19743678e321222177c05d1cb208f417786d086c714ec5ff400780ba0734757829704e639640e580070a760d6e234823d062612e48b2832f845a3154154423d84c207a611e91ac800f07340e5805d00120bbc0f482a100ce1db429b810f0da2001c8d642ef84e6396405e802f021604349ce84bb013a0a8e056809285430a8c1528ff2851f0bbc0f881ed20b90a2e31c91ac84bf04b409789ce84b3143429e8d20849f070c0b8424d8ed20d6a122c68d2211020e0338082844f33f43b183828447000c3bb41598a7a05620c6d26907e1060e025804f066208c20b8c259000635d20afc42f0699024e23a809303de07ac80240c188ce173c00a400382e2000a031c2a101e6088c766806314d902260188c4a8007093c1cf8227049e09340288567042247ac0c180890e9e1a44346818d0006087c10e8c4b012200cc1fe80c102be0914079937d08d631d20c6c0510a9e063417e806304bd0636028854f01e60684031860e81134e34347868900a2089c29b91a30e3a48f40c1824d0ace47ac1278209043a02241d6818d054203cc111832f01f1063678e81f11e75022611380510a6e4e34344821d0ace084423d80970d1e468c38e923d049a47ac127818d0542107407c8245065e02241bb8ee30e4e0a3a0c6d38d08f61a3c344822700a214dc8d1871d030609342b391eb01e606345e78bc717b22f541118366831b087407c832f06c206320c1c2270caa1d941b140899b260224597415f88ba01dc0af828b030611946c9428b9b06118c6c24279851609e403343d782ee39a40f88ebe879b01449a143bb8b660eea1e2c1dd0afd028e0f890071e96028c77543bba1ba0b548629039084a3c721d6d00b20023f1c7758425201d004e7ff801303e243ba191c32306a90cbe0f8821d065e06640c08ef4831b08747fd8fbf031a3b821cfc495174d0e260198c4a87071d7c5b84381825627521bdcdb3025a29721bbcfc520120634774436f839a12921b1c7491dca122217bc03105ed0d6e0a18384858f0024163435586523552059c0b31a6d0d3e8298ef720ae2504809434380ee026c04382a11d9d0d060288078867f2e445d3433d8096005219bc74f27190c9624983251b5236ac3a88da6864b03cc708875f1c1d0c461888ebe8633224c4cd431183de3a0a145c235017a0a2c033430d8b66438a17bc15300b905ce0b9805d069a093c95c427b80ce09ec14442f386520aa2176c02f00ba0adc65c417382e600bc625805c82e7180401b805d061a0d340f185a102e60b4a0bace6903d63a0a0b9c2ed05961ff4300805d03c6168420680090b320d341868173257200dc8cd83850cda159c1798231058205d2179c009233614dc1148869157e0bc402e42ed85920172174c8391a7d0b4e0879147059b0a2403342cb87060a5e0e6837e846b0a5c03342019b9e08d2092c2011efa049429342c5856a41820e6c2cb00ba077c162805d0596096c1668549090e077c08184bf007e0ad40e6869105a6247c04a92e50ace14f423042d3a4924c02166c05d05960b4c3b382b505990b4e15a82d305960bb412b805d05d233140a782a91abe4b7c033863926610ba617484bc85db0ad43b642cd85da12f416642ed85d20b3215ac76b05690ba613b809a85cb09dc62540d99966036216eccdf09690b4e16582d300b90b661e6910e85a7053c0ffc5711749051e22e81ff07d6051a165c24f05960fb2065ccab01950b4630087a2859f122429142cd998a4182165c24f056b153c3b480c88117303c5b0808b15dd086e292805c80cf0ad410d876b070a086c15a80670ed6095c1838382856f00346254221811e0dfa10dc22d056a017415b82c503bd07864988cc280cf465c1168067056a4dc40f08f290ed601749c692cb08ba1854090857683c301449894067856a088457f937104422bfc15a876b15ee1c7410d8aa900ce2c0c2e9822115fe014457c846b15fa32940f0421b8596086c57f42cb856a023c12b876b07110ad615a837b1996084424642c599aa465c07f857500b90ade8cb824f1f420dfa15ac2b51a8e08441ee42b586b60dea14ac3270632331a137c10f04cf00bc62542438ace47aa0b3c75902cd03f63a880fc80d3092403441e583ca)) (q (ReplayFast.packedGroup 6 0x322077c05f1e2e3fcc1ba8171049e43440d6858d059205e47b590331b021eec403909b1fe6104421590bf004a0e5c1cd82910786126c14c92191f59017e02f8f6b013e3c5a06ec1cd036a1212068c1cd011e1212049c3ef1a56091404940bf80a21212057c74f0ac216ca051c59b033d024e4478484801b18042d087b1235a042c00640118062010c0a98571002218c478a809f04d23da2008c0430022431c05890568023010c01883e709d643547498e95189614f408184bb0e32072c84090570156020c78a828505764262006c22f033e0c5a005c00b012600440068003002614f40ef84430ee1004e00688cd001a000c0ef800b001a00bc166801101260c543b882b701450036008809300160a3c3b8800d01ba02bc29d853d0806312c0198012815f002c049800d01ba1b42006c00b0022024c3b8836704e6396413082bf08ee0b3400682208023024c0058011015e048c14e40af8022048c05f82731cb203440e580af04c20cc423b821b0d3102be049800b015e03761c78ba6815f040c0e980bf062a040c1398e59051e024c00584770a4612fc11a853d189600cc0c6801389fa15ec35c83711da9004605f82731cb2024c005848706be0e6412d84770d2a04ec1648235053a027400983090bce2e9c0089197015e0c9c0f240bf8126002c00181df090e096c08180bf059214f408c8ba6817f00fc0018093001603bc09d80dd053a03bc63f8003029e15c412d8487007e002c0b8809307ae0e6423b82350756004c09d81c5174e465c88380bf015e0c9c87190dd218a3fe416a86150b2902be1bd80af06a6058c68840ef8016024c00840d1a022019a049c0d12746014429b80d123461c7491e85470126000c08d810512e6312c06f802f02ae064c3938bea8127024c23d80ee823714dc2a380030236156426380de8237084402885670006025429b854708f619f408d8c4b01be00bc71e8e411c8a391c71f829f1c950416028853701a2468c38e923d0016151c30a81d908f603bc001867d1896037c0178beb1d7e0ac419240ef8a6e0344028854704e6312c39e80df005e0b3409181cb0a46040c0f440d18422002c028854f0e9e034417e8143020a048459d80ef0c2a01940ec82c90d2202720ecc5370a8e024c75b800301bd050e028800b0ad90416005854f0e9e084402880d105fa11ac09080efa3f22cb2068c7650e9e0144108854f01de0762051d2790e8d002e0038385000e0414001868f04ae00fc0a181df029e121c12d857d254648fc2fc823d001600bc01384b30132006c8f792df01a24b1405190fc847b23345fa853d095a0b9a082c007047a000c0ef825b029e15f4082800700ce2e04179801a81b300bc085810d17ea111c05e80d8847b1a54987835e802316742c48db0801b00440068387056d08ae08181de844309f42be91ac843746b42be82cd047a09ec21682b683cb0da4002418f80060f220c6d10701d20c120c1cddd10623b920b5c0270679058e0968a26829b181c0c741499f263e3c0f88f7e827310ac1c4413781e6022a076c5a105a1023e0768007049a153c047814f261e0322047c57d000e1c7402e86cb011e2e94126854f0192041602e8051189600bc29b82d281db001c1c2408f811e017429280ed230d023e08281730ade15cc04780070a6a01740af855e820b001c09b871d0a6e15cc17386cb0b5a041402882ed059904de38e85370aba4b6c2af4105800e1c742ae85f101db002416540b38d121a1c447408f887e05ca038c355197e0c84668405b800e1dc2023c261059d00d672c8273073100a625d867906ce1dca003c05d039a016c059808f004e0b2429e8035000e3964139822b073208ec0388077009e060c8eb86d1055201dc8eb8d5f005203b41ce813906520fd41a8804681db01dc8eb822c811f02cc02d81cd052e06f4013805d000e14e472c800909260c0404782b505ca0b2408290610a7a4b7c3b386bb02920a3c29084891fca1a948df810f07220f042c180ec820b0ad415440d78652020a015c02b089902ce06b805b039a00d402e82731cb2001c059802f18960e64086810b0456063429184890e361c1c1c6816307c2041421c91650d161db2082c42b074a0bec1b985df0ed902ce06b81cd006a001c082822101661ea4004410581ae073401a8007020a0a2411041058516017206bc035000e04dc0a6823b005e035c144808281af04dc01a8007029a08ec01791f7026e00d4003814d00ba04148d680d70d99053602e82e104b6041209bc14d039a00d402e80070a7204dc925859b058a1dac0338d5f05520ca4024414d852e0c1c02e803500b607340038539026e0d9c244825b0a42143c04e826f00fe039417a8373029a10ac151414d887216b43458c0b0be505265fa8477029246b209bc2b520c204dc02d8035039a01741398e59000e11dc0a4c639059904de01a805d000e2fd48d64035852e04dc02e814d00120c040f2878905b2443c01a84cf05ba052412e919a826f0a5c09b814d80ba1304160814c826f0a5c16b813700ba1d3c004808f0602079410d878905ee13ac2b9816b1966031488084e117ea49a496f82a90e12483435d83290556223498541ab9c6e07bc71640d185524b7c35c80d1137a04b4461413d81624162068c129119d016e0d587fd01a205cc2178bf5237e49a401782d9006e) (ReplayFast.packedGroup 6 0x64e0038d4e8323001c184418f800e1dd20c6c007190d06160038c8a8303001c4ff417f800e323a0bbc007167105d60038b3482e7001c59b416b800e2c2a0b1c007166505860038b1a82b7001c56f4157800e2cea0a9c0071679053600389b4828f001c6de4143800e36ba09fc0071b6504f60038d108277024495c412580e648c41de8458824701441644119800e0464290851f0a3614440288581174d046e001822b02331e2421a800b08660464255810e823310d400581190b4e1a9c3674119800e10d4213842b006610cc223811909a21264249831904e6002c0b88015240601b45314119884e10cc0288523000e15345d340ed8b662f22031c00700c50376204923f01b703b406d821101b9036e06d89b6820b001c18240ef800e0c1482440db824e036a076c12b01b5037606e80da81cb03cc03c40db800e039406d812d1499039600382112591038e142825081bb04bc06dc0071b1204ac53240d9800e1ddc00d40c9800e32bc36987770cf60c141b240bda0aa3bdc1e890528127001c20e408f800e0c0a03ac34114f101760a68ee480af001c0cd400d800e2e9a004c00d0009001e003805d011e01d40048093070a0d7402b4093817a017498792b9001616e402e4009811e02f402e8009261e4ae400580051f660f5c0a780df0ae215f43ef4009817a0174049808f000a00fc03a80d901920b2c02e853b04b2002416d40d9817a0174049808f000a00fc16580d90a7a14ec004825305b612540a3812521ed0366047807501931b441c790608127023c03a80bd00ba05cc07682d10a7a09dc2d186d10852036418a901104590016002809301923fe2049c093187d0016002809320ed03467d983d7073102f605e82f8819b0c440bb40bf9d0a3ab40f78ec0817b001c620805d015f07fc07d407580ba02bc05e85b3017e01d40038ff9000a1ff4064c1ed000101d602e80bf00ea461a05fc1cd015e017400d80bd83c20ca418e8d72815f001c057805d017a0c8400d40bd815e017400d8329025a283a057c12d149204b4003805d14420c7400d40a39a76116a049c1ef069101d6003827e801b003403a8173189600bc04985a1061208d2050c2110c25024e03a80a0801b01d40498681001a0b240e7400d80ea1804033800d257205840f1857305e1024e03a860100ce003413392b90f4e024c131869b0366028c11a409380ea024c050c60103c5024e1648a2880eb085495c87fd085239ac21b80750c4a1884217809280eb08547358051014201d4177832e81271e9c04940a182ea05da049c103076101d6033830f001b40440068f8a80d716446a492fa80bf0924005854b029e121c12d822b02b5011602f812700be14dc87682110aa20844022805f0cba014403a8b4908d601aa03ac46500d71d94867853721da014438e92db15c2431202fc0450a6e43b43b282110cba0934028854f00024ac420b86150a6201d482f806b011a2cc459680a100bd01ae126821100a2153c022843d05f90116108824d008a0ae4126865d042214dc876804500021d949588051082e1c8c03589b514a2293432388210bb62534718406b849a1974108804500d64aba03ac00304920d0a035c00104221d9432e824d0a6e43b402292b100a2105c391846302422cb4032806b09ea1d94126818f223a17345858781227a1c0a035c24d165a105c043844100bf1c745994045842209d43af82de8057001c3b74001805641641d0800121b2017c03584850cf2112c587848b08220f0c03a8ff3128e06a45d48359085603e4022407580020cb486c406b805641641d0821100be000486c844b005641646b2809280bf00ac05740458b0a42fa010c1b7004100ae000803f21b1000600090c9005601140568f168057416409f800180023c5c02f80ab20b1000600081fb0002017c82c83df21a216bc03581bd034e426c819802b21b62e6442d816d174642d2015c02b000101ae285800080bf00040fa805f1e2e06e406e817080bf0344000806b043e017a035c1f52686092c25280be808b00040dc80dd004305c40fa40019fe60114010800100ea3c5c02581791d323a744c090d10302065c035903280eb06640c8817f01b5016607192a6800301d4000804520b202ac78b816b01c62a12000c0bd00ea41640228ff3041208a400b9033216a0da40558f1702d6038c48c905906d202ac78b85b700ba2e1c5d18059213600040648aad039243448c491d0819304841a38a38817b011403a90590042024c025816b0592009c071809708e248c2049c0ab1e2d01d603a8021008a07dc068824b094a1214028847b097901d610f8044801f03940074021808a3fcc86481c11e2e012c05e80cd015e03249bb81c30126093c7d690d1004216342d791d10f6e210c2eb83c3079e01d401690be815f04f486440939fe64ddc7d680210192093c74c8e9d0b26024c85f8597004e4a7c0c283c3015e4374346826b21b60a84931802281b741648688bbf206502f602281c11e2e426c0418ff31eba0a647d680bd02d501ae035909a808b01141d09058808b07dc02f8f17019208cc7b58ff31d2e3a6c0b8824f01de05e40d681c72136432481990d11c9e011410c858d0bea4e0458981f309e21bbc37b83cf0796053c8d687c3106a436c85f80030206036c15985a7001e1812064c1cd01ba121412b854f049a))) (q (q (ReplayFast.packedGroup 6 0x2240044037841205c41b781e90d12017c01b80390042120c1088063097a036c03e8ece807308241b781e9006e159c33e85b301da40e487080db043211e404c8f70806f11fc02880ed01b5004e0098691007a0f340098037268610b421180ab1c5a38bc0fd81250a460d9c02d403780264d0c348842b017900ce77b814720ad004e00980fd015200cc02280370b561a5c03582ff007224cc27c84010d86136c1dc810101aa4d8406183c70d521242035c0fd023207ea022c013007b073c0134013808a03f4124811b002600cc17f925f2402002a009c0fd0492046c01e8039110a22c4009403d81fa0e8c124811b119900ee02c806b01fa00ec08d8828807700ec035803d0492009a01ec5b3007a3c72035c03b0b66016416b86910d1219f416a8f1d207200048708041008a09240e8806b0b0e216c0b6815d217101ae1e180ed02360bfa022c17103ed00ee022803a80c7008409b8086808b0114343800100b21a4407e867b0eca014416b83c305fe07440b880631e323b7c78981b10bee11ac03540458042014402c82d7000614dc10891a30136036c03b82ff03a2096c0798093008a018c0458ece8127014405983a680ef000c04d805901fa2f2408986890cfa0004091807700ca069403ecf6907aa3d9203bcf15041a3b3a02cc0030d061a3c33b80590002008403b8eef1e323c4c2fb8e4f1d9e084404d40778d061a34022868f111e01440018077049206ec2f3800b01b6493403280210422069404d8f6707a23d9203bc2a700c5016634685b31e3a1a342d9868f007901561be805a8093080c78940278196009c02480ef00fa015403b80a323f2003202ac0270126012406580ef00fa015434880030d1a07d407c80b11e26029c76780590b7502c60568fef0332431a049c093042202da02ac055014302c40a04055819e1a2c09d80ab1e2a03d405582110142024c02a819482773bdc07a80450906018a07ac265001903be0b885670486033c6258089005e027405580ad09ba052482a801901ea028412f89d48197009c028800d010201fc0b88119014602f411f824104be07b205ecef720a602b482a847f0d16032c06d4027804e02f40408171049e3bdc05690550856414c06c91d701b617c4065c3d520ad02f601380490002032c110807d00f204840b980ff1df202f412b808f01de02ac78340cb825601e205ec23b029502de12f838103d9009e8f5804f017a032c0138191016d009e03b8027014600348eb824323d6013c05e8d3b019607d40be817b032204ea0bed057014a3da20bdc19d0316404a09dd0992092061c81140cb819601da098c09f1ed90126024813b0262033a0a3c3d520a504c609d820723d601dc02780bd02f6032e1fa83f7004e028c8fe800c817b009c0518092809302f409d82071a7601242b58018817b34ec09880bd110a10d401985a311ba024c249854d01fe0efa05ec0bd085e032c03e826501270a0c04940cb82620d3205ec13b026202f406d83fd0b32032c040824f028341540568ef6819702f406d83fd01960fec1db85ea819713ec065825f045a415209dc171040902f605e80b1816202ac789413182621a1c09d80b1015a34ec77b413b82621a1c3429055015634ec78941318d0e1a1409880b1014a3d9a098c13120a90496018810307cd048e78c90c107aa434a089ceef205a0f5481840fd87fa05f406d407180e2097414a40f187aa036a05dce5904e6037a036c06d01b502d61da80da812b157406d409189f6036a039c87d01b50086010803ba3f2036a010c0bb0042084407e81b28043008409183c300760844010865d08f601442a7807d00e648c409282fb077a18dc22a8405016a098419b823d011a055c0b1834501e2246c7198112807711ec028854f04220cdc11a40218276197423d80510a9e02ec04880950c9208e41088021028e00ec13181ac8077036c2e885d300ca00ec05ac46b04c100ee01d8f2d1e2602d40f8828702821ecc3fb832b0616079a0a3c0db048e06cc0bf814702ee01941ab8f20804308e406d8f23017611ec028802103c6091c0d981c300ca0e5479588a91e490086133823901b63c8c04880bb0cba11ec028854f042200840ed88810359008606d84f104c60194795821308d608940f280210319099e04a847b0ce64e32131c2350ea2067a11ccf2308f601441da84fb233200cc95040958a6e11ec04882112282147c791810f047247c404a40fd824205da010c35701f9001e003802084c3001c20b420b800e082a014c0070051088e003822284bf001c12f4071800e01c212ec0070645096e003834284b3001c19f41db800e076a112c0070449095e0038cce8363001c0d84213800e084a129c007093909460038baa849f001c26a424d800e16720c4c0070311091e00382468497001c2244245800e0a4a11ec007067108d600382fc841f001c1074233800e0cd2116c0070675021e00380868457001c4604221800e3d6a10dc007053907fe0038c9083e7001c8da41ed800e2eda0b8c00702e107a6003824a83cb001c59741e3800e366a0f0c0071b2d07660038a5083a7001c59841cd800e36820e4c00714a5071e0038da48387001c6d341c1800e36c20dec0071b7506e60038aac836b001c52741b3800e29620d6c00714b506a60038a54833f001c52e419b800e354a0cbc0071471) (ReplayFast.packedGroup 6 0x8ec00e800700ce0ca40354093800600d2045c27700d500d601a81e90d120144348800d01a200d40f48051001a046401e868f0d220c64318808b01260f5475a8398812738ec1cc408b9d720e6201ac0af0069022626b8dd0810f041c08f40638d3a018c004407d8d36007203cc6d3007101de4df8127035101ce28f8101018101ae16f806a8007000c00e406f83b204840e9406b835a04840ab403180620072010c021003901a63e7803880c716942a24023812214dc108805901e615645b0836d004500de26784db006d018638c805a80bf1a7400e405d8cfe01440044045940600e2020c697003900e601c805d00820114108812102c1016629b876500b10176096804480b300c4039403982560112016c02d0071015e028801c808b065c022801d032e153c1088051136628f452385631491012610a801c808b04bc020c1930256290a00ec01d04220fb200ec06b003900d628c803480032b140004005801a001201fc4e702cd00ee1e1848a80730f0c1d4403787f2036a019c06f01b500c624180da805f11f406d402b824e00a609082348013003400440258006046c2438158804700843b28dfc803f04840ec401b8a9e08d407981a08033003409f81930352150409e400d8032003410d874f25be32bc0114019801a031c0de400d801a1d74126400d801a031c01181c0801b003400c822702e9006600c874f0436128c02b841501ce04d40c180290036083c00f85b30e4e009481d902906c20b8c0a140298036083c10d80570e9e49ec0ff813502aa0094174401b818e00343a7821b026a015c93d801f0036128c034805c804b0f9409e400d8222003200dc01b02ad008e063805700ce16cc18f81930eba066a00dc01b02ed007e08282590435006e3ae81748033031c0e0400b80ae002a009d1ad01f600460f9800f80b6086c002400b831e0012003c02301b2002c00c8031120203f401485a909fe007c208847d01b6001c009934b0049001e01880190016240400381710346008c0f48209003600040078029002216a40bc811300c20f5463386f72185008e00c800b0062240407e8171034605e400380230076120c783909501e24262014cba50015004e00d8001002600640058031120205c40d18179000e3c4478c8f071e2a3c6c76b858f07a61bdc21893190ba9009600d8001002600640058031120205c40d18179000e3c4478c8f071dde3c5478d8f010716163c1e985f702661bdc075401f8112002a00dc0190062002c4808038802700fc00c400fa132425421290228017006401f80310032003c07e800b006e006c009821f03d1002e00c821d2572002c0f4401b803200c400780fd006e007c009815f0032004c0f4801b0446004c01880fd0942006c2aa82110aae01e403280db08fa0ffc13784d90a42040c3a682328037006c29b807900ca0252009c019006203f4001803300260eec2a385370906037c02f80da803f00c400780fd003200dc0b881791dde3c547678d6d0f7e210c00f80030066002e0058639029d007e76f80311e2200942cb8f190032003c07e817102f20a4478a80292286007c78d86a9228e00ac0fc80010bee161c0b48cb4805710b408740299e1e0e3c08a801d9fb605ca007c031003205c40bc81c5035e00747888edf1e323c1c77780250b2e00ec0f4821f1d9e0a4414c829b05023b5c78d8f01005e166c8c787850216003a00ec01902e206bc0bc803100b207a410f813103d2087c00e809f1e8900760b88179038a06bc0f48209043e00a40158001008238043dd87af25fa027c7208e431eae007414d8281005e3dbc7aa8c4b021a1e142118c3c8083027c7a6401d803a3d947a68f571e7e165c70082991c5100e6019815f01f900ce01880190d121a0c07e402382f2068c0db81bb0026008a018c0190712046c0f4842b043e0124014c0ad013e3d9a011c03b04a9006600c8029086a0d34050801900520af421a80228053028400c842f005600a401980db0046057c00c402b885e1a041a640238d0a120c01c40198082006401580310046138c022803301b60284044847d04a6006a022c1390141010600c802b0062008c27180a1027200a2018ce77015606aa015c0191cf6010c3c480288047006401880a102724d0c208853d0732018c104810309760d9c011836b0b3e08bc2ef820b00563eba011c029069d006604e80ab0032033c0b791970559006605081390046036c019809d2026010400c8e5904e6000403b802f0216043406784bb06b20d9c022905f0d1600aa03bc0db00ca3f2c7c78077051a0a94820914f051d01de7c78fcb003a000497e87ad0f6605b43cb80d301723e44820859b0d52045c82d8e01042e346a011c09d2026010400c80011f960074050813920a60f0c03b8c4b005e4a547c78b1f1312415c0438023051e01f497e87b50f1a347a03ec59b1f960a3403e408780023f2c2c8801d10161ed45eb8145051e0a342cd807da296410203bc0a108fe11f406c405f9c5a3a341ea8e92808b416c82885f7021100a612080fd008a02ac7168e2f00be10b4217809d0062018c0818029042205cc035c12100f100a600d802904a2063a031c125008d017e1a69343013901160228051004208442b38097019d01162d980fd015638b47178f1d00261a1404e803118960e6411480ce807b11fc06d40398b66)) (q (ReplayFast.packedGroup 6 0x6ca000c0010106001c004800b0daa003c0d68a7905d60382007c001000e1b5400484ed001e14ec041800d001614ac0a881b508da33949ac884705ae0914400838f01d2469c05084b0801f000400387370006016c0418009001601ec36584ef001e211c424880110ae08041868013036a06b40e481b308da21340ea401384020ebc546803f153d003e000800309de002403d800b0aa611b40074011825e06b2003c0010022067c0d68009036a11b4294800d0016020c0d984ed0d76154c42388010a0e469c00b8006802304bc004c009232e0032004c003152a000c5498a2f0dae0abc0d4800d071e00244698741150d00260018a93145e1b5c15781a9001a002c004853b150e4a4444480b300210026004800c802338cc3968a96801f04bc0da400d800601dc09781290299000e000800b0a9e0844001800d001e08d407281a100b201ac23290cf002601cc18d8011153d004e000800d0016000c108854f001e08d407281a100b211940358021013606947bc4011801608442a7800f138a023403a400f800208442a7800b00560844095817709ea003c0068211012213dc008400f8a6e000c2ad400d8002000c10880210a9e002c006800f03a62d24054802316c211ac032806b111e3ccc5ab802d0dfd003e090800d80020844010854f001626ec0098a6e80070844010854f00160034001800f1376004e0468a82800700040068003042200840938b48801b000400182110ad2003400180a90062084400789c3138e01ac4e2845f0665003e0958002801b049c001c00104220984108802100de0844018800d0c8e3c9c0ad91e50c6e101c108814d09e6004427b817700060194042800b02ae14c43e98393095e32cc06286af01060624281816b22f206e2006c0010422153c0058029001a208c4098031076608440a681530a2601ac38e8162801b208c409885700620ecc108800b001a053427980650a260f6c0b1839309ee32cc3578177049649b2006c0010e6e084400581210035001e03c8051000d002e005800f001a084400984df1385004e095800b801e002c3a7800d0a6e0254108814d09e61c74008c00103ca058c296839501ee08ac24f400f82420004005874f001a14dc04a8127036a191c41085db035a06cc395871d0391002e005800d0042007c093800b801a084401081d316be1d7c5ae400582ea000400681e1011a050a000c081000a000401240058002001402b801100761464049800b00fa02b402d400b8022024c005851900e200ec007853d00ae0034030804d1d0a10a404440118002001402b804100be0d7c029805a801f022c05880050002003c06b80fc801f090402b80130352003c0908174801f003c00880010162001401b811c801f00441208057047e004c0f6806d006608dc0c2800f012e00748cb87430032020a009c07f00260054007804b012e00742da849901fe14f42a68046803b16d424c854d0a7a0e3c0eb80b7000a000421483590081005611f800100ae001403f8015003a009c0318d5e804f022c1908026802b0044120806d06f2005424c853d005e15340238062805f04a4096814c8027090411b812d03010046009846f00220294000808b01ae3d9a009c001001e0044120823f00ae07b40e68465014a3d9c00981eb034e3d1a009c24100ae08dc0c28001001a3de47b381ef1eee01841184011809601fc9bf400f8a7a02c400084090172027c24b807f001e15241f4809901bd003e00080dd016a0272004c0ff071e043a002c08100ae003c29e8009000202c421c8509081600140e28170800b02ec00280a3006a004402d86e7011d003e0048049005e142401c40098012000429e8013001e020405884390816028a009c0130002011401e8043009e028c04040458026029c01c4043800206fc01e4013800602bc0404009810214f402e8057000202c4004800f00ce10e4205804300b6004c02286e1121a02aa01ac00f006a0154009400980ae010c004405d80020094040403980ba0122000c0010101001e003803880c7021c01c401d80c6007202ec05d0039008e011801c80b3016400e40b98c9e0072012c0250039006e00d801c8023004401c40198616006205bcc3d007102ce06480388163046400e400980120072057c30b03bd011e1858046815b0f1401c40ab84f20072054c0f30039029e18581fc81470c2c8d640a184e200e204fc45100390276282801c81334a2400e409386161082044c3b1007101ce00e8cf90071005e00b803880e3188400e406b8eca0072033c67300390186336801c80a7195400e40518ca60072027c64b00390136328801c807b1a6400e403b8c4a007201ac5e3003900be341801c801f19fc00e400b820600e2003d10f23de014c04c4001800201c4003805700fe024c2178423085a00d419891ad09120f9c2be8e5904e600145ce804708ee009c1bc80730c7201b4166803a8003015c0818001001600d40f98103000200342178093001e374402d80be801f0034217809300b60332005c4d301110006049842f00fe001c005801d0e32072c006844d0576019c0308001069607bc85080e321c5002e003810300fe024c2178423085a39641398dd1187a1c64005800f0e32024c01a81dd00a211cc4c9937f009e012c02682310cc6470c17a810502c9002e049803d005e002a003c07f006a) (q (ReplayFast.packedGroup 2 0x70400592390bb6222c002813d25e2050a002c00b000e000c004800d038e0704000826d00d2001c0018004801b0034003800300120004090838f02e9003629d8007000600244fd8004801304b400040078256000600084cf220e0032000c0090106000400386bb0021001e0038008800300240008007825e) (ReplayFast.packedGroup 0 0x20c00080070006002400681c709d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31393 : (runProg 6 (evenMask 217) (s31393,get4 s31393 0) p31393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h76 h78 h85 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u21 := (R u85 Z1042 85)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,Z7473,(R u1 Z3 1)⟩,⟨(R u70 Z1133 70),(R Z4971 u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R Z5427 u56 56),Z1888,Z1888⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z5854 u124 124),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3835,(R Z7700 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1309,(R (R Z5038 u56 56) u76 76),Z1309,Z1309⟩,⟨Z2089,Z5527,Z2089,Z2089⟩,⟨Z2878,Z6480,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4300 u56 56),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,(R (R Z5243 u56 56) u90 90),Z1444,Z1444⟩,⟨(R u45 Z2300 45),(R (R Z5652 u90 90) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3075,(R Z6830 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z993,Z4656,Z993,Z993⟩,⟨(R (R Z1673 u94 94) u95 95),Z5313,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2518 113),(R Z5752 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,Z7191,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7520,(R u1 Z43 1)⟩,⟨(R u85 Z1178 85),(R (R (R Z4989 u76 76) u90 90) u126 126),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1969 u6 6),Z5447,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2763,(R (R Z5870 u56 56) u124 124),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z359 8),Z3876,(R Z7740 u94 94),(R u8 Z359 8)⟩,⟨Z1325,(R (R Z5055 u76 76) u124 124),Z1325,Z1325⟩,⟨Z2177,(R Z5579 u126 126),Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R Z6592 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4400,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1528,Z5262,Z1528,Z1528⟩,⟨(R u109 Z2327 109),Z5681,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3160,(R Z6857 u95 95),Z3160,Z3160⟩⟩,⟨⟨Z1014,(R Z4720 u56 56),Z1014,Z1014⟩,⟨Z1771,(R (R Z5348 u56 56) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z5769,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3437,(R Z7248 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7634 u94 94),(R u1 Z91 1)⟩,⟨(R u8 Z1215 8),(R Z5006 u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2018,Z5466,Z2018,Z2018⟩,⟨(R Z2810 u56 56),(R Z6134 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4080 u76 76),(R Z7779 u94 94),(R u65 Z449 65)⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨(R u43 Z2223 43),(R Z5602 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2968,Z6700,Z2968,Z2968⟩⟩,⟨⟨Z905,Z4496,Z905,Z905⟩,⟨Z1581,Z5280,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5701,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,Z7051,Z3237,Z3237⟩⟩,⟨⟨Z1031,(R (R Z4933 u56 56) u76 76),Z1031,Z1031⟩,⟨Z1833,Z5382,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z5791,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,Z7405,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3797,(R Z7660 u95 95),(R u8 Z148 8)⟩,⟨Z1254,(R Z5022 u76 76),Z1254,Z1254⟩,⟨Z2051,(R Z5495 u56 56),Z2051,Z2051⟩,⟨Z2833,(R Z6316 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z531 43),Z4212,(R Z7795 u94 94),(R u43 Z531 43)⟩,⟨Z1420,Z5226,Z1420,Z1420⟩,⟨Z2242,(R (R Z5630 u90 90) u126 126),Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R Z6785 u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z967,(R Z4576 u56 56),Z967,Z967⟩,⟨Z1629,Z5297,Z1629,Z1629⟩,⟨(R Z2486 u80 80),Z5726,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3280,Z7136,Z3280,Z3280⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),(R (R Z4953 u76 76) u90 90),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1866,Z5411,Z1866,Z1866⟩,⟨Z2666,Z5823,Z2666,Z2666⟩,⟨Z3572,Z7443,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7479,(R u1 Z18 1)⟩,⟨Z1148,(R (R Z4975 u56 56) u76 76),Z1148,Z1148⟩,⟨(R u109 Z1918 109),(R Z5431 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z5858 u56 56) u126 126),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3858,(R Z7710 u95 95),(R u8 Z309 8)⟩,⟨Z1313,(R (R Z5043 u56 56) u76 76),Z1313,Z1313⟩,⟨(R Z2099 u72 72),Z5544,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2882,(R Z6534 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z663 109),Z4336,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5247,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5659 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R Z6840 u95 95),Z3105,Z3105⟩⟩,⟨⟨Z997,Z4672,Z997,Z997⟩,⟨(R (R Z1677 u80 80) u94 94),Z5322,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2524 49),Z5756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7200,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7527,(R u65 Z63 65)⟩,⟨(R u85 Z1186 85),(R Z4994 u76 76),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u70 Z1979 70),(R Z5452 u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2776,Z5984,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z363 8),Z3881,Z7753,(R u8 Z363 8)⟩,⟨Z1330,(R Z5195 u90 90),Z1330,Z1330⟩,⟨Z2200,(R (R Z5584 u124 124) u126 126),Z2200,Z2200⟩,⟨(R u113 Z2928 113),(R Z6598 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4416 u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1537,(R Z5266 u126 126),Z1537,Z1537⟩,⟨(R u45 Z2331 45),Z5686,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3176,Z6868,Z3176,Z3176⟩⟩,⟨⟨Z1019,(R Z4921 u76 76),Z1019,Z1019⟩,⟨Z1779,Z5353,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z5777 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R Z7259 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7643 u94 94),(R u1 Z104 1)⟩,⟨Z1231,(R (R Z5010 u76 76) u126 126),Z1231,Z1231⟩,⟨Z2025,(R Z5470 u124 124),Z2025,Z2025⟩,⟨Z2816,Z6165,Z2816,Z2816⟩⟩,⟨⟨Z475,(R Z4096 u76 76),(R Z7783 u94 94),Z475⟩,⟨Z1395,Z5212,Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R Z5611 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6733,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z922,Z4516,Z922,Z922⟩,⟨Z1585,Z5285,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5705 u124 124) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3261 u95 95),Z7080,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z1035,(R Z4937 u76 76),Z1035,Z1035⟩,⟨Z1841,Z5392,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z5798 u56 56),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3546,Z7424,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3811,Z7671,Z161⟩,⟨Z1276,(R (R Z5026 u76 76) u124 124),Z1276,Z1276⟩,⟨Z2060,(R Z5500 u124 124),Z2060,Z2060⟩,⟨Z2839,Z6346,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z557 107),Z4228,(R Z7802 u95 95),(R u107 Z557 107)⟩,⟨Z1425,(R Z5231 u56 56),Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R (R Z5640 u90 90) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),Z6789,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z979,Z4596,Z979,Z979⟩,⟨(R u16 Z1633 16),(R Z5301 u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2495 49),(R Z5740 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3300,(R Z7140 u94 94),Z3300,Z3300⟩⟩,⟨⟨Z1095,(R Z4957 u76 76),Z1095,Z1095⟩,⟨Z1876,(R (R Z5415 u124 124) u126 126),Z1876,Z1876⟩,⟨(R Z2675 u124 124),(R Z5830 u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3579,Z7451,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,Z7488,(R u65 Z25 65)⟩,⟨Z1156,(R (R Z4981 u76 76) u90 90),Z1156,Z1156⟩,⟨Z1943,(R Z5437 u90 90),Z1943,Z1943⟩,⟨Z2744,(R Z5862 u126 126),Z2744,Z2744⟩⟩,⟨⟨Z345,Z3862,Z7732,Z345⟩,⟨Z1317,(R (R Z5047 u56 56) u76 76),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5549 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2886,(R Z6580 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z724,Z4352,Z724,Z724⟩,⟨(R Z1492 u21 21),Z5253,(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨(R u109 Z2317 109),Z5667,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),(R Z6849 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1001,(R Z4688 u126 126),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5326,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z5760,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,(R Z7230 u95 95),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3715,(R Z7534 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1199 u95 95),(R (R Z4998 u56 56) u76 76),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1986,Z5458,Z1986,Z1986⟩,⟨(R Z2784 u126 126),Z6006,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3885,(R (R Z7770 u94 94) u95 95),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1365,Z5200,Z1365,Z1365⟩,⟨Z2204,(R Z5588 u90 90),Z2204,Z2204⟩,⟨Z2947,Z6638,Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4452 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,Z5270,Z1573,Z1573⟩,⟨(R u45 Z2337 45),Z5693,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3182,Z6872,Z3182,Z3182⟩⟩,⟨⟨Z1023,(R Z4925 u76 76),Z1023,Z1023⟩,⟨Z1784,Z5374,Z1784,Z1784⟩,⟨(R u49 Z2577 49),(R Z5781 u126 126),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7264 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7652 u94 94) u95 95),(R u65 Z118 65)⟩,⟨Z1238,(R Z5014 u76 76),Z1238,Z1238⟩,⟨Z2038,Z5480,Z2038,Z2038⟩,⟨Z2820,Z6227,Z2820,Z2820⟩⟩,⟨⟨(R Z484 u14 14),(R Z4104 u76 76),(R Z7787 u94 94),(R Z484 u14 14)⟩,⟨(R Z1409 u95 95),Z5216,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2232 107),(R (R Z5615 u90 90) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6742,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z4540 u56 56),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1589,(R Z5289 u124 124),Z1589,Z1589⟩,⟨(R u16 Z2455 16),(R Z5713 u56 56),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3265,(R Z7110 u95 95),Z3265,Z3265⟩⟩,⟨⟨Z1039,(R Z4943 u76 76),Z1039,Z1039⟩,⟨Z1850,(R Z5399 u56 56),Z1850,Z1850⟩,⟨Z2642,Z5806,Z2642,Z2642⟩,⟨Z3555,Z7429,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3818,Z7680,(R (R Z188 u72 72) u76 76)⟩,⟨Z1293,(R Z5030 u76 76),Z1293,Z1293⟩,⟨Z2076,(R (R Z5504 u56 56) u126 126),Z2076,Z2076⟩,⟨Z2870,(R Z6368 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z568,(R Z4244 u124 124),(R Z7817 u95 95),Z568⟩,⟨Z1429,(R Z5235 u90 90),Z1429,Z1429⟩,⟨(R u43 Z2250 43),(R (R Z5644 u90 90) u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3063,Z6800,Z3063,Z3063⟩⟩,⟨⟨(R Z984 u81 81),Z4624,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u16 Z1639 16),(R Z5305 u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2507 113),(R Z5744 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7144 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1113,(R Z4961 u76 76),Z1113,Z1113⟩,⟨Z1880,Z5419,Z1880,Z1880⟩,⟨(R Z2679 u124 124),(R (R Z5835 u124 124) u126 126),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3591,(R Z7456 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3672,Z7506,Z35⟩,⟨Z1167,(R (R Z4985 u76 76) u90 90),Z1167,Z1167⟩,⟨Z1964,(R (R Z5441 u90 90) u126 126),Z1964,Z1964⟩,⟨(R Z2756 u56 56),(R (R Z5866 u124 124) u126 126),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3868,(R Z7736 u94 94),(R (R Z349 u69 69) u72 72)⟩,⟨Z1321,(R (R (R Z5051 u56 56) u76 76) u124 124),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5571,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2890,(R Z6586 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4384,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1521,Z5257,Z1521,Z1521⟩,⟨(R u109 Z2323 109),(R Z5676 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3147 109),(R Z6853 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1005,(R Z4704 u126 126),Z1005,Z1005⟩,⟨Z1755,(R Z5338 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z5764 u56 56),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3418,Z7238,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R Z7538 u94 94),(R u65 Z71 65)⟩,⟨Z1206,(R Z5002 u76 76),Z1206,Z1206⟩,⟨Z1990,(R Z5462 u126 126),Z1990,Z1990⟩,⟨Z2801,Z6023,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),(R Z4064 u76 76),(R (R Z7775 u94 94) u95 95),(R u1 Z414 1)⟩,⟨Z1378,(R Z5204 u56 56),Z1378,Z1378⟩,⟨(R u43 Z2212 43),(R (R Z5595 u90 90) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,Z6688,Z2958,Z2958⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨Z1577,(R Z5274 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2360 109),Z5697,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3220,Z6879,Z3220,Z3220⟩⟩,⟨⟨Z1027,(R Z4929 u76 76),Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R Z5378 u56 56),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2590 49),(R Z5785 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,Z7292,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7656 u94 94),(R u65 Z128 65)⟩,⟨(R Z1248 u72 72),(R (R Z5018 u76 76) u124 124),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2047,Z5488,Z2047,Z2047⟩,⟨Z2827,Z6304,Z2827,Z2827⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4112 u76 76) u124 124),(R Z7791 u94 94),(R (R Z509 u76 76) u90 90)⟩,⟨Z1414,(R Z5220 u126 126),Z1414,Z1414⟩,⟨(R u107 Z2238 107),(R Z5624 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),Z6758,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z958,Z4560,Z958,Z958⟩,⟨Z1593,Z5293,Z1593,Z1593⟩,⟨Z2482,(R Z5721 u56 56),Z2482,Z2482⟩,⟨Z3271,(R Z7129 u95 95),Z3271,Z3271⟩⟩,⟨⟨(R u85 Z1072 85),(R (R Z4949 u76 76) u124 124),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1858,Z5407,Z1858,Z1858⟩,⟨(R Z2653 u56 56),(R Z5813 u56 56),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3564,Z7433,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3823,Z7687,(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5034 u76 76) u126 126),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2081,(R Z5508 u126 126),Z2081,Z2081⟩,⟨Z2874,(R Z6459 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z579,Z4280,Z7842,Z579⟩,⟨Z1433,(R Z5239 u90 90),Z1433,Z1433⟩,⟨(R u107 Z2270 107),(R (R (R Z5648 u56 56) u90 90) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3069,Z6823,Z3069,Z3069⟩⟩,⟨⟨Z989,(R Z4640 u124 124),Z989,Z989⟩,⟨(R u16 Z1644 16),(R Z5309 u56 56),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),(R (R Z5748 u56 56) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩,⟨⟨(R u85 Z1125 85),(R Z4965 u76 76),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1884,Z5423,Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R Z5849 u56 56),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3599,(R Z7460 u94 94),Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7474,(R u1 Z5 1)⟩,⟨Z1134,(R Z4972 u76 76),Z1134,Z1134⟩,⟨Z1889,(R Z5428 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R Z5855 u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),Z3847,(R Z7701 u94 94),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨Z1310,(R (R Z5039 u76 76) u124 124),Z1310,Z1310⟩,⟨Z2092,Z5537,Z2092,Z2092⟩,⟨Z2879,Z6490,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4304 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5244 u90 90) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),Z5653,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3076,Z6833,Z3076,Z3076⟩⟩,⟨⟨Z994,(R Z4660 u56 56),Z994,Z994⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R Z5314 u90 90),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5753,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3326,Z7192,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R Z7522 u94 94),(R u1 Z44 1)⟩,⟨Z1180,(R (R Z4990 u76 76) u90 90),Z1180,Z1180⟩,⟨(R u70 Z1973 70),Z5448,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2764,(R (R Z5871 u56 56) u126 126),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z360 8),Z3877,(R Z7742 u95 95),(R u8 Z360 8)⟩,⟨Z1326,(R (R Z5056 u76 76) u126 126),Z1326,Z1326⟩,⟨Z2178,Z5580,Z2178,Z2178⟩,⟨Z2916,(R Z6594 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z783 16),Z4404,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1530,Z5263,Z1530,Z1530⟩,⟨(R u109 Z2328 109),Z5682,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3169,(R Z6861 u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1016,(R (R Z4724 u124 124) u126 126),Z1016,Z1016⟩,⟨Z1772,(R (R Z5349 u90 90) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z5770 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3439,Z7255,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7639,(R u1 Z92 1)⟩,⟨(R u8 Z1218 8),(R Z5007 u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2020,Z5467,Z2020,Z2020⟩,⟨(R Z2811 u56 56),(R Z6136 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z455,(R Z4084 u76 76),(R Z7780 u94 94),Z455⟩,⟨Z1389,(R Z5209 u90 90),Z1389,Z1389⟩,⟨(R u43 Z2224 43),(R Z5603 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2970,Z6709,Z2970,Z2970⟩⟩,⟨⟨Z906,(R Z4500 u56 56),Z906,Z906⟩,⟨Z1582,(R Z5281 u56 56),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5702 u56 56) u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3238,Z7072,Z3238,Z3238⟩⟩,⟨⟨Z1032,(R (R Z4934 u76 76) u124 124),Z1032,Z1032⟩,⟨Z1837,(R Z5386 u56 56),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z5792 u56 56),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,Z7406,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3799,(R Z7662 u95 95),(R u8 Z158 8)⟩,⟨Z1255,(R Z5023 u76 76),Z1255,Z1255⟩,⟨(R u8 Z2053 8),(R Z5496 u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2834,Z6332,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z551 107),Z4216,(R Z7796 u94 94),(R u107 Z551 107)⟩,⟨Z1422,Z5227,Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R (R Z5635 u90 90) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),Z6786,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z968,(R Z4580 u124 124),Z968,Z968⟩,⟨Z1630,Z5298,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z5727,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3283,(R (R Z7137 u94 94) u95 95),Z3283,Z3283⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4954 u76 76),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1870,(R (R Z5412 u56 56) u124 124),Z1870,Z1870⟩,⟨Z2667,(R Z5825 u124 124),Z2667,Z2667⟩,⟨Z3574,(R Z7444 u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z7482,(R u65 Z19 65)⟩,⟨Z1153,(R (R Z4976 u76 76) u124 124),Z1153,Z1153⟩,⟨(R u109 Z1924 109),(R Z5433 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z5859 u56 56),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3859,Z7716,(R u8 Z310 8)⟩,⟨Z1314,(R (R Z5044 u76 76) u124 124),Z1314,Z1314⟩,⟨(R Z2100 u72 72),Z5546,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2883,(R (R Z6570 u94 94) u95 95),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4340,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1466,Z5248,Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R Z5660 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),Z6842,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z998,Z4676,Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5323 u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5757 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,Z7201,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R (R Z7531 u94 94) u95 95),(R u65 Z64 65)⟩,⟨(R u85 Z1187 85),(R Z4995 u76 76),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u70 Z1982 70),Z5453,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2781 u126 126),(R Z5993 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3882,Z7765,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1333,Z5197,Z1333,Z1333⟩,⟨Z2201,(R Z5585 u124 124),Z2201,Z2201⟩,⟨(R u113 Z2934 113),(R Z6599 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4420,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1540 u14 14),Z5267,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2332 45),(R Z5690 u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3179,Z6869,Z3179,Z3179⟩⟩,⟨⟨Z1020,(R Z4922 u76 76),Z1020,Z1020⟩,⟨Z1780,(R Z5360 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z5778,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R Z7260 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7644 u95 95),(R u65 Z115 65)⟩,⟨Z1232,(R Z5011 u76 76),Z1232,Z1232⟩,⟨Z2032,(R Z5471 u126 126),Z2032,Z2032⟩,⟨Z2817,Z6166,Z2817,Z2817⟩⟩,⟨⟨Z479,(R Z4100 u76 76),(R Z7784 u94 94),Z479⟩,⟨Z1400,Z5213,Z1400,Z1400⟩,⟨(R u107 Z2228 107),(R Z5612 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6734,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z4528,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1586,Z5286,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5706 u124 124),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3262 u95 95),Z7081,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z1036,(R (R Z4939 u76 76) u90 90),Z1036,Z1036⟩,⟨Z1843,(R Z5393 u56 56),Z1843,Z1843⟩,⟨Z2626,Z5801,Z2626,Z2626⟩,⟨Z3547,(R Z7425 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z165,Z3813,Z7673,Z165⟩,⟨Z1278,(R (R Z5027 u76 76) u126 126),Z1278,Z1278⟩,⟨(R u8 Z2062 8),(R Z5501 u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2867,Z6348,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z4232,(R Z7803 u95 95),(R u107 Z558 107)⟩,⟨Z1426,(R Z5232 u124 124),Z1426,Z1426⟩,⟨(R u43 Z2247 43),(R (R Z5641 u90 90) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3047 u124 124),Z6792,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z980,Z4604,Z980,Z980⟩,⟨Z1634,Z5302,Z1634,Z1634⟩,⟨(R u49 Z2499 49),(R Z5741 u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3310,(R Z7141 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z1106,(R Z4958 u76 76),Z1106,Z1106⟩,⟨Z1877,(R Z5416 u124 124),Z1877,Z1877⟩,⟨(R Z2676 u124 124),Z5831,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3582,(R (R Z7453 u94 94) u95 95),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7503 u94 94),(R u65 Z27 65)⟩,⟨Z1157,(R (R Z4982 u76 76) u90 90),Z1157,Z1157⟩,⟨Z1949,(R Z5438 u90 90),Z1949,Z1949⟩,⟨Z2751,(R (R Z5863 u56 56) u124 124),Z2751,Z2751⟩⟩,⟨⟨Z346,Z3863,(R (R Z7733 u94 94) u95 95),Z346⟩,⟨Z1318,(R (R Z5048 u76 76) u124 124),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5561,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2887,(R Z6582 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z730 16),(R Z4356 u56 56),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u85 Z1509 85),(R Z5254 u56 56),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u109 Z2319 109),(R Z5668 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R Z6850 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1002,Z4692,Z1002,Z1002⟩,⟨Z1731,Z5332,Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z5761,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3399,Z7234,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R Z7535 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1201,(R (R Z4999 u76 76) u124 124),Z1201,Z1201⟩,⟨(R u70 Z1987 70),Z5459,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2785 u126 126),Z6008,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3886,(R (R Z7771 u94 94) u95 95),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1368,Z5201,Z1368,Z1368⟩,⟨Z2205,(R Z5592 u90 90),Z2205,Z2205⟩,⟨Z2952,Z6650,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4456 u56 56) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z5271,Z1574,Z1574⟩,⟨(R u109 Z2356 109),(R Z5694 u56 56),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,Z6873,Z3183,Z3183⟩⟩,⟨⟨Z1024,(R Z4926 u76 76),Z1024,Z1024⟩,⟨(R u43 Z1789 43),Z5375,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),Z5782,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7265 u95 95),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7653 u94 94),(R u65 Z125 65)⟩,⟨Z1240,(R Z5015 u76 76),Z1240,Z1240⟩,⟨Z2043,(R Z5484 u56 56),Z2043,Z2043⟩,⟨Z2821,Z6230,Z2821,Z2821⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4108 u56 56) u76 76),(R Z7788 u94 94),(R Z485 u14 14)⟩,⟨(R Z1411 u95 95),Z5217,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2233 107),(R (R Z5621 u56 56) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,Z6743,Z2999,Z2999⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z4544 u124 124),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1590,(R Z5290 u126 126),Z1590,Z1590⟩,⟨Z2456,(R Z5714 u124 124),Z2456,Z2456⟩,⟨Z3267,Z7116,Z3267,Z3267⟩⟩,⟨⟨Z1040,(R Z4944 u76 76),Z1040,Z1040⟩,⟨Z1851,(R Z5400 u124 124),Z1851,Z1851⟩,⟨Z2648,(R Z5807 u56 56),Z2648,Z2648⟩,⟨Z3557,Z7430,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3820,Z7682,(R (R Z189 u72 72) u76 76)⟩,⟨Z1296,(R Z5031 u76 76),Z1296,Z1296⟩,⟨Z2077,(R Z5505 u56 56),Z2077,Z2077⟩,⟨Z2871,Z6384,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z571 16),(R Z4248 u126 126),Z7822,(R u16 Z571 16)⟩,⟨Z1430,(R Z5236 u90 90),Z1430,Z1430⟩,⟨(R u43 Z2251 43),(R (R Z5645 u90 90) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3064,Z6801,Z3064,Z3064⟩⟩,⟨⟨(R Z985 u81 81),Z4628,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u16 Z1641 16),Z5306,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2508 113),(R Z5745 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3314 u126 126),(R Z7150 u95 95),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R (R Z1119 u6 6) u21 21),(R (R Z4962 u56 56) u76 76),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1881,Z5420,Z1881,Z1881⟩,⟨(R Z2680 u124 124),(R Z5837 u126 126),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3593,(R Z7457 u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3675,Z7507,(R u1 Z37 1)⟩,⟨Z1168,(R (R Z4986 u76 76) u90 90),Z1168,Z1168⟩,⟨(R Z1965 u6 6),Z5443,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2757 u56 56),(R Z5867 u124 124),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3873,(R Z7737 u94 94),(R (R Z350 u69 69) u72 72)⟩,⟨Z1322,(R (R (R Z5052 u56 56) u76 76) u126 126),Z1322,Z1322⟩,⟨Z2155,Z5572,Z2155,Z2155⟩,⟨Z2891,(R Z6587 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4388,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1523,Z5258,Z1523,Z1523⟩,⟨(R u109 Z2324 109),(R Z5677 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3150 109),(R Z6854 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1006,Z4708,Z1006,Z1006⟩,⟨Z1756,(R Z5342 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z5765 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R Z7239 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7542 u95 95),Z88⟩,⟨(R u8 Z1207 8),(R Z5003 u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1996,Z5463,Z1996,Z1996⟩,⟨Z2807,Z6028,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z434 65),(R Z4068 u76 76),(R Z7776 u94 94),(R u65 Z434 65)⟩,⟨Z1381,(R Z5205 u124 124),Z1381,Z1381⟩,⟨(R u43 Z2213 43),(R (R Z5596 u90 90) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,Z6694,Z2959,Z2959⟩⟩,⟨⟨Z895,Z4484,Z895,Z895⟩,⟨Z1578,(R Z5275 u126 126),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5698 u56 56),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3232,Z6880,Z3232,Z3232⟩⟩,⟨⟨Z1028,(R Z4930 u76 76),Z1028,Z1028⟩,⟨(R u107 Z1827 107),(R Z5379 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R (R Z5786 u124 124) u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,Z7399,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7657 u94 94),(R u65 Z130 65)⟩,⟨(R Z1250 u72 72),(R (R Z5019 u76 76) u126 126),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2048,(R Z5491 u124 124),Z2048,Z2048⟩,⟨Z2828,(R Z6313 u94 94),Z2828,Z2828⟩⟩,⟨⟨Z512,(R (R Z4116 u76 76) u126 126),(R Z7792 u94 94),Z512⟩,⟨Z1416,Z5221,Z1416,Z1416⟩,⟨(R u107 Z2239 107),(R Z5626 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3015 43),Z6779,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z959,Z4564,Z959,Z959⟩,⟨Z1625,(R Z5294 u56 56),Z1625,Z1625⟩,⟨(R Z2483 u80 80),(R Z5722 u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3274,Z7131,Z3274,Z3274⟩⟩,⟨⟨(R u85 Z1077 85),(R (R Z4950 u76 76) u126 126),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1859,(R Z5408 u56 56),Z1859,Z1859⟩,⟨(R Z2654 u56 56),(R (R Z5814 u124 124) u126 126),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3566,Z7434,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3825,(R Z7688 u94 94),(R u1 Z207 1)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5035 u76 76),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2083,(R Z5516 u90 90),Z2083,Z2083⟩,⟨Z2875,(R Z6460 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z589,Z4284,Z7848,Z589⟩,⟨Z1434,(R Z5240 u90 90),Z1434,Z1434⟩,⟨(R u107 Z2273 107),(R (R Z5649 u56 56) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3070,Z6824,Z3070,Z3070⟩⟩,⟨⟨Z990,(R Z4644 u126 126),Z990,Z990⟩,⟨(R u16 Z1645 16),(R (R Z5310 u124 124) u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2513 113),(R Z5749 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7165,Z3320,Z3320⟩⟩,⟨⟨(R u85 (R u70 Z1127 70) 85),(R (R Z4966 u76 76) u90 90),(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨Z1885,Z5424,Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R (R Z5850 u124 124) u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3601,(R Z7463 u95 95),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7475,(R u1 Z7 1)⟩,⟨(R u70 Z1137 70),(R Z4973 u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1890,(R Z5429 u126 126),Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z5856,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3848,(R Z7703 u94 94),Z300⟩,⟨Z1311,(R (R Z5040 u76 76) u126 126),Z1311,Z1311⟩,⟨(R Z2097 u72 72),Z5542,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2880,Z6492,Z2880,Z2880⟩⟩,⟨⟨(R u109 Z657 109),(R Z4308 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R Z5245 u90 90) u126 126),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2306 45),Z5657,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3077,Z6837,Z3077,Z3077⟩⟩,⟨⟨Z995,(R Z4664 u124 124),Z995,Z995⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),Z5315,(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨Z2522,Z5754,Z2522,Z2522⟩,⟨Z3328,(R Z7193 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7523 u95 95),(R u1 Z45 1)⟩,⟨Z1181,(R Z4991 u76 76),Z1181,Z1181⟩,⟨Z1975,Z5449,Z1975,Z1975⟩,⟨Z2772,(R (R Z5872 u124 124) u126 126),Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3878,(R Z7743 u95 95),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1327,Z5193,Z1327,Z1327⟩,⟨Z2179,(R (R Z5581 u56 56) u124 124),Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R Z6596 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4408 u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1532,(R Z5264 u56 56),Z1532,Z1532⟩,⟨Z2329,(R Z5684 u124 124),Z2329,Z2329⟩,⟨Z3171,Z6863,Z3171,Z3171⟩⟩,⟨⟨Z1017,(R Z4728 u124 124),Z1017,Z1017⟩,⟨Z1774,(R (R Z5350 u90 90) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z5774,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R Z7257 u94 94) u95 95),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7641,(R u1 Z100 1)⟩,⟨(R Z1223 u56 56),(R (R Z5008 u56 56) u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2021,Z5468,Z2021,Z2021⟩,⟨(R Z2812 u56 56),Z6154,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z459,(R Z4088 u76 76),(R Z7781 u94 94),Z459⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨(R u43 Z2225 43),(R (R Z5605 u90 90) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2971,Z6710,Z2971,Z2971⟩⟩,⟨⟨Z907,(R Z4508 u126 126),Z907,Z907⟩,⟨Z1583,(R Z5283 u126 126),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5703 u56 56) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3258,(R Z7073 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1033,(R (R Z4935 u76 76) u126 126),Z1033,Z1033⟩,⟨Z1838,(R Z5387 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z5793 u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3531,Z7407,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3800,(R Z7663 u95 95),(R u8 Z159 8)⟩,⟨Z1258,(R Z5024 u76 76),Z1258,Z1258⟩,⟨(R u8 Z2056 8),Z5498,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2835,Z6334,Z2835,Z2835⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R Z7798 u95 95),(R u107 Z554 107)⟩,⟨Z1423,Z5229,Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z5638 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),Z6787,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z969,(R Z4584 u126 126),Z969,Z969⟩,⟨(R u16 Z1631 16),(R Z5299 u56 56),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2491 49),(R Z5730 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3298,(R Z7138 u94 94),Z3298,Z3298⟩⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4955 u76 76),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1873,(R (R Z5413 u56 56) u126 126),Z1873,Z1873⟩,⟨Z2670,Z5827,Z2670,Z2670⟩,⟨Z3575,(R Z7445 u95 95),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7484,(R u65 Z21 65)⟩,⟨Z1154,(R (R Z4979 u76 76) u90 90),Z1154,Z1154⟩,⟨(R u109 Z1930 109),(R Z5434 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R (R Z5860 u124 124) u126 126),Z2734,Z2734⟩⟩,⟨⟨Z320,Z3860,Z7718,Z320⟩,⟨Z1315,(R (R Z5045 u76 76) u126 126),Z1315,Z1315⟩,⟨(R Z2101 u72 72),(R Z5547 u56 56),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2884,(R Z6574 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4344,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1467,Z5249,Z1467,Z1467⟩,⟨(R u109 Z2315 109),(R Z5661 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3111 45),Z6846,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z999,(R Z4680 u56 56),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5324 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5758 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z7206 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7532 u94 94),(R u65 Z65 65)⟩,⟨(R u85 Z1190 85),(R Z4996 u76 76),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u70 Z1984 70),Z5455,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2782 u126 126),(R Z5994 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3883,Z7768,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2202,(R Z5586 u126 126),Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z6600 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4444 u90 90),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1543 u14 14),Z5268,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2334 45),(R Z5691 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,Z6870,Z3180,Z3180⟩⟩,⟨⟨Z1021,(R Z4923 u76 76),Z1021,Z1021⟩,⟨Z1781,(R Z5370 u124 124),Z1781,Z1781⟩,⟨Z2574,(R Z5779 u56 56),Z2574,Z2574⟩,⟨Z3488,(R Z7261 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7646,(R u65 Z116 65)⟩,⟨Z1234,(R Z5012 u76 76),Z1234,Z1234⟩,⟨Z2034,Z5472,Z2034,Z2034⟩,⟨Z2818,(R Z6198 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z480 u14 14),(R Z4101 u76 76),(R Z7785 u94 94),(R Z480 u14 14)⟩,⟨(R Z1407 u95 95),Z5214,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2229 107),(R (R Z5613 u56 56) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6738,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z4532,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1587,Z5287,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5707 u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3263 u95 95),(R Z7086 u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z1037,(R Z4940 u76 76),Z1037,Z1037⟩,⟨Z1847,(R Z5395 u126 126),Z1847,Z1847⟩,⟨Z2628,(R Z5804 u124 124),Z2628,Z2628⟩,⟨Z3551,(R Z7426 u95 95),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z177,Z3816,Z7674,Z177⟩,⟨Z1279,(R Z5028 u76 76),Z1279,Z1279⟩,⟨(R u8 Z2064 8),Z5502,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2868,Z6356,Z2868,Z2868⟩⟩,⟨⟨(R Z559 u76 76),Z4236,(R Z7810 u95 95),(R Z559 u76 76)⟩,⟨Z1427,(R Z5233 u126 126),Z1427,Z1427⟩,⟨(R u43 Z2248 43),(R Z5642 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3057,Z6794,Z3057,Z3057⟩⟩,⟨⟨Z982,(R Z4608 u56 56),Z982,Z982⟩,⟨Z1636,(R Z5303 u56 56),Z1636,Z1636⟩,⟨(R u49 Z2505 49),Z5742,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7142 u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1108,(R Z4959 u76 76),Z1108,Z1108⟩,⟨Z1878,(R Z5417 u126 126),Z1878,Z1878⟩,⟨Z2677,(R (R Z5832 u56 56) u124 124),Z2677,Z2677⟩,⟨Z3585,(R Z7454 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7504 u95 95),(R u65 Z32 65)⟩,⟨Z1158,(R (R Z4983 u76 76) u90 90),Z1158,Z1158⟩,⟨Z1955,(R (R Z5439 u56 56) u90 90),Z1955,Z1955⟩,⟨Z2754,(R (R Z5864 u56 56) u126 126),Z2754,Z2754⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3864,(R Z7734 u94 94),(R (R Z347 u69 69) u72 72)⟩,⟨Z1319,(R (R Z5049 u76 76) u126 126),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5562 u56 56),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2888,(R Z6584 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z732 16),(R Z4360 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u85 Z1510 85),(R Z5255 u124 124),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u109 Z2320 109),(R Z5669 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R Z6851 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1003,(R Z4696 u56 56),Z1003,Z1003⟩,⟨Z1742,Z5335,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z5762,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3413,Z7236,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z7536 u94 94),(R u65 Z69 65)⟩,⟨Z1203,(R (R Z5000 u76 76) u126 126),Z1203,Z1203⟩,⟨(R u70 Z1988 70),(R Z5460 u56 56),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2786 u126 126),Z6012,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z406,(R Z4056 u76 76),(R (R Z7772 u94 94) u95 95),Z406⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨Z2206,(R Z5593 u90 90),Z2206,Z2206⟩,⟨Z2953,Z6652,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4460 u90 90) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,Z5272,Z1575,Z1575⟩,⟨(R u109 Z2357 109),(R Z5695 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3184,Z6874,Z3184,Z3184⟩⟩,⟨⟨Z1025,(R Z4927 u76 76),Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z5376,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R Z5783 u56 56) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7270 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z7654 u94 94),(R u65 Z126 65)⟩,⟨Z1242,(R Z5016 u76 76),Z1242,Z1242⟩,⟨Z2044,(R Z5485 u124 124),Z2044,Z2044⟩,⟨Z2822,Z6296,Z2822,Z2822⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4109 u76 76) u124 124),(R Z7789 u94 94),(R u78 Z492 78)⟩,⟨(R Z1412 u95 95),(R Z5218 u56 56),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2234 107),(R (R Z5622 u90 90) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),Z6746,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z941,(R Z4548 u126 126),Z941,Z941⟩,⟨Z1591,Z5291,Z1591,Z1591⟩,⟨Z2475,(R Z5715 u126 126),Z2475,Z2475⟩,⟨Z3268,(R Z7119 u94 94),Z3268,Z3268⟩⟩,⟨⟨Z1041,(R Z4947 u76 76),Z1041,Z1041⟩,⟨Z1853,Z5402,Z1853,Z1853⟩,⟨(R Z2650 u56 56),(R (R Z5811 u56 56) u124 124),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3559,Z7431,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3821,Z7683,(R Z190 u72 72)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5032 u56 56) u76 76),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2078,(R (R Z5506 u124 124) u126 126),Z2078,Z2078⟩,⟨Z2872,(R Z6457 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z576 16),Z4252,Z7832,(R u16 Z576 16)⟩,⟨Z1431,(R Z5237 u90 90),Z1431,Z1431⟩,⟨(R u43 Z2252 43),(R Z5646 u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3065,Z6802,Z3065,Z3065⟩⟩,⟨⟨(R Z986 u81 81),Z4632,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u16 Z1642 16),(R (R Z5307 u56 56) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2509 113),Z5746,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3315 u124 124),(R Z7151 u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u85 Z1122 85),(R (R Z4963 u76 76) u124 124),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1882,Z5421,Z1882,Z1882⟩,⟨Z2681,(R Z5843 u56 56),Z2681,Z2681⟩,⟨Z3595,(R Z7458 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3677,Z7508,(R u1 Z38 1)⟩,⟨(R u85 Z1175 85),(R (R (R Z4987 u56 56) u76 76) u90 90),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1966 u6 6),Z5445,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2759,(R Z5868 u126 126),Z2759,Z2759⟩⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z7738 u94 94),(R Z352 u69 69)⟩,⟨Z1323,(R (R Z5053 u56 56) u76 76),Z1323,Z1323⟩,⟨Z2175,(R Z5577 u56 56),Z2175,Z2175⟩,⟨Z2892,(R Z6588 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4392,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1524,Z5259,Z1524,Z1524⟩,⟨(R u109 Z2325 109),(R Z5678 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3151 109),(R Z6855 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1007,(R (R Z4712 u56 56) u124 124),Z1007,Z1007⟩,⟨Z1768,(R Z5345 u90 90),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z5766 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3433,Z7246,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7552,(R u1 Z89 1)⟩,⟨(R u8 Z1209 8),(R Z5004 u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2006,Z5464,Z2006,Z2006⟩,⟨(R Z2808 u56 56),Z6102,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4072 u76 76) u90 90),(R Z7777 u94 94),(R u65 Z440 65)⟩,⟨Z1383,(R Z5206 u126 126),Z1383,Z1383⟩,⟨(R u43 Z2214 43),(R Z5597 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2962,Z6696,Z2962,Z2962⟩⟩,⟨⟨Z900,Z4488,Z900,Z900⟩,⟨Z1579,Z5276,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5699 u124 124),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3234,Z6883,Z3234,Z3234⟩⟩,⟨⟨Z1029,(R Z4931 u76 76),Z1029,Z1029⟩,⟨(R u107 Z1828 107),(R Z5380 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R Z5787 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,(R Z7402 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7658 u94 94),Z139⟩,⟨(R Z1251 u72 72),(R Z5020 u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,Z5493,Z2049,Z2049⟩,⟨Z2830,(R Z6314 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z519 43),(R Z4120 u76 76),(R Z7793 u94 94),(R u43 Z519 43)⟩,⟨Z1417,(R Z5222 u90 90),Z1417,Z1417⟩,⟨(R u107 Z2240 107),(R Z5627 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),Z6781,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨Z1627,(R Z5295 u124 124),Z1627,Z1627⟩,⟨(R Z2484 u80 80),(R Z5723 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3276,Z7133,Z3276,Z3276⟩⟩,⟨⟨(R u85 Z1083 85),(R Z4951 u76 76),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1862,(R Z5409 u124 124),Z1862,Z1862⟩,⟨Z2660,(R Z5816 u126 126),Z2660,Z2660⟩,⟨Z3569,(R Z7435 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),Z3830,Z7695,(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1306 u81 81),(R Z5036 u76 76),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2086,(R Z5520 u90 90),Z2086,Z2086⟩,⟨Z2876,Z6476,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),Z4288,Z7851,(R u45 Z634 45)⟩,⟨Z1435,(R Z5241 u90 90),Z1435,Z1435⟩,⟨(R u45 Z2297 45),(R (R (R Z5650 u90 90) u124 124) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3073,Z6825,Z3073,Z3073⟩⟩,⟨⟨Z991,Z4648,Z991,Z991⟩,⟨Z1669,(R Z5311 u124 124),Z1669,Z1669⟩,⟨(R u113 Z2515 113),(R (R Z5750 u124 124) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3322,Z7172,Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1128 85),(R Z4968 u76 76),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1886,Z5425,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R Z5851 u124 124),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3602,(R Z7464 u95 95),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7478,(R u1 Z9 1)⟩,⟨(R u70 Z1140 70),(R Z4974 u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 Z1892 45),Z5430,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z5857 u56 56) u124 124),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3854,(R Z7704 u94 94),(R u8 Z308 8)⟩,⟨Z1312,(R Z5042 u76 76),Z1312,Z1312⟩,⟨(R Z2098 u72 72),Z5543,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2881,Z6527,Z2881,Z2881⟩⟩,⟨⟨(R u109 Z660 109),Z4312,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5246 u90 90),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2309 45),Z5658,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3078,(R Z6839 u94 94),Z3078,Z3078⟩⟩,⟨⟨Z996,(R Z4668 u126 126),Z996,Z996⟩,⟨(R (R Z1676 u80 80) u95 95),Z5317,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u49 Z2523 49),Z5755,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,Z7198,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3707,Z7525,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1184,(R Z4992 u76 76),Z1184,Z1184⟩,⟨(R u70 Z1976 70),(R Z5451 u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2773,Z5972,Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3880,(R Z7746 u95 95),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1329,Z5194,Z1329,Z1329⟩,⟨Z2197,(R (R Z5582 u56 56) u126 126),Z2197,Z2197⟩,⟨(R u113 Z2924 113),(R Z6597 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4412 u124 124),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1534,(R Z5265 u124 124),Z1534,Z1534⟩,⟨(R u45 Z2330 45),(R Z5685 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3173,Z6867,Z3173,Z3173⟩⟩,⟨⟨Z1018,(R Z4732 u126 126),Z1018,Z1018⟩,⟨Z1778,(R Z5351 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R Z5776 u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R Z7258 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,Z7642,(R u1 Z102 1)⟩,⟨Z1229,(R (R Z5009 u76 76) u124 124),Z1229,Z1229⟩,⟨Z2022,(R Z5469 u56 56),Z2022,Z2022⟩,⟨Z2815,Z6158,Z2815,Z2815⟩⟩,⟨⟨Z469,(R Z4092 u76 76),(R Z7782 u94 94),Z469⟩,⟨Z1394,Z5211,Z1394,Z1394⟩,⟨(R u107 Z2226 107),(R (R Z5606 u90 90) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6712,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z908,Z4512,Z908,Z908⟩,⟨Z1584,Z5284,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5704 u56 56),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3260 u95 95),Z7076,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z1034,(R Z4936 u76 76),Z1034,Z1034⟩,⟨Z1840,Z5389,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z5794 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,Z7410,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3810,(R Z7665 u95 95),(R u8 Z160 8)⟩,⟨Z1275,(R (R Z5025 u56 56) u76 76),Z1275,Z1275⟩,⟨(R u8 Z2058 8),(R Z5499 u56 56),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2836,Z6336,Z2836,Z2836⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R Z7801 u95 95),(R u107 Z556 107)⟩,⟨Z1424,Z5230,Z1424,Z1424⟩,⟨(R u43 Z2245 43),(R (R Z5639 u56 56) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),Z6788,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z971,Z4588,Z971,Z971⟩,⟨Z1632,(R Z5300 u124 124),Z1632,Z1632⟩,⟨(R u49 Z2492 49),Z5738,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3299,(R Z7139 u94 94),Z3299,Z3299⟩⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4956 u76 76),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1875,(R Z5414 u56 56),Z1875,Z1875⟩,⟨Z2673,(R Z5828 u56 56),Z2673,Z2673⟩,⟨Z3578,Z7447,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7485,(R u65 Z23 65)⟩,⟨Z1155,(R (R Z4980 u76 76) u90 90),Z1155,Z1155⟩,⟨(R Z1939 u69 69),(R Z5435 u90 90),(R Z1939 u69 69),(R Z1939 u69 69)⟩,⟨Z2742,(R Z5861 u124 124),Z2742,Z2742⟩⟩,⟨⟨Z343,Z3861,Z7729,Z343⟩,⟨Z1316,(R Z5046 u76 76),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5548 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R Z6576 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4348,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1489,Z5252,Z1489,Z1489⟩,⟨(R u109 Z2316 109),Z5662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3115 45),(R (R Z6848 u94 94) u95 95),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1000,(R Z4684 u124 124),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5325 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5759 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,(R Z7229 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R Z7533 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1193,(R Z4997 u76 76),Z1193,Z1193⟩,⟨(R u70 Z1985 70),Z5456,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2783,(R Z5996 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z372 8),Z3884,(R (R Z7769 u94 94) u95 95),(R u8 Z372 8)⟩,⟨Z1361,Z5199,Z1361,Z1361⟩,⟨Z2203,(R Z5587 u90 90),Z2203,Z2203⟩,⟨Z2946,(R Z6625 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4448 u90 90),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1545 u14 14),Z5269,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 Z2335 45),Z5692,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,Z6871,Z3181,Z3181⟩⟩,⟨⟨Z1022,(R (R Z4924 u76 76) u90 90),Z1022,Z1022⟩,⟨Z1782,Z5373,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z5780 u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7263 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7651,(R u65 Z117 65)⟩,⟨Z1236,(R Z5013 u76 76),Z1236,Z1236⟩,⟨Z2035,(R Z5478 u124 124),Z2035,Z2035⟩,⟨Z2819,Z6218,Z2819,Z2819⟩⟩,⟨⟨Z483,(R Z4103 u76 76),(R Z7786 u94 94),Z483⟩,⟨(R Z1408 u95 95),Z5215,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2230 107),(R (R Z5614 u90 90) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6739 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z932 u81 81),Z4536,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1588,(R Z5288 u56 56),Z1588,Z1588⟩,⟨Z2435,Z5712,Z2435,Z2435⟩,⟨Z3264,(R Z7109 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z1038,(R Z4942 u76 76),Z1038,Z1038⟩,⟨Z1849,Z5396,Z1849,Z1849⟩,⟨Z2636,(R Z5805 u126 126),Z2636,Z2636⟩,⟨Z3553,Z7428,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z183,Z3817,Z7678,Z183⟩,⟨Z1292,(R Z5029 u76 76),Z1292,Z1292⟩,⟨(R u8 Z2067 8),(R (R Z5503 u56 56) u124 124),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2869,(R Z6366 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z566 16),(R Z4240 u56 56),(R Z7814 u95 95),(R u16 Z566 16)⟩,⟨Z1428,Z5234,Z1428,Z1428⟩,⟨(R u43 Z2249 43),(R (R Z5643 u56 56) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3061,(R Z6797 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z983 u81 81),Z4620,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u16 Z1637 16),(R Z5304 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2506 113),(R Z5743 u56 56),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7143 u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1110,(R Z4960 u76 76),Z1110,Z1110⟩,⟨Z1879,(R Z5418 u90 90),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (R Z5833 u56 56) u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3589,(R Z7455 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3671,Z7505,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1166,(R (R Z4984 u76 76) u90 90),Z1166,Z1166⟩,⟨Z1960,(R (R Z5440 u90 90) u124 124),Z1960,Z1960⟩,⟨(R Z2755 u56 56),(R Z5865 u56 56),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3866,(R Z7735 u94 94),(R (R Z348 u69 69) u72 72)⟩,⟨Z1320,(R Z5050 u76 76),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5570 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R Z6585 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z750,(R Z4364 u126 126),Z750,Z750⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5256 u126 126),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),Z5671,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R Z6852 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1004,(R Z4700 u124 124),Z1004,Z1004⟩,⟨Z1754,(R Z5336 u56 56),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z5763,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,Z7237,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7537 u94 94),(R u65 Z70 65)⟩,⟨(R u8 Z1204 8),(R Z5001 u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1989 70),(R Z5461 u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2787,Z6014,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4060 u76 76),(R (R Z7774 u94 94) u95 95),(R u1 Z408 1)⟩,⟨Z1377,Z5203,Z1377,Z1377⟩,⟨(R u43 Z2211 43),(R (R Z5594 u56 56) u90 90),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2956,Z6658,Z2956,Z2956⟩⟩,⟨⟨Z883,(R (R Z4464 u90 90) u126 126),Z883,Z883⟩,⟨Z1576,(R Z5273 u56 56),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5696 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3211,Z6876,Z3211,Z3211⟩⟩,⟨⟨Z1026,(R Z4928 u76 76),Z1026,Z1026⟩,⟨(R u107 Z1818 107),Z5377,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R (R Z5784 u56 56) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z7285,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7655 u94 94),(R u65 Z127 65)⟩,⟨Z1245,(R (R Z5017 u56 56) u76 76),Z1245,Z1245⟩,⟨Z2046,Z5487,Z2046,Z2046⟩,⟨Z2823,Z6302,Z2823,Z2823⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4111 u76 76) u124 124),(R Z7790 u94 94),(R u78 Z503 78)⟩,⟨Z1413,(R Z5219 u124 124),Z1413,Z1413⟩,⟨(R u107 Z2236 107),(R (R Z5623 u90 90) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z6755 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z957,Z4556,Z957,Z957⟩,⟨Z1592,Z5292,Z1592,Z1592⟩,⟨Z2478,Z5716,Z2478,Z2478⟩,⟨Z3270,(R Z7128 u94 94),Z3270,Z3270⟩⟩,⟨⟨(R u85 Z1070 85),(R (R Z4948 u56 56) u76 76),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1856,(R Z5405 u124 124),Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R (R Z5812 u56 56) u126 126),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3563,Z7432,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3822,Z7684,(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5033 u76 76) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2080,(R Z5507 u124 124),Z2080,Z2080⟩,⟨Z2873,(R Z6458 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z577 16),(R Z4263 u90 90),Z7839,(R u16 Z577 16)⟩,⟨Z1432,(R Z5238 u90 90),Z1432,Z1432⟩,⟨(R u107 Z2269 107),(R (R (R Z5647 u56 56) u90 90) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,(R Z6820 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z988 u81 81),(R Z4636 u56 56),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1643,(R (R Z5308 u56 56) u126 126),Z1643,Z1643⟩,⟨(R u113 Z2511 113),(R (R Z5747 u56 56) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7159,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u85 (R u70 Z1124 70) 85),(R (R Z4964 u76 76) u126 126),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨Z1883,Z5422,Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R (R Z5847 u56 56) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3598,(R Z7459 u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7514 u95 95),(R u1 Z39 1)⟩,⟨(R u85 Z1177 85),(R (R (R Z4988 u76 76) u90 90) u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1967 u6 6),Z5446,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2760 u56 56),(R (R (R Z5869 u56 56) u124 124) u126 126),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3875,(R Z7739 u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1324,(R (R (R Z5054 u76 76) u124 124) u126 126),Z1324,Z1324⟩,⟨Z2176,(R Z5578 u124 124),Z2176,Z2176⟩,⟨Z2893,(R Z6590 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z776 u95 95),Z4396,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1526,Z5260,Z1526,Z1526⟩,⟨(R u109 Z2326 109),Z5679,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3153 u126 126),(R Z6856 u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1008,(R (R Z4716 u56 56) u126 126),Z1008,Z1008⟩,⟨Z1769,(R Z5347 u90 90),Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z5767,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,Z7247,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7557,(R u1 Z90 1)⟩,⟨(R u8 Z1213 8),(R Z5005 u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2017,Z5465,Z2017,Z2017⟩,⟨(R Z2809 u56 56),Z6110,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4076 u76 76),(R Z7778 u94 94),(R u65 Z446 65)⟩,⟨Z1385,Z5207,Z1385,Z1385⟩,⟨(R u43 Z2222 43),(R Z5598 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2965,Z6698,Z2965,Z2965⟩⟩,⟨⟨Z904,Z4492,Z904,Z904⟩,⟨Z1580,Z5279,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5700 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3236,(R Z7044 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z1030,(R Z4932 u76 76),Z1030,Z1030⟩,⟨(R u107 Z1830 107),Z5381,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),(R Z5788 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z7403 u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7659 u94 94),Z141⟩,⟨(R Z1253 u72 72),(R Z5021 u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2050,Z5494,Z2050,Z2050⟩,⟨Z2831,(R Z6315 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z522 43),(R Z4204 u90 90),(R Z7794 u94 94),(R u43 Z522 43)⟩,⟨Z1419,Z5225,Z1419,Z1419⟩,⟨(R u107 Z2241 107),(R (R Z5629 u90 90) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3019 43),(R Z6784 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z962,Z4572,Z962,Z962⟩,⟨(R u16 Z1628 16),(R Z5296 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2485 u80 80),Z5724,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3277,Z7135,Z3277,Z3277⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4952 u76 76),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1863,(R Z5410 u126 126),Z1863,Z1863⟩,⟨Z2661,(R Z5819 u56 56),Z2661,Z2661⟩,⟨Z3570,Z7442,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z3833,(R (R Z7697 u94 94) u95 95),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1308,(R Z5037 u76 76),Z1308,Z1308⟩,⟨Z2087,Z5526,Z2087,Z2087⟩,⟨Z2877,Z6478,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4292,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1437,(R Z5242 u90 90),Z1437,Z1437⟩,⟨(R u45 Z2299 45),(R (R Z5651 u90 90) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3074,Z6827,Z3074,Z3074⟩⟩,⟨⟨Z992,Z4652,Z992,Z992⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R Z5312 u126 126),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2516 113),(R Z5751 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,Z7190,Z3324,Z3324⟩⟩,⟨⟨(R u85 (R u70 Z1131 70) 85),(R Z4969 u76 76),(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨Z1887,Z5426,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z5853 u56 56),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3606,(R Z7467 u95 95),Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31393 ok31393)
