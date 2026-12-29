import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s34939 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220469) (lf 5992632319232014) (lf 3589)) (node (lf 85667) (lf 14038120544272) (lf 85667) (lf 85667)) (node (lf 8470158879) (lf 6415534129699870) (lf 8470158879) (lf 8470158879)) (node (lf 28625445) (lf 29966229512) (lf 28625445) (lf 28625445))) (node (node (lf 4758337233298133510) (lf 201071) (lf 8317000722974740) (lf 4758337233298133510)) (node (lf 12805221467274) (lf 10878086297624) (lf 12805221467274) (lf 12805221467274)) (node (lf 20746823) (lf 7190141419416616) (lf 20746823) (lf 20746823)) (node (lf 61707947) (lf 16246159497252) (lf 61707947) (lf 61707947))) (node (node (lf 23526186631) (lf 32263430172) (lf 6626366559638566) (lf 23526186631)) (node (lf 8737021481) (lf 8457051554477080) (lf 8737021481) (lf 8737021481)) (node (lf 8317833031813260) (lf 16518473613356) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32408457424) (lf 6624850704607240) (lf 32408457424) (lf 32408457424))) (node (node (lf 40185491) (lf 26218131502) (lf 13081949796400) (lf 40185491)) (node (lf 25683644055) (lf 28476205084) (lf 25683644055) (lf 25683644055)) (node (lf 108231) (lf 32243769396) (lf 108231) (lf 108231)) (node (lf 33354305) (lf 8172963624921100) (lf 33354305) (lf 33354305)))) (node (node (node (lf 75403) (lf 198981) (lf 8316450161850382) (lf 75403)) (node (lf 85543) (lf 11564210999312) (lf 85543) (lf 85543)) (node (lf 34276212383) (lf 12528182651934) (lf 34276212383) (lf 34276212383)) (node (lf 27577927) (lf 28356665356) (lf 27577927) (lf 27577927))) (node (node (lf 7048439726935172) (lf 211867) (lf 11704335356964) (lf 7048439726935172)) (node (lf 6588484109) (lf 6132958833949720) (lf 6588484109) (lf 6588484109)) (node (lf 22553966184456) (lf 7472303592996904) (lf 22553966184456) (lf 22553966184456)) (node (lf 122479) (lf 14526160865322) (lf 122479) (lf 122479))) (node (node (lf 74257) (lf 14182426123294) (lf 8597241167111206) (lf 74257)) (node (lf 5480322201191731216) (lf 21217950748) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 8389164252632262) (lf 17486992433196) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32946899156) (lf 11425699351560) (lf 32946899156) (lf 32946899156))) (node (node (lf 56963721) (lf 16518894641206) (lf 16248963387440) (lf 56963721)) (node (lf 5660817894048293914) (lf 14593515615260) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114397) (lf 8953347645694006) (lf 114397) (lf 114397)) (node (lf 198921) (lf 6626088192068620) (lf 198921) (lf 198921)))) (node (node (node (lf 37032581) (lf 213327) (lf 6274245542300692) (lf 37032581)) (node (lf 8104935922943110) (lf 14175560030224) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 98881) (lf 8458289310373918) (lf 98881) (lf 98881)) (node (lf 15194165801) (lf 15346492262414) (lf 15194165801) (lf 15194165801))) (node (node (lf 72205) (lf 21917358104) (lf 16239836553252) (lf 72205)) (node (lf 14911036967) (lf 11977602127896) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 23367539756) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32409231023) (lf 31733897264) (lf 32409231023) (lf 32409231023))) (node (node (lf 14313150027912) (lf 22591369256) (lf 27961876522) (lf 14313150027912)) (node (lf 16655124874386) (lf 12529507520540) (lf 16655124874386) (lf 16655124874386)) (node (lf 14390073069712) (lf 8949635720180782) (lf 14390073069712) (lf 14390073069712)) (node (lf 128699) (lf 16236078456840) (lf 128699) (lf 128699))) (node (node (lf 81439) (lf 26222850112) (lf 8386962519522364) (lf 81439)) (node (lf 8809175004832922) (lf 16520084232220) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 113365) (lf 8458018995867712) (lf 113365) (lf 113365)) (node (lf 220445) (lf 13075507339276) (lf 220445) (lf 220445)))) (node (node (node (lf 37556871) (lf 221531) (lf 15962810114068) (lf 37556871)) (node (lf 61166247) (lf 8457050480735248) (lf 61166247) (lf 61166247)) (node (lf 5840188786643076100) (lf 11979751185448) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16042568028328) (lf 16247765915668) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14038137640068) (lf 51140636) (lf 8597928093448228) (lf 14038137640068)) (node (lf 25681548943) (lf 12527360043032) (lf 25681548943) (lf 25681548943)) (node (lf 22829382010892) (lf 13218583964716) (lf 22829382010892) (lf 22829382010892)) (node (lf 15195757105) (lf 5005819820644360) (lf 15195757105) (lf 15195757105))) (node (node (lf 11416121877) (lf 28496930860) (lf 8597928898754602) (lf 11416121877)) (node (lf 93751) (lf 31479836) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 13219120837684) (lf 29718055573) (lf 29718055573)) (node (lf 33616410812) (lf 15970871595016) (lf 33616410812) (lf 33616410812))) (node (node (lf 15897) (lf 10464701460496) (lf 15970887323716) (lf 15897)) (node (lf 50428602) (lf 7048440515153950) (lf 50428602) (lf 50428602)) (node (lf 118467) (lf 14595940984908) (lf 118467) (lf 118467)) (node (lf 208167) (lf 8597924872222732) (lf 208167) (lf 208167))))) (node (node (node (node (lf 9735) (lf 219447) (lf 6626088460504078) (lf 9735)) (node (lf 7125357093) (lf 19358824464) (lf 7125357093) (lf 7125357093)) (node (lf 5733016363415923758) (lf 11978426833950) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 62247653) (lf 29985148936) (lf 62247653) (lf 62247653))) (node (node (lf 27022135943) (lf 209263) (lf 8601224480872468) (lf 27022135943)) (node (lf 8245948290253962) (lf 20414740504) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 52792967) (lf 12529524829224) (lf 52792967) (lf 52792967)) (node (lf 15195216429) (lf 16797525927972) (lf 15195216429) (lf 15195216429))) (node (node (lf 27829019279) (lf 34134096924) (lf 8596691411293222) (lf 27829019279)) (node (lf 15183667759) (lf 7472301445513240) (lf 15183667759) (lf 15183667759)) (node (lf 106063) (lf 14595394670636) (lf 106063) (lf 106063)) (node (lf 64349875) (lf 8595175556261896) (lf 64349875) (lf 64349875))) (node (node (lf 41758355) (lf 25007256628) (lf 16243057784880) (lf 41758355)) (node (lf 50687641) (lf 12806265531420) (lf 50687641) (lf 50687641)) (node (lf 114327) (lf 8457055581008950) (lf 114327) (lf 114327)) (node (lf 31777345) (lf 5992632050796556) (lf 31777345) (lf 31777345)))) (node (node (node (lf 99987) (lf 206149) (lf 5992633124538388) (lf 99987)) (node (lf 5299825684777029154) (lf 6766963657297936) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684696735) (lf 8457052359783454) (lf 25684696735) (lf 25684696735)) (node (lf 64869095) (lf 15349712975884) (lf 64869095) (lf 64869095))) (node (node (lf 3938827) (lf 13421542128656) (lf 6907841270010916) (lf 3938827)) (node (lf 14642600461) (lf 6766277536267288) (lf 14642600461) (lf 14642600461)) (node (lf 29180138181) (lf 7191378370007080) (lf 29180138181) (lf 29180138181)) (node (lf 6597710796861000750) (lf 16247771682858) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 4464137) (lf 17480961031198) (lf 8175715893671974) (lf 4464137)) (node (lf 15450532403) (lf 12803044293660) (lf 15450532403) (lf 15450532403)) (node (lf 8389164117101710) (lf 14591904999470) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66973427) (lf 8174200038640648) (lf 66973427) (lf 66973427))) (node (node (lf 15482395) (lf 13426116558906) (lf 16799526607920) (lf 15482395)) (node (lf 25685227163) (lf 13769684058140) (lf 25685227163) (lf 25685227163)) (node (lf 113307) (lf 13219135520826) (lf 113307) (lf 113307)) (node (lf 208137) (lf 8314938064915468) (lf 208137) (lf 208137)))) (node (node (node (lf 39131781) (lf 211285) (lf 11702187873300) (lf 39131781)) (node (lf 14103629349) (lf 17474107496464) (lf 14103629349) (lf 14103629349)) (node (lf 33343) (lf 14589766969374) (lf 33343) (lf 33343)) (node (lf 6489131342348980264) (lf 15349981936654) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6047408653) (lf 21917362200) (lf 6697284791723044) (lf 6047408653)) (node (lf 8468059687) (lf 13214557427736) (lf 8468059687) (lf 8468059687)) (node (lf 28089931) (lf 14179586563116) (lf 28089931) (lf 28089931)) (node (lf 34288291535) (lf 15350799304764) (lf 34288291535) (lf 34288291535))) (node (node (lf 75283) (lf 26218093612) (lf 6626916852327466) (lf 75283)) (node (lf 15719492147) (lf 16515252375580) (lf 15719492147) (lf 15719492147)) (node (lf 43603) (lf 8950048037044270) (lf 43603) (lf 43603)) (node (lf 65922747) (lf 14317577593864) (lf 65922747) (lf 65922747))) (node (node (lf 21381328527) (lf 27431596108) (lf 8387374836385852) (lf 21381328527)) (node (lf 96829) (lf 16521157978140) (lf 96829) (lf 96829)) (node (lf 114335) (lf 8458293873776704) (lf 114335) (lf 114335)) (node (lf 205089) (lf 16236615327756) (lf 205089) (lf 205089)))) (node (node (node (lf 43851399) (lf 200035) (lf 6626913899537428) (lf 43851399)) (node (lf 31317117577) (lf 7472300371771408) (lf 31317117577) (lf 31317117577)) (node (lf 30789702341) (lf 8456229068233768) (lf 30789702341) (lf 30789702341)) (node (lf 29153899) (lf 14522669618212) (lf 29153899) (lf 29153899))) (node (node (lf 73231) (lf 51144732) (lf 8598065532402724) (lf 73231)) (node (lf 32128196263) (lf 14039194298392) (lf 32128196263) (lf 32128196263)) (node (lf 27567950477) (lf 16517131430956) (lf 27567950477) (lf 27567950477)) (node (lf 29678185) (lf 5990982246471688) (lf 29678185) (lf 29678185))) (node (node (lf 4974931403244577796) (lf 42790956) (lf 8317003675764778) (lf 4974931403244577796)) (node (lf 10915272581735462) (lf 12805191785500) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 7755433910044820) (lf 13769684058164) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33349183) (lf 5780013988191244) (lf 33349183) (lf 33349183))) (node (node (lf 14873) (lf 7469551592681488) (lf 8390129521055848) (lf 14873)) (node (lf 8740697631) (lf 8948396622106654) (lf 8740697631) (lf 8740697631)) (node (lf 120483) (lf 16521160089684) (lf 120483) (lf 120483)) (node (lf 208171) (lf 8598062311177228) (lf 208171) (lf 208171))))) (node (node (node (node (lf 69253) (lf 219451) (lf 12938336296974) (lf 69253)) (node (lf 5263726381306497570) (lf 10877018323984) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25954186927) (lf 13215362738206) (lf 25954186927) (lf 25954186927)) (node (lf 64346853) (lf 10189294807052) (lf 64346853) (lf 64346853))) (node (node (lf 27017941637) (lf 203659) (lf 6626091413294116) (lf 27017941637)) (node (lf 14642600491) (lf 13764315330584) (lf 14642600491) (lf 14642600491)) (node (lf 8106588688450694) (lf 7260785042027560) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 63298283) (lf 15349988228134) (lf 63298283) (lf 63298283))) (node (node (lf 27824823943) (lf 13423693290526) (lf 27960827942) (lf 27824823943)) (node (lf 15179471401) (lf 8950594840072216) (lf 15179471401) (lf 15179471401)) (node (lf 22967089925134) (lf 16520084232236) (lf 22967089925134) (lf 22967089925134)) (node (lf 8813030826419378) (lf 6274106492733448) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 48049799) (lf 42790964) (lf 16243326221360) (lf 48049799)) (node (lf 50424984) (lf 14180660309020) (lf 50424984) (lf 50424984)) (node (lf 8670640303869078) (lf 13218598649910) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 199555) (lf 6696319497816076) (lf 199555) (lf 199555)))) (node (node (node (lf 9703941) (lf 211273) (lf 6696320571557908) (lf 9703941)) (node (lf 23532490375) (lf 8948394743058448) (lf 23532490375) (lf 23532490375)) (node (lf 34275684015) (lf 7190827272011806) (lf 34275684015) (lf 34275684015)) (node (lf 62770887) (lf 15350786721804) (lf 62770887) (lf 62770887))) (node (node (lf 40704651) (lf 13426105548816) (lf 8385584908751908) (lf 40704651)) (node (lf 14645746189) (lf 10878109891608) (lf 14645746189) (lf 14645746189)) (node (lf 31325522569) (lf 7473128226723880) (lf 31325522569) (lf 31325522569)) (node (lf 34288819947) (lf 29979867184) (lf 34288819947) (lf 34288819947))) (node (node (lf 6581131785) (lf 22591334440) (lf 8316590822030374) (lf 6581131785)) (node (lf 5516420955310408722) (lf 14177439071260) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 32401366729) (lf 6556823522405422) (lf 32401366729) (lf 32401366729)) (node (lf 64868023) (lf 14316503847944) (lf 64868023) (lf 64868023))) (node (node (lf 49100435) (lf 17480968371258) (lf 8386823738390578) (lf 49100435)) (node (lf 33738290867) (lf 16518473613340) (lf 33738290867) (lf 33738290867)) (node (lf 108235) (lf 14043769247802) (lf 108235) (lf 108235)) (node (lf 198933) (lf 6626363069977612) (lf 198933) (lf 198933)))) (node (node (node (lf 51718789) (lf 218453) (lf 6907839122527252) (lf 51718789)) (node (lf 6587435529) (lf 8948807059921936) (lf 6587435529) (lf 6587435529)) (node (lf 50691773) (lf 17475986583582) (lf 50691773) (lf 50691773)) (node (lf 32407670473) (lf 14522128550932) (lf 32407670473) (lf 32407670473))) (node (node (lf 4829408839209325572) (lf 12803740038168) (lf 8315765919867940) (lf 4829408839209325572)) (node (lf 14914706987) (lf 17475181238296) (lf 14914706987) (lf 14914706987)) (node (lf 61710027) (lf 24441808940) (lf 61710027) (lf 61710027)) (node (lf 8953355324476590) (lf 16246165788732) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 47000211) (lf 26220194860) (lf 8315766725174314) (lf 47000211)) (node (lf 8201194005) (lf 13654044) (lf 8201194005) (lf 8201194005)) (node (lf 108179) (lf 8951422426589230) (lf 108179) (lf 108179)) (node (lf 65919677) (lf 14318919776264) (lf 65919677) (lf 65919677))) (node (node (lf 15281266963606) (lf 32255045744) (lf 8319479992864828) (lf 15281266963606)) (node (lf 8202775085) (lf 17486992433180) (lf 8202775085) (lf 8202775085)) (node (lf 58987) (lf 8951012525644864) (lf 58987) (lf 58987)) (node (lf 204069) (lf 8175025209238540) (lf 204069) (lf 204069)))) (node (node (node (lf 6977933276680327) (lf 201065) (lf 8597238751192084) (lf 6977933276680327)) (node (lf 7931189803) (lf 8458287431325712) (lf 7931189803) (lf 7931189803)) (node (lf 28642216581) (lf 12804386482216) (lf 28642216581) (lf 28642216581)) (node (lf 62773995) (lf 14523743364132) (lf 62773995) (lf 62773995))) (node (node (lf 6316367371) (lf 26221245468) (lf 16383195798564) (lf 6316367371)) (node (lf 16380782793894) (lf 20432578584) (lf 16380782793894) (lf 16380782793894)) (node (lf 31867642573) (lf 14593515615276) (lf 31867642573) (lf 31867642573)) (node (lf 32409246441) (lf 14312477300744) (lf 32409246441) (lf 32409246441))) (node (node (lf 20440228996) (lf 23396640814) (lf 8601364872617002) (lf 20440228996)) (node (lf 50163379) (lf 14591904996380) (lf 50163379) (lf 50163379)) (node (lf 36375) (lf 17480549957684) (lf 36375) (lf 36375)) (node (lf 34290392767) (lf 5780426305054732) (lf 34290392767) (lf 34290392767))) (node (node (lf 33305) (lf 10877012555792) (lf 33305) (lf 33305)) (node (lf 17062723119) (lf 12803044300830) (lf 17062723119) (lf 17062723119)) (node (lf 8530729332999330) (lf 14518635730952) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 204081) (lf 16245750552588) (lf 204081) (lf 204081))))) (node (node (node (node (lf 99973) (lf 197951) (lf 6697969033705486) (lf 99973)) (node (lf 22591915140) (lf 7469963909544976) (lf 22591915140) (lf 22591915140)) (node (lf 25954184863) (lf 6556821374921758) (lf 25954184863) (lf 25954184863)) (node (lf 64342693) (lf 14522126453772) (lf 64342693) (lf 64342693))) (node (node (lf 27022144137) (lf 221561) (lf 8174203796737060) (lf 27022144137)) (node (lf 8199099917) (lf 20432566296) (lf 8199099917) (lf 8199099917)) (node (lf 14112034313) (lf 8949634914874408) (lf 14112034313) (lf 14112034313)) (node (lf 32408718029) (lf 14523744937002) (lf 32408718029) (lf 32408718029))) (node (node (lf 7259957204161670) (lf 13424767036446) (lf 6626916315456550) (lf 7259957204161670)) (node (lf 15183667729) (lf 16513107025944) (lf 15183667729) (lf 15183667729)) (node (lf 32132931215) (lf 16521157978156) (lf 32132931215) (lf 32132931215)) (node (lf 13096848487663700) (lf 8174062599686152) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 40185493) (lf 12806293058614) (lf 31193092144) (lf 40185493)) (node (lf 8471737899) (lf 17479207775260) (lf 8471737899) (lf 8471737899)) (node (lf 42571) (lf 14043232376886) (lf 42571) (lf 42571)) (node (lf 206083) (lf 8385169370662924) (lf 206083) (lf 206083)))) (node (node (node (lf 18094597) (lf 212301) (lf 8314801699702804) (lf 18094597)) (node (lf 6415535501558918) (lf 12801165252624) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8950050334534830) (lf 8950045889560606) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 8671741968485542) (lf 16247763818508) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 44899979) (lf 21917349912) (lf 13078728564772) (lf 44899979)) (node (lf 6589011471) (lf 6555858496933912) (lf 6589011471) (lf 6589011471)) (node (lf 31329718921) (lf 8951421621282856) (lf 31329718921) (lf 31329718921)) (node (lf 32409243343) (lf 29981968432) (lf 32409243343) (lf 32409243343))) (node (node (lf 28089589389) (lf 12804414010408) (lf 12254897004586) (lf 28089589389)) (node (lf 32664020627) (lf 17475986537500) (lf 32664020627) (lf 32664020627)) (node (lf 28105347729) (lf 8949360842271790) (lf 28105347729) (lf 28105347729)) (node (lf 33355323) (lf 12937530990600) (lf 33355323) (lf 33355323))) (node (node (lf 16005653) (lf 14594341644352) (lf 8598067411450930) (lf 16005653)) (node (lf 25684694683) (lf 26875039772) (lf 25684694683) (lf 25684694683)) (node (lf 104091) (lf 16517670428730) (lf 104091) (lf 104091)) (node (lf 211229) (lf 8315212942824460) (lf 211229) (lf 211229)))) (node (node (node (lf 3936775) (lf 214359) (lf 12939141603348) (lf 3936775)) (node (lf 44388005) (lf 17474107500560) (lf 44388005) (lf 44388005)) (node (lf 102083) (lf 12804386478120) (lf 102083) (lf 102083)) (node (lf 31332864681) (lf 14525081352212) (lf 31332864681) (lf 31332864681))) (node (node (lf 27552717451) (lf 17480959458328) (lf 14318927116324) (lf 27552717451)) (node (lf 14914706959) (lf 7471064494922776) (lf 14914706959) (lf 14914706959)) (node (lf 14649952781) (lf 32241641516) (lf 14649952781) (lf 14649952781)) (node (lf 8953285932850350) (lf 15972899016766) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 76309) (lf 26222821420) (lf 14318928689194) (lf 76309)) (node (lf 10840916898629652) (lf 26862442524) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 23376052127764) (lf 12806265531444) (lf 23376052127764) (lf 23376052127764)) (node (lf 62241469) (lf 14319188212744) (lf 62241469) (lf 62241469))) (node (node (lf 8141337) (lf 34142485624) (lf 14320007678014) (lf 8141337)) (node (lf 8201198109) (lf 11566092144670) (lf 8201198109) (lf 8201198109)) (node (lf 124645) (lf 16518475735104) (lf 124645) (lf 124645)) (node (lf 200999) (lf 14318920824844) (lf 200999) (lf 200999)))) (node (node (node (lf 4757210232804084740) (lf 199021) (lf 8316588406111252) (lf 4757210232804084740)) (node (lf 5372023466279846922) (lf 8951418400057360) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036082504795268) (lf 22580062248) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65920747) (lf 14525353983012) (lf 65920747) (lf 65920747))) (node (node (lf 21378702987) (lf 27431573532) (lf 8390120394250276) (lf 21378702987)) (node (lf 6589012521) (lf 8456776676568088) (lf 6589012521) (lf 6589012521)) (node (lf 31863442061) (lf 13769684058156) (lf 31863442061) (lf 31863442061)) (node (lf 32408983784) (lf 6624438387743752) (lf 32408983784) (lf 32408983784))) (node (node (lf 77335) (lf 13217536180270) (lf 27963974704) (lf 77335)) (node (lf 50163367) (lf 24441808924) (lf 50163367) (lf 50163367)) (node (lf 114393) (lf 14595931543604) (lf 114393) (lf 114393)) (node (lf 17556546632894) (lf 6273007517968396) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 20003) (lf 19340998672) (lf 20003) (lf 20003)) (node (lf 17062196791) (lf 16513910200350) (lf 17062196791) (lf 17062196791)) (node (lf 27576901) (lf 15346490689544) (lf 27576901) (lf 27576901)) (node (lf 202035) (lf 8601223407130636) (lf 202035) (lf 202035)))))) (node (node (node (node (node (lf 5637) (lf 210231) (lf 11289065703438) (lf 5637)) (node (lf 87715) (lf 14175560022032) (lf 87715) (lf 87715)) (node (lf 17062194735) (lf 6556271619103774) (lf 17062194735) (lf 17062194735)) (node (lf 30722629) (lf 14525078206472) (lf 30722629) (lf 30722629))) (node (node (lf 4758337233298133508) (lf 203119) (lf 16245752649748) (lf 4758337233298133508)) (node (lf 16105367754402) (lf 11565283686424) (lf 16105367754402) (lf 16105367754402)) (node (lf 5876288089845695494) (lf 7260510164118568) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 8812479994762410) (lf 16247770109988) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27821153927) (lf 42790940) (lf 6696735304340518) (lf 27821153927)) (node (lf 6589010449) (lf 12802255254552) (lf 6589010449) (lf 6589010449)) (node (lf 8318658068976780) (lf 25801293868) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 124531) (lf 6906325683415048) (lf 124531) (lf 124531))) (node (node (lf 41759383) (lf 17478143769646) (lf 13494268229680) (lf 41759383)) (node (lf 33201942183) (lf 32241641500) (lf 33201942183) (lf 33201942183)) (node (lf 126675) (lf 17486992433204) (lf 126675) (lf 126675)) (node (lf 65137) (lf 8313701114325004) (lf 65137) (lf 65137)))) (node (node (node (lf 83595) (lf 200005) (lf 8386818906552334) (lf 83595)) (node (lf 7394316839) (lf 6133644954980368) (lf 7394316839) (lf 7394316839)) (node (lf 25684700847) (lf 8949358694788126) (lf 25684700847) (lf 25684700847)) (node (lf 27577895) (lf 29967278092) (lf 27577895) (lf 27577895))) (node (node (lf 7048439728771718) (lf 213375) (lf 6274522567693348) (lf 7048439728771718)) (node (lf 14642600485) (lf 10878092065816) (lf 14642600485) (lf 14642600485)) (node (lf 31325523653) (lf 8457466018824232) (lf 31325523653) (lf 31325523653)) (node (lf 17074804303) (lf 28374553642) (lf 17074804303) (lf 17074804303))) (node (node (lf 2285640201) (lf 14594742986782) (lf 6697972254930982) (lf 2285640201)) (node (lf 5480322201191206928) (lf 11978407427100) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 7825252091006094) (lf 34124394540) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 126583) (lf 6626087655197704) (lf 126583) (lf 126583))) (node (node (lf 14863981684872) (lf 24470417462) (lf 16386402865200) (lf 14863981684872)) (node (lf 5660817894048289818) (lf 16517668303900) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113363) (lf 17479207809078) (lf 113363) (lf 113363)) (node (lf 200969) (lf 6696456936770572) (lf 200969) (lf 200969)))) (node (node (node (lf 39129733) (lf 215375) (lf 6626089265810452) (lf 39129733)) (node (lf 86569) (lf 14587878463504) (lf 86569) (lf 86569)) (node (lf 8740698673) (lf 14040011151390) (lf 8740698673) (lf 8740698673)) (node (lf 16267907625) (lf 15347297571854) (lf 16267907625) (lf 16267907625))) (node (node (lf 3896777227) (lf 26212325400) (lf 16377276031012) (lf 3896777227)) (node (lf 8468585999) (lf 20414748696) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701663880) (lf 12530312829996) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34288293583) (lf 32002333744) (lf 34288293583) (lf 34288293583))) (node (node (lf 27955371148) (lf 26216558632) (lf 15965762904106) (lf 27955371148)) (node (lf 8527424342803602) (lf 12804386476060) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16520780028048) (lf 7472304398303278) (lf 16520780028048) (lf 16520780028048)) (node (lf 66975475) (lf 16373517934600) (lf 66975475) (lf 66975475))) (node (node (lf 8138255) (lf 17480559688768) (lf 14320007153724) (lf 8138255)) (node (lf 8809175004828826) (lf 27411912732) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 113357) (lf 13769696645184) (lf 113357) (lf 113357)) (node (lf 215327) (lf 13487825772556) (lf 215327) (lf 215327)))) (node (node (node (lf 39654023) (lf 207763) (lf 16237689069588) (lf 39654023)) (node (lf 31317118601) (lf 12801181512720) (lf 31317118601) (lf 31317118601)) (node (lf 5840189336398889988) (lf 6415535471877160) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16524007542952) (lf 16795911120916) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 27418237578) (lf 23396637724) (lf 14319195552804) (lf 27418237578)) (node (lf 32128196267) (lf 12802238998552) (lf 32128196267) (lf 32128196267)) (node (lf 31864494795) (lf 13768341875756) (lf 31864494795) (lf 31864494795)) (node (lf 29679209) (lf 5216926054750216) (lf 29679209) (lf 29679209))) (node (node (lf 11422413333) (lf 28505319468) (lf 14319197125674) (lf 11422413333)) (node (lf 8470160935) (lf 34124355612) (lf 8470160935) (lf 8470160935)) (node (lf 32941386389) (lf 16517668303924) (lf 32941386389) (lf 32941386389)) (node (lf 17212680288444) (lf 16245749504008) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 15889) (lf 6554757911556112) (lf 16248989603944) (lf 15889)) (node (lf 97855) (lf 7259546749259806) (lf 97855) (lf 97855)) (node (lf 118435) (lf 8951426453121100) (lf 118435) (lf 118435)) (node (lf 197931) (lf 6909212438330380) (lf 197931) (lf 197931))))) (node (node (node (node (lf 9739) (lf 210235) (lf 8314938333350926) (lf 9739)) (node (lf 7124306437) (lf 17474107488272) (lf 7124306437) (lf 7124306437)) (node (lf 5733016363415919646) (lf 8948808938970142) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 64344805) (lf 15971274248200) (lf 64344805) (lf 64344805))) (node (node (lf 20573393541) (lf 218023) (lf 5992772710976548) (lf 20573393541)) (node (lf 6588487205) (lf 12527360030744) (lf 6588487205) (lf 6588487205)) (node (lf 60661447) (lf 8949360036965416) (lf 60661447) (lf 60661447)) (node (lf 12814822679300172) (lf 14522670142502) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 23529856651) (lf 34142485532) (lf 12254360133670) (lf 23529856651)) (node (lf 15179472401) (lf 8457463871340568) (lf 15179472401) (lf 15179472401)) (node (lf 22967089927238) (lf 16519547359276) (lf 22967089927238) (lf 22967089927238)) (node (lf 65924851) (lf 5851894024521736) (lf 65924851) (lf 65924851))) (node (node (lf 48049811) (lf 26221245492) (lf 16380497262640) (lf 48049811)) (node (lf 48059033) (lf 13218583964700) (lf 48059033) (lf 48059033)) (node (lf 126663) (lf 12806281786422) (lf 126663) (lf 126663)) (node (lf 62017) (lf 11288797267980) (lf 62017) (lf 62017)))) (node (node (node (lf 6836920372497540) (lf 209221) (lf 11289871009812) (lf 6836920372497540)) (node (lf 5299825134215644166) (lf 7259544870211600) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275686063) (lf 12803060560926) (lf 34275686063) (lf 34275686063)) (node (lf 61198023) (lf 14525347691532) (lf 61198023) (lf 61198023))) (node (node (lf 11278859) (lf 13422884311056) (lf 14316511188004) (lf 11278859)) (node (lf 8199096845) (lf 7188490004479000) (lf 8199096845) (lf 8199096845)) (node (lf 31327621829) (lf 7261747114709032) (lf 31327621829) (lf 31327621829)) (node (lf 6597218146260130862) (lf 16385210637354) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 6581132809) (lf 22591330344) (lf 8316453383075878) (lf 6581132809)) (node (lf 5514450355327091730) (lf 13215362726940) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105874121) (lf 16516057688110) (lf 28105874121) (lf 28105874121)) (node (lf 64874167) (lf 11700577260552) (lf 64874167) (lf 64874167))) (node (node (lf 41760403) (lf 25007288378) (lf 6697973865543730) (lf 41760403)) (node (lf 33738816187) (lf 14044563013660) (lf 33738816187) (lf 33738816187)) (node (lf 114379) (lf 8950049647657018) (lf 114379) (lf 114379)) (node (lf 198925) (lf 8596413043723276) (lf 198925) (lf 198925)))) (node (node (node (lf 43326085) (lf 212309) (lf 6274520420209684) (lf 43326085)) (node (lf 6587436553) (lf 6767375974161424) (lf 6587436553) (lf 6587436553)) (node (lf 17070641) (lf 8951420279105566) (lf 17070641) (lf 17070641)) (node (lf 6489412817325690920) (lf 16385203297294) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10342375949) (lf 26212329496) (lf 6908391025828900) (lf 10342375949)) (node (lf 6319525391) (lf 14588952205336) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 14591904996396) (lf 54368971) (lf 54368971)) (node (lf 34288291503) (lf 15971287879740) (lf 34288291503) (lf 34288291503))) (node (node (lf 13380115) (lf 42756140) (lf 6697285597029418) (lf 13380115)) (node (lf 7126927893) (lf 22580056092) (lf 7126927893) (lf 7126927893)) (node (lf 109267) (lf 14042158635054) (lf 109267) (lf 109267)) (node (lf 65918651) (lf 8315762161771528) (lf 65918651) (lf 65918651))) (node (node (lf 25677346447) (lf 27700031566) (lf 15970885226556) (lf 25677346447)) (node (lf 8740173365) (lf 28485658652) (lf 8740173365) (lf 8740173365)) (node (lf 52837) (lf 14044574554176) (lf 52837) (lf 52837)) (node (lf 198949) (lf 16374054805516) (lf 198949) (lf 198949)))) (node (node (node (lf 52240007) (lf 207203) (lf 6697282644239380) (lf 52240007)) (node (lf 61166217) (lf 8457462797598736) (lf 61166217) (lf 61166217)) (node (lf 30791799493) (lf 11979769011240) (lf 30791799493) (lf 30791799493)) (node (lf 28628523) (lf 15347303339044) (lf 28628523) (lf 28628523))) (node (node (lf 6316368399) (lf 24470383644) (lf 8598477849266212) (lf 6316368399)) (node (lf 32123997839) (lf 14176633776152) (lf 32123997839) (lf 32123997839)) (node (lf 31863445133) (lf 24459111468) (lf 31863445133) (lf 31863445133)) (node (lf 15195230769) (lf 9638992943112) (lf 15195230769) (lf 15195230769))) (node (node (lf 4974933053048890372) (lf 31491628) (lf 16795514234922) (lf 4974933053048890372)) (node (lf 10915272581735446) (lf 13217510218780) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8600134121530516) (lf 14594320924724) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13449173917031486) (lf 9776968768524) (lf 13449173917031486) (lf 13449173917031486))) (node (node (lf 14865) (lf 8454714018508816) (lf 14865) (lf 14865)) (node (lf 17062723131) (lf 11978407434270) (lf 17062723131) (lf 17062723131)) (node (lf 124611) (lf 8953351672225876) (lf 124611) (lf 124611)) (node (lf 198961) (lf 14319994570764) (lf 198961) (lf 198961))))) (node (node (node (node (lf 71301) (lf 220475) (lf 27954536462) (lf 71301)) (node (lf 5263725831013024772) (lf 6414432739015696) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25954186911) (lf 16513910204446) (lf 25954186911) (lf 25954186911)) (node (lf 62245573) (lf 14519710525452) (lf 62245573) (lf 62245573))) (node (node (lf 22722978441) (lf 211321) (lf 6696460157996068) (lf 22722978441)) (node (lf 8199099941) (lf 14039194286104) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 7471891276133416) (lf 102985) (lf 102985)) (node (lf 32408721101) (lf 15972892725286) (lf 32408721101) (lf 32408721101))) (node (node (lf 27829026447) (lf 21918935070) (lf 15965226033190) (lf 27829026447)) (node (lf 8737020433) (lf 8458838260885528) (lf 8737020433) (lf 8737020433)) (node (lf 32132931275) (lf 27411912748) (lf 32132931275) (lf 32132931275)) (node (lf 125557) (lf 6625950216243208) (lf 125557) (lf 125557))) (node (node (lf 78361) (lf 51179572) (lf 16793084132400) (lf 78361)) (node (lf 47796376) (lf 14592978742300) (lf 47796376) (lf 47796376)) (node (lf 56994505) (lf 8950049110786102) (lf 56994505) (lf 56994505)) (node (lf 199939) (lf 14315699587084) (lf 199939) (lf 199939)))) (node (node (node (lf 18092549) (lf 213321) (lf 6907426805663764) (lf 18092549)) (node (lf 31050257063) (lf 11976528386064) (lf 31050257063) (lf 31050257063)) (node (lf 34275683999) (lf 7472302250819614) (lf 34275683999) (lf 34275683999)) (node (lf 62770855) (lf 15971275296780) (lf 62770855) (lf 62770855))) (node (node (lf 44898955) (lf 17476662393872) (lf 8596691142857764) (lf 44898955)) (node (lf 89647) (lf 8947708622027800) (lf 89647) (lf 89647)) (node (lf 31329723081) (lf 8950871865464872) (lf 31329723081) (lf 31329723081)) (node (lf 32409245391) (lf 28369779760) (lf 32409245391) (lf 32409245391))) (node (node (lf 12853773) (lf 26216523816) (lf 15970879459366) (lf 12853773)) (node (lf 25146779283) (lf 14589757504540) (lf 25146779283) (lf 25146779283)) (node (lf 28105872017) (lf 7471617203530798) (lf 28105872017) (lf 28105872017)) (node (lf 17487962426550) (lf 8315212405953544) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 49100427) (lf 13770118172736) (lf 8597929972496434) (lf 49100427)) (node (lf 25416259227) (lf 25801293852) (lf 25416259227) (lf 25416259227)) (node (lf 128723) (lf 8458842824288314) (lf 128723) (lf 128723)) (node (lf 211225) (lf 6696731814679564) (lf 211225) (lf 211225)))) (node (node (node (lf 51726981) (lf 221525) (lf 8315214016566292) (lf 51726981)) (node (lf 14105727525) (lf 13213483690000) (lf 14105727525) (lf 14105727525)) (node (lf 50691260) (lf 11979749611560) (lf 50691260) (lf 50691260)) (node (lf 32407670441) (lf 14522665423892) (lf 32407670441) (lf 32407670441))) (node (node (lf 4830535838627795972) (lf 13425302336536) (lf 8597240898675748) (lf 4830535838627795972)) (node (lf 14910510607) (lf 11977603701784) (lf 14910510607) (lf 14910510607)) (node (lf 8247326714725514) (lf 24979728428) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8460704723606702) (lf 16247776401468) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 47001235) (lf 25007256620) (lf 8597241703982122) (lf 47001235)) (node (lf 15719492133) (lf 24441804828) (lf 15719492133) (lf 15719492133)) (node (lf 109141) (lf 16516059815982) (lf 109141) (lf 109141)) (node (lf 64346845) (lf 8175711867140104) (lf 64346845) (lf 64346845))) (node (node (lf 15281266963598) (lf 32263434352) (lf 8389848737566780) (lf 15281266963598)) (node (lf 8202775069) (lf 34124394524) (lf 8202775069) (lf 8202775069)) (node (lf 6381115388755739682) (lf 8458843629594688) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 207141) (lf 8315762698642444) (lf 207141) (lf 207141)))) (node (node (node (lf 70153) (lf 202089) (lf 14318922922004) (lf 70153)) (node (lf 14373640747) (lf 14038132103184) (lf 14373640747) (lf 14373640747)) (node (lf 30791797381) (lf 13766462826536) (lf 30791797381) (lf 30791797381)) (node (lf 65919723) (lf 15348377084964) (lf 65919723) (lf 65919723))) (node (node (lf 6316367367) (lf 25812566044) (lf 16795512662052) (lf 6316367367)) (node (lf 16378768215182) (lf 17475181242392) (lf 16378768215182) (lf 16378768215182)) (node (lf 29717011085) (lf 16517668303916) (lf 29717011085) (lf 29717011085)) (node (lf 32409246417) (lf 8172413332232200) (lf 32409246417) (lf 32409246417))) (node (node (lf 28494080658) (lf 26218096686) (lf 12943168136240) (lf 28494080658)) (node (lf 48064167) (lf 16516057685020) (lf 48064167) (lf 48064167)) (node (lf 60951) (lf 16519547359284) (lf 60951) (lf 60951)) (node (lf 17557085609182) (lf 5850795049756684) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 33297) (lf 11564209944592) (lf 33297) (lf 33297)) (node (lf 17062723103) (lf 13215362734110) (lf 17062723103) (lf 17062723103)) (node (lf 117349) (lf 15343269451784) (lf 117349) (lf 117349)) (node (lf 208177) (lf 8319473550413836) (lf 208177) (lf 208177))))) (node (node (node (node (lf 71303) (lf 205119) (lf 6909075267811342) (lf 71303)) (node (lf 30645766818) (lf 8455126335372304) (lf 30645766818) (lf 30645766818)) (node (lf 34276212407) (lf 6767927609027614) (lf 34276212407) (lf 34276212407)) (node (lf 60132005) (lf 15346760174604) (lf 60132005) (lf 60132005))) (node (node (lf 5921439234722948) (lf 199555) (lf 8314941286140964) (lf 5921439234722948)) (node (lf 14645746219) (lf 17475181230104) (lf 14645746219) (lf 14645746219)) (node (lf 14112033289) (lf 7050091124785192) (lf 14112033289) (lf 14112033289)) (node (lf 63298253) (lf 14525087119402) (lf 63298253) (lf 63298253))) (node (node (lf 7259959083474570) (lf 13425303909406) (lf 6697285060158502) (lf 7259959083474570)) (node (lf 5480322201191733288) (lf 8953343619162136) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 27836386959) (lf 28485658668) (lf 27836386959) (lf 27836386959)) (node (lf 13096641922902068) (lf 8314800089090056) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 40185481) (lf 13425310200886) (lf 31729965104) (lf 40185481)) (node (lf 8202774059) (lf 13219120837660) (lf 8202774059) (lf 8202774059)) (node (lf 42523) (lf 8458842287417398) (lf 42523) (lf 42523)) (node (lf 208131) (lf 8596275604768780) (lf 208131) (lf 208131)))) (node (node (node (lf 9710085) (lf 215373) (lf 8385170444404756) (lf 9710085)) (node (lf 8104935923207842) (lf 13213483685904) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8950050334534814) (lf 13765133242398) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 119401) (lf 16385202773004) (lf 119401) (lf 119401))) (node (node (lf 53288587) (lf 20418672664) (lf 13491046998052) (lf 53288587)) (node (lf 14911036971) (lf 7048439709847576) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701663940) (lf 16515254509608) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32409243311) (lf 31193878576) (lf 32409243311) (lf 32409243311))) (node (node (lf 28089589385) (lf 13425306530856) (lf 12942094393386) (lf 28089589385)) (node (lf 12806297306258) (lf 22560133148) (lf 12806297306258) (lf 12806297306258)) (node (lf 32401365649) (lf 6768204634420270) (lf 32401365649) (lf 32401365649)) (node (lf 130811) (lf 13074970468360) (lf 130811) (lf 130811))) (node (node (lf 16005645) (lf 14594751899712) (lf 16795516332082) (lf 16005645)) (node (lf 33738815147) (lf 17481623703580) (lf 33738815147) (lf 33738815147)) (node (lf 128667) (lf 8953348182564922) (lf 128667) (lf 128667)) (node (lf 215325) (lf 8596687921632268) (lf 215325) (lf 215325)))) (node (node (node (lf 10228231) (lf 218455) (lf 13076581081108) (lf 10228231)) (node (lf 22726658697) (lf 12526303603728) (lf 22726658697) (lf 22726658697)) (node (lf 104131) (lf 13216704911400) (lf 104131) (lf 104131)) (node (lf 32407655081) (lf 15349715073044) (lf 32407655081) (lf 32407655081))) (node (node (lf 27552717445) (lf 26213891100) (lf 8175715625236516) (lf 27552717445)) (node (lf 25681548967) (lf 8456226920750104) (lf 25681548967) (lf 25681548967)) (node (lf 22829382014020) (lf 31483948) (lf 22829382014020) (lf 22829382014020)) (node (lf 123505) (lf 16383605267518) (lf 123505) (lf 123505))) (node (node (lf 7121152531) (lf 27400362019) (lf 8175716430542890) (lf 7121152531)) (node (lf 10844766129644564) (lf 27669321756) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 23380213670932) (lf 16517131430964) (lf 23380213670932) (lf 23380213670932)) (node (lf 33618516188) (lf 8316586795498504) (lf 33618516188) (lf 33618516188))) (node (node (lf 8141329) (lf 10464695169040) (lf 8317006360119358) (lf 8141329)) (node (lf 5694805928496355356) (lf 6415121812836382) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 117443) (lf 8953348987871296) (lf 117443) (lf 117443)) (node (lf 202023) (lf 8175712404011020) (lf 202023) (lf 202023)))) (node (node (node (lf 4758336132710927364) (lf 200045) (lf 8386957150813204) (lf 4758336132710927364)) (node (lf 25144678027) (lf 16512033284112) (lf 25144678027) (lf 25144678027)) (node (lf 8036632260609156) (lf 17477328726056) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62772939) (lf 15349987703844) (lf 62772939) (lf 62772939))) (node (node (lf 23526186635) (lf 27700010012) (lf 8601226628356132) (lf 23526186635)) (node (lf 8737021485) (lf 12527377345560) (lf 8737021485) (lf 8737021485)) (node (lf 31867640461) (lf 14044563013676) (lf 31867640461) (lf 31867640461)) (node (lf 16593399697616) (lf 14312745737224) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 8139287) (lf 13426113413166) (lf 15966836646960) (lf 8139287)) (node (lf 50163351) (lf 24979728412) (lf 50163351) (lf 50163351)) (node (lf 111303) (lf 27411912756) (lf 111303) (lf 111303)) (node (lf 8989227831901374) (lf 6624851241478156) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 22051) (lf 12526286288912) (lf 22051) (lf 22051)) (node (lf 8471207455) (lf 21237880862) (lf 8471207455) (lf 8471207455)) (node (lf 27576869) (lf 15346759126024) (lf 27576869) (lf 27576869)) (node (lf 211253) (lf 10189554067470) (lf 211253) (lf 211253)))))) (node (node (node (node (node (lf 9733) (lf 213303) (lf 6625951021549582) (lf 9733)) (node (lf 91811) (lf 14587878455312) (lf 91811) (lf 91811)) (node (lf 17062194719) (lf 6767377853209630) (lf 17062194719) (lf 17062194719)) (node (lf 30722597) (lf 14525346642952) (lf 30722597) (lf 30722597))) (node (node (lf 20573393543) (lf 204143) (lf 16795508467732) (lf 20573393543)) (node (lf 16103756350602) (lf 20412643352) (lf 16103756350602) (lf 16103756350602)) (node (lf 54366919) (lf 7471616398224424) (lf 54366919) (lf 54366919)) (node (lf 121453) (lf 16385209064484) (lf 121453) (lf 121453))) (node (node (lf 23529857679) (lf 31491612) (lf 8174478943081510) (lf 23529857679)) (node (lf 15179472425) (lf 8949632767390744) (lf 15179472425) (lf 15179472425)) (node (lf 8318657665534092) (lf 17480549957676) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 30729779) (lf 14313551046664) (lf 30729779) (lf 30729779))) (node (node (lf 40185479) (lf 24470383668) (lf 27966601264) (lf 40185479)) (node (lf 8668436843023510) (lf 31483932) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108183) (lf 34124394548) (lf 108183) (lf 108183)) (node (lf 65089) (lf 8595176093132812) (lf 65089) (lf 65089)))) (node (node (node (lf 99979) (lf 202053) (lf 8390117441460238) (lf 99979)) (node (lf 13838864935) (lf 6415119933788176) (lf 13838864935) (lf 13838864935)) (node (lf 25684700831) (lf 6768202486936606) (lf 25684700831) (lf 25684700831)) (node (lf 29150759) (lf 14523737072652) (lf 29150759) (lf 29150759))) (node (node (lf 7048439728771716) (lf 215423) (lf 6626366291203108) (lf 7048439728771716)) (node (lf 8200149517) (lf 6414433812757528) (lf 8200149517) (lf 8200149517)) (node (lf 31327621831) (lf 13216719601704) (lf 31327621831) (lf 31327621831)) (node (lf 17074802223) (lf 15971283161130) (lf 17074802223) (lf 17074802223))) (node (node (lf 4464141) (lf 16518888349726) (lf 6909078489036838) (lf 4464141)) (node (lf 7933291059) (lf 21220047900) (lf 7933291059) (lf 7933291059)) (node (lf 8389164252632206) (lf 12530312833070) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 31780407) (lf 6696456399899656) (lf 31780407) (lf 31780407))) (node (node (lf 79387) (lf 26220228662) (lf 16386939738160) (lf 79387)) (node (lf 25685227187) (lf 24995984412) (lf 25685227187) (lf 25685227187)) (node (lf 113355) (lf 7472306008916026) (lf 113355) (lf 113355)) (node (lf 201993) (lf 14315968023564) (lf 201993) (lf 201993)))) (node (node (node (lf 43324037) (lf 216399) (lf 8314939138657300) (lf 43324037)) (node (lf 6587436581) (lf 16512031152144) (lf 6587436581) (lf 6587436581)) (node (lf 17071665) (lf 8950870523287582) (lf 17071665) (lf 17071665)) (node (lf 6489413298765219912) (lf 29967802382) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 10339228171) (lf 11979106311192) (lf 16789594464292) (lf 10339228171)) (node (lf 14914708015) (lf 12527360038936) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701662856) (lf 12805191785516) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34288293551) (lf 15349993995324) (lf 34288293551) (lf 34288293551))) (node (node (lf 27955371144) (lf 17480963652648) (lf 16240641859626) (lf 27955371144)) (node (lf 8201201189) (lf 13216704909340) (lf 8201201189) (lf 8201201189)) (node (lf 16520780026000) (lf 8457466824130606) (lf 16520780026000) (lf 16520780026000)) (node (lf 66975467) (lf 6626912288924680) (lf 66975467) (lf 66975467))) (node (node (lf 16530959) (lf 17480969944128) (lf 8176268602279996) (lf 16530959)) (node (lf 8809037429298330) (lf 17482160576540) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114383) (lf 8950600208781376) (lf 114383) (lf 114383)) (node (lf 218399) (lf 27954012172) (lf 218399) (lf 218399)))) (node (node (node (lf 43848327) (lf 220075) (lf 16375128547348) (lf 43848327)) (node (lf 44386953) (lf 8949631693648912) (lf 44386953) (lf 44386953)) (node (lf 5840189336935760900) (lf 6556272961281064) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 16524007018664) (lf 14522132745252) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 27417449604) (lf 26218093596) (lf 8175853064191012) (lf 27417449604)) (node (lf 32123999887) (lf 13214557431832) (lf 32123999887) (lf 32123999887)) (node (lf 28105348749) (lf 14043220831276) (lf 28105348749) (lf 28105348749)) (node (lf 15195755057) (lf 5779876012365832) (lf 15195755057) (lf 15195755057))) (node (node (lf 11422415381) (lf 32255041580) (lf 8316591358901290) (lf 11422415381)) (node (lf 15988452903) (lf 23367539740) (lf 15988452903) (lf 15988452903)) (node (lf 32939281045) (lf 24995984436) (lf 32939281045) (lf 32939281045)) (node (lf 32811104444) (lf 16383188458504) (lf 32811104444) (lf 32811104444))) (node (node (lf 33311) (lf 6765864145661968) (lf 16386428558440) (lf 33311)) (node (lf 8740697655) (lf 8455815409192990) (lf 8740697655) (lf 8740697655)) (node (lf 124651) (lf 16520086347852) (lf 124651) (lf 124651)) (node (lf 199979) (lf 8175849842965516) (lf 199979) (lf 199979))))) (node (node (node (node (lf 34315) (lf 212283) (lf 6274519614903310) (lf 34315)) (node (lf 13569907237) (lf 5921851526102032) (lf 13569907237) (lf 13569907237)) (node (lf 5733016363414871070) (lf 12528165349406) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 61196997) (lf 15972884860936) (lf 61196997) (lf 61196997))) (node (node (lf 22720877189) (lf 199029) (lf 11429457447972) (lf 22720877189)) (node (lf 8200149547) (lf 12802238986264) (lf 8200149547) (lf 8200149547)) (node (lf 54365831) (lf 7049678807921704) (lf 54365831) (lf 54365831)) (node (lf 12814822679300140) (lf 15347303863334) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 27824823947) (lf 21918930974) (lf 12941557522470) (lf 27824823947)) (node (lf 8737020457) (lf 13214572118040) (lf 8737020457) (lf 8737020457)) (node (lf 22962927864846) (lf 26875039788) (lf 22962927864846) (lf 22962927864846)) (node (lf 64874163) (lf 5992631513925640) (lf 64874163) (lf 64874163))) (node (node (lf 41758343) (lf 26222821428) (lf 16792815695920) (lf 41758343)) (node (lf 50680473) (lf 13768341875740) (lf 50680473) (lf 50680473)) (node (lf 102039) (lf 8949636793922614) (lf 102039) (lf 102039)) (node (lf 57921) (lf 6274107029604364) (lf 57921) (lf 57921)))) (node (node (node (lf 68101) (lf 197959) (lf 6274108103346196) (lf 68101)) (node (lf 5299825683971458054) (lf 8455813530144784) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275686047) (lf 8949633572697118) (lf 34275686047) (lf 34275686047)) (node (lf 61197991) (lf 15349981412364) (lf 61197991) (lf 61197991))) (node (node (lf 11279883) (lf 13423689620496) (lf 8174478674646052) (lf 11279883)) (node (lf 14645746213) (lf 7469964983286808) (lf 14645746213) (lf 14645746213)) (node (lf 28104297097) (lf 7472853348814888) (lf 28104297097) (lf 28104297097)) (node (lf 6597710796860988462) (lf 16795916888106) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 12853775) (lf 26216519720) (lf 8386822127777830) (lf 12853775)) (node (lf 5516420955310679586) (lf 13765120637980) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32401366733) (lf 23385368622) (lf 32401366733) (lf 32401366733)) (node (lf 66973415) (lf 6626362533106696) (lf 66973415) (lf 66973415))) (node (node (lf 41760395) (lf 26221277242) (lf 14318930786354) (lf 41760395)) (node (lf 25416263339) (lf 14182002491420) (lf 25416263339) (lf 25416263339)) (node (lf 128735) (lf 13768891338810) (lf 128735) (lf 128735)) (node (lf 199949) (lf 11701114131468) (lf 199949) (lf 199949)))) (node (node (node (lf 51714693) (lf 214357) (lf 6626364143719444) (lf 51714693)) (node (lf 14105727527) (lf 8456225847008272) (lf 14105727527) (lf 14105727527)) (node (lf 33341) (lf 16513912332318) (lf 33341) (lf 33341)) (node (lf 6489413298765205544) (lf 14521860114452) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10346570253) (lf 12528862129176) (lf 14317584933924) (lf 10346570253)) (node (lf 14910510631) (lf 16513104893976) (lf 14910510631) (lf 14910510631)) (node (lf 61709003) (lf 23385365548) (lf 61709003) (lf 61709003)) (node (lf 34288279215) (lf 15972898492476) (lf 34288279215) (lf 34288279215))) (node (node (lf 39660179) (lf 51144748) (lf 14317586506794) (lf 39660179)) (node (lf 15717393957) (lf 17477328719900) (lf 15717393957) (lf 15717393957)) (node (lf 108227) (lf 14179597589550) (lf 108227) (lf 108227)) (node (lf 65923821) (lf 6697968228399112) (lf 65923821) (lf 65923821))) (node (node (lf 25677344399) (lf 17482447125582) (lf 16245763135548) (lf 25677344399)) (node (lf 8740173357) (lf 17483234322460) (lf 8740173357) (lf 8740173357)) (node (lf 54885) (lf 8950875086690368) (lf 54885) (lf 54885)) (node (lf 199973) (lf 16786373238796) (lf 199973) (lf 199973)))) (node (node (node (lf 43855495) (lf 209251) (lf 14317580739604) (lf 43855495)) (node (lf 15965644998792) (lf 13213498376208) (lf 15965644998792) (lf 15965644998792)) (node (lf 28641168005) (lf 8948810281147432) (lf 28641168005) (lf 28641168005)) (node (lf 29152843) (lf 28362956836) (lf 29152843) (lf 29152843))) (node (node (lf 10611335695) (lf 26220194844) (lf 15970878935076) (lf 10611335695)) (node (lf 32128196239) (lf 14588952209432) (lf 32128196239) (lf 32128196239)) (node (lf 31864494789) (lf 17479207775276) (lf 31864494789) (lf 31864494789)) (node (lf 29678129) (lf 6624300948789256) (lf 29678129) (lf 29678129))) (node (node (lf 28628560531) (lf 51179564) (lf 8319477576945706) (lf 28628560531)) (node (lf 10915271640894486) (lf 14042147085340) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 8600133718083732) (lf 16518473613364) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34291445439) (lf 6624438924614668) (lf 34291445439) (lf 34291445439))) (node (node (lf 33309) (lf 10464719286288) (lf 33309) (lf 33309)) (node (lf 8740695599) (lf 21220055070) (lf 8740695599) (lf 8740695599)) (node (lf 124579) (lf 17483234340948) (lf 124579) (lf 124579)) (node (lf 201009) (lf 8316999649232908) (lf 201009) (lf 201009))))) (node (node (node (node (lf 75397) (lf 198973) (lf 16236883763214) (lf 75397)) (node (lf 5263726380768838660) (lf 6555170228419600) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 34276212411) (lf 21237884958) (lf 34276212411) (lf 34276212411)) (node (lf 62245541) (lf 14521858017292) (lf 62245541) (lf 62245541))) (node (node (lf 27017945737) (lf 213369) (lf 6907566392101924) (lf 27017945737)) (node (lf 6051088909) (lf 14588952197144) (lf 6051088909) (lf 6051088909)) (node (lf 14112034373) (lf 8457053701960744) (lf 14112034373) (lf 14112034373)) (node (lf 62248653) (lf 28364529706) (lf 62248653) (lf 62248653))) (node (node (lf 6132957785691270) (lf 26213902366) (lf 16240104988710) (lf 6132957785691270)) (node (lf 15179471377) (lf 14588961663000) (lf 15179471377) (lf 15179471377)) (node (lf 28105873039) (lf 17482160576556) (lf 28105873039) (lf 28105873039)) (node (lf 15733664309) (lf 6907425195051016) (lf 15733664309) (lf 15733664309))) (node (node (lf 6564361) (lf 34134096948) (lf 27968702512) (lf 6564361)) (node (lf 50417816) (lf 16517131430940) (lf 50417816) (lf 50417816)) (node (lf 56994457) (lf 13768354467894) (lf 56994457) (lf 56994457)) (node (lf 201607) (lf 8174063136557068) (lf 201607) (lf 201607)))) (node (node (node (lf 5511685) (lf 214345) (lf 14315701684244) (lf 5511685)) (node (lf 31052354215) (lf 19341006864) (lf 31052354215) (lf 31052354215)) (node (lf 34275679903) (lf 8457464676646942) (lf 34275679903) (lf 34275679903)) (node (lf 64868007) (lf 15972885909516) (lf 64868007) (lf 64868007))) (node (node (lf 53287563) (lf 17480957361168) (lf 12254091698212) (lf 53287563)) (node (lf 6589011495) (lf 11565284741144) (lf 6589011495) (lf 6589011495)) (node (lf 29180138121) (lf 14178792283176) (lf 29180138121) (lf 29180138121)) (node (lf 32409245359) (lf 29980392496) (lf 32409245359) (lf 32409245359))) (node (node (lf 12853769) (lf 12529536101416) (lf 8319477040074790) (lf 12853769)) (node (lf 32664022707) (lf 16513910193180) (lf 32664022707) (lf 32664022707)) (node (lf 32401366673) (lf 8456779629358126) (lf 32401366673) (lf 32401366673)) (node (lf 31779433) (lf 8385581150655496) (lf 31779433) (lf 31779433))) (node (node (lf 12803069781130) (lf 14044996081728) (lf 8175854943239218) (lf 12803069781130)) (node (lf 33738290859) (lf 17480549957660) (lf 33738290859) (lf 33738290859)) (node (lf 108187) (lf 14593525065786) (lf 108187) (lf 108187)) (node (lf 218393) (lf 6907838048785420) (lf 218393) (lf 218393)))) (node (node (node (lf 6907426824589445) (lf 210263) (lf 8596688995374100) (lf 6907426824589445)) (node (lf 14103628297) (lf 16512031156240) (lf 14103628297) (lf 14103628297)) (node (lf 35395) (lf 22562232360) (lf 35395) (lf 35395)) (node (lf 32407669449) (lf 28358762516) (lf 32407669449) (lf 32407669449))) (node (node (lf 4830535840238408708) (lf 13426107645976) (lf 6697971986495524) (lf 4830535840238408708)) (node (lf 14914706983) (lf 6415533324393496) (lf 14914706983) (lf 14914706983)) (node (lf 105037) (lf 25786607660) (lf 105037) (lf 105037)) (node (lf 8953355324464302) (lf 16795921606716) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 47003283) (lf 26221245484) (lf 6697972791801898) (lf 47003283)) (node (lf 15719492117) (lf 24979724316) (lf 15719492117) (lf 15719492117)) (node (lf 15725791765) (lf 8953346571952174) (lf 15725791765) (lf 15725791765)) (node (lf 64346813) (lf 8316449356544008) (lf 64346813) (lf 64346813))) (node (node (lf 15281266961550) (lf 17487002139760) (lf 8390123615475772) (lf 15281266961550)) (node (lf 8202770973) (lf 11566090047518) (lf 8202770973) (lf 8202770973)) (node (lf 118501) (lf 14594330372160) (lf 118501) (lf 118501)) (node (lf 208165) (lf 8597237677450252) (lf 208165) (lf 208165)))) (node (node (node (lf 9804456457) (lf 207209) (lf 8316450967156756) (lf 9804456457)) (node (lf 5370334616419582986) (lf 8950868644239376) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036632798268098) (lf 14591099693096) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62248651) (lf 14525085546532) (lf 62248651) (lf 62248651))) (node (node (lf 10615537167) (lf 26222821404) (lf 8319476771639332) (lf 10615537167)) (node (lf 16380782793870) (lf 7190139271932952) (lf 16380782793870) (lf 16380782793870)) (node (lf 31864494733) (lf 24995984428) (lf 31864494733) (lf 31864494733)) (node (lf 32409244369) (lf 8313150821636104) (lf 32409244369) (lf 32409244369))) (node (node (lf 28493292676) (lf 12530341407790) (lf 13080607614000) (lf 28493292676)) (node (lf 48064151) (lf 23385365532) (lf 48064151) (lf 48064151)) (node (lf 23517920267286) (lf 26875039796) (lf 23517920267286) (lf 23517920267286)) (node (lf 17557085600958) (lf 5991532539160588) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 10137501241978896) (lf 19338901520) (lf 10137501241978896) (lf 10137501241978896)) (node (lf 8471211567) (lf 13765120645150) (lf 8471211567) (lf 8471211567)) (node (lf 28627557) (lf 14519709476872) (lf 28627557) (lf 28627557)) (node (lf 197939) (lf 8600948529221644) (lf 197939) (lf 197939))))) (node (node (node (node (lf 75399) (lf 209815) (lf 14318921349134) (lf 75399)) (node (lf 15690632610948) (lf 10877036149776) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954180767) (lf 7471615056047134) (lf 25954180767) (lf 25954180767)) (node (lf 118375) (lf 14522663326732) (lf 118375) (lf 118375))) (node (node (lf 7047339141565572) (lf 201607) (lf 8385310030842916) (lf 7047339141565572)) (node (lf 14641550861) (lf 5921852599843864) (lf 14641550861) (lf 14641550861)) (node (lf 22553966185540) (lf 7190828614189096) (lf 22553966185540) (lf 22553966185540)) (node (lf 62245581) (lf 15349720840234) (lf 62245581) (lf 62245581))) (node (node (lf 7259959083474566) (lf 13216058474526) (lf 8175028698899494) (lf 7259959083474566)) (node (lf 5480321169996402704) (lf 17475181277208) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 32132404879) (lf 17483234322476) (lf 32132404879) (lf 32132404879)) (node (lf 64349909) (lf 8596275067897864) (lf 64349909) (lf 64349909))) (node (node (lf 40184457) (lf 13426115510326) (lf 31998401584) (lf 40184457)) (node (lf 8471209515) (lf 13768878748700) (lf 8471209515) (lf 8471209515)) (node (lf 38427) (lf 14592988194870) (lf 38427) (lf 38427)) (node (lf 209815) (lf 5992769489751052) (lf 209815) (lf 209815)))) (node (node (node (lf 18098693) (lf 216397) (lf 8596276678510612) (lf 18098693)) (node (lf 8104385361822854) (lf 13763241596944) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8950050334530718) (lf 8950595645378590) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 16270021193) (lf 16795909023756) (lf 16270021193) (lf 16270021193))) (node (node (lf 44906123) (lf 26212317208) (lf 27960303652) (lf 44906123)) (node (lf 8468586023) (lf 11565304664088) (lf 8468586023) (lf 8468586023)) (node (lf 7614145052117128) (lf 8953345766645800) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288819919) (lf 31197024304) (lf 34288819919) (lf 34288819919))) (node (node (lf 28089588361) (lf 13216730873896) (lf 13079533871146) (lf 28089588361)) (node (lf 16655125669538) (lf 11979749609500) (lf 16655125669538) (lf 16655125669538)) (node (lf 32401363601) (lf 8457054507267118) (lf 32401363601) (lf 32401363601)) (node (lf 128755) (lf 27952963592) (lf 128755) (lf 128755))) (node (node (lf 8194894349) (lf 16518897262656) (lf 6909218880781372) (lf 8194894349)) (node (lf 25145726619) (lf 14183613110300) (lf 25145726619) (lf 25145726619)) (node (lf 8811378329097370) (lf 17479744679994) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 217373) (lf 12250870472716) (lf 217373) (lf 217373)))) (node (node (node (lf 18616839) (lf 210267) (lf 13488899514388) (lf 18616839)) (node (lf 31317118629) (lf 8949356815739920) (lf 31317118629) (lf 31317118629)) (node (lf 100933) (lf 22580058152) (lf 100933) (lf 100933)) (node (lf 16524007557320) (lf 14526155098132) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 19364385924) (lf 26216517660) (lf 8316453114640420) (lf 19364385924)) (node (lf 23533014671) (lf 11977621527576) (lf 23533014671) (lf 23533014671)) (node (lf 22825220474892) (lf 34124359724) (lf 22825220474892) (lf 22825220474892)) (node (lf 15195757161) (lf 16385215880254) (lf 15195757161) (lf 15195757161))) (node (node (lf 11422411283) (lf 27423184940) (lf 8316453919946794) (lf 11422411283)) (node (lf 10844765189326868) (lf 28476200988) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 11970669399541780) (lf 24459111476) (lf 11970669399541780) (lf 11970669399541780)) (node (lf 33618516156) (lf 8386955540200456) (lf 33618516156) (lf 33618516156))) (node (node (lf 17055261) (lf 5569595485728784) (lf 8319480261300286) (lf 17055261)) (node (lf 11122667829094444) (lf 6555859302240286) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 120551) (lf 17480549986368) (lf 120551) (lf 120551)) (node (lf 204071) (lf 8316449893414924) (lf 204071) (lf 204071)))) (node (node (node (lf 4758337232222555140) (lf 203117) (lf 8598063384919060) (lf 4758337232222555140)) (node (lf 31590276779) (lf 8953342545420304) (lf 31590276779) (lf 31590276779)) (node (lf 8036632797480068) (lf 6556822717099048) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62772907) (lf 15971281588260) (lf 62772907) (lf 62772907))) (node (node (lf 27821153931) (lf 28505319452) (lf 11704603792422) (lf 27821153931)) (node (lf 6589012497) (lf 8949357889481752) (lf 6589012497) (lf 6589012497)) (node (lf 8318658068976836) (lf 14182002491436) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408983760) (lf 5780425768183816) (lf 32408983760) (lf 32408983760))) (node (node (lf 14430743) (lf 14591925725230) (lf 16241715602480) (lf 14430743)) (node (lf 48058007) (lf 25786607644) (lf 48058007) (lf 48058007)) (node (lf 126681) (lf 27680349236) (lf 126681) (lf 126681)) (node (lf 33354353) (lf 6695219986180108) (lf 33354353) (lf 33354353))) (node (node (lf 26147) (lf 12801165244432) (lf 26147) (lf 26147)) (node (lf 17062196783) (lf 17475986544670) (lf 17062196783) (lf 17062196783)) (node (lf 30726757) (lf 14522662278152) (lf 30726757) (lf 30726757)) (node (lf 214325) (lf 8313701382760462) (lf 214325) (lf 214325)))))) (node (node (node (node (node (lf 5639) (lf 214327) (lf 8314800894396430) (lf 5639)) (node (lf 84517) (lf 16512031143952) (lf 84517) (lf 84517)) (node (lf 17062190623) (lf 7471065300229150) (lf 17062190623) (lf 17062190623)) (node (lf 26511909) (lf 28374536200) (lf 26511909) (lf 26511909))) (node (node (lf 22720877191) (lf 205711) (lf 8319474624155668) (lf 22720877191)) (node (lf 16105366963338) (lf 11977602119704) (lf 16105366963338) (lf 16105366963338)) (node (lf 60658375) (lf 8456778824051752) (lf 60658375) (lf 60658375)) (node (lf 14657821229) (lf 16795915315236) (lf 14657821229) (lf 14657821229))) (node (node (lf 27824824975) (lf 51179548) (lf 8315216432485414) (lf 27824824975)) (node (lf 8737021457) (lf 7190826466705432) (lf 8737021457) (lf 8737021457)) (node (lf 8318658068973708) (lf 14045636759596) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 64875251) (lf 8313700577454088) (lf 64875251) (lf 64875251))) (node (node (lf 48050839) (lf 26220194868) (lf 15968178829360) (lf 48050839)) (node (lf 50687657) (lf 34124359708) (lf 50687657) (lf 50687657)) (node (lf 126687) (lf 7471893155181622) (lf 126687) (lf 126687)) (node (lf 62065) (lf 5851894561392652) (lf 62065) (lf 62065)))) (node (node (node (lf 83603) (lf 204101) (lf 5851895635134484) (lf 83603)) (node (lf 5298136284355380230) (lf 6555857423192080) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34275686071) (lf 7471889933956126) (lf 34275686071) (lf 34275686071)) (node (lf 62771943) (lf 14525079255052) (lf 62771943) (lf 62771943))) (node (node (lf 71179) (lf 26210220048) (lf 6696735035905060) (lf 71179)) (node (lf 14645748269) (lf 6555171302161432) (lf 14645748269) (lf 14645748269)) (node (lf 31325523593) (lf 8950047231737896) (lf 31325523593) (lf 31325523593)) (node (lf 17074789935) (lf 16246161070122) (lf 17074789935) (lf 17074789935))) (node (node (lf 6581132813) (lf 26213937182) (lf 14318927640614) (lf 6581132813)) (node (lf 15449483827) (lf 12528165338140) (lf 15449483827) (lf 15449483827)) (node (lf 8389164252630158) (lf 12805191788590) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33353271) (lf 14315966974984) (lf 33353271) (lf 33353271))) (node (node (lf 15481371) (lf 17479217511478) (lf 16799258171440) (lf 15481371)) (node (lf 25685227179) (lf 17479744648220) (lf 25685227179) (lf 25685227179)) (node (lf 128733) (lf 8457468434743354) (lf 128733) (lf 128733)) (node (lf 206089) (lf 8174200575511564) (lf 206089) (lf 206089)))) (node (node (node (lf 51712645) (lf 221519) (lf 8596414117465108) (lf 51712645)) (node (lf 5513169417) (lf 19358832656) (lf 5513169417) (lf 5513169417)) (node (lf 17071665) (lf 8458839066191902) (lf 17071665) (lf 17071665)) (node (lf 6489413298765219880) (lf 14525348215822) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 3896777221) (lf 13423691717656) (lf 6626916047021092) (lf 3896777221)) (node (lf 14911036943) (lf 12802238994456) (lf 14911036943) (lf 14911036943)) (node (lf 20748875) (lf 14042147085356) (lf 20748875) (lf 20748875)) (node (lf 32139746991) (lf 14526165583932) (lf 32139746991) (lf 32139746991))) (node (node (lf 27955370120) (lf 23396637740) (lf 16790399770666) (lf 27955370120)) (node (lf 8201201173) (lf 13766462820380) (lf 8201201173) (lf 8201201173)) (node (lf 16520779501712) (lf 13217524908078) (lf 16520779501712) (lf 16520779501712)) (node (lf 66975419) (lf 6908387267732488) (lf 66975419) (lf 66975419))) (node (node (lf 10066995192540174) (lf 26894725192) (lf 8317006091683900) (lf 10066995192540174)) (node (lf 8809174868251802) (lf 27680349212) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 130783) (lf 7473131447949376) (lf 130783) (lf 130783)) (node (lf 220447) (lf 15961736372236) (lf 220447) (lf 220447)))) (node (node (node (lf 39657095) (lf 197987) (lf 16787446980628) (lf 39657095)) (node (lf 61166245) (lf 7190825392963600) (lf 61166245) (lf 61166245)) (node (lf 28642218693) (lf 6767379195386920) (lf 28642218693) (lf 28642218693)) (node (lf 120427) (lf 15346766466084) (lf 120427) (lf 120427))) (node (node (lf 27418237572) (lf 42756124) (lf 8316590553594916) (lf 27418237572)) (node (lf 25681546895) (lf 13764315342872) (lf 25681546895) (lf 25681546895)) (node (lf 31863445189) (lf 14592978742316) (lf 31863445189) (lf 31863445189)) (node (lf 29679153) (lf 5850244757067784) (lf 29679153) (lf 29679153))) (node (node (lf 11422411269) (lf 31479843) (lf 8598066337709098) (lf 11422411269)) (node (lf 10911423350197270) (lf 12530312829980) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 8600134121530564) (lf 17479744648244) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 130687) (lf 16795505321992) (lf 130687) (lf 130687))) (node (node (lf 7614993) (lf 7188076613873680) (lf 16386965429356) (lf 7614993)) (node (lf 8740697647) (lf 11566109970462) (lf 8740697647) (lf 8740697647)) (node (lf 120515) (lf 8953350598484044) (lf 120515) (lf 120515)) (node (lf 203051) (lf 8316587332369420) (lf 203051) (lf 203051))))) (node (node (node (node (lf 4650039322884967428) (lf 215355) (lf 6626363338413070) (lf 4650039322884967428)) (node (lf 5262036981152760836) (lf 10877016226832) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25954186935) (lf 12803044304926) (lf 25954186935) (lf 25954186935)) (node (lf 61196965) (lf 16246152157192) (lf 61196965) (lf 61196965))) (node (node (lf 27015844485) (lf 205173) (lf 6274247689784356) (lf 27015844485)) (node (lf 6588487181) (lf 13214557419544) (lf 6588487181) (lf 6588487181)) (node (lf 60657287) (lf 7190416297325608) (lf 60657287) (lf 60657287)) (node (lf 6561189211801688108) (lf 29974093862) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 23529856647) (lf 26213898270) (lf 13078997000230) (lf 23529856647)) (node (lf 6588486161) (lf 8950045084254232) (lf 6588486161) (lf 6588486161)) (node (lf 22967089927182) (lf 17481623703596) (lf 22967089927182) (lf 22967089927182)) (node (lf 65922739) (lf 11288260397064) (lf 65922739) (lf 65922739))) (node (node (lf 48053911) (lf 32255041588) (lf 27967126576) (lf 48053911)) (node (lf 50425000) (lf 14043220831260) (lf 50425000) (lf 50425000)) (node (lf 126615) (lf 8457467897872438) (lf 126615) (lf 126615)) (node (lf 197891) (lf 6625950753114124) (lf 197891) (lf 197891)))) (node (node (node (lf 3412485) (lf 209223) (lf 6625951826855956) (lf 3412485)) (node (lf 24607806119) (lf 11564230922256) (lf 24607806119) (lf 24607806119)) (node (lf 25683648159) (lf 7050089782607902) (lf 25683648159) (lf 25683648159)) (node (lf 64872167) (lf 14526153000972) (lf 64872167) (lf 64872167))) (node (node (lf 37558923) (lf 26210232336) (lf 8315216164049956) (lf 37558923)) (node (lf 14641547789) (lf 8455127409114136) (lf 14641547789) (lf 14641547789)) (node (lf 31329718981) (lf 8950596987555880) (lf 31329718981) (lf 31329718981)) (node (lf 6597710796859939886) (lf 28369254448) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 4463113) (lf 11979780283432) (lf 14319196077094) (lf 4463113)) (node (lf 5516420955041973266) (lf 14039999593500) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28105874065) (lf 17478134032430) (lf 28105874065) (lf 28105874065)) (node (lf 66973367) (lf 6696731277808648) (lf 66973367) (lf 66973367))) (node (node (lf 49102491) (lf 17479754382394) (lf 8316454993688626) (lf 49102491)) (node (lf 25416263323) (lf 14594320924700) (lf 25416263323) (lf 25416263323)) (node (lf 114331) (lf 8950599403475002) (lf 114331) (lf 114331)) (node (lf 197903) (lf 6274519346467852) (lf 197903) (lf 197903)))) (node (node (node (lf 43330181) (lf 217429) (lf 6696732888421396) (lf 43330181)) (node (lf 14103629321) (lf 11976547785744) (lf 14103629321) (lf 14103629321)) (node (lf 33329) (lf 8953344424468510) (lf 33329) (lf 33329)) (node (lf 6489413298764681256) (lf 15346493835284) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 10346576397) (lf 13424765463576) (lf 8175028430464036) (lf 10346576397)) (node (lf 8468059663) (lf 20432574488) (lf 8468059663) (lf 8468059663)) (node (lf 53843595) (lf 17478134029356) (lf 53843595) (lf 53843595)) (node (lf 8953355324476622) (lf 16243057796668) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 40708755) (lf 24470383660) (lf 8175029235770410) (lf 40708755)) (node (lf 15717393941) (lf 23365965852) (lf 15717393941) (lf 15717393941)) (node (lf 124627) (lf 14591914453038) (lf 124627) (lf 124627)) (node (lf 65923773) (lf 6909074462504968) (lf 65923773) (lf 65923773))) (node (node (lf 15277104901262) (lf 28505337940) (lf 16383202090044) (lf 15277104901262)) (node (lf 8740173341) (lf 32243769372) (lf 8740173341) (lf 8740173341)) (node (lf 54887) (lf 14182013508672) (lf 54887) (lf 54887)) (node (lf 202021) (lf 6697281570497548) (lf 202021) (lf 202021)))) (node (node (node (lf 52252295) (lf 199017) (lf 8315763772384276) (lf 52252295)) (node (lf 87595) (lf 8950044010512400) (lf 87595) (lf 87595)) (node (lf 30791801541) (lf 12529507526696) (lf 30791801541) (lf 30791801541)) (node (lf 29152811) (lf 29973569572) (lf 29152811) (lf 29152811))) (node (node (lf 10615529999) (lf 25007256604) (lf 16245756844068) (lf 10615529999)) (node (lf 13080233331854) (lf 16513104898072) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105345677) (lf 14043757704236) (lf 28105345677) (lf 28105345677)) (node (lf 29676081) (lf 6694669693491208) (lf 29676081) (lf 29676081))) (node (node (lf 28628560517) (lf 34134096940) (lf 8601227433662506) (lf 28628560517)) (node (lf 10915272581729302) (lf 14179586563100) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 42519) (lf 25801293876) (lf 42519) (lf 42519)) (node (lf 34291441343) (lf 14312746785804) (lf 34291441343) (lf 34291441343))) (node (node (lf 12817) (lf 8947295231422480) (lf 12817) (lf 12817)) (node (lf 8740691487) (lf 12528165345310) (lf 8740691487) (lf 8740691487)) (node (lf 100003) (lf 17486992437360) (lf 100003) (lf 100003)) (node (lf 203057) (lf 15970872643596) (lf 203057) (lf 203057))))) (node (node (node (node (lf 83589) (lf 203069) (lf 6626913094231054) (lf 83589)) (node (lf 30780246661) (lf 6766276462525456) (lf 30780246661) (lf 30780246661)) (node (lf 25954184879) (lf 17475986548766) (lf 25954184879) (lf 25954184879)) (node (lf 64342725) (lf 15346491738124) (lf 64342725) (lf 64342725))) (node (node (lf 27022140041) (lf 215971) (lf 14315974315044) (lf 27022140041)) (node (lf 14641550885) (lf 16513104885784) (lf 14641550885) (lf 14641550885)) (node (lf 9816541705) (lf 12804402738216) (lf 9816541705) (lf 9816541705)) (node (lf 63298277) (lf 29975142442) (lf 63298277) (lf 63298277))) (node (node (lf 7258857692533894) (lf 12528863702046) (lf 16789862899750) (lf 7258857692533894)) (node (lf 8737018385) (lf 8951419473799192) (lf 8737018385) (lf 8737018385)) (node (lf 32132931271) (lf 27680349228) (lf 32132931271) (lf 32132931271)) (node (lf 16271059509) (lf 14315698538504) (lf 16271059509) (lf 16271059509))) (node (node (lf 19244814706696) (lf 34142485556) (lf 16244131530800) (lf 19244814706696)) (node (lf 95803) (lf 24459111452) (lf 95803) (lf 95803)) (node (lf 56988313) (lf 8950598866604086) (lf 56988313) (lf 56988313)) (node (lf 203659) (lf 8314800625960972) (lf 203659) (lf 203659)))) (node (node (node (lf 9705989) (lf 211277) (lf 8174064210298900) (lf 9705989)) (node (lf 31052357287) (lf 12526286297104) (lf 31052357287) (lf 31052357287)) (node (lf 6768549873409182) (lf 13215377424414) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 60657319) (lf 16246153205772) (lf 60657319) (lf 60657319))) (node (node (lf 40705675) (lf 20410284056) (lf 12941289087012) (lf 40705675)) (node (lf 8468586027) (lf 6133646028722200) (lf 8468586027) (lf 8468586027)) (node (lf 31327621769) (lf 8951009304419368) (lf 31327621769) (lf 31327621769)) (node (lf 34288819943) (lf 28371355696) (lf 34288819943) (lf 34288819943))) (node (node (lf 19499129481) (lf 13424769657896) (lf 8390120662685734) (lf 19499129481)) (node (lf 32662972051) (lf 21237873692) (lf 32662972051) (lf 32662972051)) (node (lf 32401365705) (lf 12530330135598) (lf 32401365705) (lf 32401365705)) (node (lf 25854794590312) (lf 12250333601800) (lf 25854794590312) (lf 25854794590312))) (node (node (lf 7612941) (lf 14182435036224) (lf 8316592432643122) (lf 7612941)) (node (lf 25684698795) (lf 16519547359260) (lf 25684698795) (lf 25684698795)) (node (lf 128715) (lf 8951424037201978) (lf 128715) (lf 128715)) (node (lf 220441) (lf 8174475453420556) (lf 220441) (lf 220441)))) (node (node (node (lf 69127) (lf 213335) (lf 12251944214548) (lf 69127)) (node (lf 14105727497) (lf 19358836752) (lf 14105727497) (lf 14105727497)) (node (lf 101059) (lf 12529507522600) (lf 101059) (lf 101059)) (node (lf 32407669417) (lf 29969375252) (lf 32407669417) (lf 32407669417))) (node (node (lf 4830535840239196676) (lf 26212364312) (lf 6909078220601380) (lf 4830535840239196676)) (node (lf 14910508559) (lf 6556270813797400) (lf 14910508559) (lf 14910508559)) (node (lf 10354461197) (lf 27400366124) (lf 10354461197) (lf 10354461197)) (node (lf 8953355323415726) (lf 16797532219452) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 7400970914441363) (lf 25812566060) (lf 6909079025907754) (lf 7400970914441363)) (node (lf 15717386773) (lf 25786603548) (lf 15717386773) (lf 15717386773)) (node (lf 23380213670980) (lf 17478134067246) (lf 23380213670980) (lf 23380213670980)) (node (lf 64338621) (lf 8386818101245960) (lf 64338621) (lf 64338621))) (node (node (lf 7824008685366414) (lf 17487010528368) (lf 8601229849581628) (lf 7824008685366414)) (node (lf 8740170285) (lf 6133646834028574) (lf 8740170285) (lf 8740170285)) (node (lf 120549) (lf 8951424842508352) (lf 120549) (lf 120549)) (node (lf 197927) (lf 6909074999375884) (lf 197927) (lf 197927)))) (node (node (node (lf 9808650761) (lf 209257) (lf 8597925945964564) (lf 9808650761)) (node (lf 5372024291182269986) (lf 14587887921168) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 7473132551373956) (lf 16515252381736) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62248619) (lf 15349719267364) (lf 62248619) (lf 62248619))) (node (node (lf 4865508142411944966) (lf 26894700572) (lf 8600951750447140) (lf 4865508142411944966)) (node (lf 16380782791822) (lf 7471614250740760) (lf 16380782791822) (lf 16380782791822)) (node (lf 31867640517) (lf 17479744648236) (lf 31867640517) (lf 31867640517)) (node (lf 32408720081) (lf 9776431897608) (lf 32408720081) (lf 32408720081))) (node (node (lf 28494080644) (lf 13424771230766) (lf 13492926047280) (lf 28494080644)) (node (lf 64843443) (lf 17478134029340) (lf 64843443) (lf 64843443)) (node (lf 111315) (lf 17481623703604) (lf 111315) (lf 111315)) (node (lf 17557083503806) (lf 10189285632012) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 18979) (lf 11976528377872) (lf 18979) (lf 18979)) (node (lf 8471211551) (lf 14589757511710) (lf 8471211551) (lf 8471211551)) (node (lf 30724709) (lf 14521856968712) (lf 30724709) (lf 30724709)) (node (lf 199987) (lf 8390117173024780) (lf 199987) (lf 199987))))) (node (node (node (node (lf 99975) (lf 222127) (lf 8175712672446478) (lf 99975)) (node (lf 30644978820) (lf 8947707548285968) (lf 30644978820) (lf 30644978820)) (node (lf 34276212399) (lf 8456777481874462) (lf 34276212399) (lf 34276212399)) (node (lf 29151847) (lf 15347297047564) (lf 29151847) (lf 29151847))) (node (node (lf 7048438653193348) (lf 213919) (lf 8596416264948772) (lf 7048438653193348)) (node (lf 8200149541) (lf 10878089968664) (lf 8200149541) (lf 8200149541)) (node (lf 22553966185480) (lf 7261197358891048) (lf 22553966185480) (lf 22553966185480)) (node (lf 16524545476812) (lf 14525355555882) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 7259959083209862) (lf 13426109218846) (lf 8315766188303398) (lf 7259959083209862)) (node (lf 5480322201191733264) (lf 11566088993820) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 32132402831) (lf 32243769388) (lf 32132402831) (lf 32132402831)) (node (lf 64342741) (lf 5992768952880136) (lf 64342741) (lf 64342741))) (node (node (lf 56963733) (lf 16517144830006) (lf 32803711024) (lf 56963733)) (node (lf 5658706694147429402) (lf 14043757704220) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 23793335047194) (lf 16517133557814) (lf 23793335047194) (lf 23793335047194)) (node (lf 222127) (lf 11426236222476) (lf 222127) (lf 222127)))) (node (node (node (lf 18106885) (lf 210255) (lf 11427309964308) (lf 18106885)) (node (lf 8104935117636742) (lf 14038120552464) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8949980942916766) (lf 7473126884546590) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 16270021161) (lf 14521858541582) (lf 16270021161) (lf 16270021161))) (node (node (lf 53302923) (lf 13421544225816) (lf 15964957597732) (lf 53302923)) (node (lf 6589009423) (lf 8948395816800280) (lf 6589009423) (lf 6589009423)) (node (lf 8177095005538440) (lf 17477328760872) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288819887) (lf 31730751536) (lf 34288819887) (lf 34288819887))) (node (node (lf 19498866824) (lf 13426111840296) (lf 13491852304426) (lf 19498866824)) (node (lf 16654588003474) (lf 22562230300) (lf 16654588003474) (lf 16654588003474)) (node (lf 16520780028104) (lf 12805208044590) (lf 16520780028104) (lf 16520780028104)) (node (lf 128747) (lf 15961199501320) (lf 128747) (lf 128747))) (node (node (lf 9996488740972556) (lf 25812594752) (lf 8316593774820412) (lf 9996488740972556)) (node (lf 33737762475) (lf 14595931543580) (lf 33737762475) (lf 33737762475)) (node (lf 58043085) (lf 7472856570040384) (lf 58043085) (lf 58043085)) (node (lf 218397) (lf 12938067861516) (lf 218397) (lf 218397)))) (node (node (node (lf 10231303) (lf 218459) (lf 27956109332) (lf 10231303)) (node (lf 44387977) (lf 7190413076100112) (lf 44387977) (lf 44387977)) (node (lf 11428729413) (lf 17477328721960) (lf 11428729413) (lf 11428729413)) (node (lf 16524007557288) (lf 15971277393940) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 14038137640068) (lf 42752028) (lf 8386821859342372) (lf 14038137640068)) (node (lf 32123999911) (lf 8948808133663768) (lf 32123999911) (lf 32123999911)) (node (lf 22829382013964) (lf 12806265531436) (lf 22829382013964) (lf 22829382013964)) (node (lf 29679213) (lf 16386969361516) (lf 29679213) (lf 29679213))) (node (node (lf 7121154581) (lf 27400373804) (lf 8386822664648746) (lf 7121154581)) (node (lf 10844766129637396) (lf 32241637404) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 32940337861) (lf 17479207775284) (lf 32940337861) (lf 32940337861)) (node (lf 33618507964) (lf 14319993522184) (lf 33618507964) (lf 33618507964))) (node (node (lf 15901) (lf 5921439209238544) (lf 8601367556971582) (lf 15901)) (node (lf 50690747) (lf 6766965536346142) (lf 50690747) (lf 50690747)) (node (lf 124647) (lf 17481623728200) (lf 124647) (lf 124647)) (node (lf 207143) (lf 8386818638116876) (lf 207143) (lf 207143)))) (node (node (node (lf 4758337233296296964) (lf 209261) (lf 14319996667924) (lf 4758337233296296964)) (node (lf 31587128971) (lf 17474107535376) (lf 31587128971) (lf 31587128971)) (node (lf 101959) (lf 7049403930012712) (lf 101959) (lf 101959)) (node (lf 65918635) (lf 15972892200996) (lf 65918635) (lf 65918635))) (node (node (lf 21378702983) (lf 32255041564) (lf 6274522836128806) (lf 21378702983)) (node (lf 15179472429) (lf 7471889128649752) (lf 15179472429) (lf 15179472429)) (node (lf 7754883078391948) (lf 14594320924716) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32408981712) (lf 10188748761096) (lf 32408981712) (lf 32408981712))) (node (node (lf 14433815) (lf 23396675630) (lf 16791473513520) (lf 14433815)) (node (lf 64843431) (lf 26862446620) (lf 64843431) (lf 64843431)) (node (lf 111255) (lf 28485658676) (lf 111255) (lf 111255)) (node (lf 65145) (lf 6906326220285964) (lf 65145) (lf 65145))) (node (node (lf 84643) (lf 13213483677712) (lf 84643) (lf 84643)) (node (lf 17062196767) (lf 11978409008158) (lf 17062196767) (lf 17062196767)) (node (lf 28625477) (lf 28355616776) (lf 28625477) (lf 28625477)) (node (lf 219445) (lf 5851894829828110) (lf 219445) (lf 219445)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x283fe194864a1a79e0a027843e30a8c367b19ebe22aa4ba7988cca33584522e98fb244e90d192ee3ea0278f56002872e0ff850e059a4c2436645b3d5800a1cb9eba3d5800a1cb870e1f05ebb0ff9eb943fc72e1cc9eb21b8867a19d8e120a89ece1aa9e093cecf3a43f547f44d8fad3d5c3f279384b20ff8f5651f8e313d5c3fa7a483f679883fe9288431002de7a0ff800a3d5843610c8c2a0259ec6688c5527784f5700283fe3d5947f30a84353d5c00a38ccd0e7b39ec679e83fe91e843610c9ebe2ea8c1e00880960279ec27788a027828dd626c9a2251f869e3d58df67a486e69064d0f0ff8c3210d442f3138cbd002c00a38c9e923438096029842e0279e0a1a3869e7a8a45a7b341ab06a89b2929ceaa7b1645b3aa92bb7af9de27b18a0226c92b9343c00a1339ec212c9e4e311a4a638c9e921219e7a0ff843e2eb8be630a8c3630c9ec67af9ece37588aa38286927a88d0e79890da059850e06e874e0909eb218e86c63f784524adcf2e3ed50db0ff843e30d9ebe30a9ec679e9de228089b24ad947d343e4ba3358fd22e98f3a436400b79e83fe002a45a798400b1339ec212c9e4e311a4a638c9e921219e7a0ffa4c20029eca343843e2eb8be630a8c3630c850e7b19ebe7b3854e33488aa3829ea22e9874e4349eb23ca86c63ec8451343ce327a49e7a025809e7789e0a154854a1a79ec67a886633aa9ecd002e4c212c9e4e9298e327a484860ff8cfa14285ca1719df67ac80be1b1844e3eb8fb23c88f2a41090de3c98fee434800a10f805a02580a60279de27af9e0a05488aa0a5801d002c4ce7b084b27938c4638c9e921219e7a2f98c2a30d8c327b19ebe7b38dd622a8e0a3238ba61988e2e343800a23264c379e83fe009816610f9de230a85527b164a792984b233264a71599e7a0ff84b29189e4d3e4d10e3e44e330ff8e32782809e10f8bb2929a3dd92fc522153998f6639e61929c2a292964bb33584ed92dcce633a8b7992ccfae44d8fd5929c7160b84e3338c9e620ffa4a62eb8bb230c9ece1aa9ea21d68682010850d929c3fe10f802600aa4a61a0a4af2f2850d929c3fe10fa4a20259de279e876e1d69eb27a8837a1aa88867b3a4aa1c396ad928c096778802679e83fe15285527a89ec6924c75a9244e3379e83fe38ca45b14785227789ec6025911b30a843d38ce4a61b084ce7b084de12c8cca1219e7a0ff8e322ec8c2a30d842e916867e7b19ebe26a80423358dd626c84ee7788fc60708f220908fd618e4e3392a9ece2fb9e7a0ff843e00a8096029867e7789ebe381a4a22aa8fc63c8911a39a8e3192ac3fe30c8e1210f802a19f64a7137848679e83fe12c84ce7938cca7b08c461148fb23ca8fca9289de2025843e30a9ec6335852213b64a3055851e13a649f44e8fc9926c022009847a2ee8509195c29619564570ffa455925c8ae0298c3623c649333b850d923d1363f1648b114865a921cfb244e8fed283c0361424a032838b4a2806483448904991fce121a0647b0ff80a630d843991dc09606e647343ea46f4488f9d4aed9ae4ae869678b843e10d9e7a13384b23d59ec191acd0205f850d919c2a2384875a1a0598f1d69ea14afcc32384868200a843d4adc17231d92ba10f8bae30a850a7b185ca3758df66884f576639e4e31d849a66b8c4615992b64ae92be00a805a02580a60279de251f9ebe7828bf206a9e62172a46506ac15606a8f223eb8fc611484ea1b0864a1cb86767a441ab3d5904206a82ca23264677b28dca37f9a21663de4e4ae998e332a46315f858277d9eca05ca45f33e8509916cbe630a9ec63358dd613b8d1e3f1913643c64571d29ebb19d867a00a8bb210f547f7789df60a0824e51f423b0fd80be165845508dc23600d82397a1ce123905e7778b9ea21a89e0979ac0b63118455797d8ba3209a19792de4a7979e761689e85797c57615b9eb9792de5679a858a7975e3f7929e3e795857a7975e4b9159e4a15b9e41915c59215a9e75914c17e2de5e3b2f88d7234f5e332bc8aee05b81762de4ccb7939e7a15a9e61331ccca2ea8cc5784c49a1229e3177eddfa784869678e5dfb1a7869a77e495f0fc83ee0fda115251c95e2518b21913ccfa369644b33f8509385cb222de8e162f88e8a3994e933a58e922f864470d68055262c90e244848125fc98a2bd897d910c8ae2b28c2e23e643f33d8cf22de4c9f44f9095326cc9e2e58c993ddd09a44b8f7590ec98e26e4edb2e38b223b68b7990dcb8a24289962958a4590cce8e3bb642f26589f936bccfa1444dab36b8bba36a642b0d387a61d064273408b79908c76605e850d907c3120d583ad906c5d612064173058cb9904cd2a903cd3a2f8640b0d783a1901c64a1b564030be82c60cb63ff4c993222f863fb0d1a3f7049871d8fce3f261b83c258663f30f883ca55863ef7b29ec63709e797a5de0e1a59e9505ac16205a8b798facbd22eba3e7027843d8f8c3f6168873213b63df0a8867d8f6c3ee10963d702481bd) (ReplayFast.packedGroup 6 0x10a87bb3e7912240b87b93f2c3ee14584e93dbccce0029e2e0a89e0a0a982aa0109e7a1029c1219e8bb22ef8e1e3868e127b386ae3db9ec63f284da63098e21439e623379eca1769eb21fb83a25ec4f6f3338cd63db8ff31449e613f2c00a78b86ae3339c0e7048fca1449e623379eca3788da628f8b2232e89462c99ebe2aa9a513f2c00a78b83ee3339c121439e6233785167b284ea1769eb21fb87f23ba83a260b4f6f3358cd279885ca7b24f2b0029e2e0fb86c21b99e4e12284513c9c6ea0a9867d3c8cb262c84ba33048cbd1cdc0a22b282e9197c0de11f465b028a441195c4020029e2e7a89e761a286a67a49ece1b98e128f7400b3db84b200242d70ef96f5006c4f20068ba502bcfde005d12243940130d98362015400b79e80ae7a888963db84ce7b084860b586567989e4e3328c460058f5a3c8902a004800a66a870e3c99eb902bcf6e12182d61959e627938cca1339ec231180163d68f223f59e7a02b843f377863502bc01202b86e291540af79e888a7ac40171958cca0b5800a79e998210f9eb2005888e66a401700280120b58f6e1339ec21c399b692a8e6a7b340137938f6e1339ec231186563329e620fd84867a480163f28f2a3ec845208e86c677d9eb20048cde7b285da92840137a4865633282d600299827938f6e121865679883f633284ce7b08c460058fca3ca8fb211486c67ac823a77d845602b91023f18f223f580120b59e7a1769eca372863618e8d562208242284822e21488961f09ea1005de4e3db84ce7b08c461958cca79882d6121800a005872e1cd873a7a89eb222887c110fc65679883fe3358cde7b19eca30a843d005c3f613b84ea2e8800e0058456921865d10fc43e17680961964f5b0fd8fae3f1845600384f13cbd13a3d640133cb80127a4804200986563329e4e79883f63db84860ff84ce7b0843e3118bb211486c219f4f2f05380261958cca79883f60b583fe3cb401305380261958cca79883f60b583fe0048f2f3ec8f2a3f284f2335911a7b14013053a46243680261958cca7939e620fd82d63db84860029e7a0ff8452115823a1b086c60049df67ac821613385da7b09eca3728cde13c8fc63f28fce3c88f2a3cb8fd64408ff218d8d522208ece21d872e1978e0a10f8c327b36463793a4623db64cb3a0878992fc836368648b2f28da1918cc461339ec1436c656332a4a13c7cf1e0074fef16e80d21428bba1204f270b5800a1cb87be1ee9ea1196dde20b5800a79e9df60a0824e51a46571968cfa195872e3db84ce7b082d60ff850e00981664364df73c9801d196cf6e1339ec279e9eca37286561cb82d600283fe66c8df630a8cee10f802614346573db84ce7b09e7a1969eca37286567a482d600283fe66999b21d68df67a88c2a10f80960279de20de9e09196c6567a48f6e1339ec212c9e4e31183f20b584860029e7a3fb9df602f857e1158fae3c8902a19685c67ac99a61d69ea222187b93fbccfa0ff81721728509196c2d60029e7a0ffa46266046573db84b279386561b19eb21339ec20b5800a79e83fe1968096059843e2eb8c2a1429ec61718dd637d99b1196dde27b082d600290da669809e1d39e0a7a8837b0de96a1195cfee3db84b279383f200283fe19686563829e0a7b3809e30c843d3fbcf6e12184b279384ce7b08c463fb8f2a3eca48a79e83fe9188f6e12184b279384ce7b08c463fb8f2a3eca48a928c2d600299810e6c39a08a648b0fc856611484561b180be7ac85c277d42d73db84860029e7a0ff82d62eb8c1e30a8c327b09ec67b38552148854e7789e627a88166142850e159872e92f874e7a49eb20fe8e0a12c9e4e31186c692242d779e83fe0b59ea2152a4a10b5c3fe0b5805a10f42d779e83fe0b59ec6154a4a1931ccfe2de50fb44890f90b5c3fe0b5a4a3778809610f63e70ff843d4aeceb23a881693fae4b219048fb22b866327c88f90b5c9ee78282d619849ef0ffa3e50b5de7a1479e620ff8cee0b5843d273c9ee2738b790b5de7a1479e6200283fe00980a6928850e7af9e921cb88aa3018aaa0fe8e0a0a5865e3fa8f223d890420b5819e2324f6f0ff84364ae9e7a30a9ec615490fe7784f3f3cf8f6d930c3fe30a84393b2c5d27ac4ebb3ae8b4e3b264bb3168cbd916c2660685a2322b88f966bc0de2c8504f22a88ca38d904e447d10e44752bf34686363d590f54aec00a91e9ebe1948c2a7b190fe7788a0226c99ad43fc3fe0258431434c0d211e4f5744e8fd938cc47211d80362ee8511194c3fe10d400b0029e7a0ff843610c8c2a0259ec66888e3106ac3fe4af400b1218f56002872e79e83fe12c84ce7939ec2311865230c843e00a805a02580a6027a47e7789ebe7829e9222a8bf21a39ea24349e62332851e06a50d30ff8f56002872e30c843e00aa47e7a4809e782809677880a60099e7a1438cee7b185524ae46531339ec23d5800a0ff9ece1949e929169ea243f86aa798a4ba78246531339ec22fb84b27938c461218f56)) (q (ReplayFast.packedGroup 6 0x77dcd6235b8be1778cb9220c9c130c783a1703c35a07c839d694ccee142598f3a098c32e18d363b057ff0d78b9290287820c4831e19f52bb13e8be1446c46e1c2510719286b5250c942425d09644f9065426d12e426484b212831e90250e744f9145436cc4e3b94f8b4328f89433c30690250530d683a1109c07e10950332df88ce2b4502f05985be9174faf03e8fae44d8f4140acc6e31a8b213fcccfa3684fcf3a38fcb3978ee93f1cbee39a8c8d3edc6ee38480522f8465f1008c6e1974f9f2f28bd20aa86813e5c406908a4521424f6f02481c93dad0ca3da4f5b05981b93d5cc5a2e84f2b3058cbd3c9cc1234f47bb10187b93b2ced23718d51381cfb63b491224418d51332ccee1ee4b9b3d58f992e5cc663684ac305e8b79073cc223af41c707180260734a0f3198cfa28384811edc40a1ed49d308a80ce2c849470f5951d23dc3d654148870f493e51f2cc4e36847b70a8a47d1dec3be5f9476302492ba07247332de816a27481c91bbc40a384867d198d0c6414465751f8f9513bcc1234f84eb2ee8cbd114c1ca10fc9d627d8b79108d64a0f09511107c9d22de401b22a8aaa231400779e800a78b80061229e4e12186e610284a67b08c5a11f80da037803a7039c1219f8bb23868b221c98b2e330400779e840a0029e2e0fb80061b9841e1cb84521598732798851610f8656198847e7a884c21bb87627b084ea2f58e0619c8e127b384223e591363f190ce3f2801a0569eca1759df5108c00a78b83ee7039c1210884261ab805a01f806e78280567af9de205a8ac20ba44eb0029e2e145856610283ee8f784ee7829eca01d85d61099df63e5815a44d8fc613a46570029e2e2ef8c663169eca7b08bf613b443f1cb9c0e704802200e80de03680d21959df63868e122c8843e7b3473379e80061078452159800a78b85be16d875a7b29eb27a8853e2218db68fb8dca7b08c12130a4b9114c72e1b9840a0029e2e114865611c84821308c667b09eca2fd8dca13b9e621d6876e7a89eb214f858a22144ef102800a78b83ee145857633784ee3f391223e7842601da3de78246571b9840a00e867d114c72e1b9840a7039c122ef86723868e121209ece00880de03680d22c89df610f9e621d6876e1de86567ac83ae161838a5ff443f0029e2e30283ee15c851605684ea3f391223e784221ab9e0a0cf82e1107c0061b9840a107843e2ef8452120443f10286e619e441f00186e6102843e107845300e867510fc0061b9840a2ef8679107de7a00186e6114840a0029e2e0fb9c1211f84c27b08bf61ed9e62145867a19d8e0638482aa0a982a27b39e0a01d86ae1078f963e6913644e8fc64338fda0069eca17485d67ac83ae77d815a3f2843e1f487ca606401b3378c3e00646630029e2e14586e610286623e591363f187320569df690685ce7b29eb2337a3e11edc0061ed86e6102a4ae19e488719888863e68f5618d47b71b9840a01086751ccc00a78b853e0fb84f23f28cde1cc8eca7b244531028566114803601084822ef8685114c5661028452120803a034868677d8bca15c8ff1114c5662ee8c661449eca15d9e61001de7a1029e4e001856615f8cca160857a77d9eca7ac817233e876e14440077939e7a102800a78b83ee7039c1211491363e586627a887b61bb84260168002001807e01d806e7af9e0a77888ae0a882e20ba833e0cc8ac223d8bb23878e1a05a8b22015891203588f22748b7a1d7836a19d86e20ea48f70a8840a0029e2e0fba3de1a086c21cb875a1139e623eca49e13a46ef0029e2e30286ee7b347b7102800a78b854214585467789e627b1816692446ef0029e2e300a4a5198c00a78b83ee1e4853e1ed9ece38486627b18c02108842679d807e7af8c2e2b28e41198c40a3848f260029e2e0fb9c0e7048c22198841e1099e763038bf68f79ebe7b086ee22b80a22b2894623d4663308800a78b805a01f807601b9ebe7829de222b8aca19847b70fb8c0a1a98421114de4e79e87b611447bb059850d068c15209381a11edd0323f18fae102800a78b83ee1b08f2a1b8844e30e8b962e78c4a7ac800200380be7b29df61ed842613c8f9a798913a33e85ca05c8fda144872e1d69ea222186362048db63b38da11edc40a0029e2e150853e1459de27a89e62059875a1728501114de4e79e840a0029e2e114867619f8e127b38b9a0029e2e302872e0fb87b6798876e1d69eb27a888861a987ba10847b73f18fae13b84ea2e7800e11544533f19e4e79e840a01082aa0a982a278284521ed867a2f28e127b38f6e143800a78b83ee1ab8fc63eb9e623d684ee13c8c4a003815a7b2844e77d9c1266085da7ac87ee0e897d93dbc00a78b85161439e611edc00a78b87b62e6c53e145998d1edc72e0029e2e78280760fb84ee798876e1d69eb27a89e76221841e3e7912240b83721ed44530029e2e0a89e0a01d8fc63eb9e4e79e83ee2e68b9e114845600380be77d8f6e1cb8fca798876e1d69eb27a89e7614f8886) (ReplayFast.packedGroup 6 0xc8c15e07243170c88315961c09a07265833a88b7926dc8be2ac89b695fd07a427654322fa5422ac653b0c48055926cc2e23c641b2658a412e6e3da2e6864579ac98e286559356496ad78ec3120ab5e1391ba3d9450ce763bb513f3978ee944ecc1a23c4f6305981c93c7cf1e3d8513733e850d44bc0a630da3e5448cd7a445ce763b951139548ee5285c98e285510f02888f143dc9c62de50ef4328dfd435c0860238ad10c5c31601550cb3389e39413cc0641350c72cba5393edc40a3ed4ecb30f8ec9109cc0e1094e331018e313fbc4063fb4a0f1018a0d430c49678450bf1279e6940fc406926444f0fc844d13cc40290644570fc84550fdc3f613c48c322a88c1231c8aa23148cb22a88c92aeca922ae4ab72a48ab52abca922ab442b0fb8429409d03e409500340f900142cd0ca42c505f432905d3dfd0ca3df4f4b4488f4937dd13a37d504744e90453e6d13a3e650af44e90f541ed11641e4aeb44b8ae93fed12e3fe507344f907140ed14242b501745090153cdd03a3cd50bb40e911142dd03a43b505740e90553d3d0c63d350374439035241d1362414f1f44d8f1d3d7d1363d74ba74358ba52cfd0c22cf50b342f8b3d42bd0ba2cf4aeb42c8ae9417d0b62ba505b42b8ae9241d05a2414f374178905007cf36007657b311845b0fc845995dc76e1418bca14080421a046eb38482a61ba867d95cc3060e848d72e088d5436cb8e436652b2cba52995bce7693b50532e49051793c40a79350d310090d140bc40640b5e8730c9e8591fc40a91f498b1008989912c40691264332e3a43136bc40636b48eb22b88e9388ca9e3886423101a4210abcaa20ab443b0ff843910cc3fe10c447f100847d120c4021204503101850111ec40211e4477100847511cc40211c4adb2a58ad92b4ca962b449a722d89a523bc8ae23b5e93058a3d523cc8ae23c4a472e28a45248c8b224845131018511141c406141450f101850d142c4061424a4b2e28a49290cb8a2904a532e28a513bdcb8e3bd4ee72e38ee53bbcb8e3bb5e2f0029e2d001c0067a4468310286811a1c40a1a1467f102867d19dc40a19d467b10286798f7c40a8f743ab2e483a90e7cb920e743a32e483a13bacb8e3ba4ef32e38ef192bc83692b5ecb3949ec9332c406332646b101a469907cb92907656b0c083450ebcb920eb65672438b21958dc0e015655f082835e21483a72e483a5956c08204d65572ef8cbd235ca9638f88d5436ce5a436655338f8e3a77d654f34898ad952cc5233065472e2890a2c85c0f2e49c0d43ecd1e412d0fa4126543425893959dd67639b653f07c81fe015477b924877994eca7a04a83462c6898510dc3fe10d653739f8e7a2f8653329789f941ad12e41a652f34ba52d945ce769454f8340f8f8194bcd222f864ff29ea4fd94ac30604a8345947c3da947652739d886a93b50e79488a76949501b439901990ace721fca429949c3062e4820a0e783560d6956a0d18f6e09f65230c18b92082828a0e7810a0458356911651f1dea50e682a51b39d871e3f2cb922198fc9945c7c26304a4f2e48d7a0838ee62c58a4d944c1b60154ab32a48ab1943cefe6815a1731f8c866854f3300790c63cc65073a0a5052b5ca962e08ad5942c12a29e8289941c85693b484f2e3884d940c3460c3871d93fcb2e04a828e0a2815e072809a024897a93ecb1a0d150a343290a141fd14241f64f702081b9694c40669464ef2e3a4ed93cca920b28e2e2ad50332a5903193bcd7e3bb64eb2e18d363ad64e72de8eb69178d3626964e32e18eb52b3c3d651d48d72358acd433c85a2e390cd937cb92433640b2e4a409936cb863b064d711186dd564c3d256464d32658b79933c2da01564bb38e8be192bce5e5eacb8e5ea4fcf2d38b521e0484b2e48849213c84e3f35c1328c823562dcb522d09c1159dcc9e44a556b045810a015525759d92560f683d262d871255a47431b58742928d00a910d13e40664072a488be2ab58bf02081c1401d14240158bb36298ad62cc90242ad14242a8ae962bce523968be12b5cb2a2b5508b445908962acd3629d8a055eace763ba525759d92560ef97a9629ce4a901544320a925b1ef88a5495d6764958afe0f698b62be98ba91098bd495d67692898ae62e98be2108b92495925a0f483d655a94420c190ce0e883aa41498b20d5820a07f8502629847201587ea045834679398aa192a2368a5a4a715aa2e962ecefe62e642b192a429928d6760f698b5924cb92216a40919ace9219a64872a78b7919ac8461e0878619a92b9918c16a0154a4f29a8a4d914c7be914645f3488e7e3ad44373078435915cb92209a4093e3d03e3e3500f44b900d914ce823af64432e388423ba8b760e863ef3a28e862f863e302482e201081c97b2ca9e3a18e217b1c5a68c55ec32e38e8e2168ef57afca962df8ad57acca962b55e77297899627f5e632a58acd3c9cce23788f25793c2a219d414b2e3886a35f8ef1051c1460088149782cd8a3658be1))) (q (q (ReplayFast.packedGroup 6 0x24b80fa3528d4e2418f415e3c7be3a0871a54c870e5cb92060f7941251083c259b835e20997fe0e98bbe2f297a6082820e5ba978e36c8806353a0f5827c64a6155e3b29e828d57ec82a22955970d59e393e2c7ee0bfa65a0d490123e2838d467c31291551076708e01063c3be06350a3338a40d3d9cab64289105063c3d21c68f6658aa5ee1c395f6558818e1f188a220e884220995ba58e9606393a42a39c87a6192901e910a0b240391461b485823b5418f063a41e1c6870e57d962a97b88a61ef83aa58186762c7864a5eaa0d61fc9639063c71a97b870e57d962a06381f208288a656e87be567960614084e21faa09d063c3d64f6401f063801d3d9c70e1c6919e0f4a6563d988269a44f675658e2e93c82ca57e90a63d990029a06657210882a556954a55393d338ba4f20b287a6192a655467c71a97b870e22987924f48e2e93c82ca42990023e086b61af83d29a894423c397aa9aa834e192837e466919e56295f2150855e670a0c59aacb1e553958e46991a258083a2670834a0dfa6a7150855e83166a30f488a61e4870e1c693d238b82ca93c90a640086b657e864a1ef8f65962cc9203e9e133d390e957bca7a96255b31918c027848fdd4f4d3d20f495973bf962d4f4d7aa39d87be2c78e523bb867a0f495ee556959657f905219295b29a193d156cd5fe56c8dae990669f28c8a859a6c16662f4a1f2638a1d9a5c5fa7df55fb3bf95f94f4c3d64f456373bf8f0e58d66933bf956558ad62a5e582c654c562b0af82ca58a653b0c6a5399a3c20a0e9668b20988a599bce7699b42f70be82f6593668720e820a0ea668319287a61ad667f2d48b4e210a5b299ec8423ba64a3928a42999dc83a0ea667335f8df159dd6762ad666f3af88a25ea666b08983a5996c2fe99666672f28d3d998c9a62de665f07aa0212b3c8be2b3665b1fb98a5995d0a21ad66537e6852a8a3664f192a641992c5ca1406647138a14e89e85427d966431fa84e28a5663f32d8a7a25f663b3bf9a8198ce2a639aa29d989e62698ea63289d85567d6663b145854214f9f6198dcec23ae8e7a3906633149852a7df6627989a16e7c5853285066279899f12152a14998bc516151853e8ae662b149852e8c46627147851a7c7662314585427dd661f2ef8e41945c09e6b1cc328f95a5744c960b582880e1fe9831582d8021ff9a6144cce6e1fc880a6014e6f20087ea2019859259da566b184e266c49332a4896642490a632790aa3cf912a0cb893239b4f673bf96092aec2120a249b7263a54237489b5259ca922ae89660cb8f663cf90aa44ca515259c92e24d90aa4498e6d252c9662528b21986cc563148b21441c7a2441661730c8e41984e5d694d660f58d83c2627660b3c39bd5981db066c28f066c065d7305a5d5980cf0e62765ff34d81c197ecc2a8f95b073c38efe6c165f722f8ab197cc02614265ef1c682e5428d0a23ff65eb19287f2393a42a92886d5927e49e3f665df2428a6226142ef2e18d3627e42e70bb802a0b941870098139007c19606188c2415801d3fbc1723fb65d73048eb9974ccfa16f850968ada2a3bf9a2595fc166142654f22d8b79945c92a39b650f3848781682cd7a2905a072c783ad680cc4e3058be167fc17214259fb025a3e53cdcf3600759f730899f33388be1198cba619888c1361cd923618be15abdeb27988eb60b7959330988f14acce4a39b52af2488b212b3caae95f89c1234e43a95f8aad1ded2ae4ac88d26808b826818efe6828e762b3a5523b98b1e670877a3b04acf56488d24ac92ae68096ae9479a063bf9a0a67d82de39d8b822caa5d6798a4ea67099f23b98de62b359f739d8b822ca9eb29548ee62c799c20d184d637c59f334d8d2e23c59ab05781b91ded6ae1de87c15f9c90a2905477904a5363ad4a4f172a44d234c8d268099aa2938e769439a09293d9fe67c96ae6818efe68282b256492ae4aca5de2ad83d6424947641f83be5f98a4e43399fa240a51667da5429748c763b98df2670cd2e95359ab68088d267c99fe56496ae9479a063bf9a0a39da5de0f59476049871666a99c293c8e4a4248c9e41f912a39b8c7697899f69748ee6979cafa2c78345978cd3629d8e01977da0667f8e2e66a65db02688ed975ceba3ad8e821f065d33508d7a67ea5cf2408a15972c206015642f0eb8217085821e01544f303484f1439c20e0a250c7296a42d234da025aba51e23490c52b3d6ae9628acd234ccb656481325ab8b2e4ab92b20ef83d65f994764398a7a962898625f871626288d2028a3e613650c732d95924318acd30dcc366885a036808f0e68165c73388d3d970c8660e8494322f89422ac65bf02688f196ec15e07065b73278ab596ccb1e0e865af2db8a0911ac46a3988c7196ac85a96865a700e82e1968ce8e3ba4d6702481b9268c9a23598a41967ca92261897e23f88ba4168c9e2ab659b01082e1425d0962ab659790f8a3a26965932428a45963c902286658b04b8cb60a3828a25f809a) (ReplayFast.packedGroup 6 0x399519325d84d625e492b0b8805623bc8ae2b448e70f595110b3c71a0b395e224a818e1c682ce57888ee5519196464a446239970290e6447210a43b3bf95e50b3c8ee06382ce60a922a4898f0e3bf982660b973b39d8b825ce98a72e08d2e4cbce3e3ad42cf063871a62982ce014803222b93263bf932e21097aa2e08afa900c2e22b442cf0b38efe900884207864033c3a4020f49705900e4023bf81e1903dfc239a9fb5239cb8234b8e3e3ad8b7635283a22bf9e627ac88e60b864039008d2e903a41f3bb8ef2396a3ed900e4029038df23bb8ca68fb640f3588d6e62ba3ee99e64030638e3e0b04b3332da5dd088cb322ba421b088821a01563c3026a5b98ecc16606f60ff3808a3237c60f70278ad962ec09e0298ad13bdc4823968c663bd58a70f491cd5ffc11a13680960a3578f35e8a6a37f5113954911237e573b5c088a25c8cec24448ebd5c6ca6e34d8e015c0ce765ea8eee35898ad23bc71a0f088ed5bfcd9a90c56e30ea8b722c68a51577de625779eb15aecec23298cae94d562b19e8e1e3868ee9577c0a20b855db2e097aa39d8afa3bb9eb23628e3e62b55d729e8cb626155d31198c71573ca8a2a190332c99031571ccea26955c32c98985569c50a33e8cee37e550f2e0a66e2be9eb1496c0920268ad145ccd4a45c520b795832a824511339d99c2444517730484d945ce53e452516f2e08ad1452cd4a0ea83a60c6a445449d8ae3bc510707d820201550e7046810e0155077025a5f941cc15e08c506b8fb905f3ba98ba3bb505b2988d7a37f501344b84d93e5ce8e20a8ee93d9c12e0a248ef0ef9511063c71a02e818e57888ee24acf0e577491b1efa68923bc71a02e818e54488ee0f593c123bc71a02e818e54488ee57187be9a283be55148ef1c680ba063951257895da0ef954624695d224a8f6657b95ce22f8f96234811a57588ee29aa3c23808e6a3428acd3e5c8d25758a6a4394f671c6819e5614f4308281f236b48d322f8902234a43a41d8f3f41a8e6a24e492b1c680ba06395da1c395c254483be551891a574a5ee31d84d632b8cb657388ea22f892a29a95d6240a54224e9066310d07224cc36e90e492b0a2a0fe0828372569a3861fa88a28ec491b02e871a06391964648b8634da5e229d84d632b828e0a2a63606c81b607f88a23528055241c35e0e946db39d82c299e8eee3388c2662b432f2bf8b1a26042f727e8b6e93a418f02e818e0b3c3d25c2418f06380ba0f497010b0ce760b3418f0638e2602e8f0e3bf82c10b3e67e3ad42c30f483c25c391ce474964a5c18e7699fa67a6708eb5081c91a0818a45078c3d25c3418f06382c207882ce0bd87be02e96a25bd91d24738f0e3bf97060cb970e95b8e765ea8eee5b28e526708d621389df6141a2ce89ea2ca30c86bb151a14d0cbc0ba5c38e763bb970635f94425b287ea5bd42f722982cf06382c20b38efe02e970d0b3c18e0b080ba21083c259241e306382c202e870e5bc418f02e870e06383d25bc418f2ad90a63cf83c23bf8e4a0be893259d832e3c38c760f483de0399706592970e5bf93f221097aa29e8afa96740bb0b3925a2418f4238b81e20b183c22ad8c9e44a90a63cf900242490063bf82ce2a4818e97b870e1218f0e0bd8e4a0bea4024ac89324168c7631080ba0f7892a5ea8f963d998a619287ea1ae86da0188bf68f686561154f974fe974647791e25ce8a7a441492b50596725e8974e5dd8d4a1928a7a19da0d90bdc9061c3818e3d082ce0788f0e38b82c60f08ab64298f3e3bf82f60cb80e659391d6476972a5cca67e39d97aa3bb8afa2c58e4639499c277d89323ad8c165c68c2e26042f7241870e0638f420b381e23c38e2e0b18ab6424907e3bf82f22b882f65ca973239d8eee3508d7a5c88a2207483a9078c92a0b38f421c68906063870e546917a45c95161928f0e3bf952e54da56e2e38e765ea88a6078950e3bb8b0639499c299f87ea358867a8db950a3e5a2ea148a2953dac3c64ed492b241818e1c68efe51095350b3c90606382ce209882a24a83c23cdcefe59c492b0b3882a241871a06389290b3cf42241871a063870e3da82ce24acefe54d42cf1c3818e241871a3d08f6a210883e07842bb2f28e41079c12e98f41e338b8a92546950245b9176545950e9968f8a0bf8e4a402901240181e607a81e2327905e4498ab62ab92b20b382ba24a8c423cd4f6b1f18e2e0b183c22ad90924018f6a21082f659398a65944f6b3bf973238b82c62ad909240182fa3bf98a65d34f431c689060638f4254a83c259988423bf97993d0c70e241818e1c6972654a83c20f796665028d4a3bf979a5ea94422c7974219d90529a1864a5ae850299096e1241c9060639795241c18e97b871a1c3848658a95325e3972e5d283c259b864a0f794122418d4a19da0d61fa87f25ba97a69a18b1e5ea4d4b0d583120e8490719282fa4828a921f1883a21096ea5e98e4e39c86d640290124038c9e3da905e4528ab29008ed602e8066)) (q (ReplayFast.packedGroup 6 0x3bdc0420ba492b8a8a272151a14523bce5a2c78afa39d840211d847e362802200e803e032892a62b441f02e97aa3968b1e2be8e763bba4ae10788ee100847611f8d8a008803a00f80ca62b872624ac3460ba8b824cb48ef10780ba92b87be58a97aa23b92923bda1468a8a27287f854624a4ef75ea929292b87be58a8e763bb915e3bda2fa88fa1a214589293bdd2923968e76220928e560918a4718ef63318cbe04a8c163ad8b8607192ca5af83d6522518b56a918a3bd8dda331896e8bc55834a4958256a95ae14b9255560ce464a48afa2c7834656082b24718ef63318cbe2358c160ba8eb60108b8603b92ca57655830ac80920b792ca495958256b95db68ca5de66c55af56a8dda885848e79b55ab376a169560cc7e47152932c78afa10c808a02783454a3cd7e3588db63918e764718ef637aa19a14b99824a392925a798ae62999964afce2e0b29675471ccd62fa918a85aa11e148849a4af518b14b925612984928854ef78bda23a867852224ac48a49548ef107a4ae1c9441f02e97aa2bea4ae1ef962a39d8eee1c6818e2e08eb638f841e8a5a2a289c892a87f857a23b900a151925a8f9a14524ac4b213ca146806854616188ed107e4ae39d8eee1ef962a5ea80ba2c7818e2e08eb638f871a1078566457840213c8ef60ea803a00d8b062e3892a0daa43d457d15e15b8592885515f8ba856a88d441f92b8e763bb87be58a97aa2be80ba0638b823ad8e3e1c68b062e3915e23b900a05a841e462892a2f3925a471a2ea148a36d471d17247196ce0f495a9471d1c60f496461fb96d1471d5421fb95ad24acafa54492c662b803e24a518b47183d2462441f2e38b0605a8b1e2bea68636295124b181ca0b8836a1078ad123bce3e2e08afa576958236295124b198ae0b888ed576d1820f491bd457e4ae39d8eee1ef962a5ea8afa02e818e2e08eb638f871a2c18b8e671900a45799e65769581679cd7e4a4a551457d28e35f915d671c16a49681b9560d69e0f49581576cb825ea8afa92b87be58a8e763bb8d8a54492c68f982e22b488ae576804606e92ca457550f5a983d651b40bb5eaa4ae1ef962a3968e763bb8ce23aa8eb202e950e98c8de26718ba1543d62a3388e5a54399c71c686da063550f94fa1465438de68a6550f2e8a29e89c84a6377997525dd59e0f496c11b6cafa1b640bb3ac8eaa39d8eee33897aa2be80ba1c6818e1b6d5de7988c264b140bb3aca4ae1ef962a5ea8e5a3948b0639d8eee2e3a53e1b68046012816a42899c24b280b91b6e53e92b87263ac8e763bb8ce21ef962a5ea8b062e3897603b92ca02e8d7a34b89a64b18b7a0da950e1b652cb4b29f1a1459f7902ece763bb8ce234f8c1294fa4ae1ef962a49599c602e99b6674cf0e66c40bb3aa8eb25ea8afa39d8eee3388d3e3099e6292b87be58a80ba52199ca6748f0e67959d31fb83be5a959cb3c397f1671e2ea86484a68da54875b0947b0ef97f54c7d9ce5a999d267299c60b28c7e250497794f8eb23aa8e763bb8ce292b87be58a97aa3968e522c18b1e2be8b8e93a8d3a32f95124b1948625d836a2de89ce22d899679890a236982ea1009a1a17792ca07492964a9921a4b48f8a4a749772e38e763bb97aa2c78b0639687be3aaa4ea3388d3a54492c6521a4ae58a8e520ea947a25d90a2457a43a8ff8f0e4c752cb14a851e85a515f4b292d125dceb23aa8afa22b9e620ba9a1a457a43a25d515f4a691d2064915d686df1a7de9faa7e89ef21458e6a1ab99b5521cce210f81ba0da947a0ea52c7013805262b40ef2c78afa3db81c607281160d140bb229818e94f8e763bb8ce251097aa2c7905214383aa35280ee02e92c37d7a272150a1451b6c8a639d8eee33894425ea8b1e414850e0ea8d4a92b8d3e35f8de68a686da90e80ed1b6c6da62b930a4c4929699092e11b6d30e4c5929a99092e503bcd4a2298eaa25d80ee00b92c24b486da46f497700c92c64b691c21b6c2ea38b82ca83840ef06388a649597aa2c783aa3aa8afa39d8eee3388e5a3918b161b698ae6708c1251ea69e25d80ee521a59e68d82ca5b054874fa82ca521547b9a1820e36940ef51e9a366899a1a68f948e32080ee250547b967947a521948a320a5df38b9675967cf0e0f596bd543d7aa3528afa3ac8eaa39d8eee3388b1654395de798833a0b788ae30986da4b4a59e23c8d3e3788de6261659f93a92cb3c392c990ec4de3ac8eaa2be80ba402950e79889f23db40bb02ea43a14a851e14ea16a8bea53f30a865190ec0ba90e9f7a43fa16a14ba2fa3aaa2fe1aba0ae911c0920ba643b92b87263948522145a43a0b0a616868643b2c78afa338a44630a8d3a7c68f6e90e81c5911cb1e2be86527c695120ba99aa90ec26e0d1551300b803262b500b5449f5e7de85161489f1a4029fa5544d51214a851e14ea16a402a2f9544e27215485428a8a146402cc2a62ea3e51b5c2fe0d487ee8ba86d67e7851e1cfd00a910873d465c19e0df44f331984f1314cc52) (ReplayFast.packedGroup 6 0x3968e5223b8ce23aa8eb24998d7e34b84764aa80ee4bb92ea77d52672be92e24b998ae3099e62499931123be4ae39d8eee5ea8b061ef80a21cf8f420b089661c99292466879223b929e3ad8e264a892e24b9931238f98ae36292a603b91c54c4cf0e5ca90026cd52e73c393414b8cf0e4cf52a73c39a694a8ce764a78eb6389a4ae5ea8eee259872623b8b061ef80a21cf8f420b0929246687923948d6235f92a640092a262992aa03b92ee4ba98ad4aad3324cd9df54a9c2c21efa4ae5c480ee5b3500393c82ca1afd0a640086bd03bd7aa259a4ae1c992923d0873e3968e762e384e2850a14e15e80ed4a8d90a6c39a664a3c4e24a3529f92b97aa39d8eee25987262c187be028873e3d082c24a4919a2e08eae99f927638b983a0ef972549de16687d8522862519b39d8b8e33e850e1ee927242880260108d7e2e08eb23ab8b860ba919a469926738b8f0e6cd51a77cda1f6154a189466c6961a68412844990e3449901428e46a33ea4222de496792b873e0b089661c68f0e5ca83d257c49670b097aa2be8e763bba4ae358871a0638b8262992c654482e22b488ae62b919a0f491d50b0c2c20b382c23d0873e02897aa1ef8e5a3948e763bba4ae2e391a611d927242886c603b873a69393124c58f0e200856e259981e670a67e3ad9df630c926388a852e84640ef2c1872687e92928458546150a20e7ce8eaa3ac816a88480ee39a8d362e8a209428ce763bb87be469927292b97aa39684760b08f421cf8e522c18b8e49d929e1c9a27a4a4a14e12285461509266498a2ca7d98eb2428816a03b529f1ef873e5ea8f423c3896639d8eee92b8e5a11d92761c992924a7a17214ba31e379a3214a7c51615a85224b892e6670a1cd49dd2728818f0e259a25e379a262148a21d49cccfa14151a70b097aa39d8eee35f873e2c78f0e5c183be0f598269a194a90b0c73e02887be5ea8b1e39d8eee19282c235f8f0e5d183be0f598529a194c11b6d25a0a342c31b6a4ae5ea8e5a11d8e763bb87be028873e3d087264a4864a3c391a60b08412846a12e17c9a7a3588de6141a136148a1150b0cf0e1ef8e525a1927649c992a0ef99c277d8d7a35897ba0b08c164a78e01469cf0e19286c6469992a1119a79469ce763bb8d7a35885064698dea4a7841285c849a872529f39d968649d927264883d662b944e629a5e229e9926647991a4a6c19e23451a78c7a2c6145a1c5468c3c6594518b0ef83d650a46db028864a1cf87be5ea8e763bb871a063918a47891de1b68d623c39745462c0a2192873e1ef97aa39d8eee0f491a246986da3588f0e58046db2e08e7662b8e3e1b68eb53d0c73e5ea8afa1ef8e462c78e763bba4ae46299a65aa99be4aa92a60ef83d60f497e251c958e35290520ea8f429a1917255a84f266283461c682b202782de78f9256678844638b967612a84ae846518b1cf80a25ea8afa1ef8e462c78e763bba4ae46299a25a992a24a783be0f583d25f7946e5628d4a41483aa3d0a68645c956a13c99860d1871a0ac809e0b79e3e49599ce38b967612a84ae4a5c49e846518b2c78afa19296a24a5929a0ef83d60f497da51a958635290520ea8f429a1917255a84f266083461fa82ce0279e3e495844688784a2849473f02887be92b873e67a99d619299b51cfe4ae1ef80a240297aa2be8b1e39d8eee4628d4a41483aa13c931e4cb9aca4d5935a0f583d253196069a1917255a83461c6809e1cf532f4c790520eaa64a19293224c9905235283d60f494ae578a68655a917269683461fa809e024a6454c7d0520eaa64a3529aba4d19b164d283d60f494b657da68655a917269b8346138871a0279912104928f17ca141462e4ae1ef80a240283be02e500b5c2974a192972d1cfc64a69f992e111841217ca1191b5c3be0f0953102ed82a8279841028d7aa2bea4ae1ef962a1e48e462c18b1e39d8eee2e380a2137a46a33e850e1ee85069088026010905235f8b7a2e08eb23ab8b8606382ea1c984320d180ba1cf900a1b597ce4a398851b5d18a1b583be5cb518b0ef9749402db3e6dc86d6626473f1cf900a4628f0e5f2988e620966a1048e2e0679f35462c41e462528f1888d128be518b3c383be5d1500b4029189471cf0e6c4518b3c3983d402cf0e3ffc3be5ca473f1cf82d61b583be5bc473f3c3982502ed25652199d203999ca02e841e4c7812a543441f0d4a65a1fb873d02ec3be5aa40a310780ba5ea8afa92b87be58a8e76028871a0638b823ad8e3e25d892a67e9009028c41e02e97aa92b87be58a8b1e1c9929224a94865b08d4a41492da4b480a255a83d652340a310797aa2be80ba92b87be58a87264a4892a5b092d24b68b1e52183aa07483a22dc99ea0d399b61e48e763bb8d420d182b24628e263ab86b63fd8ffe41f8f7e0df81820f5948e45c820e0289a2e2828a1e689492b24a91c68be851686851c7148852e85a518b5eaa4ae1c9929210780ba1ef962a39d8eb60b08b822e1948624a92ca03b8092)))) (q (q (q (ReplayFast.packedGroup 6 0x215a5a1520cc4e33c8be1519d46666481d6520546707a81da51955db05c8cfa57659df6779d2e76185a67225d3b8b1a1c674e853e73561c7146a1c58b1dd62737852674b629f0599a522088cc9897c03606e621300880360705da7769a21214f855a7606213737854e74148fb0268c2623e5daf0f193c9762dcf6762853e75a5d9335d8d6a2f85cb772d9dae2aa9d916c6c03288459cb25889fd665d86a0ef9761611c38a61c4e6f2e38b9266599ca6118e6e1fd9b1988fc022009823d6addab688ecefe3c19aa5611cb8e2e499ca39b9996611621f4ee83d65404f6b0ef83c23da62176ee8d4e6e7621331c8be1882c16669462077379d8214b9d2d42fc3f242f5c932c48af20d15b136c49c9187fcbba14261f709e81b9872c4061438bce01561c71459ced844c02e0725da77699d621519ced827c096930601b059850179bcc1e0258439797cb920f683ca5905e431bc9e3f3168475714da6649599276479c46714853e70b591f6479cde1529ced647c5421559d61646cc16330529b5a1991e646992e4a6992576ecc1e1349d5702284396fdc4c66fd4fa73d38fa573fcbba34f55f314795f1683c9b26835c1b16d88a56c4db1270684a273f5b131299b11749d17a0f091b5748c0ca747cc6611f5d1b25b813d733d23e0ef91e95dad7663bf9769725c3c25475c937379c0212a9d79721cc5a11f5c830f49551068c36e0685bf73169bf3032847d6cdccd60fd584b2e487ce6cd880e1fe98496cdcb8e2e498721fd9b556c5c3c254b5a936a48efe6a35a7b69e9c816c4c4ae6fc5b0f31984756addaae601cf0e6aa47d303484711f3c7ce1f447e71f99d1e700848e73747e71f9848a1259bf11f9dbf61289ccd1f5ccd234747d32e38b921f49a821f998051f4cb8e2e487d21f59815672cb8e2e4999660599ca69c5a7b2e492e169dc0ca11e5a1b0328471677d9de6865a6b3168479699da6669a9cce1299d2569ac49a1229cfd699dcde75e84927475a573138479692da4a5f488026455a4b20388065ed5a3302388f15dbda321f8c7e2162976d1f8c7e275a5a337259dba1619d8568bc3e64f8580b2e38b9269d980a1ff9a91689c3be61b59b302d99b15dbc56616c85aa722976e74747e3159858e1609c925db9d211f7cc6611e47cf2e38b921f887de1f39859116c0b61165a1b7558572725598716f9985685ccde0fd59e737299e330f8c91677cb8a2e4856615d85821639d1a72180d2057823d674c5ce08f59cf02f85ae66c59cb1fb9a81671c7f21ff97b5642cb8e2e497ba642993166fd8ca63687fe5eb59b33128455669c3be5da59972e38b92695598b50b83b24ff59872e28b8e33e8c6636c59832e28b8e33e99233138db1643c17236b590b20298f9640cc92637d0b63f0583b63783be60e58df2e4963e2e498430f49539541c3be541583b0f09505606d7ba0ef96855f8cc66434576f2e28b9205c80d208f57270ef97f1542d50a8c9a28e168a351542d50a8ef85768b3550b15b858a8b846d30f095091b3c6d22b986cd5a3c17216e850959dc0628f6560703780d2291560391c8d1d57cc15657c55f7256a49557cccde15d863a92783f556bc0be56b55db172850956bcc4615f863a92c845556ac83a9a3558f2c78ee63ba8c661748702120558b020826e96e558735c8916290558323789f9558c29e05b8055550c31e20c83a9544cb2a04582de0d1550f7dfa16e157a311530c08e306896223c54bf33b94ab30a8d3d51cc096072546f59c83d2559546b0f4955d1b5c6d659b83d2558515745583d646e544f2e08b86688515f1018402102915e8a5a1fe15ea271512c02e0118b8607253433098c2e3ae533f5db8c7e5a34c7b5a48c7a5a3533763b8c7a63952974a584a612684ae78552974a584aa1249e414a5d296787533315584927cf532f86285567e6531f4c5a2b686d85168c353174c5851a14fa1594c5e17e149a2854c4ccfa95f530f4c3a1b67ed85428c3530f4c39f8e14f9f294c3c556152a17d4c2cd7a2a08e014bbdfa28f79f014bad2566859e5e68f52e702181414b8c38a55083d259152ab2e0818d4a9c492126a16d4a8cde22e851c74719b15065d4725aa8196677529f4a792a2873854e86a52a314f85468df529f85ca322156a3014a4c08a930526f16f8475499d266067819252f500338b900149ae5d632f52674fe819a5cf519b0638725028c0a22294f430b38725259d9b619299e923bc02e06e473f33e87b90b0c5528b240ef3388c2a544a3e5028e4ae0b080a25bc80ee0ef981903bcf4225982c292b80a26378e763bb873e5ea8f0e6ad8d7e69285f21ef9ab213892723968476394930e4c29df6670a67e3ad8c1603ba1fa124a285028c9660b08f421cf80a25ea8e763bb8d423948e462c7a4ae23b86961a684125a0926e49a8f0e6438d7a77d9906629990a0ef83d693c96765ed944a4248c760eaa5e241f81d2287990123be4ae39d8eee5ea8b061ef80a21cf8f420b089661c992924668792) (ReplayFast.packedGroup 6 0x38a8661466d19a1c8580b1ef998d199c83e93b43630d88665475c26e47547cf1f398090c4c3560c44f233408f21939ca8a93956af2e096ad4ccc53e4cc680b2668d05a01d4da3c694f5a00cd3238060271549f1d237dac6237a3e57b7dede098a0259ffcaa22a7867d58edbba3c19bb158cd63a3c196319f8ca5e0a05d6f75b8b799dac03e01288b208a8a45906cb8a2658a5a9daa41919ac8469f886699fecc5e399654f32aa54d9fdc0968ec67f32bf8709953cca22f84a8b2a6a54d280ca0a28089962a267ef34d8a6e27e67eb2a78e41199c66699664d32e2a4d19f9c8e22b449d727a89d629067e311b85ed5f9d0464384a572658a565f967df215905d921cbe23a4a4853bcce5e20d8ef1682ca6a68267db3b08ebe34b8e4162acb8662a67d70ef91e5918cb0a0c2a4619f4c9162c851971ec91959f3c3be5c567cb39d98a69549df77b29df59f1c7aa1de511b21191199f0ce7663067bf00b804e0b867bb05a81c99edc06230084299ecc2a202782e9038c91e03867af42e8fc1926cad29269eb19eac09e10c510342b91019e9c1f605a827d9e8cd3629d8df99e7c49666c679b1bc8ee99e5c3be5d7679308180119e3c0d211f64d795a8055200c2fe200a4d59e2cc263089e61261ca7a261560f0f0960d9e1c3be5d4678333ba4219dfc11a09f677b0308055976c9de976677729d8a01237c8de2b6677300e83699dbc0d208a4aaf22f8aae97348db23690d649698ba02a676b2c08b799d9d046440676313290fd9d7c0122de675b28b8b21422ca7a380462f59e862e4fb4aaf4228aad2ccc1322cc6567398a56523acc2623a675743092559d4cd02269674f2ea8da59d2c8ba27067473978ee59d0cc1232e4faf42f80b63eb508b422909d292cd7a292673f132828e28c827d9cec0969b9673740a847d4cfcbc22f58e664cf67339868cb9474cbc222c8bce22d91d19cbc21229f672b0ae8ec59c9c15e030822978ec12a78e4c370298c359c8cde63b9671f436926913acbae13a671b02784399c5c96e3314abb2998ab99c4c09e97e670f05782299c2c47211d80da40a462b344862a0669f913c8c17e14449132448f21999cbb2999670791a8b799c0ccee14366ff36d8c7e4cd513b25591399beca2a2de41132448112260513f20d913d688cc2e0269a219bdce5e3bc66f32bc8b799bbc45e17766eb3088c262b665cb33b850507ec1fa97266e730c8439292ca6a29266e339d8ec19b7c17217b66db20aa4314c2d30a37c66d735e8e763b999c23b066d3032813d9b3ca4a294890a2a342bb2eb82b99b2ce2e2ad66c720f80a19b0c7a21d1c4e21d166bf43583459aec02200982299adc6821c266b3860a4b28a266af1438bae8f9533f22c8a9a2c84c7b4cf8c8631e66ab2e38a962e08e7605a656b2ca82da95a5a2f0f29a2d9a8cafa2c78e5e8fe66932bb8b0a0d1527749da69215185168b766938d3852e8a346bf1af8ab59a3df9a2aa9eed9a0e682154851e8b466838cb853a89f667f2eb8bba330665b0c082ad995c30a038664b29a8ab998ae53e1948c323ad65937c19ee21519eed0b0c51e0b064fb91a85ea3608d6a26952332bda4f9475c0c2020813d425ce7635f8ee524ecb2e0d181321c7410747691d601541034258939000c102000810548bd22e48c8055418c8529024a1b299a5910e1c98e240893a418907e42a838628665c33978e5219f65970c7885e0ea584b2f184021018bd236785e156bc3ca0f993b9499c49a56b41974998195107c64a107580b61298090c4c3120e764b3145a629582d60a44ccece44c584b15998494a8cc4e4a8526f319926d563c0da56354730599471109c31e97043ef0fb8425283c5be2836467102a465915c30691548d72c988d53c8ca963c863cb2de817696563c70d7839d8dac98e96361d704b8a7d487d1860f0921d84ccbce2f58bde2f08bb68b18efe4eb529745e921d47ee3c68cc8dc28f251d33688a51470cb763b0517b45e83be2f58bb62f38bde2f091bb8b1920145ecbd62ed917a4a5914e0498bc204a8cc246e803210ea13239088ae97883be48391ee47491fa47091f238b841222fa1d584cc8ae2e08b2a0ce8ad14a5d17a1c6914e45e80322f08bb600f91ba4a5843a7948cc2430871211f5e5329ea4b14a5d1ba45e80322f08bb600f8cbe1c4847e10e90c34a5a36a430a1321289e5146ec3be46e514f0ef83c6453517b0f083be45e664737b827a4a5931d990c03201281ba07282ef29d82ed1dcc7722de663f3e0837d98dc82e22966338a788a597bce823b062e3397a2e196eca5a0bb659f22b82b20af8ad22ca91a90bbc8ae22d82ed92cc8ae22ca43b04a8b2e25e63df29aa37d4e2d38a3c58f0a4ec538b4e08efe4e263bf22b88b62e18d36282637f22d88b2682636b4a59e7e85f848e88963530ef92518c7c3be48362c73c68be23c3a2c64e062e30c38b218b1e2c648380a2210a2cf0ef924d8b1cf064ec61c70f491e9761c8222295c8b4da88be4dd5993)) (q (ReplayFast.packedGroup 6 0x3f692743890ea37d8f4e03f69233118c8d538d4e2067940d549c75e3e753cf549819206793cd326d7e632655274ed819a549689b0f697896cfdb3e97d60f7029a0f5965c20a965667794e8b216d0c15e97f5b3f424907e97350d7082917249690d609f5b1f2e08b795cac30699d4fff6cf8ffe3bf9b413ffcffe5ca996a6c7572b0f6972960fc306703a89a55a4fff3ff983da47cb8238e8e227939eb1a46c5527aa4cf733d89a5a45c7fa3538e723b56913265a43624289fe09b89798f0c9de8f057bb28c8da91fdd7ba1fd87fa5f457bb5ee880e64c690f30ca7193bed45a5188efa0c2690b5a1969a59e880e201963e2129681a41d67a1fe80a25a6680f2fca80da40c35e3a3885a1e1400f3128cde166800d323c4566378c8da3fcb7e23389f926dc90226d68fb9898779a3dc2161708d49a3cd8ae42568ef54f83d259068eb91a8cee2b0850da39c16206f68e310284061e368df2a7868196de5b642068db0c1839da35d4da6ec86166a363276a9860e53d622f8bfa28e88b9a628c968d3094824a77562e32e3a2e1a33c53a85068cb10084061795def77b825e7b55a631ce85921b19a61918c30291868c790f8a2626966fb0e5a6f9a2fc84ea0b92723b964b3a2fa62e92ca275a2fe16e86e8522852671f08395418f1ce769c754f3042812a0cd92ad53bc4c27214d571608d55534c3068f1543302182e9502c83a229508f39da7223b04f8f3e3943253ba8be534996a3bf94f13e3c3be50247470d387aa1d14b37421908e2ba8f8e2cd68c30378479a2fc3da50255871768dfd107c7a210750c762b9115268ca5a43189a25618d3334c8be1a2ed0d692668b70c783a19f1c50a208850d1e7c79e9f168b33748fc5a2be6ea2b69eb227c8b2696f68ab16e8c5a43446eb3318c161ba8e1232fa61a2c98e41a21cafe1bea8a56f7dbde3c3a8859d9e76623068a7197847e0368b21a25db0a3c59ae18d9cdce376a3cd68bda2e0f283be0f193fd68bda2e0f683d650b5a2f68b9655834c036009813d81ee07a83b836e0dc9f421229f7d81ee07a7b88376817607b81e837682c848a821607b7bb848a7b946a781ea36683486a61a2a0e1863d3f20f1964983bc36e0dc9f1d81ee07a83ba1c21a7a18d83bc68e1aaa1a581ee05a817869281e60d38d9a0d21a6a0ed8d9c6ae1a886968d9686f00d802604d42af0d582ad1f5cdc21f5684b0d0897205166c330286ae01d84293e9c0663e980f90fdc02610e400f115800e0fd666b2dd83ad55ecc1a330528720ea6690c2c30a55e83d25a5430ba25a86e5f392860c299494a1e8a60c1a686635a45664b996a65f87fa39c96960d39286451925663ca4429b0596b21080a14a1c3069a198d6915992e1fa92864a08e723938ed63c18d4e65d996a1d0c20e29aa8490d4ce4e0bf83521e88e721928741a29c71264468a33608df9a27c0c241c689b09d83560e7689751783d65a5430b0f6969507fc30a07f839da24c3d60f693c9413caaa382904d76bce768f28ee556bc6e219d555356b9dae55441c30128032070688f011802e0704c2f30ba5bda22c07e3e690460fb8d122305bdf58e8f1a3c29bdda21cf163bf9bb598fe63e42942a719d9e4e0a98345a20c29e0da687f0bfa5e9a1ece423ae57b70ef97b5a1dc3be5f268735a58f0e5a4522f48b83be04151e332f90c1476d1e247687ee46d4fa73e983ed492c3be492686f0ef9695a1ac17214468673bf97d1a18c85a0d7a5a290c8b1e57683ada17d70a696a686a15c3d652b685330784396b9dae61c4a8563bfa4560c1a8660b3a862028970e0f594b29a1a852a1768670289abda18c0a263d685f0289a5da16cefe66e6857210883a6b9871291582ce3bf9abe63d9a5ea14c4466979ace66e84e217ca1fa6c1c1721405ae71c49ae60b39b059bfcaa22a582e9960ceb29605b0703484f20c18b9211f8472316a686173822637f8df20e88b6a40a8b2e34d8a816b9c71213c8306a1485ce0e88b763bb9b054cde6fe4cd8c866b9685303487120b384719afcb2a0b7a6bda13ce1219e684b0c19c0e0e7828a0d595690e3c3520bf87ee0e366df39d8fc992ecb82629a4ba3ad60272fc90be23090463ec4df73038f9a4118df610a550f543a025681e3ca68157d7141a6de14348db2c988d938ace2a5f5684733f850da10c7a2192841286341a700d8479054c9b205481a5a0fc0be15f8455543e83e543853e1509fb9543e83e7e48556543683f156855e1519f7d809e83e8099f16158950d809c54e809683f8609f2e152a1b9a0ed02a4ab683720888461c8683339386dda0bccfe1414f1f7648df10b4cf1e0b4682b2e08e763ad68270a782e1200ce4a2004f433d087212cdcb360e368233a38ee5a07d6fa0ef982193bc6f293b681b03f8df70b188c5062c8aa3ec8fbe4118df63d388c206280f9a05c02a009875a1438bca1a068130178bea26ca80f24d88c193bc5ce12c847167fcd02142599f33b99fd5a7cefe6674e2b0ef969d198cc06) (ReplayFast.packedGroup 5 0xeea51e1e584162ca86621ac8b920c1940a4cf83d210586621ac83060eea51e9158b921e599da2ca8a96495a70a24f8446250d69e666493f676893e66d9a4625999ea1fc86cf92886cd24fca963bf92de66e99ee19287a6894a232975a61a19ea536386a91d1acc6b251e47db1ac99b669197f6a1f99e91acc3be1f646630eea51e2e087964958b8e39d80a265a94423af883e38e8e2a19e844a198a3c65c98f0e18299d6259a2f5198d7220ef9219112c04a014836a2a244175669182461972256742f30f482f20eea51e1e5893e56742f30eea51e1e582f224f99d90bcc2f20eea51e1e5893e25042f30eea51e0bc8a921e592564b592ce67599b60b2893e6918e4e0ef97f6915896667aa42a0d387a61fc8e72407902291090262cf8ffa426900e3df91461ad86b22ac86ce0df8ed6105844a26b8cda19842f30f487960eea51e0bc893e56799da25083be69199b65fda5ea91599e9250ce4a4afa85924fd96a0ef97da5fd97de39292bd0bcc3ba94787962b982f265a893e0b2a5de67582fe5fd493f66882fe5f642f30bc82caa1699b50bccae60eea51e2509a422b882f224983be0f5893e95080e668a8d365fd948e9a18a76978828a37ea67e0839921250cefe97799b924fda422b882f20eea51e0ef83d6250893e4198c9e2ac8ab622e8e2668a8b8634da4ea3ae8b6e2dd88a227e83a229d941d25de53e3438eb91f6cefe5fe47971f6a4ae5b187da1c4a4ae1e583d256847973bf87951f6c7963c587791e5c3ba1e5a51e5b047971c489750eee9364878e763ba8e5ea4e877a3c68f1668f99d695b999a1f6a94266d83ba58a99ea25987961f0a3550eed6c20ee90ce5fd6943a508779a4de93aa4d8779a4ed21e1c680a25b183d2567d59e3bf95a1676d9d63bf99d95b1d6c23bf96c5487e93e0b3871a1c3818e228a93a487a94a675959e69182faa5199ea97a96c1a51d59e209a9465b0694b3bf95a20f496c54b7cefe4b7521f210921e5c891820f09219a4ee93a690da426918f0668f5a433c38efe690693ba4e959b5678f0e566693b65aa93a65aa946a52694f0f097f1a52cf0e5af69470eca8eda50cf1625d693f1de8f161de83da5b057232e08e765c8693b0f097f5a4dcf0a3c59a45a4cc74a19e47571d4875610f692f3c59aa544ec9de44e4733026873108ecc4632498de08e692b2ca9e61640c49e415cc4624d80662ffa02642f8d12640401b01e8019031c0c60cd8135412d04a3454f534158f52))) (q (q (ReplayFast.packedGroup 4 0x1accefe52483d65b14667a4f82f231d87960ee92561ac8f0e9b180a265a893e228866620092ea1f683c6566948a04a8976430480319982f21ac83ba4958c8620083be5ac4803199a93e02888a29b1944239d86b20bc8c7641698c21e588021b4c3be1b4480393f94660ef96a65aa8f8a5a84667a4f80a2228996a39d82f21ac83ba4958c863c397f25fa98c259083d20f5953e93f941d052c842199814a2dda5b11ace93e65a94850bcc2f21ac877a3c596c11acc2f25b182f21e596a61ac879665a8e2a02888a20ee893e25082f24a591be65a964249584465108ab22d296c25aa88024038f860e383c64fa81d207a8a4a5ad4ab39b899c2445908e4a8a26526be5721c949431e5894269086b20bc83ba49580a265a88a238aa3c624f8446889860a5af49436758f0e3ff493f11d9b0e39691151f6cf0ea5346b30bca6c65b146630ea83a62c78b7699e441711d87d211c8bc200891490bcc2f20eea51e1e586622a58b8210588a21ef80a21c999da2ca893e1f68b92352894219d86b1250cb2a2e483065caa6be4cf821524fd2de4b446b3495a70a25084461ac8efe201896688d46b367b99ba19287ea88d46630eea51e68d8efe68e996a0ef97ed105c3d2) (ReplayFast.packedGroup 1 0x1e5866667682f269188060ee925611199ea66d89661b346b31efa68a52142f33bf86660bc83ba4958c866879a4231d87961ac971a93f8725)) (ReplayFast.packedGroup 0 0x6cf082972a1c946b30bc9485199c2f2a4f999a1ac96c2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,27952964616),(2,27960610824),(3,5378642594998538279),(4,6838640511356036),(5,203625),(6,11407790176242197),(7,242125811912511557938190854),(40,66945726),(43,185137),(46,6556821391173150),(49,11565176787588),(56,8139017555611783),(59,17556681120421),(64,4088545415564356),(65,3283766948358286364),(68,8177644760814215),(81,13766483845257),(82,17555863723679),(84,2473829706062095981060),(90,8811378329066123),(97,7047339142091398),(98,365434437400631317535345871876),(99,55673513),(101,14043775529997),(104,4829585861253011972),(105,15828877659787),(106,32932193957),(112,27431608461),(113,53551245),(115,17211738929340),(120,34124359705),(121,16588423123601),(126,3735817411837107844),(127,10947106513543),(129,14321487258247),(133,3500961729889246852),(134,3735817413582200452),(136,28946757094422),(141,14179607584911),(142,1034912703362023575055),(169,7612630668489352),(171,12253446875283),(174,64345812),(176,4258094769580038669),(179,50680372),(180,203411527983025379720301572),(181,24979728415),(185,55652501),(187,32400311953),(188,61996),(189,4404008917366053572),(194,44101672),(196,41756302),(197,6838365632402564),(200,27417975428),(203,15969947823752),(212,2290014103618738719),(216,12875144177811),(222,4198878947853),(225,1090234288351553554463),(227,19661703626254),(230,3446882592060413062),(231,21381065870),(232,25543128214),(233,25543128206),(234,25543126158),(235,13078081645710),(238,86572),(251,20075359784997),(253,30645766795),(261,3429151252303135903),(263,2181821884297139231),(264,21246273564),(265,34273574554),(266,10280715587439108),(267,16524813650088),(268,44124804),(269,61165733),(270,30645766788),(271,4511953607518925965),(274,8811378325157022),(275,10347922430381574),(276,2310120247042841580676),(277,10351220965264902),(278,10351222039006729),(282,8389854532038313),(284,12530342776454),(285,15829952975015),(286,15828877659782),(287,15829951401606),(288,15829952974470),(314,32273978024),(315,16524545202344),(316,32125832847),(320,25010198154),(321,31455796395),(322,31452649098),(323,31455794826),(324,16105367754378),(394,8313147726518801),(395,3140426219502459932),(404,59855013),(405,151333),(406,32936921749),(407,26757124263),(408,17549420478094),(409,89132),(410,576527182422131912653485198),(413,25012299410),(414,32529542323),(415,32528492178),(416,32529540754),(417,16655125669522),(425,8597929985124405),(428,80940),(430,1755508912484799240746),(431,4087236384802836),(435,6803114290134673),(436,39868447),(437,41496696),(438,3970782161661137029),(442,4421987925613962920),(443,32931145362),(460,4511425704496542861),(461,32935062162),(463,32126883469),(464,4348766559171064465),(465,5660817893910927901),(469,2189945772035003479693),(472,4277237835871103629),(476,2309849960702910756523),(478,50364460),(485,93740),(487,25785824797),(493,32932193941),(494,31455794829),(498,8953355324478126),(499,15350261963839),(500,12530342776463),(501,6561154026617987628),(503,16447352950406),(504,15349989563951),(505,15346766516265),(509,4582213080711978536),(530,49114783),(531,66942647),(545,11564209943056),(560,11406618723912196),(561,11406619797654020),(562,11406619798702596),(564,4263160801694220),(565,60140233),(566,15146926024837),(567,7755226666051716),(569,20414738449),(570,16315023724741),(571,21915310730),(572,15695473642116),(573,11565283684369),(574,31865277069),(577,25550470798),(580,8670639898832007),(582,50689695),(584,15833181032070),(586,8315766739854381),(588,11686650724760085),(590,7085277397200020),(591,17547939893415),(593,13214557417489),(594,4439755275993715350),(599,22860613667),(605,49369253),(607,15970888681608),(609,4349647685546484360),(610,13839371951271),(616,586260219893907408806839458),(617,16108059989642),(619,13081172328090),(621,3981685824983572),(627,4511953607518947994),(628,595841864647956746922434186),(629,8390194910039181),(635,59853461),(640,2217868441569631215756),(643,32125834919),(645,22967089928774),(646,14252096430734),(647,22967089928718),(656,16383207118022),(657,14321487285390),(659,8460704180426383),(660,16383071587470),(661,31998188233),(674,17209723291290),(683,4088957734001225),(686,14251955397256),(688,4511425704497862283),(691,4088820294521356),(692,15147331848340),(693,32805040788),(694,16797136160916),(698,28946758929430),(716,8494304916230809),(717,6038980075275955214),(719,29703210046490),(741,8953355324447911),(742,529828537933653616107524),(744,16524545215656),(745,7281835314229838882),(779,16863704746637),(781,28507736741),(784,14677322352310805),(788,17487962428086),(798,8458015777018396),(803,567718890720012741398022),(806,11443182326026280),(807,213845),(817,32273436840),(818,31858448013),(829,16451657373322),(835,64311461),(844,2236405857767107429538),(850,49888915),(853,3377775690885187002919),(857,20036262538),(865,4602202692574348450),(874,17487022103726),(875,16448965138058),(893,3626084677652035414532),(897,5318195852086902318),(901,74784054865502219011070316880934038),(904,17212950832818),(908,6556823552086183),(923,15349455608895),(932,8847113526539938),(942,64084156),(946,12885122301066798),(950,1206236493492571726492822),(953,34291182830),(954,34291182782),(955,34291178686),(956,34288009911),(957,28493289092),(958,8953345771327504),(967,2236405822445025058466),(968,27295046827),(969,32140284620),(970,16868545252520),(971,201485),(972,7298155903778819076),(973,17475985226780),(974,208749),(975,14820951428729924),(976,47788084),(978,203529),(979,207625),(980,5857215542374697988),(981,16524545183911),(982,22989052548),(983,199439),(984,27425315460),(985,14320673301134),(986,39919647),(987,27419548298),(989,174877),(992,221981),(994,4261370867760654),(995,28491950096),(996,204577),(997,34290107067),(998,201509),(999,31590016667),(1001,665327331016819347974),(1003,969752721797568008708),(1005,8636282449259699),(1009,12674429190720552),(1010,34291150495),(1011,15212555105970),(1018,5318192614606393360),(1019,24472538767),(1020,8953355323399339),(1023,32260022326),(1024,4263158245247005),(1025,211767),(1026,12806281782812),(1028,15969403882632),(1029,211771),(1030,196411),(1033,222011),(1034,8142874722520726),(1035,32122949261),(1036,28642218644),(1037,204607),(1038,28397539988506),(1039,11980184309381),(1041,201541),(1042,11442632167835724),(1043,2110363386524740100),(1044,25543126155),(1045,1007241494749486534153),(1047,4602483407068946082),(1048,25144671894),(1050,4601779719627169442),(1052,7259957204163206),(1053,62212749),(1054,217933),(1055,211791),(1058,16593130197649),(1061,34290131631),(1064,2310156276534584112299),(1066,28397003115542),(1067,201581),(1068,29497051616282),(1069,208745),(1070,208751),(1071,20217631100425),(1072,15965241806889),(1073,8988401584932002),(1074,2236369828554684335266),(1075,34274623129),(1076,15828877659791),(1077,1040916718497013514714769),(1078,34291176167),(1081,3500750621911618697),(1083,586260377142401652160038050),(1085,2310120247737570400922),(1086,5858627669931890732),(1087,44124813),(1088,188269),(1089,3500961728144154244),(1091,15695473642133),(1092,4602308381116564642),(1093,66972910),(1094,4439682498435833494),(1095,204661),(1096,34290131663),(1097,4602061611485199522),(1099,101029),(1100,6556271637200439),(1101,32126883466),(1102,16039741299332),(1103,34291155639),(1104,66968766),(1106,6838846670838916),(1107,51191839),(1109,26216570920),(1111,25544123439),(1115,29046966420),(1116,6838846670840452),(1117,8354455671621768),(1118,51216927),(1122,12803066852381),(1124,7614145052117161),(1125,5118802021523403796),(1126,55667864),(1127,25953123987),(1128,12803044292625),(1129,4403828036941666852),(1134,2236387737540332700700),(1136,31733151899),(1137,16517686654006),(1140,8953351019256974),(1141,13766481484425),(1142,6873758849072668),(1144,2217760634106358599721),(1150,8390129546748520),(1154,5991532003873817),(1163,3284189711116601398),(1164,26749511816),(1170,16518888349725),(1173,44062760),(1174,15147331820165),(1176,4257249930452948518),(1177,2021310365301481487),(1178,16524007536808),(1179,16448427479207),(1180,32126885035),(1181,8601227446249517),(1185,14250881662618),(1187,3068222044403683876),(1188,31853726345),(1190,1003026871699433755007528),(1191,8316593789500461),(1192,32140284584),(1193,6625946055496231),(1194,58032809),(1195,1163827537165161588665478),(1196,25854794059831),(1197,203559),(1198,2236207379969596020386),(1199,4265431901956637),(1200,3212555566740691498),(1201,17556679805075),(1202,6274107029609003),(1208,6132958838414351),(1209,7048439730082438),(1211,2236241786563474237452),(1218,4602167302579916944),(1219,8175715634696237),(1220,32123737741),(1221,8174478674655789),(1223,8175716446294061),(1227,4401293109648187437),(1228,2995323188410602021),(1229,8458015777018420),(1231,8952115276639382),(1232,60132028),(1250,66684608),(1267,7188076605747213),(1268,4263158111562269),(1292,28493292681),(1296,66945723),(1298,58017421),(1299,30659676804),(1306,8455127409114141),(1307,17475993402398),(1308,27425327757),(1309,2254870369535062803618),(1311,199463),(1312,4530145099213014178),(1322,16524545464485),(1327,16524537583269),(1328,31326309001),(1332,25140474510),(1336,4330643164830638093),(1339,31320526470),(1340,1163827537165161576342153),(1345,11565283687960),(1346,8601367571130415),(1347,16243072505901),(1348,14657823253125),(1353,31590803099),(1360,25952075406),(1364,13215385853976),(1368,3500503850672786564),(1370,3500503712831706249),(1374,16042560686760),(1376,4259470416373979850),(1377,8495404559457935),(1378,27417975433),(1379,34291142295),(1380,16313948932740),(1381,23932512403),(1385,16589356881546),(1386,13286388872337),(1387,25684436626),(1388,529911548281985309089796),(1392,8177439543233672),(1393,16314218419850),(1395,8458914655447184),(1396,4439931887864602281),(1397,4349083704390656648),(1398,62740111),(1399,8600134121500818),(1403,16588827087505),(1404,2021521471400058893),(1405,14389802781321),(1406,34276210875),(1408,5282166917628467244),(1409,14321487269511),(1410,6556823548657215),(1411,7190826466705439),(1420,17486999253016),(1421,17486999253528),(1422,17487009738816),(1437,10280714513697289),(1443,31451860623),(1451,4512199486209101977),(1454,2227092272033307906722),(1464,8388131031955086),(1471,17551299540655),(1472,8988606929140898),(1478,32407395017),(1480,8988604915873954),(1482,13286388871822),(1486,8988604915876514),(1498,34141667356),(1499,8389230546721839),(1507,17555873963665),(1514,66972862),(1517,6415121812836381),(1518,8953355317894287),(1525,8389986464913062),(1528,16447352950415),(1529,185157),(1535,8177090702156421),(1537,8953346571956782),(1538,32400310971),(1542,12804412699688),(1550,29974671400),(1551,3771846210603000457),(1552,5921852599843869),(1553,4582423495455047183),(1554,8953350883729059),(1577,33617726165),(1578,16588961555084),(1579,8989020060222626),(1580,14539265597542934),(1581,29712019103),(1582,15147331832453),(1583,14038137640073),(1584,33617713852),(1591,185127),(1600,1967268544432590345),(1602,4023767690332894248),(1603,16448965138063),(1606,16867604926632),(1607,15349719259661),(1609,15349719308333),(1626,66945695),(1632,16455286217899),(1633,32136582823),(1634,6766276462522896),(1635,32400308411),(1636,34290103983),(1637,16518485696576),(1639,31855302287),(1641,17480549957663),(1642,19364911748),(1643,4439367835572841607),(1644,10351839440555529),(1647,2346093309130715192360),(1648,8989021002106018),(1649,3284542377976165928),(1650,2153016184723300751497),(1651,20218434833935),(1652,3717697805418828934),(1655,8389227854764591),(1656,6489131755068493864),(1657,6489096157701104168),(1660,4367909821669803170),(1661,4422058708693517474),(1662,59853453),(1663,27291899530),(1664,4422058708291650722),(1665,605631542721451687497252506),(1666,8988604112669841),(1667,3681981670456842253),(1669,10492576929961482),(1670,12530342776457),(1672,16864779537037),(1673,13215377424413),(1675,50412688),(1676,15695473642121),(1682,4582072343223623208),(1684,31855302282),(1685,8425099965320838),(1688,3357093644141876775),(1689,15972892756009),(1690,16035036089990),(1693,15828877659785),(1694,2059952250260723358756),(1700,17480562540590),(1709,34154306606),(1713,64309892),(1721,6801530782806580),(1729,25010198159),(1731,16448428265639),(1732,15972892217385),(1733,16513104887324),(1734,595936515325344499736593541),(1735,8811377389573274),(1741,10492439491008010),(1743,3876132708717076),(1744,8495739554306692),(1783,66707648),(1788,15829951401609),(1789,31320526473),(1795,21380014731),(1796,8423450695245967),(1798,13288137905831),(1812,4187199511029434508),(1824,6766277536267293),(1825,16036109831814),(1826,3826243522003241536),(1828,29970737288),(1829,13214557421084),(1837,4403372845578627644),(1843,26222869568),(1855,16524544690380),(1862,4204719950711295108),(1863,16448426692230),(1864,16448426692233),(1865,26213953564),(1870,15349720893485),(1877,30645766793),(1883,2309849960152339875888),(1889,25953400495),(1890,7859196952345645),(1892,4367980327575576226),(1897,16247776430125),(1899,2356399237508428280975),(1902,61164169),(1912,25952075418),(1915,5005819829559822),(1917,2356363878522562372770),(1918,4401293662086260232),(1922,4602202692570930850),(1924,185097),(1931,27952957448),(1932,17209454042763),(1934,16588411839116),(1935,16036111405223),(1936,16037319364775),(1938,8386960110411272),(1939,25012299413),(1940,16588422853265),(1943,58491436),(1944,16797136956100),(1946,22962928651278),(1947,31316855437),(1949,7754814357316236),(1953,32939009701),(1956,14039616135309),(1957,2179927580279842294280),(1964,16797136956052),(1966,25012299429),(1967,16796599294612),(1968,17556546614943),(1969,4294045636832810511),(1970,34289608370),(1975,7328126355119113),(2054,25010198157),(2057,969825696179090625028),(2078,3392558815444488733),(2087,31853726349),(2100,13766481745545),(2107,6625950746819093),(2109,16797136145029),(2111,16593130200719),(2116,27423218314),(2124,34154317433),(2147,21244176412),(2161,26222821401),(2162,6556063871077508),(2165,4330823359679242889),(2173,14381331583620),(2175,31049995914),(2177,8318859116306477),(2178,31855302285),(2180,27418237575),(2181,4582918412333514799),(2183,10878116183064),(2187,590854768435778451842590768),(2190,32257932846),(2191,14179607584389),(2199,19364384388),(2215,16312470165133),(2225,8530729332982897),(2227,26213937181),(2232,8986886527348377),(2247,51179551),(2249,4329587634759303729),(2260,17480961031197),(2265,16386965430833),(2266,22962928652814),(2271,17555867672259),(2284,14041762306692),(2287,32400311948),(2288,14388849352333),(2289,17555739998376),(2290,2310156276534588028047),(2293,14038809516682),(2294,10280714513697284),(2295,17555867403921),(2296,27420338829),(2297,59853444),(2298,61688469),(2299,8989294401258658),(2300,25811300472),(2301,13218607342217),(2302,3897878005008640145),(2303,8530729332961332),(2304,3970782160052364420),(2305,23380213668425),(2306,25550470806),(2307,4403688948722071564),(2308,8530935485400226),(2309,16868545252552),(2310,4512095445861636762),(2311,8988400770710690),(2312,31456581275),(2313,4511883240118245018),(2314,11056628142729757),(2315,917894696594268122326148),(2316,34288008379),(2317,27836912270),(2318,7332188635869841),(2319,8425243860378778),(2320,213819),(2321,28493292685),(2322,33734350474),(2323,8460704180427947),(2324,32806896315),(2325,25953123993),(2326,4829585862192010244),(2327,32812422876),(2328,1182643179314186465122948),(2329,16861685962389),(2330,53310635),(2331,203557),(2332,187173),(2333,22183746186),(2334,51728549),(2335,32932193938),(2336,203589),(2337,566865534806481813436712090),(2338,8953561618435246),(2339,199467),(2340,34274623126),(2341,27432946341),(2342,3970782161138690180),(2343,156459),(2345,3429002802364175911),(2346,32931145381),(2347,66945719),(2348,8316453934626861),(2349,8354875116201114),(2350,2310192798877575644322),(2351,2217922979063415008942),(2352,31853726340),(2353,4241209726855632538),(2354,12944407090330),(2355,1968078747563299769476),(2356,8811239547181722),(2357,1968078747561822850180),(2358,33616403132),(2359,25550470809),(2360,33618516173),(2361,1182846472790521782285450),(2362,33618518733),(2363,13147877744262),(2364,23380884744733),(2365,19364385929),(2366,2226514753687180352650),(2367,16588827079313),(2368,7613041099483272),(2369,34288793263),(2370,16588411839118),(2371,4512236522915853978),(2372,1894291770786889143430),(2373,64309909),(2374,34275938463),(2375,25813866525),(2376,3753832705850946193),(2377,34288787103),(2378,13833995626641),(2379,8531211309384866),(2380,4259152862596663441),(2381,17279518606498),(2382,6836922120737924),(2383,62214309),(2385,8670227180917398),(2386,17005043355816),(2387,4367979984651125922),(2388,4602308384607536290),(2389,16731106298024),(2390,5921439235773062),(2391,25144671889),(2392,1792258112351080090756),(2393,4169151857939541654),(2394,28628559496),(2396,25543128217),(2397,25682599083),(2398,10351428197436934),(2399,31452649101),(2400,8353980147661466),(2401,27432131210),(2402,271296174662301883736263684),(2403,22962927866382),(2404,4257178474545162252),(2405,24607800977),(2406,20440225412),(2407,2032985789145871038997),(2408,34290105531),(2409,20440223364),(2410,34290103967),(2411,8847524772546700),(2413,44993391124),(2414,32400841411),(2415,15695473642125),(2416,34290362002),(2417,16524814698700),(2418,31858449579),(2419,22967089928777),(2420,32122949258),(2421,61196988),(2422,14596633102989),(2424,32407394961),(2425,33191962760),(2426,4472477100292630),(2427,31733151931),(2428,31452649093),(2429,23376050819604),(2430,62212740),(2431,8495739553780868),(2432,8953344424473118),(2433,66707508),(2434,8953351672230484),(2435,8953344431291504),(2436,8847319953406114),(2437,32946890917),(2438,8213862748890262),(2439,32944015572),(2440,4401504215877573157),(2441,12942121703469),(2442,33612189861),(2443,8316453904472613),(2444,16312469378701),(2445,25953398447),(2446,8949635718870062),(2447,12001997950035980),(2448,63276685),(2449,298917569017931142805918603817),(2450,16589222912648),(2451,1755653235342195318317),(2452,4401504215877311013),(2453,6977933679333511),(2454,12252776573075),(2455,3391708537523559967),(2456,1182753896725525078029450),(2457,32677944012),(2458,17274131786894),(2459,17556548204737),(2460,17555875025071),(2461,595841864647958121852769412),(2463,31602348200),(2464,8317003665267213),(2465,13286388870289),(2467,4400730155536113676),(2468,28360124552),(2469,3391636861363692044),(2470,14041762306697),(2471,8460701361315983),(2472,8989014403393681),(2473,8313688345028621),(2474,34281429643),(2475,12804817228932),(2476,4258024414541537325),(2477,2273315703342694476946),(2478,11978433175173),(2479,15146913442949),(2480,20081801185813),(2481,66945711),(2482,23380884744724),(2483,4331843775197945998),(2484,7048441742037636),(2485,4602166199710218402),(2486,34288009915),(2487,66940575),(2488,34287499452),(2489,32927468164),(2490,16317309627028),(2491,6697629893874318),(2492,8811240487490714),(2493,34288008375),(2494,1182643179880373492203151),(2495,55388804),(2496,31858448010),(2497,4511425704493667994),(2498,4006810749039628455),(2499,6132957785692806),(2500,62212757),(2501,16524002021513),(2502,30645766805),(2503,14250883759761),(2504,8989227832695505),(2505,6132957785692809),(2506,8812342417664188),(2507,4330823221704991375),(2508,2217814681019461767318),(2509,2051487103507484191878),(2510,32927468173),(2511,8423312587039372),(2512,16524545215688),(2513,34291178679),(2514,22841335519756),(2515,8460704723344558),(2516,14183645927050),(2517,8174341519904812),(2518,2273262788112292355734),(2519,605513308098504043514104964),(2520,43326089),(2521,12919546723731972),(2522,3754291962547092624),(2523,6133578140294794),(2524,12803069777031),(2525,8495679036007052),(2526,3500503231390880388),(2527,11633090435205),(2528,31859234459),(2529,13769684058143),(2530,16317309628629),(2531,15829951401615),(2532,984165112195654569763460),(2533,14594320924703),(2534,17557085580967),(2535,10351839844781577),(2536,32408967825),(2537,2309849960699274794632),(2538,44124821),(2539,188199),(2540,28501166741),(2541,10281334062729737),(2542,4511425704498371204),(2543,42807445),(2544,34288802492),(2545,16106311734922),(2546,4602167506185577634),(2547,13218583964703),(2548,4439684908055109270),(2549,25812566047),(2550,8812755539830972),(2551,4602483407068159650),(2552,7297272013985928),(2553,7755433908709509),(2554,32943220947),(2555,8494579525980868),(2556,8670293209736358),(2557,14041767813261),(2558,17487962431158),(2559,55405747),(2560,16592592543949),(2561,16518482030608),(2562,8812479994763946),(2563,11406962320478724),(2564,11407241090701833),(2565,25414162053),(2566,401731358463195667910101306372),(2567,25811255348),(2568,34290130107),(2569,20843670148),(2570,34289604821),(2571,33737497771),(2572,10915891057019926),(2573,25684696728),(2574,1163753641891093769170054),(2575,10351221367918095),(2576,1737206280162253232681),(2577,33737496202),(2578,16040807440521),(2579,32932195507),(2580,31316855428),(2581,19358836765),(2583,6801530374088750),(2584,34274629279),(2585,8948396620795934),(2586,16105367754383),(2587,11565311006345),(2588,32256315420),(2589,8455815409192989),(2590,16661848631484),(2592,12803069782666),(2593,4439649722866683543),(2594,3626824679493685497893),(2595,27423219853),(2596,13214578391576),(2597,34141699124),(2598,17482160576577),(2599,7259957204163209),(2600,16593123909295),(2601,2273100658525699920039),(2602,16034633436815),(2603,8601302889474189),(2604,12674428788067368),(2605,25549422234),(2606,3970782161138690185),(2607,17556532190379),(2608,15832234676391),(2609,1130697148568806995342474),(2610,31989778062),(2611,3068225480511735821),(2612,9638992945679),(2613,4330223018264526897),(2614,21381067406),(2615,28368791186),(2616,17205419656858),(2617,14039614823044),(2618,4511953608862430379),(2619,21246269470),(2620,4602167164601458338),(2621,3500962348770598532),(2622,6768341562759232),(2623,8318177032639689),(2624,17548748608671),(2625,1783539672463860060188),(2626,4581790855494914076),(2627,32927468181),(2628,2033040290787992373393),(2629,13449173369910831),(2630,2180107296821870860808),(2632,1108825958292836601350),(2633,1705439627506012945386500),(2634,16797136160921),(2635,16516057694766),(2636,16655798594739),(2639,98348)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34939,get4 s34939 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34939 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23d488722193bd113c44e89b858e805444f160857e81243eb0fa85461579f3e7e585ae7b543eb0faa22a8d285ae80a43eb1509f521609fed06bc1ae11383ea0bc444f846a18616ba0050fac5527c385827cc41af860a13615fa00d068d2b6113414f172990d01ac36e01a82663708382352a126162863e3f68fe23cb8f92068917e06b83ea7ff814e26c832a84a9e1622b808e9de517f0dba45945ed67e11196f1455d1560ef83ca725515745596560f89501455c3da7204ae72eca555041cae604151537bd9eee14f9ee12b9d17a2b9503b29e8cc1353cafa4454b370b88ad9041c1062cd4cdb2e08a89052cd4e7b0410705281063c58cda4d4938a3e1e5aa353cb1e9244cdb0528efe041891a65a93612cdc14a04192362cd92523c5944248f4b373bf81492b9c3be0f291e90bbc3d2463414b041935a8c7924e48383da0f4938291591ad041cbd62f78bb6041814a4e98bce2f0a2c5052c2ee45e82ee04191f64938b9265a93b2052830648387124d2933e1fc8b2e2ca938e4e78b360ab8d4e2b993252cdd20e22b92da990a3be4e4819e336414b04182ee65a93b239c91f600c8bce2f580522f08bb646b920e0d382e28ff82be4b6a6428ef939226391960678f727089039041c2ee0418149198cb8e198414b2f38bd62f78bc22eda2c63bf92024eb996a492410704182ee05283be0f4917e65a8efe46c466365a91510e3cb8222b8032014a401052c1060bb9d2665a838d041c2ee47d814a19881060e3cefe48542230c1a685041de5247b8032014804a00f87120418e4a65a8032014804a00f81061cb8bc246d91da08881d207a91ca35f883e17b871a11f42230bf89020e38b363e1822296346630bb86624558efe8d451570bb871205282ee0c1a6862e48662794933e00f8bc212080322ed871a0d08cc210e90c23bf9289198c71265a8b8e1cb922e0ef922a4f4924639d8b82112414b45382ee05283062e480322f08bb600f871a1c4843a4cf847e2cb83423308661052c04a00f8149198d0c2455414b210814a08c86614c1c3d63e352bb0638cc1487e6269d551ab11185f287e516f8aca28214fa155458cefe4ae4ff72cba2e1285ca163c593a5285cbce2f58bde2f08bb68b14933082a8d91adcb2a45b42ef0bb8f160f6920d0bbd38a0bba51a73342ef47d88ae2f58bde2f08bb64c1916287191aa4dd81e64d9938a0bb8ff6733936e4ce91ea24c8b2a2e0921e4c68e2619287a696786b50bbc2ee4da8e7622b81e64d989021cb907e285a36a350a7464e5a52673353972f3804a2f0803e4bd851212085ae16385a687e53774e08f0e4de536f9b79389454ce7611248672198fca0c7a669453d14e45483d646d51c3470a172853851e7c853070f591e948bc032014804a00f922d24ccbce2f58bde2f08bb641b90928b1937a0bb93764da9c8a24ca5f54c0cb763ad52430f98f8d2a2ce822a251f7490936e0f691f54bacb2a2b44a8b2e4835e2a252434e5917a490996a3bf93994b7cb662d68b214b5cb422d1a619470d1c2150852a89e51c37e085167d94fcf33b968d357cb524704d5b3a08fcd2e7cd5a2e78d5d4b4e6123b052cf3738dbe8cd52bb3c399793f3cfce3b0529762ea851487cb829179e6222b8be1486cb82798401b2fb893600651871d6a6ad42cc4ca9b9502779c90230969df10abc2ae20e88424099022461502752883d65bb50230f58efe527501f3bf98050abc2ae20e88422cf8efe56f83d25bb4b3f56e83d25ba4adf0f496790abc82620e88422b7883220e88422cf902620e921a696883a5ba82ae210883a6ab8e724c08a920d3a42a88e90221d090b26a6901e2639a95486d21a20e88423bf9a5d486c2ae20e88424f491833bf96ed409c83a21090250abc83220e88422cf82ae409d3063bf92fd2cfda723bf9a6d0abc84220e88260ab8adf6a08efe69f42af486871a20e883221088264608a962e48b2a9c283064cf88a27038b822b79a5e636864a1e98b3e0d19eb255aa84e0ab4b3f0ce9e4e7a2a2e6125a2312b7d21a0d38b920c1884220c883a4608b2a4cf8e723bfa23a6968742407a42a97a9a9a6a590262b7898e2cf521b210883a46fd6ee461cefe5ba51836a88efe6a751377898496848509b2e4820a95795aa9a1908e2da835a2bf8b1ea298bba319850e17a508f082a55e56a85de17b835a44d50671018402082883a17750630e983aa4528b522bf811a063925a09f505b2e1a4d1407cd362e188a23b08a7634d8b862db8e7a27e8e0237e8c1a520501b009a3e5403cc361364ffb0c190613dfcce29d3a5c53cfd8ba6b14ed73908eb538ad9aea0e410322f89020404cdb22f9fc532ac96e2a34ae73938e7290a901a3b54ae3909878d2add2ba17a4ab3057a3d5292e4720fb49673cf9085250c066a03480332aa8011b4c6d2a3b479748683be46f46cf886a022165a2751acc5d26c346671bc9b0d0eecd4a19da2350bcc2f20ee948e0f596c10eee93e1e583ba19986ce1ac47db1ef9d85) (ReplayFast.packedGroup 6 0x2284ca10c40e72a78aa21a09d3274d806e73480e6745889612ca7aa74a9d36152837a729489701b9cd212c9491039dd362a78aa21a09d3201b9cd22a580e61a4a61675640e774a849674d806e7348a963829526063912e7529d2a0398b022bb9d4226089362259ad1549dd4a039806e7348b022bba47a750898224d98e5382c06e7348a96307950213387769c69d4263a8e0a756550301b912e734549301b9cd21a38692729a90e756548f311a83d520cbf61248c463245433160a79d4ecca96523524f2a58aa250c511f1bc9a193e8c9364ec4e373bf974d302ca9e2a58e411ddca9e2a5877501bdd2a540806e7568eaa4939d4d01bdd2a0bc85421519c3a753806e12184a612284a27529d166fe84023169bf669d948252488fb1bc85e901bcc0a2a588fa750806e0638a9663a9486382caaa7294c0b1ab9486729406f01b8c0a540842a3e8911e2a588fa7508a9e5219ca62aa8e366b58e0a74c93962239d3d540dd3614f82f1524ca9e2a68c1267c406f2a5807e01b9d4223e9c39523c92624d9d429769d45522c0b209580f9521c0929bf54830208a9a2a8815e9de547b2bba6f1519d3d65029f05507c51a7ee540b14889ee7ba53eb774852277a53db7ce85227d445634f685627d685367df4563158853a89d53db7e4a28a14ca3114f5d3d61508552147a15d4f5d3b67cb85167dc53b714885467c452f715085527405223a269b9928dcbaa2eb8da108ac03e012822921ecb8a2c08a362de486f21ba74621e47773058e411dcc7761dc43e70f8a8920f993b5472e68e7e1515b456a346374a349456cdbe371a3410bbc2ee4bd83da47242ef0bb92220ef91c90bbd15a041820e0ab83aa47283060bb515b45683d647253cf24d88c54f0cb1ea2153bf3a3a7dd4ecc066809539f303a88937dc07637d504f1a7904d0d4c7ee0d4466351086614e6ce5ea2f48cb30388c9423c5224235187a059185199c5d219953971b8a9314e4c2728f0538f09ba7254e0c4d6a1253771309e414b6c8b64b651d3474810542cc08a42c536f05fa7514dac17e67f53678df81054d8e3de041535b96e81054d4c60e17e87794d2c5ba4348bba5a3466ba328669007c8aa007533b2ca96ad237cb7e237531b2e1a7ed4b6e76a041528b04b95d5446ce62446525302782e1232c07e232524b0c1951245c52475c383d257983066b988a20ea523f02099a947be09214a9eed46cc082059a1f521cc8720ab887d45fc09a23e89f25709591442c5d65f8508f15c815a6cd4ed71d782aa91f4ecb549a43d239c8e64f583d654b48e70f791ed206c8e620693c1239c8e6206c3de0f493f1188e2ea86485427e7441b2dfa7e501ac41a12188a22af821e140850e2eb8bba33b8cfa17b888601a808243091b232f406b2288abe140850e33e85ee0898cee3338bca2ee8bae4238566087a84610684062208ed63b2862201a924a2069f5215082f1206d24e49246232288486188848e122881a0bc855e775814625b917d206de82051896e8cd462300c905e1598d4a1218382220881a12582f2442861e1889e36873a1f20518ed225b8dfa53e510b00c905e12182f2376861e1549f227cc8ed246c94f9206e172861a1823128dbe3b48d52442903620686c21b1868685a4ecb0168486430808e0518926494923e491a17285f9f16861a18285d8eca2fa89b29d9523f124848a8d0923e7e3525301a924a129a26a493c5460bc524b88a923e7cf52471269f2a463a1e946bd1ae491a17a126a1d9491c492122a33146be26688884a684b4ed700c802222884862e4830695c8ed60488b6a43089220d091ad01ae11a84ea04e84d9f0e154806948fc55e0bc421f1018d4a2afa1ca140803e087914948dcb922de8b0a0e8522b8159ee281c918f15482f13e4c69e1a5a1e52afc406009804a05c9149221c65210c8bae009850d0d6db06140835a0e9441b91a88a23528f925769b0605c8226087820a159a846143a1ca2ee8bca3338cee2218d4a1a080a20168b9222082ce1c6870e0638e662a98a962e08b7a3ad88da0e489222c88abe4638db637c8dfa13384d62a089aa10682f1412cc0259d441b106904a48d923e85da06609a832a48a523f151a2ee1a5a0b948dde0678a86967a3504b2ff904a232441b48b841a7a59e35106c26a48a86420ca8fde81ca102920841a232522f8bea1821a5a0c548ad3de47dcefe4f6518f236a41657389fa071918e022800a0bc91f68419fe20ca93cd47dd1f67f79f4a4159fd547dd3ce154832a82f518f07182f245f93ce46391ee4b3a3668ce51ef0f4940d476e67e37c51b7458997546cc20a37e8df2330896e2558a6e071865202a4ed70c1812233048873e481721438cee2f28bae2288d4a6c1821e872a846221830695c8b529af8ed546bcb221c4905e39941232cb81220d1518f45f826685e855e8cd517f7e29f261519fe1221cf926c1820a2214fe309a825e7e24f932288b920e98b522da8b760d690a217b8501221c88623dc3de)) (q (ReplayFast.packedGroup 6 0x419aba36c8bd23b2a45e0ae91721c28afa4915abb2ef8e629ad5a3f43f843260bc08a09f55e7550946f92b93271b591db3bf8f4351b83be3d051473aa8ea2451474347687ba1cf8cca1d051db57893260a193d629e80269c0850e35a91d9578c172053a7021d0850d4f5d3260a1827e29e814200d80ca1438d6a17b532780685026c1828609f80360098a7a05052472e0925a6b495de3aa852d419ca6a291438f082a686419909a2bf818e0e390613ddc2ca93c8f764655147388a52d078d1460ef81e11d1e53692e41e307887463bf9829451c746406cefe5c241af9b180a292b962a668a5ca49ca01a140901a2ee803612081ad1d1c2d61d143eb00e80220ba41af0fa81ad1d1c1e21d1970d3d0c3c254d4e730b2a63e93c42170859149393e596426820a9df481b2ca9ad11aec6ba68f47470ef982d1d0cdfa37c8a7a99f42d722880a1078c8a20788742206a5963d041e31d0996a0b587be1d181e20d68e4e0f496c9393c4e21fea27a17c83d20b3967d078c74265a81e21d1d5e63bf95e114bd3d614b47430c1996a0b587461d082ae0ea9ae6a1747431d087126ae47431fe87411d1d96a4919b091d0ce723938efe4c8970a4c987463c1a4426c09146a459afa1d0a8556aedabe3bf9ab9607c5026c1817a0e742d71ef82d6607996a6b38efe6b242d71ef82d56b4cb82656d12e6565aa32e08ad96a7c55289c5a9b8299a9782485527ba5a838a39f76154a2dd69fda7e147853a8315a7f7bb85227c1501b14185022eb9019656cf3e79847cb3388de21f2452f656852e157a8cd14bdf1614b9f5968fda3e85c5a7334d81c569bdf36147a165114c02a0aa8451697d9f2148a071696e05648aa0721cf85228145a4b9868cc1691c04200a81b9690d5727e05a3f8c8852e89e5a17685a2e93bdc0263bd5a3b02182e168dc51e8145a2b2e181c5687cefe5e55a17864862215185168db8cca8a546bb1aea1ce145a2c91aec5221ae5a1330c99f9683c08a10c5a0719e86762f280421435a032d08b5a3ad59ff14ba0c567ce0a68248546814557f0959edd55cdfce1519f2154ed7c6a09a661203d57e55b87fa2039572212953966fc3c65f2592f458830963ecbbe92258cb64b99f11fdc7f666f58c763e98c663287f263658fb63e87fa1fa991563ed8fa201993167cd9f250659f767d99763c180a265f59f7028916164bc3be0f193e5570da4a57098c5644cb6e3b78a510eed92e64498d60ee98f15edd7b65a057b35ec83be59f59f30f183d658f46db2c9811e29e86d967bda7e65aa63967ac99694c59db0c18345675c2ae95c59bb3a3878d66dc41266be14285a9f1614e995a3aaa18a577869e0b9a055656d3d6860a28a14a9f91554d5520f799590d9c50a4da85060d98b79668e6c65108505666e4229c1598b0a782e965ee70a9d5596f05a8f6d658cb06681595b55483e2662592317280c228c8276641590f2ff8072230590705c823163acbf612aa3d903cc32a03c58e72ea9cfd601e7866174faf2e38b8a36a4a072e18a050e6c05e3eb40cf03383995fdd7f65fee92e6a257f73c38f1a6a349ff2e189fd560cec22e181bd41ac106369906a367463b148825615c908e9278639449e4b20bc4e8b2db8b4e5604e873a18e8a7829125551c3be55157f366a802241c57ef5fb836e7ea9fd21ce9f755fbe0fa82a873a83857eb008a5a5551c3d255157e30f59439489c3be48957df0f594215f6c2ca0af96115f1c02696657af0c181fe958572722c81064d8822a35e8a515b1c3de4fe56b70b1975d5a8e3628b9857616396a1306cc1a3059e61109c4261c843bb19287ea8a5a4a60ee56b30f696495abd6ce19296d15aae6260bc4c8f02f8c4615f8c8d5a9d56a0d1517730a91755a8e02ea1aa2915a7de72127a30d59dcaa2a375643214a42d58ac5c26c155d716e9b05570d8da20297ad370d90665b880a5f14d1f3708cd226c8d1d56fdcea1299d9556ed5ba12984a270555bb6fb84ae73e55a32ea9d55567c5be69d559b3bf96993b1c48a3b1553f00d8dad549ca9e2a69a01540cce252a54931bc85ce1f453b331985d21204fd32a78a9a67d40e733780e63728c3e3f490ba354524f2d98b063b94ec71269cf9039c576685406f01b9cd20399dba01b9cd2039808a74a8b622a78a962a88b4675295027508ec670e90b2756924e1329ca69308aaa7538a0a26c99626bc849a1a79d1674c86e619f4ec701b9cd29d880e701b9cd20398e0b1338435039dd4a382806e73480e66fe8b022bb912e750898224d93b23aaa7127568ec672953b37509c3a74a8b622d19d4e28285526834ec76fe806e734912e750893674a84ae2a58aaa006995a684904206384b251f9b7e74585f642f4e0b74a9bfa12b806e73480964ec90fe41d94868f99ac644b84b27539ca62f99d5a7509d16375801a31188975f98c91039cb6a2d98a9e2a880e61e1878a1b8867d039ca9e0399c3a01b9cd241d8b662a58b469858ec5039c06e73480e66fe837b) (ReplayFast.packedGroup 6 0x34ba5e236d824237f9c966fb95e63199cfb11f9cf300880360725c97249893696fa3296fbc0b6311a5895d2c38e09e916e5cec5266fb56a312484aa5798c8e09e9a1a22985d237f4c8f79c8526795491b2fb8e6a32348730bc9b0a9909b1e97892fa047818e60e8b820e382ce7258ec294b8d228f8973a2a59d3a05a81ca00a808219f84da1198c6637f82722298872246932521cc8725a89cd21e887b238dce365d25cd3802a16e15ca1495a8dca65a8869682c85168265ca7149853e1a8a091725ce7a3a0867a8f882f21a98e9a14d5b0b0e39b0a5aa5c833a6a53637c8c6231792dd6c2db0a7208c328f9808a00c89760ff9b1e348828e06384b2379983a6b48be22bd8afa31c5c8f8af858e8075c8344b8eba9c49c81722d83a94b5c8325d9c176a8818d419c8b64195bc3379828d6c7db1e7059bc171fde5a8af9c3b50ca201708ddda7ef94327d05c1776e9b360a35bfb50785e16fbe2b2145a3096f0c38e0bc9b1e6f0a1b28c2851645b5bc36c782f26f0838e6f1e17a146916d6f0c38e149916d290c8b222d8a420415b1f0e38dee6c79b366dfc2f214de4b26df8536146854e857453786085368505b7f92ca62e156a6b16cdc4ce79b5b1f37b9b0b0e39afb15882f14f5c8b222d810629a93d56bcc1663329acfa118ec1696c1661f6c50a1f6850d2b7c1662b758ab6028a7634da46a37e873e62a53d729092bb5768d824da8a451d0d83a2f8438f0e388a61d092ba37e95da17193120a152bb2298a7a4f581669f18bae2ee8e7e33e8ec237c8b824ae53d73ae82f2543897613390b237c95da09f47432298d36348a29e9f1817205f828629e9ace0638b8255b8e9a696438f1ef93d60e38cca9c08dee05c82850e3c8a21ef87421ef9a5e29e8a7622880a291a811e3a78eae4669a5a140838e4c953d722887be1019af23aa8e9e6978df229a8cfa49c8d764f5810692e818d6bcc8a21ef87436bc87414f5ccfa576873e14380264f55af322880a21ef818e2e0a45e908850656a93256b9d7323bf972d6b3e7c68a780360098172050827d621d8863bf988969edbc23bf9bc5697cdfa576873e0a15a5b009817a5f1947a9265a4b1efa5ed677c1669f159b70f483c258f59af972a82e3b0589737e8c4e380583b2e08e7a38e8ebd60be116846851a84855e7579a202145a219579c53e149a1f9419c8b2419810555bd7c601080262e095de6a88b2656455478f8a8ad530d8963bf989151bd8c29788d3639ea5d6a1e4b3f2cf8369507cd820419d914bec04684450ef29a90ed4b8d2e2126849677952e377384ae7d3528f7759f3e1279f8d158c5624a392e2147941d4b8d28e8ae854a7dc528f15385521489f613b2d07660ba5f938ac0422cfc02a0724b1b697a0552b7c082072480f0a290c229e9a491fdc57e880411f047883251b442355184211d1c2e69ef87451bee53e10d865237ca0fe2ea8bae36c46db2a59b1d047c8a61ef870e1d08eca0478df237e843657982721b4c52e0bc411f3b288a61ef870e1d0a4ae3ac8eaa3a88d3694f811e55085ea1b481e207c86da1fd841269e92e207ddc7e800a00607d851e7b446db22981e247086da07d983a1049cf51b6c06e73c851675941f722987be1b641f322981e217a87be07c91c267781f61b6c16a072802a020836a0a28a6a93941f701b9db61699c8d07cc7f610485f286185b2801411f2298ea23aa8eca1ef870e1d0811e07d81f20bc41f707d821208085e2041840211b866e94b41f3229870e94f87be1d08d36047832247081e23aa8eb21e4a4ae1b68dee0a380c205094c22038972104921a6b38d4a9c781f2041805610299ae17c9a6e2cf8e2e4be46db22981e2047870e94f8ea23ac8eca1ef874292b8dfe29e8a6a09c827604191c220390c26c484021be86e61bf80d245c823e0109e3238a95ba66d411f229870e3b287be1d08022009802a0478bbe1a086da11b8c5a37f8a6a09c823e0bc88a61c3a53e3aa87be92b81e2470880e1048ade2cf85f24a3a1863b49b792b7d1c22b799ee2c69a6e39aa15a1cea19d2c6e1421cea1692b7c5f25428e6a85f46db0478e6200a88a61c3a53e3aa8eb23b287be1d087921789aba2bf8b1a0c795de31c82e637b8ade1b486d60788412696411f00c802e34b88a63a88eaa3b2870e94b8e5638886e61b6956e09d811e3308dfd55bceca22987be1c38742178a53e2b790c237b82f2078841278ba12e125a1792b7c8a61c3a53e3aa8eb292b92560c281e220391c2a2b9ae62b7956d6b9d50a38b9ad73bf99711b6ceca22987be1c387423a8802e00ca52e3aa8e5638886e6178a53e34b8d363aca4ae0b9a3e202186da33090c249591c2203c80e0f4a906a42466f2f68e5619b80556b3da5a1b55a33a2b9eb26a8828e2c99a31696da5a6af8e2e8795abf54a83c25995a5b400955b0f483be55658b76879799491c69a1a79a5919bc66e3884ecb92b93260bc870e579910a22987be1d0a4ae2e48d4a77898b60c7a5969c78b6a))) (q (q (ReplayFast.packedGroup 6 0xa9c0f678e82fa29e880267e98aa34d87129788cb62cb812a60282a60bc81e224a81fa104a15685e852287741fb606864a5ed404f03d9e3a0be8a7a20099fa62a8d3637ea5e232887122cb812a60282a606d8b86942815e7948b8a67a899624288ce51b81fa0cc82ea66294860138e1507ec20e2e183469a483020da81fa9348e9e1e5838f078892a49192750bee4fe03d411f4c88efe4ca40f70bc80f61ef82fa0e385a614b8eb23a890561d18d3657b8eaa34b8486078811e220824206388a22a580a24708e8a793a7be41880ae0a38286046810e135956223c8dfe8f28af248640af14b8db637b8de602b873a162852a147a17e861906e862458b1ce858a7cd9f2a7cc906f3b48e6a6de458b1a685167e640af02b869a41b9f7502be166858a1428568c3e162864202b8fc541bc5421a6a28d418d2ca4b04e8b03d82fa0e385a614b8d363aa8746063956e2a588a257b8ea23ac8d2e12181e21ef811e36d9eb26a89a322bc8afe5648a6a379802a93986760daa6863a292ca3d74e8b0908e8a54299ee5fb96ad3a2c69a1a79ee2814a05657ca075169c74603d85a63a28d363ac95460634e8b04780f61ef85a6322874607882fa0e3927624a869a1a78b1a063a3e20248a7693a82e26258e8a41b45a703d874607882fa1ef838e0478eaaa1385a624a88a202886ba4188a7697884d6130828a4f6820a4c950630e382fa03d8eaa078811e1efa84e24a85a622886ba02887460638e3a38f8a963ab8e9e99095ee4be8e2a30b8ad22bc816a41882723808dfa1309d924f6d3da498c69667c9a6214592614f6e156698a12d418d0620da8b7a93e960a3d051db43098c5437c7d2686827d41be6420138e2a94da4e9322cc8a19e505704190662e2820e11250070a390c237985e26314f5f851a2a61aba095322c67639e804200aa4ea07247470478725169c0f63ab8e9e99082e68f88aca6298a7627e989626687450bec0f61ef838e047888236d824244b9eba0be85a6343843610ca53e68fa7aa0228df244288a202886fa15982f207888721b79a8226387c689c869e824498f4b89f5921cda7e21c897e1489dd67cf9f867e3928e415497f7fc869e7e94873147853a8be869e8d345a70bc80f606384ce21c88a212c84ca12182fa44b838e2208db609085a61b748732e0a5fa3aaa0f51b7c6de9a080721f1a28a8a19e5687e8bfe24d9bed1f1c5520b0a2da8839e6615e898d1b7df5a7dc9f6e7749f3a7da9f6615e9055169c0f6228818e12c84ca13382fa1ef811e7ae912e0ff838e2208db609085a66a88eaa30c8e3a37c941e1b787c64fa85224f6948e7f947c77cf9f7a6989f811b7c51e14ea32288a9a628be45a703d88a24948d4a03d86d622880a2476452769f9a990bed12e43f99fa6848c1e978a3e270540f76c280f608ec09607be5fa6b18eb903dc38e14986de85b9b1e6c288720bca5e24c7823a6f1838e850853634b811e36d824229e8de609c827a991a5be86188a68019e1e85d815a1698bf224d80660ab80f69b1893d03dcc3e03d8c8a3bf96220f0987903dc0b243790ea3d78f4e07b83c203d423b0e385261b7a1420479b1e6c288720bc853634b8d0a4c781829788db625f9e1e4018a7a29a8de609ca5be229a00685d87c62fc893608e82f9401c6de14982f20e39bc685b497f0e3a16e09e9bc51b7c5266c7838e0479b0a21c82f24c7888236d82421b7897e09e826e2298dfe80086b260b849a26fc57e401497f1b7838e6c79b0a0bc931e149888236d8242786897e263857e800827245b498f12b948125fdb1e0e3811e6c288720bc931e1b7852678684ae978853634b898e60b865e41b8dfe45f86b26c3897e028909a26fa14d41bcd0a060811e29e8a6a37988a61f182f91b7c38e6c7a5e26c2811e21c82f24c7853634b8526263888236d8242146906e78984ae523982e5a88a7a09c95762299cd21b756a31978dfe1ac9b0e45f80a2426a1aa25f89bf65789be63f548f12b856a520cfea42f506f4c7888236d824209e826e2298dfe734a00a199982e4a990073fa948d263c92696f898e146a1ae24da1b209e9e25263e15224d916e09e9e19149c38e6c79b0a0bc853634b931e978852614f8516263892696fa2ae24d916e09e9e59263c11e6c79b0a21c82f2149851614f838e4c78db62638a7a37f900657986b222950071298bf60909482437947e523a01e09b9e5a0189bed263db1e0e3811e6c288720bc931e14984a6145853e2fd853634ba5e236d824296f95768ab807e2638dfe40195e66fb948279690de09b947e523a01d401d8fe1ac9b0e028909a8aa995e26fc80a5f0498f379827272388a61b7c2ae0f097c1149db1e0e3811e6c288720bc931e2fd853634b8d0a060a5e236d82425a8974a32380627258a7a29a8de696f88a61f1852624d9bee0be45278c1852689f42fb655957665498fe26382fa26f906e40186dea0c8e46445995d725c38e0479b1e6c288720bc974a32380624c796a22fd8536) (ReplayFast.packedGroup 6 0xcea8b91d1cb2a1beca96496a7b91b7c35203d804e02a81fa02b8d2e348871a94f8ea60be8de61078d822e28e9a2a78366169c2f20a9d16e5ce82a5107c71210788a636c9586171828a0bc810a0ce83360d09d3a248a8ba9fa8b210d4c0ae3a68ea603d80aa1c6a53e3488d2e07e87122298dfe29a81060d484068a787da4db8be200d817a2a7847e7148b790d4cdfe29a810603d80aa1c482fa10780ae3488d2e3ed8e9a3a98e261c6a53e34281fa01385a60d49d861e284762da8b5e0bd90c2495a62606092fa2f8983a13745a71c4871a08884765aa8306703818209e90c2072a6be137435337f8a6a04182fa03d80aa1c480ae3488d2e3ed8e261c6a53e34281fa229804e21f83ba100a78e11f8be2042983a09f81820bc931e137856232185a62b39bda5309b3a6bf83526da45a76bd9b62a109b31158c5623bf9aee6d7a8426cb456361d9b2a6ef9aea0d49b59137c4de3bf8309137d9666578ace65c43bb179827209d921d0bed78e02b8d229b180f602a936265a88a620a8b8e34b8ea607e804e0be91162be8b1e2c18b1667092c601189a60da8ed90bec71222984de0be833a0d082f6a2ea7e90becde60a2828e88f83210a9dbc686c40af03d80aa1c4871a2298eba02b8e0237c8a6a19981060a982fa2d08b462e082ba0ee84de0bd827e1768db220a996aa1aa23e15884329d544df3b8841f3838e650eec0aa3ae80f60be8b820ae871a9ce82f269685350bec0f602a88a61c480ae3808a6a04182a637c8eba1c68ec29b88b662d68e7a39f8db239985da0bd827e9ce80ae37c80f602a88a63808a6a3b08e7e1c481060a9a6e236c85c66df42f70d094f10a9cdf23ae8baa2ef8bc635d8d6e3908b822ca9a4a3b0887e0c19c8102bc0aa3ae81fa03d871a229804e975a54a330a61e3158b822ca92966928ec24b783320cda49a2b4809a02b82f107ec0f61c6804e29da5e234d98960a940ab01380f602a8a769788d366258d361c682a507cc1663db40af09f962a14b40ab0bc80f61ef80aa1c49e4e1c6a7aa22880a20ce833e0cc80ae07881f299092fa38a9cf20248f6e521a44645c83220598b8224a86ba07e82f67218c1a1f9880d0bdcdf274785a507cc27e578852d02bc0aa1ef804e03d88820908d223aa8ea29c4933a3bd87da3db88a21c687120cc833e0ce80a2793828e09f8dee0bc81e2470906240180ae9e384126c4902a56e9cd902ac0f61c482f634d804e3488eaa03d8ea24ce88ea1ef8eb241580aa1ee8c8a07c82f107dd56a43041f373c8e2a4be871a94f8ea23ac87be07888a202881f207d81fa08884720ee8efe645864a64c41f71c6a53e3d781f6145a0ae0aac6ae8bf41f794fa196816a1a62aa9ad60c241f310481f207d816a55a82aa788a16a12b84968679c8684742ab77e82aa1a7a05612b849681b9c8681342ab86284ae125a1ee721a13d02ac2f63488d363aa80f60138ea24ce871a94f87be0bc81e20aa88a202880aa1c682fa088841e578828629a81fa6858dc24a699c65a683be5f4441f07e90610bec50663191c102ac0f61c682f694f82f20788d223aa82aa2288ea23ac87be10481f207d999a470906202a822243782fa1a7838f7b89a3681542fb69ba22d07ddc9a738869e74341f37399c9e1a79d1102ac2f2078841203d871a0bda53e3488d363aa82aa22880a20138ea24ce88ea1ef8eb2415999a41881f207d8dee09d90c202a84024379106996834a0be83be6b9864a202974d0bed88653080ba3dd8f3507dcf9281a41f303d80a234d827e0a181f604283360d08de60e2a73607c85e2605913260042ab0bc81e21ef82f63ac8ea241580f61c6a53e34d8eaa34b804e1029a069ff867a38686762efa66e00e802a0c082aa2288cc211f917247090060d082fa6998b2253c8a6a21e82850bed5c20c285de17881d28f2990a5ed8efe3e297d10bdc0f61c687be0be8df20e382f649c82220bc87be49ca6c633e926e221873e68184de078841e1049a6616292464698e9e3ab999a7328ec6736458b7c6a16a154a1a1107c30a5ed981a3bf841e5f442f70e382fa37c82f629d80f61c687be22880a216290fe09c827a73c9d1e43085a61ae9255169c5de476458b03d82fa37c838e22880a21c687be2208db6090858a09f84f20bc81e214b912e34384327ae86fa016856621c86de2639a821f1a68289ca28a82489b2413458b04584321b4438f1c480f50bec0f61c480f61c682f637a87be01382fa0e388a299f95e25f59bf609f438f1c6a67e1ee42fb03d87be1c6843601382f20be81e20bd8dea29a810629d852e24a92fa38a827209e92329a488a21ae85ea39b9e3e498a6562c6869e49d8e9e3ab8c1605a8cc2015a61e2ca92590beda06a138c8a14b42f703d871a1ef804e3808dfa6259a5e10d8cc22ec8c161c4867a0e382f10a9cb86330957a30582f5013c04e0be8d3629e98c251b8b6ea3f404f0138a7a0be8d3637ea5e232880f678e81b679482a665a822236c88a22f49171)) (q (ReplayFast.packedGroup 6 0x3588d7a0418be1062c05e06249a326589a14b1cb8e76b407701da9254b0cb1291852af2e2a6f94a6cb4aa3151134d991111d8d4861d8509b9659099105c4021055297299a91145bc406a3d485394e8851435c20a45b90d54a2cace0a043630b68361498cc5a1f952472e28e629f4521b0c19c0e5a9505f22c88b63234e873a1905d476ce922b88be1469c10629a8a412add41e2ad441b0b78419467c5be36c5017405a429214c35e214a8e2590518b1419125291ca46041516f100840617744476ac9a4e11198e144ccafa1c251070419105262c71e049928a0798cb626250ef2e1a4192cccb2e2cc50c726ca24941bc9ca071505708394d1413cb8651d500f2e19e75401cb2240aa8c1217c85ea2d4fb732d9089370cdc24504f938c9861218c949d0fdc3f61424f5f8089ec689d4f4321a85e9165dff6824859681f4f37216835e1e34edb0dba0b13b1cdae009a6e53a2c9ca2798b7939bc03a0c092ad262c98a4034e1722d9725370cd7a0414ca336681067824c872da839d263c3da6ea48eb21e88e9233c87a263487f122a1b121ec87e21e88ce599487b321804e21e4c8721f97923c3979521fc87e328996a3214b079b38a85294ca522d28b6e3af48cf65a98b507ec8ce07e88e9233c8ce07e8dc203d880e0f6877a1e793724d683061cb83d63e38a762c19a8660784e21f0a2b1370c1fa2634d330098511263c3da0ef986507ec80e26381fa65a8ca30ef988e3c39891263c1fa321490b94d98c103dc0f6263890923acca223a498f2638c873218f0e3c19bd9321dbd63bf9bd1263d96a55640f703d8909248cc86370892103dc0f64c148cf233898e20397425e58d323c3979134cd80a5d78f0a5e690ce0f296652c1ca76948498f2c1880e26381fa6d98f0e6da41fb07e93052c1c8ce2c183be3854d273498d31385c3da6198dc24339bad370cefe6ea4ca33c58f1a6f44b072c1880d323ca520414b072c19442602a60a6f64b073bf8f066029bd1233c8ce2c197422129abd2c1c3d22c14c8b2139bdd321cf0a2484bd30248a092c1c8ce57f884a5564acf06ca511242c3d254a83da58448cf233880d23ce862a4048cf23388f224289223e19742263c3da6d249236eb8f166f6490b23c8f0a58483d25d748f32e188ce65a88f26db8e8291487be0d7882646786ee1e048f33c188f20f49a1d23adba63c39ba9233d15623388ea24297420ec984d242d4423d048eb58b944257f48cf3c28f0623a88cd23cd62660295fd233c8ce23c980a584975e0ec986523cd18a5d048eb23381fa45548cf62383be5e4480f2039a7921fc04e4c1487b0f18f8d203c80e61f83be5df480f65a880e6e348733a3835e2e4885a96a996290c480f0f6977d202c76a1d9936e2de480319f86a51f1e62649547975f696b654741f70c28f1607d478ba258f0a3bf9add107cf163c29aad07dd94a3bf994d02bdb563bf9b5102ace2a911404f02a80f622980ae07d8dee013828e8a7871a94f85a50bed5e6122848e323404f07d80f602a871a01380ae34b8cc23158bbe95281fa045833a0cd83424b592de926a7d907dc2f207d82fa02b80f602a871a94f8d2222987124c3a62610193d61f681720a1827e0ce983e0ee8e6a10786a61db9a050eec3ba1e2853e1509fc11e2d32e8c643bb870a18a1529f3507dc2fa02b80f602a871a94f81fa1c488a68a782f24c783ba2e08e2a73ca44607d86a619d9d8611c878a1e58e6a1f1a1c2862851a85947c7729a31a145a2c11e5c71a0c2478b104982e4a9849a1b7e0561aaa18907dc0ae07e9cf238a80aa03d871a94f88a68a787120bc81f619d94427618472158a6460a941f702b81fa0ee8e2a990944a2d480aa03d871a94f88a68a787120bc931e0be8d2234b804e93284de07d856363c8efe63d41f707d86dd137ddf643141f70888306703839e1f481f50eec0aa02b80f61c6a53e229a29e1c482f24c7804e34b81fa96f81820be8d0a9148ebe2dd8e7639e867aa4a83ba2bf833e1a982a609c839e1078e6a15884dd0eec0aa0be8ebe39e8e762dda45203d88a602ba29e1c6a53e1c482f274e8d2e07e83ba0cd827a09b839e4cf8dfe4be9d9221f43bb02a82fa3af8e7691480f61c488a60ee8a6a992828a083887d0eec0aa0be8ebe39e80ae07e81060ee92fa94b43bb03d82fa01380ae34b81fa96fa92a02a87129148ebe39e867a39d8b762d9871a94f88a68a782f24c79d3a0ee90c240a83320c186a61b7c41e158cc86158441f5c283be60a43bb94f931e74e82a6060a53e3428de609c83ba0cc84de1a98e6a63c43bb40a839e0ee887d0bec0ae03d80aa1c6a53e3488d2e07e8712229804e3a98e9a0be8bbe2f08bc639090ee0d4841e6c4925674ea29e649441f95a8b2a2a58bc62f087460a3827e379841e0b791060d9a62665e441f2caa49a48ca5e60d180220098c720c199d10d4cb2a1e242fb02b8e9a3a980f602a871a94f8d2234b81fa01382fa0d48de61078b8a1b78e422ca87460a3878b) (ReplayFast.packedGroup 6 0x26488c212886ca1219da63168b0a4d2861a4a7a00a0ea892d03cd77a26a974227780f286ea1be802a1ae2058bfe18f87d503cd742122a25a895a01220580f218fcf3a096889e3f9863d264c99278984ae86d499312984a27a9492f229838b0e29655005d136128848a7914003000801679ca30a5de881346c9125195c0823d89125005c65686c82f200586575de800244982f219591b278946575de912615191b27aa407726a977a277892e5d08df229b95e226488121958c0203c807643c83ee51f99ce80d499313591d524bdeaa7a78a4a03c48c7020827a06f48c378985467aa4817160858e8044657810a38e67386560fb4813892a0120fb858e3e68fda22786351b2c5b64dd46273b98c6a12040773348faa3ce8d19000c0028c297b6000c00226a977a277807685ba3128c5a30630086268c3893658b462701d977a00089ca279a31626aa16e8c48cd236f86ca189a022300881288688c6673481300080768c4a31636f88c2449977a000807626aa16e8c4a3163348dbe30081666918d6682c88123ea8f3a34548139eda6c21a5a31a8b986e61bb478722c8c8d189e31236f8cd27579d62449977a0598272189a21a381a44a8068b7a1dc87860d7a6b91b2cc02580904901dc0025de89e627289de26a88120bc86ca5df881686da1ae01da009205c5465b8a3a201da38d204d742000977a27989ca27789aa0bc977e1b2881686ea1ae8028cd22ff8256204a12250c88c73ec90ae34548132308811205c2f215196e2095858e205a25642e9431205c816230ca765e44817095881313093e51b2c2f25df9da65d091265de816609c86ca73aa1ba1898cd28488e062e78a125fc46cb0bc977e7699742449977a05980621519da2767a38e303862689594322e78fb22849046230892e5fc94323ee903616081d20bc977a05985c2381929e3338992351888e143a58e1cb908620588120bf86ca2ba4627575968e5f0835e93140f330087d5000d67a0bc80025e6a309005c5468e64003449977a059800285ba3128c5a30e0188c02071827280880b200580f243a401730f95baa2c892624d97be8c640030bc8df2449977a05997425df800286d96de8028076961a1ad000c2f25de9126151a3a22fd8c3e000a042095858e01da38e22786423f780166798fc62498c2e8eb407724d9489000cbf6151806209ca3b2024809a83aa38e24d99e643890ea01d904637d8f4e02d88c6000959e2a9862617e934a16e818e6a257c316ea76d5efcc2e8c1567b5de967a8c2977a59e97b70bc979b8e6854686c579313096915e3c25680e577b54382f159ed126059967a02d978e85ba31601897795e3c44e59e577f8ea854686f577b5b7a0225d7d9ce3ef80f33d381c63db824203ca0b1381cc4a15985c266c8e064a74e931018e92a11444f5d096de110c4425d7a042113a3aa09590ba673575f0bc854686fa00a50c858209590bb51f8fd622786412e7c2f2449975e8ea943216095c23f08cce42e850a2e785c23b4929d5d7c54686f974b33495c1567d59e84857433768dce8ea573b94d95815c9d40e5b9860e5d8567b44982f25c9a16e86fa122130934a802858e59e85b64a7888e22996895c9c2f2769912656784c2316934a5b8972616d929e2c288a60ea838a22497bd5c9cc5a73c84795b8e022151a0415b7c272071559f886854689544c731384c656756b730a808a588466b304840688280ca6fd96b60208cca00486695adc4c6a2a56af0939265561c0c256152e70ce92e5578c0ca13195e15a9c5d241a56a33198cfa28c814e13c884e36c56431dc962958bc9425f995b9589d0fa25056231328439584ca122a0560b30a83fe1d055ff255a49532acdee32a548b0198bf25229e1267955e3020827a74655c350ca7ae35555bb36e99e1561c27604f557b3168cc155dcc2696f55633078cc1556d6da5de81ea59755470669781500c9b2500501304b81e632d9011293ca3229341db5b581da5cd553f54f93b154acd7a6448ee5547d6d64ff81de5d6463354796d618c93ed547c61618493fd33fccfea1a41db1388779075c1d607696dd544c83e229550b5e288be5dd4ac333b8f222b085113e7cf9e2de4b1b2c699f214599fd53cc84a455478706e816605887853cfcb2a44b8f3ea4a54cf29789969e4a4d1530df2e1a69fa5270c9c23de548f0a8a44551ddb8222f9b9151bc3da064819e533400778b9ece1a680054a2c0ea7a2528720e928608996e1081c99629782064a2498704a8985512c106083906647453eb79c93db091a021354ccde02d8c4a1668457115a7ae35453cf544a4d53e3d7223e348ef01188ed306cc1a32f49672ab896697353c33e19155349cd2627e401f24d801d270d07a2704f933e4a8d5355cc4a355529b2d892994edcbaa987537315493b54cfcbf24f343e722083e5426c83a4264b0b2c293c13cdce8e3cd532f01898e94cac9b2643523f09b923d4c8c0d293b530721e975d106cb2a106513b02691394b2cd6e)))) (q (q (q (ReplayFast.packedGroup 6 0x184c1ea0008d7e5da888e57e85c617284d623141eb07a80023138eba3ca863239d8ec22e0818e2fd8df618493633c3976518cc1ea3ae800231395fe3ca41eb07a800218c8dea013a5d63138df65918b8e3588e7635e93623b08b465a38602479970262b872a4dd82f689384967a8568f5a58f165a2564756686025da463307a804e3ae8e260008d423ed86329f08e7635e8ec22e0952b22794075d497564c18aae5d64df75ba8f165b5463307a804e37d41eb0008c4e07a926a07a8632501a6e22e18002510918a12e84d2462952a58b9afa56e96e63c396e958bc14e4c4825554ad52a503540700081ea3138da23fc8cf26be841f68a8ec107ac00237a841e58b996a510a4ae35e918a08d9dba40894124fb94064fc93e24fe93f607a8f8958bd62e591567b25d9125591ce06566860646f559b566969558bc41e00095fa3818dea58484d24c494f9584d18a580d2aa692441f0008dea9758c4e18b841e3588d7a4d98faa58091266be83fe1348096408815e5ce56039758c4e10198ae43e9022134977a0598f030209739107cf025da860e10755ff3fc95fb1339125462d12633e918918cc6325c9414300d802605054f737a9e6e76e94f94f9d1265de85be05998be005462f53d862e18386024f955bb025931206f815e15c55634ec84d954acf0e504492f24b887953ed0f200254f75b5968a18193fd3c0d4125058f024ff54eb53a848a126a1b553ae122129a251539caae64d548b1079a9110bcc1e133842d518e2b215aa24d517e35a86c869683954034498cfa57e9189244cdda8e6431b3768dde8e8411333e85ca641926636c831a0448b92317891230d51f347ca389499c5ca70451f380d9266892519f2e4a6750ebe53a0eb513700d8509440d39a28350fb08da5aa053457315ca01e15aa0111fdc5da229457315c87f543cc2627ec50c7313956142ec5c622950af1dc88a5408d78e7a84b9f848a00a86d891a87046871df8e1e1a146b733e8c6646740030008b9e1ada3128c58dbe408508f42c9e71341d7461929705000cb9e1ada3128c58dbe5e792025e080020ff8efe5e88e763ae91169b88c3262b8b4a2e08d0630d94728c1908726c9f7d40dd8de42f4b9f0008df240d84ce2e7504b59181d64fb503737c8dfa1ada312000903657fa30679b9f7e26c91f25e183fe3bf978a44597223ae8e52985503700084ce37c4c4b5e18f165d5445731284552e7e47a2e18eba3b0a73a96b46b72e786b65d090235e78efe5e88b869b84b9f0008df21ad84ce2e18eba630a6e62db895702580a628246b70008f621ad8df25d080022558bf65d08ebaa43979e3bf97a23bc91169798725255c9561ad8df22e79afa5d0979e3bf97a22e3a6da9b18e763578f221b6818d407c05e03e4fe77ef85827d049571ad8df22554fc7218a6f51adc0021ad8f6342c8eb937dc89e5da46b71ad97420008b9e3078df65e096923318cbe2498c5a91e8f621259f42431a255255d7422fd46b7255804e1ad4d470b188791adc0022558dfa29ea49637d80023078cc22ef8ebaa4386b52fdcbf65d84d1f4459bdd040d7565d4975a0409305255c00237da47a37d8d1e24989562e79afa5d08f6209a88a61b28d45381d412355cefe5054d4735193e5347c0023078df69258b9e6be83fe3318cc29528dfa2f08c563168d1e2a08e063ee8d467769eaa7a789b25398efe53a4d471259f4289594028924d1f92597425848d467769eaa7ab8d1a7a79e463348bfe35591023474fbb5178efe518495737d89563cee3c66f7495737d80022e7974237e8f3a2a089262558f6209a8fab5048f164ff4f637769eaa7ab8d1a7a7932a33489b22ff90f93cecc1e9c68a629258cc22ef8eba1ade6161ad8729381d7023b9952aa0885c233f4df71338001351c2627ef9fba5d29f41095c256776824e77c4d1ba469dd9095c2560989ed9345c2627ab4c8f4079aa52e7c0020258b9e2ba8df25d08bf65d8818e2e0979e9b88c3f3bf97a12fdcf165e74b9f00080961338aeb9b98eb9295c4ae125a251292d4f63bf94f924bddaa7638aaa72c400f7969eae791856a18d8fde3f592b6923800d231e0320959e9918fc26a408461b7969eaa4239df115ddc8e15d857281144a38ad9ea68e8863a80f413f8ad85768e940035de800212184a2186863e04fa21a4a9a30e8c29d5e758938202080c6986896e9758cc118fc61a128838b5de830309ea30904fc61a032863e5de80821289d5e75880021219126059840604d813e2cb8a5604180560c0902a69d85ba16d838918fc4a28c2861a449977a05988c5186c4a279c84a2449a16e000848e88684aa8c386ca1219d623168b0aa2a838b808a3020ea88a62248389128c0025de82f2128861a567848a18f881709ea1b118fd77a0208f5a449461b00082f2128861a5df9742121977a449892e09e863e205a1b124bc0823d6481712987d7151a3a118fd77a09e8dfa6fd8c5a69d85b64a788a69bd8ed26ed44a30bc91260008016) (ReplayFast.packedGroup 6 0x3c838a57f9646380908a09e9f420db9612821564757f838a76e962f56782f157fc38a8869e4657f80150e2c38a3d88ed9205e65a55a438b03c8eda0e2848a2059779584d2e60ce97e90e2cf620e2555b9f188a54c2c36e7df4edb000848e184930a3b6848d03cd55a03c96123d89e45584d55a88680f257fca5657dcc1e2ba95bb9c6a0860008096561c36e7d04edb1848eda000555b03c8f6200086123b6930b12684967769ea6307a71a4c24edb79c9f7e127a30e307a71a3b640f35de9126059955a886959e005808206f95865de801602080f253a5587893955b5de9126059a4f612340f329b958637a80f1123c016123a16d407c0b64074d073419eda0949dd954ad96aa1d551f4588f0665f550b6f28efe6f354073b49aa94fac65210c8bae97c4b4f2d3a5ad4f6c3da54b539f83ba05d4d0db9a3bf9b954cad4da3bf94dd4c2c36e78052ab0dba0854a2cb866929af149bc86a68b51bf5a383da6518f0e65251bb630998ea11519f24298c22e18bb24d08b6e34951830f6908f0f59451421d116975a549412c96e8344fab319926e11e80362138dad3c0cf028e88dbe8e94f033718dd28ea4e873c3949d381e24e8ac859a8e749d346789d137dc996581495379689527ab4d336338f0a6364d07092825e77c4cf311d84722ea802210e4ca37ef9f421669f61312e1be80285b286a4c3b11c847600da1fd30dcee6a08a82d298e432a0b8eed254c59a791442f254842e89685928af49538aaa382166a245218cb2e55445a32bea709167d1d6298a89d10bc5aa168a201044e506a118eed03ac5c63a140b315985be88692a602fa921000c0ea8c4800204480b2167842e46e459f1678eba02c80ea044a3129b8944292b8b827a1a2e621880fe8c38dd234148633ff8f0e5cb459f02c80ea044a3122fd9bde374a30e03fc4ce8f140b300080ea044912602c90ba449a312462944246e859e3fc40b33ae80024498cfa03aa16e5de81128c494f62fd9bde3748e768c3a30a313a3c6975a41644e8a4e121a2c6249896e8c1a022394939e79c807e3ba8f4602c85c603f918a0c98c8a1c8442f374842e8c3448f1239e71167cc4e077cdd28c3411303a80023128112077859e35f8eba0138e0659ea6e69ce85ca02293ea7df459f077811231280021678d623ae944259e8d329b9459f077811203a80025668eba1849afa33e859e36c86b6313a21a8c3849e423459f04481de1849afa03a9f7e167a309184e73a3ae41df0448c4a03a94f600091265dea16e05981de35d8d8235f85be041959a886804e124848e8c39e729758f01077d1265de816603aa16e0448c4a000918a510959a013998e06f80220209e7212a848e8c39a56886411331280022188df631280ea8c494f6000811235e81069f0804e65a972208d8c36808a306412955a42184ce38081de12c8cf1077d31207584b21b341d702599a9044cdf63128db603aa31200091be0138e060759f7e6be8cfa0778e021678db230e8112663814e07a41138c38bea1218a822498c9243890464caa30657d895279c81124f6459f0008cfa3ae8c3231280ea8c494f635c8a6229686129258b828c1887a26c950a3bf9785077c00203a8dea8c241d701380ea53d800202593123288faa380918206ea27600d815e80886ce16781d60778c66120a30220c9661460ca5a0714fab0258eba30c8c4e12e973a05786cd37dcc4a000912637d818e3ae8e3e4dd4df70009612312c0ea0008eba57ea7c231294f635e81069548d7e8c48d8a30c8c368c189b267e9f7d362d1264c4977933cd31209c86cd18bc69682c41eb092a02103ac1ea0c680ea3ae80022fd91ba510a6e29b1918a2e0818e9b9967a0ae8d31183d68a3c29699180d77a09e84d903ac1ea3ae8e260008d4203aa7c239d8d7e35e8ec22e0860e180944225d9189180c62e37d968e4228602501460f00080ea3ae8d7a39d8ec22e08d7e9f081ea3898d42063860e3ed9529183cdf64c28faa18397565be97664c1951e5d68a1e4208c9e9b282b21e59a2e04c8b2e67640eb00095fa0138e0603a886256688c718782f1218ceba53d886223140eb57e804e38191be03a860656640eb57e8eba03a886338f818d03ad1be57e804e38181ea00088624499afa33c8bbe3198d7256e85725c6998ea2795fa1c3871a19e80ea40297724a2953103ad18203a9e5a15a9e4503acefe54d80ea5dd4cf30139afa449809632894f624281c5328c04a4d681bd218d5fa0138e0600096124aa8eba69290b258b46133b09a4a94d804a14441eb18481ea97580023138eba53d8cf29b18d9a3628ca22fd810641a8e1237693be218a35e3c3900933cc00253d8c4e975861233c8ec22e08eba3ca818e6f751bb5e88efe5e74cf333c8e7a46ea535184c1ea0008d7e184804e57ed76a4f9cf163c297a5184d4f607a800235f8e0618493e656654f70ff840644953e736081069758c4e24294f64f9461300081ea975861257e937710188c7507863360e818d)) (q (ReplayFast.packedGroup 6 0x1d0d12633e8c4e00c94f61d0441f10784a23808812132801d128c4d6007441f01d801e10784a238084da29d818e1c6809669182e2237461b059a475128c01e10794f632b8ca64d68909107cdb600083da00784861078e02136947207182423ed827292580c615886421288fde3f592b692390be186476f1db95ad107c01e01d84ce01394f6449816606381be2e080325ae42b713381dd095cb7a1dc817a36b407701d82560009bde39d8ec22d2977a3ae8c326be94f60ad838a077857233e8c4e2938cba8b18e0e3ba85c69138a1a3c383d6a0142b75de9bde39d8ec22e0800223a840e0f68c9a18d42530949025095c0760008d5e09582b609b827a15c841d0adc0760009bde39d8ec22e088ea0f6801e0ad81de13686361038c9b4009ad90adc25601d9bde39d8ec22e08b863ae9a22357801e12190da975a41608e82b518fcd5e39d8ec22e194722e08eba7a1a4ca00088ea06083da18d9b4e0d38e726b6457f03197f90add4f600091260ad838a33ea2c63838eea17193110adc2b609c841f0f683be0f4986aa3696150adc926090a30a7a8a39a86ca38602d85463e9425701d9bde39d841d01dc0765de801e132801e0958fb609080765de9afa36d8002121863e3808df229da49615895da054c2b60f6857e47c864601c8fde3f68f4a3cb8c9a40789368e8815280f4c9b7a996ae77c457f3468552067a3a2810a38e15f8fa10addfb67ee9dda0ad9fad244cfe63fa9dda50c9fbd095c0765de801e132807618f801e2448e0229681066be8df25de94f60008c9a10395da0958bf5326d77a36d84867df80020bc8192315c56202981ed303c3d24f24913007807618f89112fdc3da52994da3bf90023e394dd244c4860008db66be8df20f682f2576946e7b69f7e7ed9dda095857e52048cb2329e7118fc076180c01e115c4ce5de43af02d845503cc0f2789407708e83ae00780761808e0101dc3ae44993d605994f60078ca632b91ba38a89124398dfa09c912605982f212188c201d863e80849130598e9233e93121438be21718eba357a50d18fc0b6072805a5d7a3150ebc63e08e814737c8e020079126136816602098be6488a5a041912653d8d5e05185c60eb9a2d18fc01e133863d18be2e618ba16d18fd12605991ba071425318f825280848c32309e711b3c936326894118dcbf60f69bb1184c71a23945af16ba921110d4960f693ed03cc3ee7a7406350383da535401f018801e03c84420778635110e7161108573244a309031c5721b34063007806237c80c600094f603c861235f8eba510918a022a6e5184cdf235e810635083da64f8eba9f09722389918264e994242294e5031c06237c801e03c81f63ae804e22980c642c81450c6d8d63bf98d9051d77a449918a02081663a09581031c5c659e406300780c60189dba36240630078dfa25b90860078dfa25b80f207d804e4129dba01840c700780f253d80c63138dea35f8d8207d8106013919e76e967a9a69779031c01e37e896e421801e37e896e15980f207d804e357814667598c9018e5d63308c56952804e5de808256080c64e092dd007c0f2018801e18481df0c681de8c44aaf65191b620f99f5232c25e7df45638c49e728c3a3060adcbea24d80666fb401f0188e022328d4203c94f600083da3ae8e26007908a0138a7629a993649f81f664e993e5c88aae650401f3ae80f200091820078cd230c95ba9b9401f25d800203c88ca4608062007a672500401f449800203c88ca46080620078e023ee863e2299266209814d007c0023ae91828c49e728c38bea334801e99c94423b19679007e90e82c80b60fc8fba9b980a602585628c19f7e0ad801d300cf6244948cb0188df23c0863703c861300083da651952a46d45ab886a2565679586848406301895f658b406303c8062110838a31392690e2d7420e2a311110e3c646d442b44581f5018c43603c80620138ed901dd77a36d8dfa09c8441018c0f2184977a449816656c807616a806237aa399018e1ba018800237ea3aa44e94328e38fb23038f9a41181c6359842a26aa0ea0b288c916ac5aa229912633e85c609a850620a8fb916ac0b636d908e0bc977e16a929d01dc0f218495b25de91260598db600083da7aa9e262308c0201d81be0168b9a8f68f9a3f68636159857e1609df27aba6ba053a45623d407703c8612230807637a9ea1184c6120138cd34498f625de45ab3348ed216a845556cd77a07da7c2071558701895b1423d77a449816637e81c69f18a6e99f40777898dfa01d9ead3d8d28a0714edb5de912605994f600083da49f81f69758e765c090da33083d65148a7a37e85c6569461300083da07da5d639d90da330a30a29e908d03cc6123b6a21a3d88eda18480f29c5a24d3b6c6123b695863d8cf6253a55878c38f624a94edb1848f6218480f23b6848a9c5a1b13b6e7168c246130008eda8869e460058a56307a71a821861256155ff5a7849a1259ea54c2d30a82c438b36fa31503cc002) (ReplayFast.packedGroup 6 0x7196a90bec2fa46f82fa3ce848d166c0c617997f5128c0c65fd42fb0be87c616691a60008d2234b838b128838a49e457715d82f1166c00234d8d2234b81c2a2384a115dd35217d9451128c1f662b84290bec0021238dee29084a20be80c6522857344599c24bc8f164bf44c7886a276166a315128c5e612887c6131851309c85a5131c4a21f184bb69c800112de30a21fa24d123d4ea88692a68c34017123801688644a300085e60becd360bca62605782fa09b98bd0bec48e0bea1210e2cf164a0415303283361c483429cd40df16d953d007c7d26c384a9000c0de00784b200781523ae80de000a6e6008802611e84722ee86f21b98d5a1444003007800270681530378eba0079afa12ca739037c002037801e44981520e284b616f9401054d126000801e05484a2063870e39d84ba500912639d84ba2e3977a059a6da3b98eee3c88c6a210848200e836a1b644bb16f883e3bb44a35448571054d12600080de00784b612e84a20638b8205499ad12ed1b6077841e22985b644741df3169269000c0de007800207784c612e8f39131c01e000838a07780de44984b613084c5000c00200784b200080de3ae857639d8ec22d1801e2e3a73a6be84c601d8d1e9d185b616845ab0ef9869000d77a449857603780020078d5e40b83da39d958e01d8d1e9d185b631a848203483be0e7986915dc0de6f74573131a6da3bc8e31131c5be3ea44b731985be3fc44ab15d8f5d128c46610085ba417818e2e08eba3b08e3e94d445732391b629286063d741330328132956441f264a16e79c84aa8c340df115841e037801e12884b244985be1308e0229a94021ad4457007845612c84a3007841e03786662294457007841e31980de5de912616f9986462845638084a2063870e2a5848288489ca27990ad128c5be319847a3eaa21229686b5115cdea13085be69a8faa8848df61ad441f0078df2037841e37c845600784ba79b9af9115cdf2037801e449841f1b288a5051c5b28c040df10780de35f801e4408571037c1460378e02007841e1288a6a1ad8455128c0de380801e107857213196a205180020f685aa12d861a12845ab007841e40b977915cc01e1158145131c146107801e16f845712c9125051c01e107814635f8faa59e4147007841e44280de3808c6600083da0519afa16f86b669d8a6a12841470378e02007841e319814616f86b611e8a5a29aa211051d1260258aea44940df03784c200740df1078dea00083da007910a0379afa16f84c63ea828212840df007841e44284021158d7e69a9e3e3ea80de219912630792ca2a7814643144571078dea0078c66100845616f86b669a960600f8b4a4b4445779b9125113d0228c2441f0078df237e8c5a1079afa5de84ba307845640e801e6be977a12ea8aa00083da11384a33419329113c4ba25b808a9b4441f0078df21308df29758dfa1078a7a55e801d107c01e37c84c2107844e0078df29758457a2a905e31684028fb97029d185b678f441f0078df2130844e00780020f68df237ea8aa578841d113cdf2007912612e9e6d107c2524ca42b73ea8ff108ec5b250141a731981a697441bf2ea8bae44d8479051cff645541331c49a1901fce5e24f40774509bdd017c022897401f00780765de84ca017801e04c8076115a252895a21a7d0855237680020f68486791826206386463f7a482a04a24a3ae8aca4aa40770078076132805e0518eba895a2522fa807604ca21a37680020f6801e12191268488572567816662f824204b8b9a30b807d051c4a201dc01e01d823904cc01e06f8132132977904cc1be017a2568868dda00083da00781466f78e763ae8ec22e18b8223a9a22892a24e51d827a04c88e5051c1be00782b6380827a13281450adc4a206f407f01fa24906fc05e895a21a06f918e7d041bf0078076136805e895a21a37681be18f9bdd06fc01e01d84da025805e895a2522fa9e468868dda1218e020ada2021488cd618ea01205782724e481be89289aa58942b705991ba51c40770179e46895a21a37680020f6801e12184ce09a85a9017c41e5de801e132841e6be8076007818e01788a61708b823b0815233f405f107827e107977a00782b60178076184801d054cb82692405f113841e6be8df20178152663814d054c41e5de801e132844e107977a000801e1218d060548d063159779017c41e6be844e37c95da113841e5de800200784ca01745635278efe528405f1218d06017815344b8151017e31279ca30e7df85622fa805e92589266fb444f180841f01d801e107844e13285734a29125113c41e00784ca195841f007841e08ec23a136441f01d801e10784ce449928a22984ce0b3870e449816612182f238a8f6e9f188c22f28cfa19f844e18b441f00784ce107824201d801e449818e1c6870e0b3928a449816615c80020f684860bc8e2a8f881ca23087721d0a30a5df85823fa9431107c41e01d801e20481de184481300784ce30080751dccbb23058801))) (q (q (ReplayFast.packedGroup 5 0xbb80d623184ce64b48c700080d60bb88c66cd848633188c30a38a7213b458316082f110bcd167ef400f6f788821808a8628488c2098842e00348c703584ce0bb8002035a3c6185e09e1809bde22088c645891b618e98d618584c5231c60223188c9279ca5679140e7055851e03949d765a8e161d048ef191800e3f792b623ba25a8afa3a615a90bd23bd5f270e44d316086423f792b6708851e71f42ef23b84d20bb80d6272c0020638d2207b9ad200c8af62be8c7258248ef13484ce03548c37ef9f427d89dda33795c121fd4fa8c244d325d80d50bbc00203583fe13482ee46987410ebc51e333a2028af83ae79645737ef9f427d88d5277642ef00080d6134857223b83fe44582f2670858204182ee089914d15cc4d24178571134c0d600088c221f824224e848625e8992134827637f45831318ca21478581264c2f236d95fa21983da244df7e2449f4125ecd36025832124ec0020bc8c2a827843a07d808a2199f7e7d08496776487f035887e132800203588c223b82f24e28c2a0ff840e27b95fa2198bf64c2892709a9dd9242c2f257e88660f69f7e77690f24ca48ef0259b4121fc00282781f60bc95fa21983da7df861e4ca486757e8d360f6819e4d0465b4ca85b30f695f9035d6aa0008866035865a5aa85b206391162e0a6aa2be925a07245b321f96aa16c8512237c0c61799ab516cc5b2196458388085828af48038f88e2a200465b21f96aa0358002237859a6f7827209b8b8e4938e7644584da45da7462be8b1e2c5a73225e89f2026944e3af87221968939237c87e237a7a246996aa00091164be99c115cc00203185e615c48df21f96aa0bc88c209c82a5230c0c6179948921fc5a200096aa219c9ea16948133a194991b2c83e17846573c38efe983462f69c96a917ddc8a063442f292819a54241cf2c1842e2d28b6e073442f34f8cea2c142fb23ba41207140d718b96aa03585f60be863e031827238142fb17d862e0be8882178883e18e40d75aa862e0be80021b2865618f80c610b84c618f8812210a70e08d80d6275a211204cefa18591b51dcdcea757851601b46cb5aa862e0be86560bc86ca65a86ca0008e161dc80c6057a6ba97f4773497874367091151b2c31a3ee85fa13146570be862e178830b15982ae20f8fba0c283c6a19463f6348f0e635463b5478aad18bc5f612380169c584b5186d5b60f496e5184e716672460758d9631180ca4a3c18f0e53f45f70be85b30008d3601385a3) (ReplayFast.packedGroup 3 0x4198ae0eb82f1039c00e03580e6075818e4458afa6b441d700380e61b280fe3b3820a13182ee0358002827858218f40e703f800e3b3820a23184c60bb80d616681d6018857210b82622549e5a0399ea5082e21a89da31679ca30e57f8dc6354400f03f82ee03580026f78882003824208284c641d84d218588c73738dde8e9461713188ee24444c757f89e5082c8de6f7a21a13195fe6ad992e082871a4c9400f0bb9bde03f80020358c2a0ff86021858486063907660e887e232842e373800e34a9ad207b8af62be9b1903fc2ee03580fe23144d31348dce8af851e7ef48c7)) (q (ReplayFast.packedGroup 2 0x57f84c688641d7067891103fc08a9308001035e2c62859379003c0d6003808a0008c2a58840e78c58dc68c3400f035800203f800e3b3820a13188c60398242075888241d84d218541d703980fe0038ece08288c613182ee0358002166907615c85824458ece00080d630a83fe5fd8212) (ReplayFast.packedGroup 0 0x3af60e80a90bbc0026f78d360718909039c8c6039420b)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,61962300),(1,16795505289736),(3,16380513045564),(5,6626091433228329),(6,11407790846519817),(7,1737278697243070461999),(19,63275665),(23,37821063),(24,16518482026512),(26,3483441563472314004),(27,55399466),(29,32274743486),(31,17556664045735),(42,28507712141),(43,17480565686330),(44,151717403387735397351201524703247),(49,6626366581143599),(51,6732192562617994),(53,2236387737540332716194),(55,8422215361582759),(57,16386423317052),(58,4602096378972034722),(60,1380742186403670657093640),(61,28494047261),(63,12941853528636),(64,1003045390995336957296668),(65,105667),(68,4602167434374108810),(71,66668084),(72,13833189533829),(76,3482912560397752969),(79,2199348511583874605615),(80,13766483842697),(81,3429358014681865743),(82,34288006815),(83,32126883471),(84,4006598472695100041),(98,713739135548108042061222406),(104,13971912755531270),(105,16447353737383),(107,8985302751010349),(111,15760158970023),(115,2217905068776388370574),(117,77354780764316041652056638917458448),(118,6768204634412572),(119,16523996516519),(120,25953593389),(122,6624428184052237),(123,49367684),(124,27425319565),(125,34141720616),(126,28476217373),(129,1912937800243756735624),(130,8175715902060585),(133,3501490389229839492),(135,13081709985412),(136,13286388871825),(138,13423693340815),(142,4584113442960211471),(148,12938356226065),(149,1182800013585708811639979),(169,14318928742445),(170,4401779703401171477),(171,25954172462),(173,4331880536083353767),(181,66945725),(187,4582988790213185596),(188,44),(189,2273100658112838574729),(190,8530935482491021),(192,6624645237471280),(194,6803732765417512),(198,17478145039400),(212,7755226541011593),(214,13081710778015),(216,14662395310739),(217,4511848055746157739),(222,84617),(226,4295675682454851624),(227,3068228172919359508),(230,969752721797568010761),(235,16726262622861),(238,8597928099768365),(249,39919681),(250,55650951),(253,8248834508279973),(261,6697561039654559),(262,28642194053),(263,8175715633625129),(264,41496628),(265,17549278131352),(266,16936985514024),(272,13217531190288),(273,3357093658236577831),(275,7331287750703121),(276,2310120247046198598282),(277,315018180032258975980636921916),(291,8175715909400617),(296,2217074680000968989756),(298,8386822673037359),(301,7331290979268649),(302,16586664647228),(311,2356363878178964989090),(324,6626366313537165),(329,8315214024956436),(331,16240656586797),(333,16243074091053),(344,17478138747920),(349,6766963653369384),(351,1135142236160496122781756),(354,4257672155267357220),(357,3068298541932764692),(359,2226603803815463164553),(360,14044050835600),(361,27966657700),(362,8457464676646941),(363,567718998911956108975622),(364,66682945),(381,2227110179091860509346),(384,34154291216),(385,34154295320),(387,17480560955420),(388,1135520971967678734473353),(390,16516068204590),(392,3429009823834334253),(393,4602484092648902278),(395,8495745466976400),(396,32665598121),(397,32262647920),(398,8953346717155368),(399,16516072365096),(405,17487000842361),(406,34141708304),(408,34283292353),(409,32128192679),(410,1126113366289273293970057),(411,2310247085608601717892),(417,17273063298706),(428,16449638322343),(429,17486879217319),(430,8316591373581357),(435,2165675696575500297),(436,31720032396),(438,17209721459866),(439,4401293652019929124),(446,4511425705306069133),(464,8988608282592418),(465,4511425704901030541),(472,8353979338926733),(475,25682597522),(476,7436844632406061),(477,64344787),(481,31996872334),(482,66682932),(485,7472301440264725),(497,6626366855387176),(498,17486887375534),(501,2180901762968771123749),(502,31457629834),(509,16449908334223),(512,1154493159417599171303989),(514,2051559162755627185835),(515,28507678796),(516,16516066073616),(517,917783781660757141558409),(518,55921305),(532,1182384329753501452801156),(535,24607800986),(536,14939154627728),(537,8953423764412941),(539,4511986727751605406),(540,17553048041119),(542,55673428),(543,3753620909464778769),(545,25009410213),(549,5858627394517110824),(560,2217886913085791606920),(562,6624300948807697),(563,28495620125),(569,32252174448),(570,63023188),(572,34274899615),(573,22588444689),(574,8386479754137230),(582,2111632497415573007),(584,34146975828),(585,3391642085789803020),(587,2254329266874057041980),(588,12047289496209),(590,2347084735743193074236),(592,22279223282185),(597,8318657665518213),(601,1118012596406291041348),(606,16593246822029),(607,2254760447494271019532),(609,4349647685546488465),(610,583724235251445492124037777),(611,14594330372125),(612,161290546348118183628165734223888),(616,1145039491980287370429602),(623,1034911435143677485071),(624,19599566604300),(626,1140289671060335934130748),(628,156196369766274334317391816496260),(629,4602167440687062178),(639,14321218848908),(641,16245767640204),(653,17487022115502),(656,62496963),(657,14320815146638),(660,8601369860208782),(664,17555460283563),(674,29579114143),(684,14038809517709),(685,586260312505542291845104782),(687,25546276491),(688,2310120247737564355755),(691,3699788614818142854),(695,27425315465),(696,1182763120097559780877466),(697,32677941928),(705,4331843912636899470),(706,15835320110743),(710,8315216174537236),(716,16589229740697),(717,4403268461768287364),(719,7190414975900298),(723,17280317884556),(743,302619200504871877864681918500),(756,4259152724753459845),(770,64342227),(771,6765864145664528),(774,4331669436036655784),(781,17556546608299),(782,12530343563431),(783,17486991122460),(786,2198591906439259774500),(801,28361698446),(802,32262682295),(810,8354735928189065),(822,28639590047),(828,12530342776485),(833,6624438944561169),(841,586260312361920717789430946),(844,8950048048045096),(849,14594446995989),(851,66968793),(853,17474106177552),(880,34288797374),(893,14321488055943),(898,119461),(901,17555864247454),(906,53552781),(909,34140091420),(915,3483475990314031237),(923,1163827537165161588667027),(930,4511425017169654925),(946,31852929678),(949,32932980379),(957,55650955),(973,17548612031647),(974,16523997575336),(975,29583821465),(976,8988393650863758),(989,2182738189799930394),(991,8460705119967406),(993,66942623),(996,8457466832547889),(999,2310084218940549592243),(1000,3699591022661129),(1003,32275021486),(1005,16593122054801),(1006,17477333438480),(1009,34288004783),(1011,31854513807),(1012,8636626986706594),(1016,27953996297),(1017,2198555101925778677260),(1022,25144671897),(1025,2272956331814239162006),(1027,14252497773196),(1028,16588416044177),(1029,14539880979524125),(1030,33318940),(1031,4758337235311401481),(1037,24821836041737),(1043,4404043690494231714),(1045,14250072158865),(1046,17208109275802),(1047,62490254),(1048,6274522591290413),(1049,32397664910),(1050,2217922979068116565154),(1051,28104794253),(1062,13286391234193),(1067,2051559162479272621739),(1070,16449908334251),(1077,2033040465814479519377),(1079,6415535501550220),(1083,8812686414289562),(1084,3753619180717613577),(1086,2356399834675840622735),(1088,17555590305447),(1089,3717134510257938052),(1090,32122162831),(1092,8988883556868258),(1094,8140465103265430),(1100,7648090052447382),(1105,2273299345634812585122),(1108,3392487346090027020),(1109,50412696),(1110,16386971722288),(1115,6837817086647940),(1117,16317296233608),(1118,6415107583921692),(1119,4277589541349825160),(1121,13012050987658),(1130,3068292138269955113),(1131,15970879490089),(1132,28096404105),(1135,32262672424),(1136,6696735056362541),(1138,4402419562538360844),(1140,17487010552974),(1142,153671001157223430222937863046298),(1147,3067664660862093844),(1149,10464721121296),(1158,1995748864086720455825),(1159,2143215012380540999816),(1160,17482177903692),(1161,21918935069),(1162,8314801708091412),(1163,4257672156356307504),(1165,8811238468959898),(1167,37558921),(1168,28491950145),(1169,8142461599575702),(1170,3843905729190507153),(1171,66968787),(1172,22185847442),(1176,8213862869438505),(1179,17549286530704),(1185,16383069216415),(1187,4185190698959524364),(1189,3970781748956334225),(1190,4313266564174263434),(1195,2309813579994122501775),(1198,8495885600001195),(1200,2309813013807095421572),(1201,4602342121975919759),(1202,8988677405264034),(1203,31729967727),(1205,16042700419222),(1206,14319869312144),(1207,17281662946454),(1208,4185190698959786508),(1209,13766483055238),(1210,15146924716692),(1213,8318033647131149),(1214,53560973),(1216,32811104411),(1217,28476211228),(1218,6624851241492509),(1222,16588961583812),(1224,25679448719),(1225,66665624),(1226,17480554676240),(1227,20080191621641),(1230,8812889216487577),(1231,11406963394220548),(1232,17482177878080),(1234,22995357327),(1236,25782672913),(1238,63281859),(1240,25799458844),(1241,34288804035),(1242,53304491),(1243,27702433451),(1244,5992632068366893),(1245,2227146137450741323433),(1251,11978432912009),(1253,32530856627),(1254,34273582251),(1255,3392487346093967389),(1260,16449638321798),(1261,64343764),(1263,8987709010697890),(1264,34275948184),(1267,1007656318752479142023302),(1270,16513104904728),(1273,66617884),(1274,23398797477),(1282,1078270508649607589013516),(1287,8531211577286306),(1298,17480965242513),(1303,3753621806042347573),(1304,3753621256531894831),(1305,1116584486446300155619340),(1307,7190825384819213),(1310,17209454072986),(1313,55388813),(1314,34141723694),(1315,28501158541),(1316,25679711887),(1328,2179928143505896008204),(1331,605503771077880293263745668),(1340,25818918552),(1344,16524814686373),(1346,17487012880460),(1348,34276210863),(1353,8636626584839842),(1358,605569995123468839950559876),(1361,4330640956810338829),(1364,25811300496),(1366,16106310948490),(1368,2208571990007230828678),(1371,8601301947592843),(1372,2180144316280612346380),(1373,16313948932749),(1375,7328126363509257),(1382,34135363612),(1384,31048419977),(1391,4186777297999651369),(1397,25009409679),(1401,6626366555704357),(1406,66682908),(1408,31726073513),(1418,25684432527),(1424,4006951489216796303),(1437,55407795),(1449,1135576565282875677429410),(1450,25277581452),(1452,21223467038),(1453,62212745),(1457,12801165244441),(1502,31724750988),(1515,1792258112626897789572),(1516,22590023720),(1521,39922315),(1527,10877018323997),(1528,10877036149789),(1530,39922311),(1533,32262675502),(1534,16518489890862),(1537,13769706606656),(1543,12805221465750),(1547,3392699692494375972),(1550,63810236),(1573,32408456912),(1586,22590070824),(1593,32274501324),(1598,17487425035950),(1611,34154303528),(1622,29584632485),(1627,4511425704498375309),(1634,28494867076),(1638,2310066204542036702379),(1640,34286961323),(1645,22590017561),(1646,8985096728695962),(1647,8455815409192977),(1655,16106311734925),(1658,8318657934755985),(1661,16518628331560),(1664,64084191),(1665,25012299435),(1667,44124809),(1668,64309901),(1678,20440229001),(1680,4258094367735568908),(1681,38609037),(1682,31733154491),(1691,2253571004612508670500),(1692,32408674445),(1695,8313701097821716),(1696,4403828449258527274),(1701,3067664669049377812),(1703,3212551775088563213),(1704,32805062804),(1710,4168023892815326354),(1715,8318655379625610),(1716,56732325),(1724,15143566661261),(1726,31724754060),(1741,61164173),(1759,31724754084),(1776,8495889476032648),(1787,529875304121149771747844),(1790,2236405538076710489250),(1797,16793909678740),(1852,53549703),(1854,8106448825437837)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36b8036009959209f81424b983360d08b222a58fd224b4953000950200349472e39502136827a06388a65aa8a963b7882a2e08ac1249cb8e3388c4e2e8a742369896e28c8a6639d9442094818e2048a962e08ac2031491b10180c6497483f5448309200d6aa172824d1fdcce20ff8c2a41a47cb172826e5aa460f0f983de251430b183830a000800e3389bde20087f63eb87ca36a8da228f8a3a2f08bc6317883e246818e2e0a73e249493b44b89fe97149270638a965aa90ae053491b000860e0c29bde20087f60038fae1f28daa28f8ce23688bc22f18c5e20f97ba18084d213295da5aa483f20f826e244d076136483f057871a06390762a584da030808204e8b2627447f7200830a6f787f60034803183883e132830a6f7860e00380020638a962e088023eb9ab618c80c5200c30a6f7800e20090ba5aa490b8b18be284c93a5200c30a6f7860e00380020bc880227a88a617182a5200c18e60e82ce1c6870e9718c22200483f0c2860e003800220f84da41d8d0623bc27e180483f33887ca3138d9e9d082522ae860120be30a377a395183c30a00380024a8992e160c48e4a48209131c4ca0a343ef86d83ee8e2424f7ec824e8c2430b000883e5ad830902cd30e989848e13183ba1838e6a2fb80b2808430b000800e0bc882e0bb99269898de2123830a34b85824dd818e2e08631160c04e0008de616082f1061c08206e81865f19031237c71a20082cd232cd3621fc04e071483f20f80020038de6378830a41d887e30a83fe0828ce234d804e232818e8f9983a0088026507850a15880c600c90ca08c48cb0138fb920fc00e0008de2136820a0c28de6013882e1348fb920bc30a01384b90c2c30a000800e576882e5ad883d22cc19a9a5483f5aa815e09b808297f482f000800e0c2882e000897a379887e0a3865920bcde2082881f13681f516bc8c622f89210c2c30a24e84ca0c280020038de60a280021969a7221f430b000800e379842e0c244c712384c64c343130c4915512dc5168ab442f22c88b6291430b00082f20038de21238db60c2842e88299260bb930e207863110bc0c6522430b0008d3634b800e378830a3798ce23608d7610b84064db941e2a78d2e101a5360bc8d36136848e36d84b6046810e2b799264c385ae207cea621984c516bc406a3a801292144b723182f2196a69a0669fb110bc00e0008de6169430b003800237884b5005d9f62e8848d003c00e0008cee005830a9b697d620f85050c2c0164938b8e00380020c2842e45094be2e18e7618c8856a3a430b0058002003914216b81720c245af0058002003881e121905e33b84064458e5239698ae0bca41245da5d63088ade16b930d207c42e3ce848e46f45af16b8e6a0ee442f000800e10b80151e1cdee0a1459b694a5069c0442f1018742450804a22d87860c2c5c269441d70499155005c0020038cee0c2881e07580023b28015075c002003830a33b881e00581d6000a53e41d86021328d05005c30a000800e33b82f2005881e0638b8260e8a961c68cee232992618c85ee208842e166463333b86329724017005848e20b48cb882a29e17b482f075992d207c17255645af4c380e62f98c220ee881e183a21a8c5a02202f85ad183c5422e744c720783b90c2dbde075c0020058db60c284c60908dfe29d804e07584ca000800e0058db60c284c60908dfe29d804e075848651c8991075cc2a0bca09e10e808a08281d618344c7005830a20b89ca0c2800e000882e13284c5231d3423c29221131c65a34da7f623284c6249482f000a53e0c2c00234d8309061c03606141eb09981e9207df7e7d0891a7b6459b0b3870e229a7c6009804219f82e21a9430b005830a37f80020bc800e33b881e063871a98c8a962e099261668b822a58cee143a8ea3a6956d207c4da12382f236d86ca090827a09d930e57e88660f69f7e7d089be7b646cb19686130f595f9166ce8276183650c2c002005859a013800e98c82f21238fba0c2959a0649f7e3f99d860c6430b000800e33b97d60c28505166c01612dc48e07d41d70f681d664e40170008016133a53d122e53e000401700584d612d8002304800e33b8d3e2e18016122a632166817e1848cc5093c24e80e44b700584d612d4617207882e141459b33b955912dc00234d848a005800e00082f2013a69a37b84b6160d59a3ee81927ec448b00584d60009bde0bc8d36005800e07d8ade2199f7e7d0848a7c7442f3a6a8e90ebca5229f42ef73a9d5e1509c4d005c00230482ee10b8582166801664b818e2a585822e080020038cee0bc8d3e64989c618583ad18cce820d94617229964209f43af000800e0eb8601166c4d20a38601160c00298c800d10bc2ee0008c120038cee1018dee290842e329857318c8be1134e30a43c9ea1131c266232442f00080160bb800e0138fba0ebc8a633ba29e9f1817234142ef0009bde37b801607d8ca60bb828e1e280026f78d3600384064e2a52e60e83ae57e89220b2a0e5) (ReplayFast.packedGroup 6 0x13480b20c28d7e33880ea51183f603140eb0c2800e00583fe0008c2a4b28a9e35b8de64d9a3ee13480b235f8b8e33880ea11080c605b836503ac00e00080160ff830a37993665c8818d02cc30a003801635f8002378810e03a80b2827a20a09b848e0318302013889e63340b303a830a003801635e8d7e02c80c207a814e5aa41eb03a810e03f416f35f8406379936634b8ea65c0a57677d40eb043830a003801635f800237980ea827a20a169410f0c2800e0058d7e0008de6043a20a1698002003801604384ca3788911043c30a003801635e8d7e0008de202c816e13696aa043814f05381723e1823d05bc4ca03ac0160009bc200340b300580020038de60a14063093896e341401701880160008f3a16091bd018c30a0058002003806202c8c4e3648d9688297f60318912033c26ea2740b302c8062000907603aa20a033882e136923e07a40cf05b8b86018830a2e38e7600082f20038ce2005907603aa20a1dc816a10f8da612884c69d097f60959352886a276164a3023b880ce0e5886295144c727c820e455a7422cb9295128c0020038ce2369a4369d040eb000806241d84a2136923e018800200380160c2907612884da05b8d3a03a85de21a81d649b44a3018816e000830a39d800e27c80b212885da3baa7422be8b1646444a305b8b86018830a2e38e7600082f2003907634e80ea1dc816a10f85de215886a20d800202c8f669d040eb366810610180e907ac01615f416f05b806200580b25fd8002882883d05bc1ea000806241d816e136958a01884da9a680160c2926e17741eb0008016018907602c81ea05b882e136826e24697f907ac242000800e018907602c848605b882e13687ca8c2a24e8e5a03a22789bd02cc00201889ea005830a00380b22a1a69e366a20a12840b3000800e338806227a94aa09e8f26136406301896aa00395da07a863e005824e095406307a863e02c830a00580020038ce20ff8c2a131810636998ae313882e01890fa20f97f9018c24e01844c70008c2a07a800e131899624e44c700081ea02c801652f883e5fd41eb18f80b20c28e760058b8e000800e33887c6131a69e0958d0632a81ea3af8c2297141eb0958ea607a9f7e9038f911f1c63e02c830a39d80162e380020038ce20ff8c2a9718b86271880204198ae3ba87c65fd8256031935208d9d5e0e58b79200c30a39d800e000a5c62e18ebe0058b8e3388d9228c8fd20d984a118fc00e20096aa18f95da0a1480318f80b200597f6000800e20095da20fd4628c248030a0811a97e463f02c830a39d8b8e000800e338863e3698c4e20084c687584d9200c30a39d800e0008ce202c863e3698c5e3ba8bbe00597f62e387c60318f7e2e189c63afa61607b86da0e5a23d1f1ce7633894be2e1850a3af80266b1463f02c80165fd830a000800e3648a5e28c8a66031a74252f84da04980165fd80c60c2939a1c845c72f580d5131d6aa2e182f20bb836502cc0160c2800e0008d9a36580b209584c62a1880209385da1fd44c73658d9a3388d3a13187f641a84065aa44c717685c634196b65aa42570188f0ea0140b3003830a3668d960008ce209584c61fd96aa10185ca41aa5d630882f220b80b1131c5da0a14257003830a3658d9a0008ce209596aa10185c641a8d3a8759175095c00e0c28d9a36580021fd85da3b2401709584c6005883e0c280020038ce266882f21f1863e0a94837691836918fcce26688d3a65aa09e18f47c70c284c600082f20038ce2668996a095801620f82a634ea09e91e843a403808a88f8281095c0160c280020038ce266882f20a9801620f830a65a8256131800e0008ce26688d3a41d863f1f1823628e8939095c0020bc800e338830a66880160a980160958001131c016000800e13192a220b863e0c2996a254848e66f94591f1c0c6093881118fc01620f830a003800213192a220b87c612399f618f9976210882a20d97ca64a8ffe24681d23e298ed246c0c688282851f1c00230aa09e755828d131c16e003830a20f801620b891a0638a961c684da2e3800239d996a5108b822b096aa4e380c6186425741d84c505bc0023c9800d005c83e0c28002003816e095801622989ea2498ce22109c1224b848e66887c524bcc2a668843a031808a082863d005c25605b8002003830a20f89262a18d92254848e0058842632491b5408001095c16e000800e0c2883e338891a27a89e2271825666896a9095c18e2a584ca2e38e7665a80a20959c1209480c6204491b05b8002003830a20f89263388a862a38a260638b2652a84da2568a962e38e760288b821b682562b49e925aa416f000800e0c2883e2498ce22468a5e27a8da63178f9605b892e12385061f1492f25d816f0c2800e0008ce220f891a2978da63178f9627189e227a8b8e0638a962298ede2b08b7a5aa8842132827e05ba77208f491b000800e20f8f7e000800e0c2883e2498b8e3648a3228b8a6625189521238016246863e3b8882a031a20a)) (q (ReplayFast.packedGroup 6 0x95860251080b297284a902cc00e0058d06095860292b944202880de12c96a900dc03600081ce03fa09e003840202c824e107801669c81e9093c1f60c091bd03fc002003840200580b203f8d0607381ea34d83020bc81f6231861e0669f7d07ac0026f7929207a40ff196830209540b30738036005800e00080b209380ca03fa55a0eb8dfe27a81c503fc00e09381ce03f424f00d8002073824e827841e005a6c60948fb9093c1ce00d801634180029b18fba94f841d02cc8820738036005800e000a6c618e860201880ca093a09e95680b205495be75743af1c49d1d093c00e000803607388829b1863a005860201880ff03f83ad073c00e12f800e005840200081ce093830209486590c0cd7e0bbd05e1d0424f3488d3634b8466100824e0708571093c46610084b206396aa60e85be417a52d073c016000824e6f782561138d0627a8a8636681cd093c0169b1825218040b37669d621299ced018cd06827841d00dc01600384020008c5a30480b20938de237b905e00d8cc208e8062113a09e19a9bf625c894e17a87021c1a52e0bc8a9e74e8b2100dc24e00080b2003801634d8036884a636721403798d8c123489c86008803610e87da5aa424f02c80023d5800d08ec742196414f11389ea07340b3130800d005c002005814e827800e10080b2419824e08ea20a12a82ee37f827a10787420138d310bbc01608e800e02c800237b8c5a0bb423b09380b24198002005814e827800e100823a37f827a10787420ad423b09380b24198002053800e0c0823a19a88f90c0cdee6fd8289093c0b200080160038c66379824e0bbda760a242b701381f5093c00e16f80b20008de6005814e82785a502cc01600382ee0ad807e0bb8002005814e827800e3388c6669d824e10791be02c99f50bbc002005814e82782b607acb8e003a6c639d958e07a924e3f1911646f8f3a2be841e032a73507ace769b1800e0008ce217481ea3baa5d646f8e5e748841d0adc002005814e827800e077992e107827a0bb424f3198ba1053c2b6053905e003840200087420ad814e0fd8dfe29e82f20fb80160038002093930e07d841e03292e657e88660c09309093c2b60008d2e005824d10fc35e45543f70ad878600043ef01382b50ebdc1a5aa42b7053801600383ae0ad807f01f91150ebc14e005800e0ad91423f185b65aa8432445802231a847d0addbde053801600382b60eb8ef243743af0ad814e005800e000992e6ad84aa0e581de043439733b8c2a0fd410f039841e68686f2312810e80884a680f42b70039c1a0ad43031299f1d0bbe30a86c84a68e542b700580025aa8c2a093dd5609f42371858c39053c0160038002319814e379828269d85be4a496a9053c00e00582360008ce25aa8c2a05382b60938c663699a769f842b708d95025aa424f07a9bdd08dcc6616f82b5053c00e005800233888a602ccc661ac85d292f401702c814e00384c237f8a7a29d8002005957609390661008d2e1d082368828cca11985b62ada55e60e82ee0c0430b0f693e50c0e39280da3068de889e3b4984508dc002003840202c906605387421308dfe29e8a76005957609382f212c84aa08d948a119a52e60e82ef16c8209093c04e02c423b37b828908de1ae12da305082c5ae081db8a3bf9b85053c0b20038002379814d03ce46e92080f20fb932e86b80eb019933d02cc0b203a800e0008e7644591429d18c6a081820a16d8f4213080e618d8f16665420b5fd848212a80366944207000800e02c80ea9b6a6c61c6a5ca12a84c2039861907acc661008d9a5a940eb003800202c81ea12f80ea882827d03ac00e12f84b20008ce231980b203a81ea3698e7610096aa08282063ba8e5e39484829049cf1081c00e10080023388c6608296aa1bc93b200e820673c420b2ed85c507ace760038c660008ce21008d9a16f85d241a87f63ba8c269758d3a2be8b160bc84be2608a7e0a940eb0038c660008ce202c84029b180a292b8da63b893b200f818e60e8b823618c2299b40b3000800e02c91d203a801688284aa6ad410f043a31608ea301043c58e161a38103ac4023388c6628d98fa2f840b36f780ea02c82f2000810e33b8d2a33a8ce617a883a208816e74e87720a9827a0638b821b6a7a62cf416f12c800d043c00e03a845e0009076043814f12f8289043c9ea34fa66630888dd03ac2f2003800203a8cee03140eb02c905e0038466100800212f818e0a0983a2e0890a904a78a30888d62bd83ad031c4b298940b300385d22299bdd005c00e12f827d003c002005800e02c9a71003c002003801603196aa0c28d7e2e38ce20bc8506166936a0bb8e8e05e816e2de40c70008c2a031808a10e84ca031c016000800e3798de2134820a03184da5aa95da0c2800e0058d7e02c944635e94560008ce249c88f266885769979419031c0020038016379830a35f83fe338936630a98ae02c8d7a03190fa134970208d884220f8441031c00230a800e0058de20828de6) (ReplayFast.packedGroup 6 0x2cc83a02c411f0f5860205b871a144811e05b82ae04a8222512a4560ce8342083921a4ea8efe4e842af05b851208882b60bc837295c8d4a0ab8b522da85a50dcc8a200082f71eca6050abe57210585a2430411f05b871a05b8222512851291582ae04a9a0e0ce83420bd820e48688a219d811e163843a0bca8420ad42af05b82221448f0616b82ae228800225d82b60c18b9218283720cf83aa4308cc62b9926a314a61a24392d64b787763af437394a8cc643086660dca0ca371a0c116be4560888306607a57235284162d48b6a168867616990c249598da63d99169939931169c3062e48cc694a8b2e3318ae69868c1a399a446252828d168cb762d4a629167cdba8ce459b9af88790eacb921f48c869c2420f0c18b920d595960e7867a0838bbe38684a10bdc116088944a0c18b9295c83aa45c8b6a0838bc62f68e660bd45131c4816f0f6816e14481e9163cffe3c18f0e6d1443b10e8f063c39b7915dc6da0ae4573078857113cd4b23bf94ad05bc57605b83d213c83da15f45870f6877a1f085831ec800113cc04e13c457f5868efe5874513144857e65a804e0c6457f0f485760f591f515dc04e14445731ea800108ec83a9a1823a56a401f38c801d144d96a13cc3d218141cfa1881cd0adc2b664b41531c68151137c16220d447b1548479134c5be44044cb2cb8985131cb564a640ff21e80fd12fcb122c244bb27c957512de6fe54e41af51081ad12ac83a39344530108451128caa239b448f1279bed122ce962b8447b5029371119cbd619b445f4b8928d115d5e660b439b1278399113e62269b4443989a702543443b6dd8efe6dc442f3aa8d2e34884dd0fddba23bf9b9d0fbc3be61a8f0e61b43af3c39b510e5d3625d8438b59c83da61c42ef0bb83d60f493c50dfc37e0ef83c6505437f59c83d650f413315481310c6c31a0f483de505431b54d83d64f743034f696150bbd6c6546427709d9b1659a42770ef9469096e7ce60d4253831a32e2aaa34d093e7d648e423b2d48afe435423788783de0f493e1085c2360f0821508dd51a0ef954d085c3d259441eb1838c0e4ff41df5d983ca59b41cf49c981e2c78c35069c3be5f8416f39d8fca1c8414f22f8902259414749c8a6104fc8565bf413742790a641e8f8226e8b3a0df4133157a171043dc4214a9cd903fd8660f6966503cd42e0f693e1039d85e0f69659032c0caa349ded032c26a096826677040c775f92f671b40b3352821501fc85666e40631bd8721005cfe279e400f8859a8d000c00e005806202c800203280d269a910a01f8dfe09d934a16796a901fc00e0188016442800201f80c66f740cb56890d1000c0b20038016018910a00085ba17380c603996aa020815e09ba5fe01d40b3003806200580f24348c6a0349a6a032910a00080b282780fd02cc00e018801644280f201f90d22ea80d269a80ca000810e3f393229c681f65229e4a57e80b24c2410f3f396a903cc00e0058062442810e3f1800203ca09e17385ba03281f601d841e37b85a5043c00201880f2827800e00580ca44280d29e39c8631a80ff107842903cc00e00585ba5aa80e70188489032c00e0058062031d49222940b312b813d018c00e12f800e005800205b806202c8fce18b40b3005816e000800e3f385125aa4063018800e00580d203180ca9c380b26f78e763f280fd02cc00e018801603480c6032a70e1c684c2000996a02c80e623940cb0329bde018800e00580d239d80f203fc4f218940f3397a799032c01603182720908062000a20a05b848600380d222084c21c3818e20b84822a98c6e45f82a603c8fde191a309031c016000816e5aa8fce00340b33388b95018c062003801617385d616e800202c807613084b237f96aa27a85a102cc00e00d8015018c00e00585ce17585ba00d84c212c96aa09c8dfe01d403717388a5005c00e01880ca00d8016100800202c9a7669a8bc2319807e03f8d360bc80c669d8baa7559a1a03281325aa903e1c4813503fc0e664b84566ad839604340c708e88c652284aa88288b102cc00e12f806302c80020188d2234d8d2e00d801600380fe031a09e070a21269a847a1078c660e240c703f80b200082f200d80160038d06031807e19640ff02c80020188d3600d801600380fe882a09e8849a6a11e84721078c6692b84aa0c640ff02c800201882f23488036005800e34180c601f8fba15885f212aa0228c5823605140c7069a53e98940b3018801612e8062005800e100800234180b219682ee341801602c865a0bc8036003910203140b3341800201882f200d8016003840202c89d615884aa9729a524da8e8205e84b206380df64986d902cc002018800e1008c66379842e17d4063000801600d80b200381de0378d0603f80626c3992e92b91bd037c256180a4ae24f40b302c801603f80de094825503fc036000a20a00584aa0538811037c03600080b2005800e3388c663698da292b80a24eca21227a8df502cc03600580023418812))) (q (q (ReplayFast.packedGroup 6 0x3608de64b68a8a014a3e6110422b013860e417870233687be76182291c0d35a01381c20bc80322ed80528f98705014c60e2e081062e288ae00c88b62a68eaa960a92aa098ad900fd35a01381c21838b8200c8052012803e692a1ca1c0460f1d1860e1dc877a0f6872d1ded20e3c591e91dcd96a1dc460f4e2860e1de8efe483477b02e93891dce6c638547472f38bd62f78bc22eda2c603580ba480472f0039ccd1c1c04a11047030bc80322eda3e614b464785aa18a1a7a055189c89a00040d72f38bd62f78bc22ed80d517cc62609f45a340d8c9110ac70247e43df0f296f90dfc7b21e887ae5cd435361b83be5d9430f06c899e28141d32ca8a960c38e622e087121c585f2074a61a40a8b2231883522b5833a43084290d4c30e2a58b2a39881d22c88c6298687120d48eaa44583dd074cb821c585f21c483522f18bc22ef8bba0df8b2a2e48b8e0748eaa168864631381f66f787e6953833a926a7a268b46476998705168cb8e3198c5a0f7cdf26f741d32e0871617c87122b5833a07487050d4c81a398830e2ca8a961c487160d4902a11b8c5a1bc86e62d68b5e1e087ce73d85a27629db212992550d4c7161c4881a2ca8b820f786460d4872e1f99a660ce89622b4472f1c487160f787072e381f50d4cb8e20681f62e087e6699835234d8cc5191dda679787790f7c81a0f7977a0f7881a2e086463a09af26df46470f7837e1c58a962ca830e9868e622c8891e2068bc62f08bba2e0816a1d180560d882da1438ad214d89de46b92550f7c37e1c487162a58b2a0c3a5669868e622c8891e1918bc62f08b823a683de12e816a9338ad10f7c37e1c487162a58b2a0c3a5669868e622c8891e1918e9a2068b821c183de0d4921d1c1c81a2f18bc22ca8b822a58d361c18ad22738012a3aa626a3ea51e5b08f125af47070ce90c246f46472068baa2e08ad6a4a82da0ce910e43092561918d3646f46472f18bc25438ace191459f8cc859e8cd4703372a3cd1bdcdce376a3d11accb8e6f743df2ca8a960c392464db8e622f18bc29598b222dea49a247817a933437f2e0830e9af41d34989b11047c71204741a70df81a5047e4ae074a4ae0138236047831b0c68efe0f785bd074c1d2083466f4c7a01a4c3466b44b8a769dd8e0232b99f9199ca962df81b69d746475438f5a14d456383d8b35144c562144971118fc60618ec3b207f458716197321fb967118bcb7ea4a462708491050edc6020ed820d0f3c3ce181461b18083b70ed81fd183c0ba485460b003970d17dd5ce21e45f32caa47a62ea6e6a4a45d300393f5173c00e54545c7047953516fc00e50445b3047952d16bd43e0479415169c3be50345a375a9d66401459b65a820d0dfcefe0df45871ff87f2593456314496ce1fe97310f7c3de54c451314487ea201974d144d6d21fc96ed13cd52e3c195350ddc37608343f735583f5132d8ae96844172ec867d069c1a60fdd4120f1966d0ebc71208dcf6a08d43ab0ea984258f43ab66d95050abc3d650d420f08397a63c1979d083cf0e30f420b4cd98f26c08c826ba41ff082a60262841af052800102ec3d606b80ba0ef800e07f41af01380ba0ef9442003820a06b989d082cefe3c1989907fd43a3bf944250f41af3c3944262840bb02e81ae0ef800e013942906bc3be02e887a003804e508943a4f483d250987124ee40bb00380ba0ef98523c39855052c7b20bc40bb0528e7644f887a00380ba3ff83be60993d262640bb052887a0ef8f0e39d913e003982a02e82ca9b198120bc81ae13885fe8249e4e89c41d300382763c386d505bc3be614414b0ef814a003989e3bf9899052c3be3c38f06628800f0f5814a003820e047816e0f684160ab81064338209052c3d607f800e083811e05b83da10581d20ea8d7a05241d3105816e43383da05b811e00384160eb81fe6eb9ae253783f693c8e2e534884a4248c9e0749b2641f912a4ac8c769789b9a79aa36a23f84ca6e24417083811e0f685866b043af4339bb90abc30692483a9082d38610541ff088816e0c1a492083811e0f69b4e083811e0f683ad003c3da05b811e0838ece3bf800e0f59b52196938a4df81fd003c3d63bf8ece05b820e04783da13c800e2cb820a26a963a196884a3fe8989082cefe3b3811e0f6963a1969b962128d360ab400f05b811e0838ece13c8efe0f6851226a865a0819baa08294d23fe9056074800e0fd8a1e6cf8c424204513144811e0f6816e0838ece13c8e823bf81fa19682066e594d23fe905693a81d200383f6389878a24082ca96d8a21144cefe3b3811e0f6963913cc3da02b441753781ff0d78306703884a07fa3f64f343ab6d59056537420f047820d0dcc1064d992ae41742af3ed871d088c11e6f7420f1cb87c21e78001047d96a144816e91583060f5811e13c820e08887a619280021c688a23eea57235282f21048b52168867685aa19217c87f2158916645a94fe02c93d216642235318efe532420f52d8efe52e411f013811d) (ReplayFast.packedGroup 6 0x6b1808a6848d0e44b82f222884ce1c384b20da84fe11c436b34384b20639ac600a8026945a46aa11806a3ab9ad20da947913fc26613c9fce7d4873a1b191c513ce682147a32288a9e828d085920978399099e28a8b4a2ca8839e668b682667dc439b24d839912ac04604b837212a87be22880a244b82f26a8820e063887a0b2888643f844d12ac12e9ea912e228818e1c680a22e0856235284e1120cef620697c511ce2fa7e9851e8a84267099893615e8399113da7e82944038739a42150a32108ec58a8be85427e941470d684aa087412f0dc87be08e814604b804638a868291f8676387a4ae3ad8b8221e80aa0bc844e2c643df1519cc10a1e6a69644147051823b04b811e681414701186d104bc0460bc812e14b812e01182f20518b1a22880a2071823a113887908ec03222880a200b820e13882be4928605051c032228802e8f880aa3db81c6492a6aa13841437359d061489cdd04bc142120812e1ee81660518af22d081ca49682b9051c03205987ba806a46a0718e2a15d836a426823a063412f12088a2050a46a01182f204b8146140817a3ab82862de86da112818e10484010a1d2726c1976e6ad412f12088a2050812e0a180320f79f160bc80467cb8dda70b844a91a8eae02888e666690a22de84720ae84e20e4a6be45b43df0bc804611284f21549d063ab83de4288dce87c44f30bc80461129cde011a1820bc8eae0f790a236fa1850a1c2f2011812e12088a2050a46a13c80c60a1854248b9d820f78eae66690a22de84fe8d2a8824b392862a142870bc84f2031a46a7e4957271c9fa61a59f063ab80a266690a22de84fe7fba8823b48dce0a144f391a82f215785467e09c427de9c461a59eee3ab80a266690a22de84fe7e5a8823b48dbe0a1c00e5e8412f00c88a200b812e1438bae33ea41e0a1909a138c1fe0ef820d0a1c0321c6818e08e834d04bc2f212088a291a817a05c827e0a1812e138841267d44e32288482138814104bc18e04b8a7e2e286d9138c04691a817a05c85360bc844a0a1827e138922a13c8a7e2e2850513cc36e04a896a2568eae02884f22b48d4514dc2f21129c2e141ceae2de44e30ce97c5120ce9e05044732c19f26877a1e236f83dd112dcda4bd9c29111c542157a34e1a6a2f905bc16e530869a102c5467de416f7fc85467e64143011814207c816ea0a8b823ada8465f181720ce80ca23b416f05080466808ef6143a8462eb8bba3ad8b4622882e60fa840a0cf83320ce818e1c4a73647841430bc804622880a21118486104814221e844a1c4844e81ca056376950a083816e3ff444f0b2820d112c11e46641432e09eb22b58eb61c98b262dd8e7ea119de205087ba05c827e08d444722880a21118b827ac8ad63ad8afea1190520d34447228840b06399f5100cabe0ad98c90d3c63e083404722880a2083811e01182f20788eaa3ac87be342819e02e800e10083be60c834e0f4954a2b5a92a0ac88ba2709195100c3be3aa80ba22880a20bc81e210082b20af8ad618144031ef8eaa0118eb202e840222880a200382f206781e2342840a0d383d23c191965598f7aa4a907a9d2440b1ef8eaa011840222880a20038f0661644030bc81e2228816f00380ba0bc80a205b83d210083be0ac8ad6557416f003816d100c00e0d391960ef8f72405989d011c046100800e0ef9881100cf060b5800e0ef9889011c2f207887be99997825cf811e19e971e19280469b18f065e240475cf82f297296da17f80450f7d4e20649545093e1fa1549f39084e6827da41af113a652862402f00b81ae084800e479421300b824e06bcf160f69205011c4e289c402f06b82f210183fe00b804610288a202883de418915e24a81ba2329ab6101840208443df06b88a202887be0bc81e20f7864a047934e3bf93450f7d35e3bf93550dcc1e20bc41af0f782f211188a60f7837206b91de20a92123c191fd0dcc2f210183fe00b80460138371111c7a20004213612821217743df473800e4894373989a5fe14d40db141806a6078bba036848108ad70600398260ef9705070c3da003a81d041c1060f6a81d041c3de592401f013801e510a605035e53e10c80966be404b11c90de33c80d273c853627a828900fc12a0499a0e0828cc64c7401f0078b2a012803e1c682f20789ad274e8a96047a70a115844615c80d5007c04a00f811e01382f207880ba5c196f25b296f61c684e259f91aa007970a78f8cf231f9315035d17a5b240533a0a82d012c03e1c693ea01382f2078804a014950e667827d014c11e30e93ea8068166915850a2eb8bba32f90c25ec404b00c82f2078803e101871a4fa936a013812a0428cc6082930e19b81668828ade3a0850a7698b86199a72900fe6c6013a60500cc032483800e8b340331838bce2f58bde2f08bb68b180320358efe2e086624eb403318381062e28bd62a68bde2ed8b8200c938a39d92ca3708372385a50611240334d6860e2e0810600c804a2ed82f201381c200f822a)) (q (ReplayFast.packedGroup 6 0x9441971ef883a352819607886e619d41e30bc81e21ef80da065909a071802e02c8092026802204790fe0be88ca2c6892a1a792761069de2550846e2dc85d64c6991a37c441b74785890bed96a036909a071802e02c82fa106803d0bec2f207887be65a80da065909a0718b8600b80b2024809a04790fe1c99de255086fe11b86062dc8b7608982fa2c689fa0b185f50beceaa38882f90f3c59a0f38601065c0da42681c620e8d4a1ef819611f868291f8e7a93841971ef80da047883a1778226178819600b80b202090fe65a88ca111447f1ef80da047883a1778226178819642681c62e1802e02c8082024809a43f996a0bc81e22c6892a1a792763a7844635d834221e82ca56690c237a89fa2dc9de226b44473678c4e094d0c264b41971ef80da42681c62e1802e02c8092026811e2eb8bba2f28d2a2668e7e138a80a27e8d6a36395ce0ae411f00ba01a1ee816602c909a2ee8d66008844601a40db1ef82f207880da91ea53e19484329ea8d0e2219aa22ec802a21e868214d825211c844e25f869e1479a81036c7be04781966c18502607954200980420c182e203641970bc87be047996a0e081e2426819616b8efe16f44474d2954211f419706588f600b830660780b25ca85ba1118069065c2f2104861e7c5824a097a006787962a575821e0218069047d96a0bc81e204785c209085d2104861e7c5819206682f214b8eaa3a8996a1ef859a93a88a2065971e1889789174c00e56645c3047996a0e087be0bc866616b85d222891c21fc85c1199c2f2047996a1ef909a228851247046231fc91c10adc2b63ee45c300393f9144c00e1444447009840a9ea800e5a1969a0479e4e5a0864a1fc82f241886221708501102da460248d6666a82e2058a8d908ec69608e855e102416f111816d198e06281686c6813465f28384c237c465733e803500cc032214463f00c97ad086c03208640b300c80b1132c032132442f00c842d0bec0320be462f00c8741183c03253345b700c8d2515dc032476455b00c8acd153c032451453f00c970113ac03294b44e300c904d12fc03243944bb00c9721129c03294e449b00ca8f1124c0324b0445700c93bd114c032268441f00c8f1d0d0c03292e431700ca54d0b4c032921429300ca7c9082c0329b5415b00c8315054c03245c414700c9149045c032670410b00c8d85035c03294d40bb00c9569015c03262b404b00ca41100dc0322f8401f00c8055004c71a0138012a1c8012013800e0ef97ca3c397cd004c04e0048046228801e3aa80a200d803e2b5862e0ce89da0a3403f02e820d00dc20e27c862e02e401f004804e00788a201184861ef80a22e1803691e8b4e98a403722882f214b8146138401f00c802e00488a2013804606d917222880a2138401301384860048cc604a801e05688c1007c036121801210d82f2543804e13a99de229401300d8486004863e221401300c803600b804e12182f200f81660049da6012812a55a8aa205480d6082841200792a684840d7035a1b61f5a30d012c03e00482f2107804a035c0d614f855a8d040d787a854e85f404b00f80364308712121934a0a2865e107816601382f20078b2e29ca586260401f121820a1ec801d00fc03601384860bc930e00f90c24d2827d00fc48604a833a082841200787b24e7401f1218c7a5e78c825dc401300c803600b87120138cca059803e042811655a80122a885761df86720079a66114401f04a84ba0d0833a1c484860bc82d26fc8b422ea8ad2390801e21e841272d9d121aa9c9d00fc486430934a0a289ea6399cf900dc71201384860bc80d674ea6266df815a00f865e0b4841e0a4803699998e600784be11d847e104a6c600e9cda399867e2c8a16a0cf868e815403712180d60bca6266df9d3a00f82d21c489ea01280360a242d300c802e1c4804e121810a0549bf22a88ace63942934c784ae129841e1469e1900fc2f212180d6013a6266df815a4c78456126803d056cba213b8cc624389f227aa43900fc48603582f2115895e6dfa6261c4804e0c9931e43084924a9812a0ce803e475a1421ec84ba815860e801a1761a3807a30880be05688aa85a86ee38482923908aa60b4404b686804906fc5b606f463f76193e9183c6de85b458b7218df115dc0320ce88150f9d8620f6965d07ac3e607a45631589c2d0e4c90648d839290245631479cdd141d6763e7447b352874a56541ab70f9cd61509d2d04be0521479ee1011c1aa01188a21c68505011c12e158847a01183260b992522288d4a1b5a82a0c98655158c1aa063847a04b912e6a841ab11e812e44ba7aa6a881aa04b90fe9ea847a44b80460bc887a14d87be221453714d9a820848aaa6a54537148853a472450f352823511ec12e343871a11e88a2141c0a218144ff6a79f5d11ec12e1ef81aa0119a129459ac60228c320bc84fe69f836a11e920913fdac6022a51668482f20da832a12a920a1549dd112ac52214e9dd506ac7be04b84aa01181aa) (ReplayFast.packedGroup 6 0x8cd0e1c684ce3aa80da6b1808a44b9a12945a692724a5e63a78eae2068b7a0ae81221f0808a009912e095905a09d8df29dd802208ce8da68b4023009802208b8232176a57109dc08a280827e6f790ce664a23d095c9a609d832e0a39bde09592c6032432f2a38a2a09f427738084c637c40db3aa8d0e0cb871a0cb827636d9ac62d48b722558ed603687660da40db6b1808a016912e6848d0e12c870e13388a210f80da1329dea7f69f527f9826a0cd44cb148824e0849f667db82b6774443f6b1808a44b9a12945840a0eea68211f853a10fa27911fc4f28a2443f14e824e26c920a1b195e9036c552036432f10f835e09d9ac62d48b72255808a6848d0e30c8f3e0ae8e429088e0e1338e020cb8a6a09fa23e4259a12041a51630c95fa231819e102946611cc2ca248432f0d79a2d09ddac62d48b722558c320ff82763cf82ba01187c21d484ca6f741230cb812109ddac62d48b7225580463b58d0e12c872209d995a2bf91326b18b5294582762368b72255804634384ce12c835e2dd808a6848752554827e5ff8a7e11f8a3221b42776b18b522dc895601187221b08d0e13384b20d78ed6022805a44b9a1294582ba9089552090827611384720fe829616c85c277a9fda7d485aa7f945c3147a6828b6a20e16a9e6516ccd0e1219ac6022912e684840a7a0a32e88aa34202da57a2fc8936062435f0d787c110fc43e1f045af7ada3b68eea26216acdde0cd45a73138655102d12e7e19f922ff9ac60229dd69459eee0168d0e121810613384b27e39f3e24d8dd202d840243890ea4118f4ea06437f0df840a1ea879a5be4557155996d05ac16a071459f00393fd166ca2633d45930039765162c76aa11457300385a9156ceb693885572e080a914dc84a937872114ccb2aa4a910e7ac452f0cc833e40a451b015a82111dc71e1c8833a13642ab19182aa82b869a83342ab1a582a911bc47611b45133c68f1618d45032e2a75913dc05666444e327890f5108c42217a448f85ea2f21a5a0bd11fe72e2a3447711da1d21a7a19111dc6ae1a5a37111be0d6818869a83e4447111a1e6866869e81a4447111a3761a5a109111c69a1aba0d910ad75a0f296610f8e5e61c842770f883ca09d8d1258343e311183e210a445384fa04e1a7a11d0f0c59264042770f08275111d862344986910ad556344955d108c6f2179438304985f10dcc37221d85ed0dcc5e61d385ed041c37210883820414423108800e10a84433c583da5c2442b0dc96f9108c42a59284225f7442b5ac9821108c012108441b0158ee9102d6f60f69ac1100cbea311849e324424755f9ede0919f890fde32288a85928a243e712283650f4ccfa14241ef07b82f10f3da828d3853a7e643bb89c847214e9f790ebc59e10a8dd647e43372fc89361234303a2895a50abc3e60ef83ca5d5427709d955e16c830109dc3020e08275088c20e0cd82ae0cd822209d42af08883d20ab955d0cdc3365d8822216a43373c29bb60f697a105acd665218ef62df816909dc27600483350ddc2ce0d5c1965aa43370f185a504cda4204c84010abc0120ab42fb8cfa0be1aba1790adc57a6404267003900907bc18e0b3870e7ae80020ad833607b8b82009826602582fa1a3a09214c9eed0cde5169c48eb90adc002146854a07b8b82009809602782660be868e7ba424b09282f200f8196060a6265438cee668959a06482b5092c2f200f8196060a6265438cee092861622942f70bc804e0bd820d0c7c7b2083424b00f82f206581820d5831e155854a989950e33b99a20eb90c20dd83ba0ce8336229a07a9f1817a05ca0060e7824a0fd43bb0dd82f200f8196060950e9898ceea1b95590ddc03e0bc8196060831e989950e33b99a201383750ebc1960bc803e060a6267068c390d5c2f2065803e060a6260d58c5a70684750d5c2f20c78556065854a00f8182543835637ba1790d5c03e06582f2060950e9898cee3048d3e2e1831e155854a8469cda668991e0d584429f1a45285c86ea85a86c6163435773682f2989950e33b8c1234f8b8618c99a2010817a05f84f62de8e9a1a183ba85a843a1a48572083434f1b58c7e09d431f00f80010bec2fa7de851a7d742fb152853289c42679c09acd094d8ca00483a9078c5c61fc85cd065c03e25d40db147826500fc0da00f80121c9403f00f811f22880a206940db00f83ae92b803e026c012017c04e0d3403f1ef80da0348b86065811e43f996a00b82f2026805e2288d4a156840a0788eaa232a8ae00f41e314486b9034c87e011405f00b802201788a2054409b06580da65a802e77895421c4835602680d21f79a6a078804615683cd078c8ca37c409b0789de22d4954220c831e06580da00b870a2c58e56094804e071805e66a90720268451094dde22dd8b52036835620c831e1ef9aba078870a39582523ad954248f90fe3ca90c267d425300b88ca0128045078c0da550923e77883562dd8b5243f996a1ef868291f86e62ef8eb62328ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x1419999069c1a650f425f1d287c1094cfc242d8fb241189362508d12100424724d90e243a90463d38942066901d030c0c200741ef0108a8237e41ab1c6803d069cece3bf85be069417f7099c7a1a79c49029ca96063817e07b809e02980960bc84b213381aa7099cba72a9ca272f825e0e685fe09141ab2bb8b022608a960ca81aa1e583da1eb95220929d8e24d9d95092c1be1c841ef02780960bc80262da8b662d88a962d19be26fa836e0fc836a1e5888a154851e1529c0a707806e701874e9c041bf53c87c106ac442572417f9a4809e9bf40d706a856214a851671140d32098abd010c0d633b82f201080d201199a205ec2ce160820d034c0d633b804234f804652f80d233b99a230482220bc88a6092930e06f992e0008dde0cb40df2af8235010c0d633b87da05f817a07b82660098d2e8f98172101834e0108a9660e956e2e080de13aa8da14c8ad62d683160ce852e09440430d382960358cee1f681ee0098d2e8f980423bd86a61db88a50d3c2960358cee1f6817e05e81ee099802634ba3e603482f23a68ea60378ef609299264548b7a00086a270a40df03480de0bc42670098d2e8f980d20bc871a063992655b8e9a1b641ef3aa803e1c6956e06340d707b804e09980d20d3871a5aa88a608d8826035434f09980d20d542670d388a200b81ee03482f23aa81ae3ac803e01387be063870e1c682360998d4a32986765778afa15342670bc91c2041804e1ef82360bb8d4a19d9062099873a1a68e6a856434f3aa831f9c4a53e44b9c1507bc04607b831e51080d50c7c2f20118002034831e0dd41ef01180d25aa40d707b8195034c8ca41d82f207180124be80d2639834e063a3e22e0a6ea0358d3e9718cee0009d3a0bd8d4e1be434f034a632034907613b81c610282720bc931e0048726550834d102c0d222990760bc80d28a782a50eacee29fe42fb87982fa145a2d50e4c59e68b425343082510d3c34e0ea421b352821a051435b4da835a2afa44a0e443fb24d89420198f510fde40a2af84a50fcc4425be433710c865200a84150a5c3360a582420f5a18d0e8da52009a5f90cdc00e070996a40686090cbd3327c541c311081c10adcd7a18b42971108296070c1c25be42970138296508800e4fc42970ef93f109dc8469bb4263004a6a1091c0660cd42132208511062c4061694187004a3f9055c186071411335f811103ecd7203e41236e183da5dc400b091800903ec916329846903de0a21479efd036d7661649a25016d0be3f090b63ef8f4e31180b62fc89363e88c9218a80f9008c25634384ce12c80223aa80da1219ac6022805a0099a129458c323a78eae0fe821203da0c688a83f204891861d3a2fa8c886c60a585b1048ceaa30ca5166849ac6009805a0228d0e12180da00884b213382563a78eae0fe821203d83fe0558e1292a9396322884e0fd9bfa52240f703d9a123aa8c329459ac6009805a0228d0e12180da00884b213382563a78eae0fe8212102912e14e8122055a28687ea27e92a8dd2213833606495f9048c0f630ca5166849ac6009805a0228d0e12180da3aa802212c84ce0958e9e3ab83fa084912e461874e062812209d8105062dcaa72ba0ba81fa0c212299021598509048cc329459a126b18026016808a34384860368eaa00884b213382563a78eae0fe82120988122062426303d9a123aa8c329459ac6009805a0228d0e12180da00884b213382563a78eae0fe8212102912e37481220cb89b23c586cd048cc320ff81220c240f730ca5166849ac6009805a0228d0e12180da3aa802212c84ce0958e9e3ab83fa08481060ff9e8279f84aa77f836a7958dd2340936a048822237c8d7657e83420b280f5084d12e04183fe08491861d382620ad85520e89de67719dde374888e340936a04884e50addeb61139e0d098d12e084874e04183fe0ad843e09885ae131857a13c90be51f8fd6377888e19044f3041844e84344c7041a08a113c88e09dc7966b482761c8443f7f39fda7d49fe63778bf224d8c4615e85a10adc55210f82b62de848a0d98122159844e7f29f466409fc5113c55213c8dd613182221139efd13cdf02376888e139c2221e58df235d8341131c5661548dd664082227b9844f37c8d7622383421e542b71549c667179c320ad9c5510fc5527169c3671882b671a43fb09587c10e8dbe26f98b7903ad04603a436b7009bfe2de432f75c9d6d062dd7675e8b79055c25634384ce12c8eaa1219ac6022805a44b9a12084840a0eea682055853a0938bfe26ca2867958c462508dd224d8895055ceaa44b9a12102a68222a83fa34384ce12c84866b1808a0168106945844e8a29e8288aa3420a5815624d80b63118bf216c8f32062864e42f84e62e94213084855214785c20989e65084c32e37682110cbdf7277a9fda7d49fe615a89362fc8c4637785a1084c52209382127db9dd264093520cd42772bea7f1095cd0e00880da06388a26b480a22bf83a24c94123340a46a13d9369) (ReplayFast.packedGroup 6 0x1d9874e2b581026f795fa93aa57268b813603981222cc90121ad8dfd048da2e29e80e5040c74e450a8621349a2e04984d9015cc760bc876a1d6874e00b81061c7872201584fa05ba5a2115a50604f8e4632c8c12938a82a08482da0409baa04886366e79b9601689b505bcc7600b81066f78ca632d8cae93a95fa0c280364ce89223888e464af859204d8121015c2f24da876a1d6874e041871e13080566f795fa5228ca632ba4ea0b488c6067816e07c846e0aa857a093416f04c816e7c3857a7c540574da876a1d9875a1d3802e0418b8e450a5a21b683d233e80563bd8cae11b82aa093857a5fd42535fa97c61198721093c45209386ae1a5a241093e08e1a6a081039c3be03941370ab819e23381061e482ca22f813697d42472d4930108bdfd21a79f9d089ceb292d420330a83fe6f78d2a39d841903cce3a38f8035032d9aa05140b709f80ca03c407b0808225005d80e0f29a85001c006005405b0b288e9006c6c244b837a1b88246006805a02d853a9a0824e8a19e56127807902ddf3e1179f8e7e19dd601ec0b6094a579016c552132401b44b839200692e20a09f727f99fda77a9f5215b807a01641ef149810607b8256006897d07bc52607b853a148838107bda821a784fd01cd12e1f0829a08b874a0f3837a091839201c9f5a7e39f867e09dd60f09f3d01ccbfa041853a9a0a1fa8a1a09279589b212780b601c83fa09081ed0e4c47e7e443837de9f9a1a79eed0dfdfa27c0869e7fa40ff03f83ca9e5429b041822e0f383ba1a782990ddc0e60f297510dcc3721f0406701980590dcc74a0da436f1f0874e0dada2e93781e903ac75a1f0407324d80724078e2e03a8f450d5c19e07ec2ca07e42671d6a46a099421708593fa38d996a46842170048e3665a82150d3cd36010433737ea7a229a88090b6c1060b192be23a42cf9e580fd0b1cf0e5d842c357e830a68942a30a8874a9708ee90a0c2c27f385227d9426b93f853107bc1060af82c607b400709a8005002c28200280f303c83ca0e441035d9930638b81010a5c98e5e5422b0a582290a7c2ce111829e517802e1238eaa37e8e0235895260b78b1a1a5a1de148a1550b3c2ce0b642df9418e8e2e38eae0ca42db0a7945e1118eaa38042cf866829e517844600b8c16123853e145874e8a6429f0a7a0da1a8a1990a7c68e1a2a0690a6da7e82440335658031095e34e831869e8be422f44b8022041801a08b9a7e148897e7f6874a01e9fce15b837a77a82467d484960168e0a7f942471b984b20cd422f008801a44b81067dc9a827ba869e7d7874a0de822e10d83361b984c908bc4ce12c84c9006c106147855200642271ab91ed080c54214586ae7ba412f06b82aa418869a1a7812d01cc9363118246325401b8b7801a829912e8b48c069ea912e8b4837a01c9e65006d12e8b48c061a7a2a20de9e6601c84360cda2da1b086e6006a20e4108c46127947e116407301c848613384b28b6a20e8a28936311805a09185fe32441ff1f09a2e0d790ce10941ef490930505cc17205786d1074c3ae08840e301d82f20748ac603841d339d802e3b08c2200084560df40e39458ea62e180aa5de407f38f8e3a074803501dc01e1ed8eae3aa810600b807601f80e20bc88a2095803e063871a1c38aca38f8e3a5f181ee011860610e858e19283b224a81fe087a46a2f441ef00f871a228804e107941e3598cb613085ee1788236089a46a28281ed038c01e1f0407f007807d01dc01e01d807f9b187c101dd5fa083803e013871a0c68235007c01e3bd829e0a6a5163aa8eae69280e2521809252380aa359998a080807601f9bdd01dceaa3ab9a4a3a7874e1ac8e8a0a295da01d420308ba7a229d85ca0a240e33fe8eaa3ab9a4a0bc80e294186d257e9a2e0a3a64a09f8a7657688c637c819e1dd880a71c9c2e1519c45038cffa00b8c8a6f7871e1158c1668b827e1b485ba136401f0a78ffa3aa8eae692802e0b682de0d3871e007838268b401f3aa8eae692834e1c7802e38f84560a782de0b68e3a0cc829a0b3816613e801e35980361188202038434f00b8e3e1158e3a0a7a5163aa8eae69281d200d84fa1b482cf08b9bdd0a7ceaa3ab9a4a1c882ce455429b3aa8eae6928e9e00b833a68e82e60a682a238f8e3a0a7872213e911a00d434309f80ca069d32a0f281a5056c15a1c2429f0a782daa0d878d08bc02e3a78eaa0d38df237e822e0da82720d583421ca436b10885e6130871d0d0c02e0d5871e10881d22aca80a0d0435737c8ca61308342179a80a2ac422f3aa834e37c8c1637e8e9e521802e0b98ef60faa4460ae93b60a7849a0d5a3d643b8e8a29b8b92330822e1c584c20dc435724c827210894ee0dc434f3aa8e9e00b8d7635a83420b9833a911829e3bd948e1f080aa359878e29d85da0a2410f01b810e145851e70a42d31d68cee9e0802e3ac854e2c382d10cbe01a014832b1d3875a1d983e50c5e4323ba8ce2015419b51b93fe06697550b3c35e2174267)) (q (ReplayFast.packedGroup 6 0x38c2d61f08eb200b80e23968e5201288720b58e5e1c880c200c40eb00b825e10b40e35ea8eaa0308106038874a11140e30b587c1037c2d639d80c200b81062e080de2b58eb67ac8ada1c8a6ea2bea7465ea86e20a4a5c62768445037c2d60388b820308afa2b48e3e3aa8a9639d8b8e005802e04186d22c687c203787321be845614f86ba1d789de5fd892a1a5848e15ba155038ceaa2e082d603080165ea86d2037ca9639d8b8e1f0884e1d487221cc92e9030c2d639d8b8e00b87c2037948615580c2156875634e8315030ce762e380de05a948615581b200b8b861f08092183884e1c8833a00582a23cd80e20308a76444828a0fa823d037c7c239d82a2005802e030842e1b440c339d87c20a880c20058f3608483ed031d3c21f040c308480163cd82c607740630c1806102fda1241d87c20718e8293840a71c3803d028c08205780c101fc02e049831212f405700395f900cc26268b401700582f1009e5c256b8ee9007c47257e401700987c2005802200c8eaa00780c6112855e1519c41007c0163aa874e3ab876a01580a2007802601f80160088032015807652287e27429c761579dbd028c0a200980161d3805691980220298b1266180761c2998211d40a70058eae1da801e01540a30058eae1da80562c3801f007832901fc0560058022009802e01f874e213a5a290c8a0e3968e5233e80363058475015c0261f0801600880260158eaa00c810602880a648a844a00b874e968a4320b78e5a33e80f202dc21201ac05a0e540570058eaa01a8056028801600880320098106029844a48a807e02d835657e40b71da8016009802e6f798a63ab8e3a0ca95fa50781920cd865901fc0261f0406b00987c20098032005802201580a201a9f163aa9ee270a810600b874e1d9876a04c888e3ab832a1229bde57e82ca0af892215f8e3e38e80f201f841e329871d01ac0a2005802200c810601a80a708e8285028c02603a406b3aa8015015c01600880320159c2e71185463aa9c71015c016015855e1508eaa7604057005802273785523aa9d05005c02600540330098032005c0161f0403300c80560ae807695f403300987c21d3802600c816601a9bde322a5a22be8b1e4558346061a4f501ac026a189bdd00cceaa015802200987c20aea57e94180323058df2380902e46c90c2207403300980220158eaa1f0875a1d382ba95fa50602985663ab8db6059858a00b8e423028e0e01a8242028830237e95da40b880a06d803205681060c295fa24882ca096866202da07e82d86c682b40b71048546190a0de83c9ffa8228fde1b180be06840a704195fa24882ca72b83de72740a300987c21d391b229d827229a89062029c92455406b009836d015c166162802600b8a9601a8eaa38f8e3a3ab87c21d6874e1d980564968af251e832e15d941e625833641b405705981ca01581b901ac06a2a5802638f8e3a3ab86b20cb8a96059858a099802e1f0874e1d985761cc8ad24ba8afe446872101aca96059858a0098f6e359a4662b18e3e38e87c21d3876601586b212280760d940579e8818a9784027009818e00f402700980560108b7e06a97c69c08eaa91440570098ea200f818e01580422bc8eaa7af405733b80422df8a961ef9999009c7be00f88a21c6818e2e08026011804e0158eb6037a845015c7be00f870e0098046197804e0638b821c688a208d806a01d8359009c7be00f818e2e0870e22880a21c6a46a00981661ee873e806858a2eea4e201d903201589de2b4947a029804e197806a13740a79058222019d15a37786f5015cdfa90581d1009cb8291a8a0a238821e4c9401700580561da874e938a4ea0804017015876a1d9875a00b80169c4a53e97e83a252f8eb2009808a0298e0a0929c9297992322de880a15395d216692b9005c01601582f21da8eb62e0840e1d38102019a3ea120850a02d81120848395019c0560bc837a1d380b621383e29684017015876a3ad8b8251c875a1d381060de8e0a019837e04f822e2248796005a5e696895f904fc74e7be9f0a2248e6a1649766005a3f1019c0560bc9472382837a1da8eb62e0912e103874e00b81060aca7aa8fa89ee02784820b9848612c87162ec83f61428566019813e4bb9f4e7f29fea1b180fe2278e2e6c8413f377813e18da5060b0413f041879239a86be03f40677759f867e380667cf410304187920f6819e20390026e540b7231819e57e40171d681060158e0a0df840e1d380b61c784b20e081020a588ea2488e6a003a5067d59fd215e8015040c3da04187920b290027bc9efa7b986c66c840b71d681060158e0a0df837a213871624881f60b29dc612b8381015c106015884e0bc80b61c581f610495fa0c2879221281022b580fe048d00268941031d38056213876a322a4ea57e82f2231819e0da810602d871607d841207c833a772827e7c5934a1259f0d02dc1be015c0560bc876a1d3871e1c8810211d833a2838fee93791426f7a4ea07c80b5040c76a) (ReplayFast.packedGroup 6 0x9c2f200196aa6df89ea0a940230018eb9007c3da15c401b0018001005c0065de40130019b7d002c626001c0120029bde00182f2008831e00182f2008912e0048046002802e2e1a4e2088820e2db8e7e2d389566cd99fa0198baa28d8d9e02c99ea186400b001800a0bc80220c78e76001800a0bc8022004a4e2011400b0bc8006008800aa0a8012084839623a87c210381061e48f86048400b001800a45080ee5ea400b1f0800630a8b8e00b88562168752002924e0898519002cb8e0048eaa0bc8e76001a5fa00a801a7b2a53e12c912e9c49aa20228c2a41d801600b8106971810a88f800a138806e05f97f6012851e165401b97080261d297a9004c00600b801230a834e00680ea14f401b00180120bc912e9c480226a88d360d3a53e23189220c2803219681e608188be007801900cc0120d38611006c0060bc912e9c4907600580f682e40130bc801200680063828df2380802200587c268082463a0a4ea3ad8b462e0807202789ee9eaa7b20b982ea2ea8bb21e387160cc833e0ea8502128a4fe68b81fe015401300680063828e02008912e00b8182025803202f8e2a09180124228a6a6a8803618f806a02d82ce001840e0418792400837610a88d25d54037001801a3828e0202f8a6a00c80960c887c267e8bae2ea90fe37c801600d8db209d872100dc01a031403300190fe006866a02f401b00680069ea871a228800602782e2352804e08d401b0018e0a008801600c852607b801a1ef9eb900cc006008912e70590fd004c00600887c23a08559001c00600c801604180360bc88a200e8b1a1ae805a0af80121ef803e1c6870e08d81e20bb401300d810600580060bc803a2c6805a0af8032004804e181405b00d8032083804e00580360bc88a200e86ba00c87be00f8e361c6870e0c6858500ec03601088a2001803a0178326029807646689f6016405f00e832601e405b3aaa8ad00ec03600c803e0d3871a1814037001803600c81061e495fa016803a01781f69408b2a24882f2104900202d405f0bc803a00c800600d801600b87c23a0805e018801e2e08b2a0d186d22ca925a124406301780060058b19017c03a016803257e9bde0018d363aa8ad604d9a2e57b80e500ec05a455401f0078105001c05e00c803a0ed8006017801201e403b001834e00e4007017803a0bc803204180062d4834a6f795fa0c28d2e34d8eaa231915668b9a263dd826a03f400700c9bde00e8eb23a88eaa01782f200d8032005810634b8d36018834204380d62de81765718a2a0a380060694063071a3e209a80a9017c062017803a01dc0160bc80760298d4a00c81061ef86760d3906210e864a163407714d87c1018c0322288055017cb9200e803200b809201888a26f78d361d8403b005802e00e88a21b48092017806305480c9017c03a00c809a047803b0bc805a00c87c23a09bde00d80161b48092521855a68b8eae00e828a29da7ba88181421518516754403b00c87c23a080161b4855a3ab807652180926f7802e05c832209c860e9e8989608f8db200e8bca266873616d405b00c805500dc05a0ce805e023805a01780326f780620ce872a135a5e200582f200da3e2035403700c805e6f78d2234b8eb23a88eaa01680620ce872a135a5e21c8808600b825212d80fa00d405f016802e021806222881520ce8032017407b00c9325018c05a021833a01888a214382e1018c05a0ce81e9016c06200c801600b807a3aa86d202089aa0bc8b1a028826e09e830e01f95fa1f0808e02e871e0d88059028c07a00c86c9020c07a005806200c8eaa1b480826f7958a02380a2a398231028c27a380812604a9896646408f00c80161b49bde1ca84d6380827a07a407b2288032005802e01e86d203081aa4c9407b3aa806301887be01888a200c802e01e801200f804e0468606083815218e407b01882f2005810600f818e1c6870e2e09eb22b681562c9808e04b813a00e8675018c2f201e80326f78082028801604187c20c295fa3a0a4ea072816201880ce2c68eb60b28b8224840cf0418eb2a2b892238b9a2501ec0a200c8016041807a0e3830a57e82be0b2857e2b58921028c01604180a20bc81ae49d804227a82f9030c08202c814608680cd028c01603082f206b835e1f0806300b847a02883a6018839d030c0de0bc80e20dc827a07580c1038da2e041827a11140df00581ae0bc40c300c810607d8412879403300c82f102dc35201ac3da3c581dd00cc0c20b58032397872209881fd012c0b6041403301282120b5803203780c2005810601a8b19012c2d65ea80c2041804a1f0874a0a7405b07e8105012c01600c82d639d8ee61b48dea5ea87c207f884e09ea5e21c79cf2558403339d802e0388032045a72100cceb20b580c200b87c221387220168e52396804a21c8031016c2d61f0884e1c8871e03782120e588ea041805a0388e760308b8e5ea8ee696a99921d49a2e04980f29a484e103cc3963aa81063df8a26689a58238b9cc5))) (q (q (ReplayFast.packedGroup 4 0xef8019001ce5e005800600a804600b911644880264c18d420538051001e6de005803e00140230058032001804600680260ef804e39282fe008802a00fc04693f402300b93062a4805622f803e424a4063898e6a00883860ad805100fc02e4c18a9201590aa62c88fe0149a0a2d2803d000c002066406b000859d019c0020e2406300081d9017c00257e405b00080ad015c00247940530009759013c0025c5404b0009655006c002006965500ec002669402700080260ab401b00e814a006403b00081c1004c00a004403300c801900bc02e012403300c8039010c01a1ea82f100ec00a0008f86003973500ac00a000802a6014037000800e5b5402b0008029009c0020039755007c00268b4017002800203680020b18f0e007401300080d9001d156000c036006804e0bd800600d8822000400700080125108006694834e03483b5001c012001803a0054007014a20a00181c5004c012010803a009401300e8011013c82a0004007001a4d9012c00612e4047001a7c100fc006082403b00182f20009442065803a0d3817900ec196580800100dc0062294003001803608580020bc87b208a8f0e6b24037001800200cc2f21e887aa08a8f0e5c2402b0039751) (ReplayFast.packedGroup 2 0x830a004800e017400300080120018f860074003008800a00682f200483d60058f160118002071800a0f1804a949803601885fa0739f59008c01a00480073c58005003cefe003803a019401b017830a0108059002c01e0028069001c022001800e)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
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
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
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
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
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
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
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
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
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
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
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
  have Z1609:=zu 30 1 [28,26,22] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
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
  have Z1777:=zu 33 1 [41,49,1] (by decide)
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
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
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
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  intro h16 h48 h64 h78 h86 h88 h90 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 (zu 47 0 [45,63,15] (by decide)) 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 (zu 47 0 [43,63,15] (by decide)) 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 (zu 47 0 [39,63,15] (by decide)) 16) 48) 64)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34939 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 25 5 (by decide)),(zp false [6,17,20] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1589,(zp true [14,22,26] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z166,(zb 54 1 (by decide)),(zp false [9,33,53] [] 0 0 (by decide)),Z166⟩,⟨(R Z1089 u86 86),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,26,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z332,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(zp false [18,20,29] [] 0 0 (by decide)),Z332⟩,⟨Z1206,(zp true [11,28,55] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1992,(R (zp true [21,31,55] [] 0 0 (by decide)) u86 86),Z1992,Z1992⟩,⟨(R (R Z2892 u88 88) u128 128),(zp false [3,9,29] [] 0 0 (by decide)),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk107.1.1.1.2.1.1⟩,⟨Z1403,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3271 64),(zp false [5,9,51] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 0 (by decide)),(zp false [6,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z936,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),Z936,Z936⟩,⟨Z1608,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1608,Z1608⟩,⟨bk49.2.1.2.1.1,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z191,(m.conC 6 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z191⟩,⟨Z1107,(zp true [11,14,22] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R (R Z1863 u40 40) u44 44),(zp true [19,31,41] [] 0 0 (by decide)),(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨Z2787,(zp false [20,33] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z353,(zp true [14,38] [32] 0 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),Z353⟩,⟨Z1226,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),Z1226,Z1226⟩,⟨Z2043,(R (zp true [21,55,62] [] 0 0 (by decide)) u86 86),Z2043,Z2043⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u92 Z611 92),(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R u92 Z611 92)⟩,⟨Z1489,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3351,(zp false [5,18,29] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 38 1 (by decide)),(zp false [9,18,24] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z988,(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),Z988,Z988⟩,⟨Z1625,(zp true [14,37,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2647,(zp false [6,17] [46] 0 1 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z247,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z247⟩,⟨Z1155,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z1155,Z1155⟩,⟨Z1887,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),Z1887,Z1887⟩,⟨Z2823,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2823,Z2823⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u40 40) u88 88),(R Z402 u88 88)⟩,⟨(R Z1305 u90 90),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2097 u112 112),(zp true [22,28,62] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z724,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(zp false [29,30,54] [] 0 0 (by decide)),Z724⟩,⟨Z1515,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp true [31,35,55] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3458,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 5 (by decide)),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨(R u92 Z1024 92),(zp true [7,28,55] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1754,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨(R Z2678 u124 124),(zp false [9,53] [46] 0 1 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),(zp false [17,29,57] [] 0 0 (by decide)),(R Z296 u86 86)⟩,⟨Z1188,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1188,Z1188⟩,⟨(R (R Z1969 u40 40) u46 46),(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,⟨Z2844,(zp false [3,5,6] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z472,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(zp false [20,29,57] [] 0 0 (by decide)),Z472⟩,⟨Z1360,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86) u124 124),Z1360,Z1360⟩,⟨Z2199,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z2199,Z2199⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R (zp false [33,39,51] [] 0 0 (by decide)) u40 40),(R u48 (R u16 Z784 16) 48)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(zp true [14,19,35] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3506,(zp false [5,29,57] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 4 (by decide)),(zp false [6,18,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z894,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z894,Z894⟩,⟨Z1594,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1594,Z1594⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,39] [46] 0 1 (by decide)) u40 40),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z177,(zb 54 5 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),Z177⟩,⟨Z1094,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z1094,Z1094⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2750,(zp false [17,57] [46] 0 1 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z336,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(zp false [18,20,57] [] 0 0 (by decide)),Z336⟩,⟨Z1210,(zp true [11,31,41] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z1996,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1996,Z1996⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,9,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk107.1.1.2.1.1⟩,⟨(R u92 Z1445 92),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.1.2.1,(zp true [26,28,55] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3282 64),(zp false [5,17,20] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 33 4 (by decide)),(zp false [9,17,20] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z958,(zp true [7,19,31] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1612,(zp true [14,28,55] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,14] [32] 0 1 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1111,(zp true [11,14,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1874,(zp true [19,35,37] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2809,(zp false [20,53] [46] 0 1 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z358 16),(zp true [14,62] [32] 0 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1261,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1261,Z1261⟩,⟨Z2048,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z2048,Z2048⟩,⟨bk107.2.2.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),bk45.1.1.1.2.2.1⟩,⟨Z1495,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1495,Z1495⟩,⟨bk109.1.2.2.1.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3359,(zp false [5,18,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 41 0 (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.2.1⟩,⟨Z993,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z993,Z993⟩,⟨(R u64 (R u16 Z1635 16) 64),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2651,(zp false [6,30] [46] 0 1 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z261,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [17,24,30] [] 0 0 (by decide)),Z261⟩,⟨Z1159,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z1159,Z1159⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2830,(zp false [29,33] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z406,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),(zp false [20,24,29] [] 0 0 (by decide)),Z406⟩,⟨Z1314,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,31,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u40 40),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z761,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(zp false [29,33,54] [] 0 0 (by decide)),Z761⟩,⟨Z1519,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [31,37,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3472,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 1 (by decide)),(zp false [9,24,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1031,(zp true [7,31,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1769,(zp true [19,22,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z300,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),(zp false [17,30,57] [] 0 0 (by decide)),Z300⟩,⟨Z1192,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1192,Z1192⟩,⟨Z1976,(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),Z1976,Z1976⟩,⟨(R u64 Z2851 64),(zp false [3,5,20] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z481,(R (R (zp true [21,59] [16] 1 0 (by decide)) u86 86) u124 124),(zp false [20,33,53] [] 0 0 (by decide)),Z481⟩,⟨(R Z1382 u28 28),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2203,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z2203,Z2203⟩,⟨(R u64 Z3220 64),(zp false [5,6,17] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(zp true [7,11,41] [] 0 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1575,(zp true [14,19,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3525,(zp false [5,30,57] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 28 4 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z905,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z905,Z905⟩,⟨Z1600,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1600,Z1600⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,9] [40] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z182,(m.conC 2 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),Z182⟩,⟨Z1099,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1833,(zp true [19,28,38] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u126 Z2762 126),(zp false [18,30] [46] 0 1 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z344,(zp true [14,22] [32] 0 1 (by decide)),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u40 40) u88 88),Z344⟩,⟨Z1214,(zp true [11,35,62] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨(R (R Z2021 u40 40) u47 47),(R (zp true [21,37,55] [] 0 0 (by decide)) u86 86),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2942,(zp false [3,17,24] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),bk107.1.1.1.2.2.2⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u107 Z2241 107),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(zp false [5,17,30] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 0 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z968,(zp true [7,19,62] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1616,(zp true [14,31,37] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.1.2.1,(zp false [5,33] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1115,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1879,(zp true [19,37,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2815,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z365,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(zp false [18,30,53] [] 0 0 (by decide)),Z365⟩,⟨Z1280,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1280,Z1280⟩,⟨Z2081,(zp true [22,26,28] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,62] [32] 0 1 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1499,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1499,Z1499⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3412,(zp false [5,20,29] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 4 (by decide)),(zp false [9,20,33] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1001,(zp true [7,22,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u92 Z1652 92),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2660,(zp false [9,18] [40] 1 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z268,(zp true [11,28] [16] 1 0 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),Z268⟩,⟨Z1163,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2835,(zp false [29,53] [40] 1 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1324,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u86 86) u90 90),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [22,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u126 Z3193 126),(R (zp false [3,29,39] [] 0 0 (by decide)) u40 40),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [55,59] [16] 1 0 (by decide)) u124 124),(zp false [29,51,53] [] 0 0 (by decide)),(R Z773 u80 80)⟩,⟨Z1524,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1524,Z1524⟩,⟨bk49.1.1.2.2.2.2,(zp true [31,38,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3493,(zp false [5,24,51] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,(zb 51 1 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),Z139⟩,⟨Z1044,(zp true [7,37,55] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1775,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1775,Z1775⟩,⟨bk113.2.2.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z314,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (zp false [17,39,54] [] 0 0 (by decide)) u40 40),Z314⟩,⟨(R Z1196 u88 88),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1983,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1983,Z1983⟩,⟨Z2867,(R (zp false [3,5,39] [] 0 0 (by decide)) u40 40),Z2867,Z2867⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(zp false [20,54,57] [] 0 0 (by decide)),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1387 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3255,(zp false [5,9,17] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1581,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1581,Z1581⟩,⟨(R u113 Z2521 113),(zp false [3,5] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3548,(R (zp false [5,39,53] [] 0 0 (by decide)) u40 40),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 30 0 (by decide)),(zp false [6,29,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R (R Z930 u86 86) u90 90),(zp true [7,14,41] [] 0 0 (by decide)),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1604,(zp true [14,26,28] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,18] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z187,(zb 59 5 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z187⟩,⟨Z1103,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z1103,Z1103⟩,⟨Z1847,(zp true [19,28,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2772,(zp false [20,24] [40] 1 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z349,(zp true [14,26] [32] 0 1 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),Z349⟩,⟨Z1221,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1221,Z1221⟩,⟨Z2032,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z2032,Z2032⟩,⟨(R Z2967 u62 62),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [26,28] [16] 1 0 (by decide)),(R (R (zp false [23,39,51] [] 0 0 (by decide)) u40 40) u88 88),(R u92 Z594 92)⟩,⟨Z1468,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk45.1.2.2.1.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3325,(zp false [5,17,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 37 1 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z983,(R (zp true [7,21,28] [] 0 0 (by decide)) u86 86),Z983,Z983⟩,⟨Z1620,(zp true [14,31,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨Z2626,(zp false [5,53] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.2⟩,⟨Z1151,(zp true [11,19,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1883,(zp true [19,41,62] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2819,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z383,(zp true [19,28] [16] 1 0 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z383⟩,⟨Z1299,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨Z2088,(zp true [22,26,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z683 16),(zp true [31,41] [16] 1 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R u16 Z683 16)⟩,⟨Z1506,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1506,Z1506⟩,⟨bk109.1.2.1.1.2,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3451,(zp false [5,20,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 2 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1017 92),(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2670,(zp false [9,29] [40] 1 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z277,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u40 40),Z277⟩,⟨Z1168,(zp true [11,22,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1962,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u86 86) u90 90),Z1962,Z1962⟩,⟨Z2839,(zp false [30,51] [46] 0 1 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z459,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),(R (zp false [20,29,39] [] 0 0 (by decide)) u40 40),Z459⟩,⟨(R Z1328 u28 28),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2177 u44 44) u46 46),(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),(R (zp false [3,30,39] [] 0 0 (by decide)) u40 40),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R (zp false [30,33,39] [] 0 0 (by decide)) u40 40),(R u16 Z778 16)⟩,⟨Z1536,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1536,Z1536⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3500,(R (zp false [5,29,39] [] 0 0 (by decide)) u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z162,(zb 53 0 (by decide)),(zp false [9,30,53] [] 0 0 (by decide)),Z162⟩,⟨Z1065,(zp true [7,41,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1780,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1780,Z1780⟩,⟨bk113.2.2.2.1.1,(zp false [17,30] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z328,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(zp false [17,53,54] [] 0 0 (by decide)),Z328⟩,⟨Z1202,(zp true [11,26,55] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1988,(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),Z1988,Z1988⟩,⟨(R (R Z2888 u88 88) u128 128),(zp false [3,6,29] [] 0 0 (by decide)),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z512,(zp true [22,31] [16] 1 0 (by decide)),(R (R (zp false [23,24,39] [] 0 0 (by decide)) u40 40) u88 88),Z512⟩,⟨(R u92 Z1391 92),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3262 u128 128),(zp false [5,9,24] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1585,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3557,(zp false [5,53,57] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 26 0 (by decide)),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1590,(zp true [14,22,28] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z167,(zb 54 2 (by decide)),(R (zp false [9,39,53] [] 0 0 (by decide)) u40 40),Z167⟩,⟨(R Z1090 u86 86),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1807,(zp true [19,26,38] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2731,(zp false [17,53] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z333,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),(zp false [18,20,30] [] 0 0 (by decide)),Z333⟩,⟨Z1207,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1207,Z1207⟩,⟨Z1993,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1993,Z1993⟩,⟨Z2893,(zp false [3,9,33] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,62] [16] 1 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk107.1.1.1.1.1⟩,⟨Z1404,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u78 78) u90 90),Z1404,Z1404⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 (R u48 Z3272 48) 64),(zp false [5,9,53] [] 0 0 (by decide)),(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 1 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z941,(zp true [7,19,22] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1609,(zp true [14,26,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z192,(zb 62 1 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),Z192⟩,⟨Z1108,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨Z1866,(zp true [19,31,55] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2801,(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),Z2801,Z2801⟩⟩,⟨⟨Z354,(zp true [14,41] [32] 0 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z354⟩,⟨Z1227,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1227,Z1227⟩,⟨Z2044,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),Z2044,Z2044⟩,⟨Z2999,(zp false [3,18,29] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R Z613 u80 80)⟩,⟨Z1490,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3352,(zp false [5,18,30] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 2 (by decide)),(zp false [9,18,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z989,(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),Z989,Z989⟩,⟨Z1627,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨Z2648,(zp false [6,20] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z249,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z249⟩,⟨Z1156,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1156,Z1156⟩,⟨Z1888,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1888,Z1888⟩,⟨Z2827,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1306,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨(R Z2099 u112 112),(zp true [22,31,41] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z729 16),(zp true [31,62] [16] 1 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u40 40),(R u16 Z729 16)⟩,⟨Z1516,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1516,Z1516⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,⟨Z3463,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 4 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨Z1025,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1025,Z1025⟩,⟨Z1755,(zp true [19,22,26] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2679 u124 124),(zp false [9,57] [40] 1 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(R (zp false [17,30,39] [] 0 0 (by decide)) u40 40),(R (R Z297 u78 78) u86 86)⟩,⟨Z1189,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1189,Z1189⟩,⟨Z1972,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1972,Z1972⟩,⟨(R u64 Z2845 64),(zp false [3,5,9] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z475,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(R (zp false [20,30,39] [] 0 0 (by decide)) u40 40),Z475⟩,⟨Z1371,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1371,Z1371⟩,⟨Z2200,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z2200,Z2200⟩,⟨(R u126 Z3209 126),(R (zp false [3,39,53] [] 0 0 (by decide)) u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [7,11,28] [] 0 0 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u40 40),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1572,(zp true [14,19,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.1,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3517,(zp false [5,30,33] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 28 0 (by decide)),(zp false [6,18,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z897,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z897,Z897⟩,⟨Z1596,(zp true [14,22,62] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z178,(m.conC 9 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z178⟩,⟨Z1096,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.2,(zp true [19,26,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2755 u62 62),(zp false [18,20] [40] 1 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z340,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z340⟩,⟨Z1211,(zp true [11,31,55] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨(R (R Z2017 u40 40) u47 47),(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨bk113.2.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1447 92),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 (R u48 Z3283 48) 64),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u64 (R u48 Z3283 48) 64),(R u64 (R u48 Z3283 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 5 (by decide)),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u65 Z34 65)⟩,⟨Z959,(zp true [7,19,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1613,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1613,Z1613⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,19] [32] 0 1 (by decide)),(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),bk1.2.2.1.1.2.2⟩,⟨Z1112,(zp true [11,14,37] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1875,(zp true [19,35,38] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2810,(zp false [20,54] [46] 0 1 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z359,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),(zp false [18,29,53] [] 0 0 (by decide)),Z359⟩,⟨Z1275,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z2076,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z2076,Z2076⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(zp false [24,29,30] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1496,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1496,Z1496⟩,⟨bk109.2.1.1.2.1,(zp true [28,31,62] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3372,(zp false [5,18,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 41 1 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z995,(zp true [7,22,31] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u16 Z1639 16),(zp true [14,41,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2652,(zp false [6,54] [46] 0 1 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z262,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [17,24,33] [] 0 0 (by decide)),Z262⟩,⟨Z1160,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2831,(zp false [29,51] [40] 1 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [21,25] [16] 1 0 (by decide)) u86 86) u90 90),(zp false [20,24,30] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1315,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk109.2.2.1.2.1,(zp false [3,24,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z764,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,39,51] [] 0 0 (by decide)) u40 40),Z764⟩,⟨Z1520,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1520,Z1520⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3488,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 4 (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u92 Z1035 92),(zp true [7,31,55] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1771,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z308,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,33,57] [] 0 0 (by decide)),Z308⟩,⟨Z1193,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1193,Z1193⟩,⟨Z1979,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),Z1979,Z1979⟩,⟨Z2853,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z484,(R (R (zp true [21,59] [32] 0 0 (by decide)) u86 86) u124 124),(R (zp false [20,39,57] [] 0 0 (by decide)) u40 40),Z484⟩,⟨(R Z1383 u28 28),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2204,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z2204,Z2204⟩,⟨(R Z3237 u47 47),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(zp true [7,11,55] [] 0 0 (by decide)),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1576,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1576,Z1576⟩,⟨bk113.1.2.1.1.2.2,(zp true [41,55,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3545,(R (zp false [5,33,39] [] 0 0 (by decide)) u40 40),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 28 5 (by decide)),(R (R (zp false [6,23,39] [] 0 0 (by decide)) u40 40) u88 88),bk65.1.1.1.2.1⟩,⟨Z906,(zp true [7,14,26] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1601,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1601,Z1601⟩,⟨bk113.1.2.2.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z184,(zb 59 0 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),Z184⟩,⟨Z1100,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1837,(zp true [19,28,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2763,(zp false [18,51] [46] 0 1 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z346,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z346⟩,⟨Z1215,(zp true [11,41,55] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2025,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u124 124),Z2025,Z2025⟩,⟨Z2946,(zp false [3,17,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z565⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3319,(R (zp false [5,17,39] [] 0 0 (by decide)) u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 1 (by decide)),(zp false [9,17,33] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z969,(R (zp true [7,21,22] [] 0 0 (by decide)) u86 86),Z969,Z969⟩,⟨Z1617,(zp true [14,31,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,51] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,62] [16] 1 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1148,(zp true [11,14,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1880,(zp true [19,37,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2816,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(R (zp false [18,39,51] [] 0 0 (by decide)) u40 40),(R u16 Z367 16)⟩,⟨Z1292,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2082,(zp true [22,26,41] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R Z3047 u124 124),(zp false [3,20,53] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,35] [32] 0 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨Z1500,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z1500,Z1500⟩,⟨bk109.1.2.2.1.1,(zp true [28,41,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3432,(zp false [5,20,30] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 5 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1002,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z1002,Z1002⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2661,(zp false [9,20] [40] 1 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z270,(zp true [11,28] [32] 0 1 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z270⟩,⟨Z1164,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨Z1939,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1939,Z1939⟩,⟨Z2836,(zp false [29,53] [46] 0 1 (by decide)),Z2836,Z2836⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1325,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1325,Z1325⟩,⟨Z2155,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z2155,Z2155⟩,⟨(R u126 Z3201 126),(zp false [3,29,51] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(zp false [29,51,54] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1525,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z1525,Z1525⟩,⟨(R u49 Z2505 49),(zp true [31,41,55] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,(zp false [5,24,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,(zb 51 2 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u40 40),Z141⟩,⟨Z1046,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1046,Z1046⟩,⟨Z1777,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1777,Z1777⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z317,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R (zp false [17,39,57] [] 0 0 (by decide)) u40 40),Z317⟩,⟨(R Z1197 u88 88),(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1984,(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),Z1984,Z1984⟩,⟨Z2869,(zp false [3,5,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1388 92),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3258 u128 128),(zp false [5,9,18] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1582,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1582,Z1582⟩,⟨Z2522,(zp false [3,5] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3551,(zp false [5,51,53] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 30 3 (by decide)),(zp false [6,29,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R (R Z931 u86 86) u90 90),(zp true [7,14,55] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1605,(zp true [14,26,31] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.2.1,(zp false [5,18] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z188,(m.conC 0 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),Z188⟩,⟨Z1104,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1853,(zp true [19,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u126 Z2774 126),(zp false [20,29] [40] 1 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z350,(zp true [14,28] [32] 0 1 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),Z350⟩,⟨Z1223,(zp true [11,55,62] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2035,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u86 86) u124 124),Z2035,Z2035⟩,⟨(R Z2971 u62 62),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [26,28] [32] 0 1 (by decide)),(R (R (zp false [23,39,53] [] 0 0 (by decide)) u40 40) u88 88),(R u92 Z599 92)⟩,⟨Z1471,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk45.1.2.1.2.2.2,(zp true [26,41,55] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3327,(zp false [5,17,57] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 2 (by decide)),(zp false [9,17,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z984,(R (zp true [7,21,31] [] 0 0 (by decide)) u86 86),Z984,Z984⟩,⟨Z1621,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1621,Z1621⟩,⟨Z2628,(zp false [5,54] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk65.2.2.2.1.1⟩,⟨Z1152,(zp true [11,19,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1884,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨Z2820,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z386,(zp true [19,28] [32] 0 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z386⟩,⟨(R Z1301 u90 90),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2091,(zp true [22,28,31] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R u16 Z685 16),(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [24,39,57] [] 0 0 (by decide)) u40 40),(R u16 Z685 16)⟩,⟨Z1507,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk109.2.1.2.1.1,(zp true [28,55,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3454,(zp false [5,20,57] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 4 (by decide)),(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨Z1018,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1018,Z1018⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2673,(zp false [9,29] [46] 0 1 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z286,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [17,29,51] [] 0 0 (by decide)),Z286⟩,⟨Z1185,(zp true [11,22,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R (R Z1964 u40 40) u46 46),(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90) u124 124),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨Z2840,(zp false [30,54] [40] 1 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z465,(R (zp true [21,37] [16] 0 0 (by decide)) u86 86),(zp false [20,29,51] [] 0 0 (by decide)),Z465⟩,⟨(R Z1330 u28 28),(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2178 u44 44) u46 46),(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [3,30,53] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(zp false [30,33,53] [] 0 0 (by decide)),(R u16 Z779 16)⟩,⟨Z1540,(zp true [14,19,26] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨bk113.1.1.1.1.2.2,(zp true [31,55,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3501,(zp false [5,29,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,(zb 53 1 (by decide)),(zp false [9,30,54] [] 0 0 (by decide)),Z163⟩,⟨Z1082,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1082,Z1082⟩,⟨Z1781,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1781,Z1781⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z329,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [17,53,57] [] 0 0 (by decide)),Z329⟩,⟨Z1203,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1203,Z1203⟩,⟨Z1989,(R (zp true [21,31,37] [] 0 0 (by decide)) u86 86),Z1989,Z1989⟩,⟨(R Z2889 u88 88),(R (zp false [3,6,39] [] 0 0 (by decide)) u40 40),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [22,31] [32] 0 1 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.1⟩,⟨(R u92 Z1392 92),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3263,(zp false [5,9,29] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1586,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1586,Z1586⟩,⟨bk49.1.2.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3563,(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 26 1 (by decide)),(zp false [6,17,29] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1591,(zp true [14,22,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,30] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z172,(zb 54 3 (by decide)),(R (zp false [9,39,57] [] 0 0 (by decide)) u40 40),Z172⟩,⟨(R Z1091 u86 86),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,26,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2734,(zp false [17,54] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z334,(R (R (zp true [13,59] [32] 0 0 (by decide)) u78 78) u124 124),(zp false [18,20,51] [] 0 0 (by decide)),Z334⟩,⟨Z1208,(zp true [11,28,62] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z1994,(R (zp true [21,31,62] [] 0 0 (by decide)) u86 86),Z1994,Z1994⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u40 40),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u40 40) u88 88),bk107.1.1.1.1.2.1⟩,⟨Z1412,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90) u124 124),Z1412,Z1412⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 (R u48 Z3274 48) 64),(zp false [5,9,57] [] 0 0 (by decide)),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 2 (by decide)),(zp false [6,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z945,(zp true [7,19,26] [] 0 0 (by decide)),Z945,Z945⟩,⟨Z1610,(zp true [14,28,31] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 62 2 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),Z193⟩,⟨Z1109,(zp true [11,14,26] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1869,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1869,Z1869⟩,⟨Z2805,(zp false [20,51] [40] 1 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨(R u16 Z355 16),(zp true [14,55] [32] 0 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1255,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),Z1255,Z1255⟩,⟨Z2046,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z2046,Z2046⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z618⟩,⟨Z1493,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1493,Z1493⟩,⟨bk109.1.2.2.2.1,(zp true [28,31,41] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3353,(R (zp false [5,18,39] [] 0 0 (by decide)) u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 3 (by decide)),(zp false [9,18,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z990,(R (zp true [7,21,55] [] 0 0 (by decide)) u86 86),Z990,Z990⟩,⟨(R u16 Z1633 16),(zp true [14,37,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2649,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z251,(zp true [11,22] [16] 1 0 (by decide)),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z251⟩,⟨Z1157,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1157,Z1157⟩,⟨Z1889,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨Z2828,(zp false [29,30] [46] 0 1 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [19,62] [32] 0 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1312,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨(R Z2100 u112 112),(zp true [22,31,55] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,62] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R u16 Z732 16)⟩,⟨Z1517,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [31,35,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3465,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u40 40) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 10 (by decide)),(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.1⟩,⟨(R u92 Z1029 92),(zp true [7,28,62] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1756,(zp true [19,22,28] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R Z2680 u124 124),(zp false [17,18] [40] 1 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(zp false [17,30,51] [] 0 0 (by decide)),(R (R Z298 u78 78) u86 86)⟩,⟨Z1190,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1190,Z1190⟩,⟨Z1973,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z1973,Z1973⟩,⟨Z2847,(zp false [3,5,17] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z478,(R (zp true [21,55] [16] 1 0 (by decide)) u86 86),(zp false [20,30,53] [] 0 0 (by decide)),Z478⟩,⟨Z1378,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),Z1378,Z1378⟩,⟨Z2201,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z2201,Z2201⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [3,39,54] [] 0 0 (by decide)) u40 40),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [7,11,31] [] 0 0 (by decide)),(R (zp false [39,51,54] [] 0 0 (by decide)) u40 40),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1573,(zp true [14,19,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.1.1,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3519,(zp false [5,30,51] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 28 1 (by decide)),(zp false [6,20,24] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z901,(zp true [7,14,19] [] 0 0 (by decide)),Z901,Z901⟩,⟨Z1597,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1597,Z1597⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z179,(zb 57 0 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z179⟩,⟨Z1097,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,28,35] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2756 u62 62),(zp false [18,20] [46] 0 1 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z341,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z341⟩,⟨Z1212,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1456 92),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R u48 Z3284 48) 64),(zp false [5,17,24] [] 0 0 (by decide)),(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 34 0 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),Z35⟩,⟨Z960,(zp true [7,19,55] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1614,(zp true [14,28,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.2.1.1,(zp false [5,30] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,22] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1113,(zp true [11,14,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1876,(zp true [19,35,41] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2811,(zp false [20,57] [40] 1 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),(zp false [18,29,54] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1276,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2078,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z2078,Z2078⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R (zp false [24,29,39] [] 0 0 (by decide)) u40 40),bk109.1.1.1.1.2⟩,⟨Z1497,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3373,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 41 2 (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z996,(zp true [7,22,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u64 (R u16 Z1641 16) 64),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2653,(zp false [9,17] [40] 1 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z263,(zp true [11,26] [16] 1 0 (by decide)),(R (zp false [17,24,39] [] 0 0 (by decide)) u40 40),Z263⟩,⟨Z1161,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z1161,Z1161⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2833,(zp false [29,51] [46] 0 1 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),(R (zp false [20,24,39] [] 0 0 (by decide)) u40 40),bk65.2.2.2.2.2.1⟩,⟨Z1316,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 Z3189 126),(zp false [3,29,30] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z767,(zp true [38,62] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u40 40),Z767⟩,⟨Z1521,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1521,Z1521⟩,⟨bk49.1.1.1.2.1,(zp true [31,37,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3489,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 5 (by decide)),(R (zp false [9,24,39] [] 0 0 (by decide)) u40 40),bk65.2.1.1.1.2.1⟩,⟨(R Z1038 u88 88),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1772,(zp true [19,22,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z309,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [17,39,51] [] 0 0 (by decide)) u40 40),Z309⟩,⟨Z1194,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1194,Z1194⟩,⟨Z1981,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1981,Z1981⟩,⟨(R u64 Z2855 64),(zp false [3,5,29] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z489,(R (R (zp true [21,59] [32] 0 1 (by decide)) u86 86) u124 124),(zp false [20,51,53] [] 0 0 (by decide)),Z489⟩,⟨(R Z1384 u28 28),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2206,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z2206,Z2206⟩,⟨Z3250,(zp false [5,6,29] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1577,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1577,Z1577⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3546,(zp false [5,33,53] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 29 0 (by decide)),(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨Z907,(zp true [7,14,28] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1602,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1602,Z1602⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z185,(zb 59 1 (by decide)),(zp false [17,18,33] [] 0 0 (by decide)),Z185⟩,⟨Z1101,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1840,(zp true [19,28,55] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u126 Z2768 126),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z347,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z347⟩,⟨Z1217,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1217,Z1217⟩,⟨Z2026,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z2026,Z2026⟩,⟨Z2956,(zp false [3,17,33] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R (R (zp false [23,33,39] [] 0 0 (by decide)) u40 40) u88 88),(R u16 Z576 16)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨bk107.2.1.2.1.1,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3320,(zp false [5,17,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 2 (by decide)),(R (zp false [9,17,39] [] 0 0 (by decide)) u40 40),bk1.1.2.2.1.2.1⟩,⟨Z971,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z971,Z971⟩,⟨Z1618,(zp true [14,31,55] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.1⟩,⟨Z1149,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1149,Z1149⟩,⟨Z1881,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1881,Z1881⟩,⟨Z2817,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z370 16),(zp true [19,26] [16] 1 0 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1293,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨Z2085,(zp true [22,26,55] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u64 Z3063 64),(zp false [3,20,54] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [31,37] [32] 0 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R Z665 u78 78)⟩,⟨Z1501,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3437,(zp false [5,20,33] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,(zb 42 0 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),Z87⟩,⟨Z1005,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2666,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z272,(zp true [11,31] [32] 0 1 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),Z272⟩,⟨Z1166,(zp true [11,22,26] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1943,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90),Z1943,Z1943⟩,⟨Z2837,(zp false [29,57] [40] 1 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(zp false [20,29,30] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1326,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z1326,Z1326⟩,⟨Z2175,(zp true [22,55,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u126 Z3202 126),(zp false [3,29,53] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [55,62] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1527,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1527,Z1527⟩,⟨bk113.1.1.1.2.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3496,(zp false [5,24,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,(zb 51 4 (by decide)),(zp false [9,29,53] [] 0 0 (by decide)),Z159⟩,⟨Z1063,(zp true [7,37,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1778,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1778,Z1778⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z320,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [17,51,53] [] 0 0 (by decide)),Z320⟩,⟨(R Z1198 u88 88),(zp true [11,26,37] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1985,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),Z1985,Z1985⟩,⟨Z2872,(zp false [3,5,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [22,26] [16] 1 0 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1389 92),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R Z3260 u128 128),(zp false [5,9,20] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z798 16),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1583,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1583,Z1583⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,9] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3553,(zp false [5,51,57] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 5 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u40 40),bk65.1.1.2.1.2.2⟩,⟨(R Z932 u86 86),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1606,(zp true [14,26,41] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2575,(zp false [5,20] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z189,(m.conC 1 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),Z189⟩,⟨Z1105,(zp true [11,14,19] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R (R Z1858 u40 40) u44 44),(zp true [19,31,37] [] 0 0 (by decide)),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨(R u126 Z2777 126),(zp false [20,29] [46] 0 1 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z351,(zp true [14,31] [16] 1 0 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),Z351⟩,⟨Z1224,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1224,Z1224⟩,⟨Z2038,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z2038,Z2038⟩,⟨(R u126 Z2978 126),(zp false [3,17,57] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [26,31] [32] 0 1 (by decide)),(R (R (zp false [23,39,54] [] 0 0 (by decide)) u40 40) u88 88),(R u92 Z605 92)⟩,⟨Z1477,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk45.1.2.1.2.1,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3328,(zp false [5,18,20] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 3 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z985,(R (zp true [7,21,35] [] 0 0 (by decide)) u86 86),Z985,Z985⟩,⟨Z1622,(zp true [14,35,62] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2645,(zp false [5,57] [40] 1 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (R (zp false [17,23,39] [] 0 0 (by decide)) u40 40) u88 88),bk65.2.1.2.2.2.2⟩,⟨Z1153,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1885,(zp true [19,55,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2821,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z392,(zp true [19,31] [16] 1 0 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z392⟩,⟨(R Z1302 u90 90),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2094,(zp true [22,28,55] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u40 40) u88 88),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z688,(zp true [31,55] [32] 0 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),Z688⟩,⟨Z1509,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨(R u109 Z2328 109),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 44 0 (by decide)),(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.1⟩,⟨Z1019,(zp true [7,26,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1731,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1731,Z1731⟩,⟨(R Z2675 u124 124),(zp false [9,33] [40] 1 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(zp false [17,29,53] [] 0 0 (by decide)),(R (R Z294 u78 78) u86 86)⟩,⟨Z1186,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1186,Z1186⟩,⟨(R (R Z1965 u40 40) u46 46),(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2841,(zp false [30,54] [46] 0 1 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z469,(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),(zp false [20,29,53] [] 0 0 (by decide)),Z469⟩,⟨(R Z1331 u28 28),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R Z2179 u44 44),(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R (R u126 Z3206 126) u128 128),(zp false [3,30,54] [] 0 0 (by decide)),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u16 Z780 16),(zp true [7,11,14] [] 0 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R u16 Z780 16)⟩,⟨(R Z1541 u62 62),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3503,(zp false [5,29,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,(zb 53 2 (by decide)),(zp false [9,30,57] [] 0 0 (by decide)),Z164⟩,⟨Z1083,(zp true [7,55,62] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1782,(zp true [19,26,28] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z330,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z330⟩,⟨Z1204,(zp true [11,26,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1990,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1990,Z1990⟩,⟨(R (R Z2890 u88 88) u128 128),(zp false [3,9,17] [] 0 0 (by decide)),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,41] [16] 1 0 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1394 92),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3269 64),(zp false [5,9,30] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1587,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1587,Z1587⟩,⟨bk49.1.2.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3566,(zp false [6,9,53] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 2 (by decide)),(zp false [6,17,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z883,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1592,(zp true [14,22,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,39] [40] 1 0 (by decide)) u40 40),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z173,(m.conC 3 (by decide)),(zp false [9,51,53] [] 0 0 (by decide)),Z173⟩,⟨(R Z1093 u86 86),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,26,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2744,(zp false [17,57] [40] 1 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z335,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(zp false [18,20,53] [] 0 0 (by decide)),Z335⟩,⟨Z1209,(zp true [11,31,37] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1995,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z1995,Z1995⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1444 92),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,28,41] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 (R u48 Z3281 48) 64),(zp false [5,17,18] [] 0 0 (by decide)),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 3 (by decide)),(zp false [9,17,18] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z957,(zp true [7,19,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1611,(zp true [14,28,41] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z194,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [17,20,30] [] 0 0 (by decide)),Z194⟩,⟨Z1110,(zp true [11,14,28] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1873,(zp true [19,31,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2807,(zp false [20,53] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z356,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (zp false [18,29,39] [] 0 0 (by decide)) u40 40),Z356⟩,⟨Z1258,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1258,Z1258⟩,⟨Z2047,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z2047,Z2047⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u40 40),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [26,62] [16] 1 0 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk45.1.1.1.1.2.1⟩,⟨Z1494,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨bk109.2.1.1.1.1,(zp true [28,31,55] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3357,(zp false [5,18,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 5 (by decide)),(zp false [9,18,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z992,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z992,Z992⟩,⟨(R u64 Z1634 64),(zp true [14,41,55] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2650,(zp false [6,30] [40] 1 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z258,(zp true [11,22] [32] 0 1 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),Z258⟩,⟨Z1158,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1158,Z1158⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,22,37] [] 0 0 (by decide)) u86 86),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2829,(zp false [29,33] [40] 1 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1313,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨(R Z2101 u112 112),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk109.2.2.2.2.1,(zp false [3,24,33] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(zp false [29,33,53] [] 0 0 (by decide)),(R Z750 u47 47)⟩,⟨Z1518,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [31,37,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3467,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 0 (by decide)),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.1⟩,⟨(R u92 Z1030 92),(zp true [7,31,37] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1768,(zp true [19,22,31] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2681,(zp false [17,18] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z299 u78 78) u86 86)⟩,⟨Z1191,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1191,Z1191⟩,⟨Z1975,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1975,Z1975⟩,⟨(R u64 Z2849 64),(zp false [3,5,18] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z479,(R (R (zp true [21,59] [16] 0 0 (by decide)) u86 86) u124 124),(zp false [20,30,57] [] 0 0 (by decide)),Z479⟩,⟨(R Z1381 u28 28),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2202,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z2202,Z2202⟩,⟨Z3211,(R (zp false [3,39,57] [] 0 0 (by decide)) u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,11,37] [] 0 0 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u40 40),(R u16 Z788 16)⟩,⟨Z1574,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨bk113.1.1.2.2.2.2,(zp true [37,55,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3521,(zp false [5,30,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 28 2 (by decide)),(zp false [6,20,29] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z904,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),Z904,Z904⟩,⟨Z1599,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1599,Z1599⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z180,(zb 57 3 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),Z180⟩,⟨Z1098,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨bk107.1.2.1.1.1,(zp true [19,28,37] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2757,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z343,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z343⟩,⟨Z1213,(zp true [11,31,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R (R Z2020 u40 40) u47 47),(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R (R (zp false [23,30,39] [] 0 0 (by decide)) u40 40) u88 88),bk107.1.1.1.2.2.1⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp true [26,31,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3317,(zp false [5,17,29] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 34 5 (by decide)),(zp false [9,17,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z967,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨Z1615,(zp true [14,31,35] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,33] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [17,20,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1114,(zp true [11,14,55] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1877,(zp true [19,35,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2812,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u16 Z364 16),(zp true [19,22] [16] 1 0 (by decide)),(R (zp false [18,30,39] [] 0 0 (by decide)) u40 40),(R u16 Z364 16)⟩,⟨Z1279,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z2079,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z2079,Z2079⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,62] [16] 1 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1498,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1498,Z1498⟩,⟨bk109.2.1.1.1.2,(zp true [28,35,62] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3382,(zp false [5,20,24] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 3 (by decide)),(zp false [9,20,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z999,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨(R u64 (R u16 Z1645 16) 64),(zp true [14,55,62] [] 0 0 (by decide)),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2654,(zp false [9,17] [46] 0 1 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z267,(zp true [11,26] [32] 0 1 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),Z267⟩,⟨Z1162,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1162,Z1162⟩,⟨bk109.1.1.2.1.2,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2834,(zp false [29,53] [40] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),(zp false [20,24,51] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1317,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 Z3191 126),(zp false [3,29,33] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u40 40),(R Z772 u80 80)⟩,⟨Z1522,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1522,Z1522⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3491,(zp false [5,24,30] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 0 (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1042,(zp true [7,31,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1774,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1774,Z1774⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z310,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R (zp false [17,39,53] [] 0 0 (by decide)) u40 40),Z310⟩,⟨(R Z1195 u88 88),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1982,(R (zp true [21,28,37] [] 0 0 (by decide)) u86 86),Z1982,Z1982⟩,⟨(R u64 Z2858 64),(zp false [3,5,30] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z500,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),(zp false [20,53,57] [] 0 0 (by decide)),Z500⟩,⟨(R Z1385 u28 28),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.1.2.2.1.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3252,(R (zp false [5,6,39] [] 0 0 (by decide)) u40 40),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(zp true [7,11,62] [] 0 0 (by decide)),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1580,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1580,Z1580⟩,⟨bk113.1.1.1.1.1,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3547,(R (zp false [5,39,51] [] 0 0 (by decide)) u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 29 2 (by decide)),(zp false [6,24,29] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z925,(zp true [7,14,31] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1603,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1603,Z1603⟩,⟨bk113.2.1.1.1.1,(zp false [5,17] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z186,(m.conC 8 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u40 40),Z186⟩,⟨Z1102,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1841,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1841,Z1841⟩,⟨(R u126 Z2771 126),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z348,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z348⟩,⟨Z1218,(zp true [11,41,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2028,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z2028,Z2028⟩,⟨Z2962,(R (zp false [3,17,39] [] 0 0 (by decide)) u40 40),Z2962,Z2962⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R (R Z589 u28 28) u44 44)⟩,⟨Z1466,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3322,(zp false [5,17,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 37 0 (by decide)),(zp false [9,17,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z980,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),Z980,Z980⟩,⟨Z1619,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1619,Z1619⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.1⟩,⟨Z1150,(zp true [11,19,22] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1882,(zp true [19,38,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2818,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z380,(zp true [19,26] [32] 0 1 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),Z380⟩,⟨Z1296,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z1296,Z1296⟩,⟨Z2087,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z2087,Z2087⟩,⟨(R (R Z3076 u28 28) u44 44),(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u16 Z682 16),(zp true [31,38] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u16 Z682 16)⟩,⟨Z1503,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk109.1.2.1.2.1,(zp true [28,41,62] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3439,(zp false [5,20,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,(zb 42 1 (by decide)),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z1008,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1008,Z1008⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2667,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z273,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [17,29,33] [] 0 0 (by decide)),Z273⟩,⟨Z1167,(zp true [11,22,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1950,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90),Z1950,Z1950⟩,⟨Z2838,(zp false [29,57] [46] 0 1 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z455,(R (zp true [21,31] [16] 1 0 (by decide)) u86 86),(zp false [20,29,33] [] 0 0 (by decide)),Z455⟩,⟨Z1327,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86),Z1327,Z1327⟩,⟨(R (R Z2176 u44 44) u46 46),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u126 Z3203 126),(zp false [3,29,54] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z776,(zp true [55,62] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z776⟩,⟨Z1530,(zp true [14,19,22] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk113.1.1.1.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3498,(zp false [5,29,33] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,(zb 51 5 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),Z160⟩,⟨Z1064,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1064,Z1064⟩,⟨Z1779,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨bk113.2.2.1.1.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z321,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [17,51,57] [] 0 0 (by decide)),Z321⟩,⟨(R Z1199 u88 88),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1986,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1986,Z1986⟩,⟨Z2878,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [22,26] [32] 0 1 (by decide)),(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1390 92),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3261 u128 128),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1584,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨bk49.1.2.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3555,(zp false [5,53,54] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 11 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R (R Z934 u86 86) u90 90),(zp true [7,14,62] [] 0 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1607,(zp true [14,26,55] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z190,(m.conC 7 (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),Z190⟩,⟨Z1106,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z1106,Z1106⟩,⟨(R (R Z1862 u40 40) u44 44),(zp true [19,31,38] [] 0 0 (by decide)),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨(R Z2783 u86 86),(zp false [20,30] [40] 1 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z352,(zp true [14,31] [32] 0 1 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),Z352⟩,⟨Z1225,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1225,Z1225⟩,⟨Z2041,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u86 86) u124 124),Z2041,Z2041⟩,⟨(R u126 Z2989 126),(zp false [3,18,20] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [26,55] [16] 1 0 (by decide)),(R (R (zp false [23,39,57] [] 0 0 (by decide)) u40 40) u88 88),(R u92 Z607 92)⟩,⟨Z1487,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3339,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 0 (by decide)),(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.1⟩,⟨Z986,(R (zp true [7,21,37] [] 0 0 (by decide)) u86 86),Z986,Z986⟩,⟨Z1624,(zp true [14,37,41] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2646,(zp false [6,17] [40] 1 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk65.2.2.1.1.1⟩,⟨Z1154,(zp true [11,19,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1886,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1886,Z1886⟩,⟨Z2822,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [19,31] [32] 0 1 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1304 u90 90),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2096 u112 112),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z696 u46 46),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(zp false [29,30,53] [] 0 0 (by decide)),(R Z696 u46 46)⟩,⟨Z1510,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨bk109.2.1.2.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3456,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 4 (by decide)),(R (R (zp false [9,23,39] [] 0 0 (by decide)) u40 40) u88 88),bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1023 92),(zp true [7,28,37] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1742,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1742,Z1742⟩,⟨(R Z2676 u124 124),(zp false [9,51] [40] 1 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),(zp false [17,29,54] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1187,(zp true [11,22,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R (R Z1967 u40 40) u46 46),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨(R u64 Z2842 64),(zp false [53,54] [46] 0 1 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z471,(R (zp true [21,37] [32] 0 0 (by decide)) u86 86),(zp false [20,29,54] [] 0 0 (by decide)),Z471⟩,⟨(R Z1333 u28 28),(R (R (zp true [13,21,55] [] 0 0 (by decide)) u78 78) u86 86),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2195,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z2195,Z2195⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [3,33,39] [] 0 0 (by decide)) u40 40),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(zp true [7,11,19] [] 0 0 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),(R u48 (R u16 Z781 16) 48)⟩,⟨(R u126 Z1549 126),(zp true [14,19,31] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk113.1.1.2.2.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3505,(zp false [5,29,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z165,(zb 53 5 (by decide)),(R (zp false [9,33,39] [] 0 0 (by decide)) u40 40),Z165⟩,⟨Z1084,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1084,Z1084⟩,⟨Z1784,(zp true [19,26,35] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z331,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(zp false [18,20,24] [] 0 0 (by decide)),Z331⟩,⟨Z1205,(zp true [11,28,41] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z1991,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1991,Z1991⟩,⟨(R (R Z2891 u88 88) u128 128),(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1395 92),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 (R u48 Z3270 48) 64),(zp false [5,9,33] [] 0 0 (by decide)),(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1588,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3569,(zp false [6,17,18] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
