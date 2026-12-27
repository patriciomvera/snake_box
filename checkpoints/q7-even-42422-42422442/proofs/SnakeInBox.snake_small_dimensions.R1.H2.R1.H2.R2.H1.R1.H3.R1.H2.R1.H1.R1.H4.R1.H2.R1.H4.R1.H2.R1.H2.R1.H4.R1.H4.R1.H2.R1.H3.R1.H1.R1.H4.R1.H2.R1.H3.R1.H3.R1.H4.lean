import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s31836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 140749434224690) (lf 57349)) (node (lf 128105521225897) (lf 6715389554328785485864) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111747322053) (lf 122607895019576) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 7674584206371291693076) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3244397) (lf 8781713142954398154832) (lf 2885804043)) (node (lf 11476983951) (lf 8855392013067104190508) (lf 11476983951) (lf 11476983951)) (node (lf 1679437) (lf 1153011673687425032) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182222) (lf 936849888300892216) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12282159251) (lf 878307492667850806) (lf 12282159251) (lf 12282159251)) (node (lf 7852236821) (lf 7600959383852160712768) (lf 7852236821) (lf 7852236821)) (node (lf 1080987069898670284) (lf 936830091722391564) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007269) (lf 9002839860469435924516) (lf 2007269) (lf 2007269))) (node (node (lf 1351843) (lf 1144027568137027662) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 116010288283660) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 936856480001851404) (lf 778271) (lf 778271)) (node (lf 9408965512754617893054) (lf 882798990016872490) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3522881) (lf 9002866893062316474424) (lf 1335443)) (node (lf 11611234443) (lf 7084387486198430908456) (lf 11611234443) (lf 11611234443)) (node (lf 6912811079) (lf 950373883335802942) (lf 6912811079) (lf 6912811079)) (node (lf 15638241449) (lf 828743699323617300) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288703017) (lf 8855301946572114755638) (lf 3288703017) (lf 3288703017)) (node (lf 129756332400842) (lf 792708305234821128) (lf 129756332400842) (lf 129756332400842)) (node (lf 9372026984762366017742) (lf 1071971071261786192) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101165137297544) (lf 900827140340645946) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802505322675) (lf 9371900858127027437632) (lf 135802505322675) (lf 135802505322675)) (node (lf 134154714497172) (lf 936838887815544844) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577781943) (lf 8560172045895129923620) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144912192706764834) (lf 9371702681051725103134) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575583) (lf 950356288330924052) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1044923084010487822) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1153035865225297962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 1044942872669356092) (lf 13221568645)) (node (lf 59926403964941) (lf 9372026945722454507560) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 936823494652559368) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 747687708834709540) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435924489) (lf 927848736225869854) (lf 5435924489) (lf 5435924489)) (node (lf 132503030833321) (lf 8855392018564662329398) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 936823494652952584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 6494019616045590200356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805797013) (lf 918839888039215168) (lf 10805797013) (lf 10805797013)) (node (lf 12416639145) (lf 7822347340931912024140) (lf 12416639145) (lf 12416639145)) (node (lf 2023647) (lf 1062942977795899404) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1153018272770555942) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061863) (lf 8855256897381701435422) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356260913) (lf 122606552842276) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 7010555459613533536270) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 1044931877553012784) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 140753461166140) (lf 13356032135)) (node (lf 96768634470564) (lf 7527136367765052981292) (lf 96768634470564) (lf 96768634470564)) (node (lf 128107132035209) (lf 855771899257929736) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177933) (lf 792727003643379754) (lf 16175177933) (lf 16175177933))) (node (node (lf 1243039678052057092) (lf 1144021519011135528) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3825623061) (lf 9371846811632964010042) (lf 3825623061) (lf 3825623061)) (node (lf 5436448841) (lf 8781695088973470040072) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014928) (lf 9002803831672416895012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843104910) (lf 927851487487967304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911276715) (lf 9372026976508780085344) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 140749434142732) (lf 1827019) (lf 1827019)) (node (lf 17181917428) (lf 8707908129171172032550) (lf 17181917428) (lf 17181917428))) (node (node (lf 89464347826477860678565896) (lf 7600959365160463040542) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197630113) (lf 950360688256548912) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638241477) (lf 7674728318260832927758) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 1153049059767681072) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 8707800049377184710706) (lf 1106053)) (node (lf 8560118009301034123428) (lf 7527046293573482151976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111478853765) (lf 1071979319209607224) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 765693304540315668) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 3342703) (lf 8781713156148537688168) (lf 11476885643)) (node (lf 16040419471) (lf 9372026947921477763116) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162573) (lf 747672308961034248) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058063) (lf 104464342564924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805764245) (lf 927841589735833654) (lf 10805764245) (lf 10805764245)) (node (lf 31339772796951) (lf 9371846814931498893376) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745107) (lf 10737909772) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 936838887815741476) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 116012436029452) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1071971067906097164) (lf 1826975) (lf 1826975)) (node (lf 17249067201) (lf 1071950177185005610) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8560226100085774745656) (lf 872488965)) (node (lf 15772115115) (lf 8855274917277769089064) (lf 15772115115) (lf 15772115115)) (node (lf 13490512007) (lf 140751650029648) (lf 13490512007) (lf 13490512007)) (node (lf 132506789159081) (lf 1153022669609173012) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 4362477609) (lf 8265042165009354391606) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 8560081958509419560968) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946225) (lf 140753327358060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080595987) (lf 927848738104918074) (lf 2080595987) (lf 2080595987)) (node (lf 9076626847213796245654) (lf 7600977402648716738632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 1098968476816801804) (lf 729111) (lf 729111)) (node (lf 17249001705) (lf 8707908128071660404772) (lf 17249001705) (lf 17249001705))) (node (node (lf 11342766215) (lf 7379472335485979164702) (lf 11342766215) (lf 11342766215)) (node (lf 105015911309471) (lf 122607895838776) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 738668408241160206) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 801737494722134064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 882795696851320965) (lf 3375445) (lf 140750642249788) (lf 882795696851320965)) (node (lf 33538393350157) (lf 7822239236948668891180) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754491495030974873608) (lf 6493893499862860808200) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13429734148749317144652) (lf 828752502127525924) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1225023082331226124) (lf 1080953531370700830) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 7717969971) (lf 9372026953419035902006) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 1098953083654209544) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074417) (lf 7010528450110397169700) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261716) (lf 954868685058244672) (lf 1261716) (lf 1261716)) (node (lf 1581241) (lf 8855392030659290234956) (lf 1581241) (lf 1581241)) (node (lf 2023575) (lf 801737494051029004) (lf 2023575) (lf 2023575)) (node (lf 2056427) (lf 1153022670817132582) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999399) (lf 7527109338470707314718) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806208975238779568176) (lf 1062972118612672548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1153019370671587342) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 140749300006960) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 8707800055974254477374) (lf 9740205152082650513412)) (node (lf 129754184655012) (lf 8855301941074556616748) (lf 129754184655012) (lf 129754184655012)) (node (lf 1044949476249747592) (lf 6125057697579801018376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 140748898172970) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220741) (lf 878307491996762156) (lf 1220741) (lf 1220741)) (node (lf 7852236851) (lf 9371864826031473524794) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192777) (lf 765690004797243404) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818463007429755056) (lf 7010564478907416199204) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12953329823) (lf 1080973874818842696) (lf 12953329823) (lf 12953329823)) (node (lf 1126004372998078634) (lf 950356287525617672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 1062950674377408524) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 792726996932493354) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 9371846796239801221150) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231053472) (lf 1004407182319927344) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676901) (lf 1153035863346249742) (lf 15906676901) (lf 15906676901)) (node (lf 3522857) (lf 828760191998033970) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 882806686598266936) (lf 1597573)) (node (lf 8560118009301034107016) (lf 9371720700947792756776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840311429) (lf 122609505796156) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282128667113555558440) (lf 7674638249566820237332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5167489035) (lf 3506545) (lf 5167489035) (lf 5167489035)) (node (lf 16040583311) (lf 8264979114614571089974) (lf 16040583311) (lf 16040583311)) (node (lf 100344237589254090412032012) (lf 8781397851398063046664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194319) (lf 134151156957244) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458903) (lf 1008906383028650038) (lf 12416458903) (lf 12416458903)) (node (lf 93696104730989123407855638) (lf 8855355995265201438784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 17181179916) (lf 1744981) (lf 1744981)) (node (lf 2023667) (lf 1098968476816998436) (lf 2023667) (lf 2023667))) (node (node (lf 125905692598437) (lf 1144037463741677664) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672799) (lf 122606285078542) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 140753326931980) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2105569) (lf 8560145027595900534826) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1153055657374416952) (lf 1409392645)) (node (lf 33538393350187) (lf 9371810772940340330536) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 666607512983797768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 1044916484390223892) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394254614662) (lf 819744752982736926) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11216124835161333661736) (lf 8265060179407863906358) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100949364644900102929432590) (lf 7674647250169005228040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 6567788577942053109796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 1008913531397734458) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 7822347338732888768584) (lf 4362543159) (lf 4362543159)) (node (lf 974919) (lf 792726996127137804) (lf 974919) (lf 974919)) (node (lf 17248985273) (lf 1153051257985663012) (lf 17248985273) (lf 17248985273))) (node (node (lf 15503646887) (lf 8855211861385427648542) (lf 15503646887) (lf 15503646887)) (node (lf 140200551866527) (lf 17181696160) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 1153011674090078222) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7010591507102250238000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 140751447654460) (lf 2617368583)) (node (lf 59927477723173) (lf 7084387488397454164012) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 1152999579059339272) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148748914294828) (lf 1062939682751217700) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1543675923) (lf 1543675923)) (node (lf 133602945163411) (lf 7822284280641524072506) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 1153025967338799112) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856721) (lf 8781415881189735350308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399830) (lf 1080969474624847936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638710399019) (lf 9372026965513663807564) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 882802288551657484) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 1071947978161750054) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727649128485) (lf 9371783745845017919518) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187618913452080) (lf 950356289807319082) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 882783596854083598) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 8560172052492199690288) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520453) (lf 3342691) (lf 1153049060707205182) (lf 11342520453)) (node (lf 16040468651) (lf 9371846803936382615596) (lf 16040468651) (lf 16040468651)) (node (lf 7181295691) (lf 6789140484234552836104) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 1062946279820984368) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 4094107685) (lf 9371873833230728282170) (lf 4094107685) (lf 4094107685)) (node (lf 114912858317001) (lf 936826793187459084) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 9002812838871671652388) (lf 16846315699) (lf 16846315699))) (node (node (lf 1581217) (lf 1008918479804039244) (lf 1581217) (lf 1581217)) (node (lf 9224227823600260169882) (lf 122604673794056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 127550328635404) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 9002803834970951778346) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128104447402121) (lf 9371864810638310735902) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 950373882396278832) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 87970862825492) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 1153022671622438962) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1071957873766400056) (lf 1597575)) (node (lf 10994736873683535806474) (lf 7822239234749645635624) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670170696942895236) (lf 17181597756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 7010564470111323176980) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176731336846) (lf 7527136373262611120182) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130305886871749) (lf 7674611221371986198536) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452495) (lf 140750240350270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12416360585) (lf 1144014371850010678) (lf 12416360585) (lf 12416360585)) (node (lf 101717107957911) (lf 8855365002464456196160) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 828752495148040204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 8707718976887310499876) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026913085091496068) (lf 6862945487022662680606) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200686117051) (lf 1004417075643023374) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589668560) (lf 828750301896310798) (lf 140752589668560) (lf 140752589668560)) (node (lf 17248821441) (lf 1153029268155433002) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 1062953972912341052) (lf 4630683653)) (node (lf 24741897609229) (lf 8265060171711282511912) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 828737101985054728) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 9002866873271107174420) (lf 16846266603) (lf 16846266603))) (node (node (lf 3288457225) (lf 864780749256523806) (lf 3288457225) (lf 3288457225)) (node (lf 12953460905) (lf 8265069186607118663734) (lf 12953460905) (lf 12953460905)) (node (lf 114912858267791) (lf 7674674271766769500168) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225344864161882050265136) (lf 7674593222366639472676) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671579275) (lf 1144016570873266234) (lf 10671579275) (lf 10671579275)) (node (lf 1405158271937331240) (lf 9371900862525073948744) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1728711) (lf 855777391849848844) (lf 1728711) (lf 1728711)) (node (lf 140753999134904) (lf 6789194543922755797030) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 26940786663461) (lf 7379517371482252951582) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325151) (lf 1004399484933111844) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 765690006005432334) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1153022671488221232) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 140753058463804) (lf 13355786375)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 738678308946083848) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 828753601639153702) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 878304193193394216) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 7600959380553625829434) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223439) (lf 8781587002582412951560) (lf 6510223439) (lf 6510223439)) (node (lf 132507057660081) (lf 792723698397610020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615255) (lf 1144019866924638272) (lf 88521357615255) (lf 88521357615255)) (node (lf 94902964506261946789871642) (lf 9371954909019137376334) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 1071953475719790604) (lf 1007691) (lf 1007691)) (node (lf 17249034477) (lf 8560145025396877279270) (lf 17249034477) (lf 17249034477))) (node (node (lf 31339370061833) (lf 7822284265248361283614) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744801) (lf 116009885728810) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564517) (lf 1098956382189092878) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 9002947953457562779696) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812293645844612) (lf 3309929) (lf 8781587035567761784900) (lf 900812293645844612)) (node (lf 12819243151) (lf 7822347323339725979692) (lf 12819243151) (lf 12819243151)) (node (lf 15772278987) (lf 7674584199774221926408) (lf 15772278987) (lf 15772278987)) (node (lf 13503584177088541573222) (lf 855781796473192498) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302679) (lf 1144021519279570988) (lf 1302679) (lf 1302679)) (node (lf 7852204069) (lf 8855446063959214129210) (lf 7852204069) (lf 7852204069)) (node (lf 132506252353743) (lf 738671705165299724) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852564565) (lf 7674674287159932289060) (lf 7852564565) (lf 7852564565))) (node (node (lf 303139) (lf 1008919577168183374) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 116009482878988) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 17180360716) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 1153019372550635562) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101716168319113) (lf 9371900839435329765406) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 1098994319367241776) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 6567779561946705330196) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 1044932977064640562) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 7674701316454277955634) (lf 90119)) (node (lf 128104984289417) (lf 6862963506918730334248) (lf 128104984289417) (lf 128104984289417)) (node (lf 125907840344261) (lf 1004407182856798264) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 9002749779680795328532) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3309933) (lf 9003074071839315427408) (lf 10403045515)) (node (lf 16040419495) (lf 9371900847131911159852) (lf 16040419495) (lf 16040419495)) (node (lf 42336231399437) (lf 6272640657369000624136) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 1071957877122252856) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 900827140072210486) (lf 10671546503) (lf 10671546503)) (node (lf 7852040213) (lf 7822320312737077985344) (lf 7852040213) (lf 7852040213)) (node (lf 1080987069898670280) (lf 90170691190796) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007253) (lf 1153022670682914852) (lf 2007253) (lf 2007253))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 69823350956091) (lf 122607358050316) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 140750642249740) (lf 1843423) (lf 1843423)) (node (lf 2105599) (lf 936842186350624810) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153025970560024632) (lf 1597587)) (node (lf 15772000427) (lf 7600896320263237877800) (lf 15772000427) (lf 15772000427)) (node (lf 5302181895) (lf 950373883738456132) (lf 5302181895) (lf 5302181895)) (node (lf 128108474212521) (lf 7010591491709087449108) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480971) (lf 3441023) (lf 10671480971) (lf 10671480971)) (node (lf 4362477613) (lf 9371810780636921724982) (lf 4362477613) (lf 4362477613)) (node (lf 129756131049668) (lf 7010555456314998652936) (lf 129756131049668) (lf 129756131049668)) (node (lf 1974385) (lf 1098992669026058320) (lf 1974385) (lf 1974385))) (node (node (lf 101165808402568) (lf 918836589504331834) (lf 101165808402568) (lf 101165808402568)) (node (lf 7010591510958326464662) (lf 8855446067257749012544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729171) (lf 1044925280483049484) (lf 729171) (lf 729171)) (node (lf 17249001717) (lf 8560226089090658467876) (lf 17249001717) (lf 17249001717))) (node (node (lf 10847144904496058220550) (lf 6715389548831227346974) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114341567) (lf 950357387842568212) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 1071944681774759950) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1153049059365027882) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 1062957271447273532) (lf 11074183301)) (node (lf 33538393350181) (lf 6863008545114027376684) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 1062924286097981448) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 765702107344224292) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219405) (lf 954870333990141982) (lf 5436219405) (lf 5436219405)) (node (lf 1080969475564863656) (lf 9371900852629469298742) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125265038) (lf 1044909887320457224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 6567806592340562624548) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10738679956) (lf 918841539252813888) (lf 10738679956) (lf 10738679956)) (node (lf 1515703) (lf 8265069198701746569292) (lf 1515703) (lf 1515703)) (node (lf 1826967) (lf 1071950177184858124) (lf 1826967) (lf 1826967)) (node (lf 8523833403) (lf 6789203551122010554406) (lf 8523833403) (lf 8523833403))) (node (node (lf 26940786663433) (lf 9371765731446508404766) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356228145) (lf 950373881590972452) (lf 35738356228145) (lf 35738356228145)) (node (lf 1597603) (lf 7674638246268285353998) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 1062946276330930224) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 140753863868476) (lf 7305658333200028598407)) (node (lf 1062946280693907620) (lf 7600923344060025405484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044949476249747652) (lf 936836692550746120) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177901) (lf 93469226270762) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220755) (lf 837764099630121004) (lf 1220755) (lf 1220755)) (node (lf 7852204083) (lf 7822338323837052616762) (lf 7852204083) (lf 7852204083)) (node (lf 62128917192781) (lf 1153049057083326472) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107210014896) (lf 1153018272636338212) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8191210140627843072142) (lf 954873083104755784) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 102816351084699) (lf 1004392885984198664) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 101159096745996) (lf 2056415) (lf 2056415)) (node (lf 17181917420) (lf 8781695105466144456742) (lf 17181917420) (lf 17181917420))) (node (node (lf 97318121824421) (lf 7822320294045380313118) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194036617376) (lf 1004403883784994864) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638241445) (lf 8560226076996030562318) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 8781713125362212110384) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 8781587025672157134898) (lf 1138821)) (node (lf 8560081976655523119240) (lf 7822194198753371848744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907571875973) (lf 140752455139384) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040712) (lf 6567833605142233874452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3375473) (lf 1153051262549065832) (lf 13624500363)) (node (lf 12819161231) (lf 7084387493895012302902) (lf 12819161231) (lf 12819161231)) (node (lf 51132458639373) (lf 7010510420318724866056) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 107762877497404) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659209) (lf 927848737836482614) (lf 10134659209) (lf 10134659209)) (node (lf 34638441930791) (lf 7600977398250670227520) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 104464342564876) (lf 1728707) (lf 1728707)) (node (lf 8523800691) (lf 1044925280483246116) (lf 8523800691) (lf 8523800691))) (node (node (lf 3020234789) (lf 1080987066810892384) (lf 3020234789) (lf 3020234789)) (node (lf 34638576148511) (lf 129757338238988) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1098992666072973324) (lf 1843297) (lf 1843297)) (node (lf 17249067249) (lf 1098971775351881770) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8707800052675719594040) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 9371783751342576058408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 140752455336016) (lf 15503843527) (lf 15503843527)) (node (lf 15638012073) (lf 855765297222090772) (lf 15638012073) (lf 15638012073))) (node (node (lf 113810124955783) (lf 878294296917508126) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446953) (lf 8855337975369133785142) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465414) (lf 8707655911099364409352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 140753461575790) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080595979) (lf 954865386523361338) (lf 2080595979) (lf 2080595979)) (node (lf 9076653869361651826838) (lf 7822338331533634011208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974931) (lf 140748494503948) (lf 974931) (lf 974931)) (node (lf 17249001657) (lf 8781695104366632828964) (lf 17249001657) (lf 17249001657))) (node (node (lf 15503532199) (lf 7527046288075924013086) (lf 15503532199) (lf 15503532199)) (node (lf 140200551866551) (lf 14161281084) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 7010501416418004992014) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 7674647272159237783600) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1044949469739221052) (lf 1105927)) (node (lf 59927477755949) (lf 8264961094718503436332) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877768) (lf 639585917903945736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429734148749317144620) (lf 90170691387428) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1225023082331226120) (lf 1080971123556745246) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7718002739) (lf 7379562422871689527354) (lf 7718002739) (lf 7718002739)) (node (lf 53331750412365) (lf 140746615652360) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363537) (lf 7674611236765148987428) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1310868) (lf 954870336271843392) (lf 1310868) (lf 1310868)) (node (lf 1515689) (lf 9371900864724097204300) (lf 1515689) (lf 1515689)) (node (lf 1108007568218308758) (lf 828759092217905164) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056379) (lf 882796790993616934) (lf 2056379) (lf 2056379))) (node (node (lf 57727112241161) (lf 7822257243650597011486) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 1004399485067329574) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 828740400788733966) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 7674701315354766327856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11342520455) (lf 3195235) (lf 8781587032269226901566) (lf 11342520455)) (node (lf 11879669927) (lf 9371810775139363586092) (lf 11879669927) (lf 11879669927)) (node (lf 1044949476249731208) (lf 6272631650169745866760) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307497500845) (lf 96767761154096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1745045) (lf 918828887084204067) (lf 1745045) (lf 1745045)) (node (lf 3422855189) (lf 7822347331036307374138) (lf 3422855189) (lf 3422855189)) (node (lf 6510223433) (lf 792711602964119564) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 7674647265562168016932) (lf 1990771) (lf 1990771))) (node (node (lf 15100813471) (lf 1144024267454660680) (lf 15100813471) (lf 15100813471)) (node (lf 1126004372998078618) (lf 1004399483054063624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 104457765879820) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 7231916403891613597738) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101716705222823) (lf 7822338308443889827870) (lf 101716705222823) (lf 101716705222823)) (node (lf 9445602264933327044768) (lf 950367285326413872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443547845) (lf 738678309751390228) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 8560118010396182773810) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 936849882932019256) (lf 1138823)) (node (lf 1400875) (lf 6863008542915004121128) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 129756532932668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145191) (lf 8560081965106489327636) (lf 16175145191) (lf 16175145191))) (node (node (lf 3020005381) (lf 3252619) (lf 3020005381) (lf 3020005381)) (node (lf 855780697633505422) (lf 8855274924974350483510) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947084) (lf 1153012773199069192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485263) (lf 17181179964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12416376969) (lf 1008913531129298998) (lf 12416376969) (lf 12416376969)) (node (lf 93696104730989123407757334) (lf 9371864829330008408128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 765702099425329164) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089207) (lf 140748494700580) (lf 2089207) (lf 2089207))) (node (node (lf 774711505958748292) (lf 1144046257687216240) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691405495) (lf 950352989393338382) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457348688) (lf 747685508603494414) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2105537) (lf 8707718980185845383210) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 882809985133166652) (lf 2483134469)) (node (lf 26941055131661) (lf 7527172394363048755240) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 87970057125896) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 1062930883168141332) (lf 8255299691) (lf 8255299691))) (node (node (lf 1006739465) (lf 878301993499017246) (lf 1006739465) (lf 1006739465)) (node (lf 11879686313) (lf 8855355989767643299894) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644899552838074382) (lf 9002812823478508863496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 6789149506826970382372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269899) (lf 1080966176089964602) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 8265069196502723313736) (lf 3825655849) (lf 3825655849)) (node (lf 581655) (lf 801734195516096524) (lf 581655) (lf 581655)) (node (lf 16443580601) (lf 1153055656032239652) (lf 16443580601) (lf 16443580601))) (node (node (lf 15503515783) (lf 9371720695450234617886) (lf 15503515783) (lf 15503515783)) (node (lf 12819292319) (lf 1004393987374891044) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 747675607495917582) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 7674674293757002055728) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 1062977062656868412) (lf 2617434119)) (node (lf 59926403915789) (lf 7379535393577343860780) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 6493920521460625080328) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 1098968479770247204) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 819747502097350696) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 8265006138411358617658) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434569) (lf 7674728314962298044424) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856689) (lf 1153014974101405732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 33539064487979) (lf 8855392031758801862734) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 936845484885409804) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 1098969576328626214) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338833158153) (lf 7379562407478526738462) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389105) (lf 1004399485335765034) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 936826793187835918) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8560226095687728234544) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490004101) (lf 3178857) (lf 1153052359242137662) (lf 13490004101)) (node (lf 12819243175) (lf 7822338316140471222316) (lf 12819243175) (lf 12819243175)) (node (lf 13893214411) (lf 738665109706276872) (lf 13893214411) (lf 13893214411)) (node (lf 62129856929871) (lf 140749300826160) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2080563219) (lf 1008913530458210348) (lf 2080563219) (lf 2080563219)) (node (lf 4094107669) (lf 8265096210403906191418) (lf 4094107669) (lf 4094107669)) (node (lf 123709085573325) (lf 1062927584632881164) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 1153019372147982372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843361) (lf 1080976073842098252) (lf 1843361) (lf 1843361)) (node (lf 4362575931) (lf 950373879711924232) (lf 4362575931) (lf 4362575931)) (node (lf 1126021966727823514) (lf 129749620326412) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 115457101795695841518534718) (lf 1153018273038991402) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716705222821) (lf 8265069173412979130398) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 1004417077924724784) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1098966279941685268) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 855781789896507442) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1098979471933276216) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 8264961092519480180776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172895966150788) (lf 17180647484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608430249) (lf 7674647256766074994708) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 7600923349557583544374) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 8560054936911655288840) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 936856485370658884) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458889) (lf 1144021519950659638) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669491) (lf 9371873836529263165504) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 90163980304396) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 9002866882067200196644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026915284114751620) (lf 7084306415907579953182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 140752454795278) (lf 12953575607) (lf 12953575607)) (node (lf 123709957996704) (lf 87970460172302) (lf 123709957996704) (lf 123709957996704)) (node (lf 17248952545) (lf 8560226092389193351210) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 1098982770468175932) (lf 4630814725)) (node (lf 59926403964965) (lf 8265069178910537269288) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 74770817318920) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1153025968144105492) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435940873) (lf 878307491057238046) (lf 5435940873) (lf 5435940873)) (node (lf 16174686377) (lf 8855364996966898057270) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 8560117987306438590472) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 8560036937906308562980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 1144016568389754938) (lf 12550660251) (lf 12550660251)) (node (lf 12953526455) (lf 8855446071655795523656) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 882798990016725004) (lf 2023635) (lf 2023635)) (node (lf 135256306679992) (lf 792724797909237798) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 31338833174565) (lf 7527091324072197799966) (lf 31338833174565) (lf 31338833174565)) (node (lf 9371810785588751548574) (lf 950357388916310052) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925315) (lf 7674611224670521081870) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 855780690384879664) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1071986461069115452) (lf 10134610055)) (node (lf 130304007577771) (lf 8855274919476792344620) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 747685508200841224) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 936839992696242214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 7822320309438543102010) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965263) (lf 9002947931467330224136) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314385) (lf 7674638258362913259556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014166282391) (lf 1144021520621748288) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 9372026966613175435342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 1098975073886666764) (lf 614427) (lf 614427)) (node (lf 16846332141) (lf 7674728331454972461094) (lf 16846332141) (lf 16846332141))) (node (node (lf 57728186064937) (lf 8265006123018195828766) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115288670369) (lf 122606955495466) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 140747018305550) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 1153035865627951152) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3342697) (lf 8707908152260916215888) (lf 1138699)) (node (lf 16040583345) (lf 8265069181109560524844) (lf 16040583345) (lf 16040583345)) (node (lf 13893197963) (lf 8560027915313891016712) (lf 13893197963) (lf 13893197963)) (node (lf 13503521126143666995278) (lf 1098976176351641650) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1237127) (lf 837769597188259894) (lf 1237127) (lf 1237127)) (node (lf 7852204053) (lf 9371954898024021098554) (lf 7852204053) (lf 7852204053)) (node (lf 132505178579145) (lf 765693303332175884) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007283) (lf 8560118002699601379364) (lf 2007283) (lf 2007283))) (node (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 1423172670715281452) (lf 122606552645644) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 794719) (lf 936853181466918924) (lf 794719) (lf 794719)) (node (lf 9445881521099733975230) (lf 828755793951522858) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160357) (lf 8855446048566051340318) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 140752455073840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 6789140490831622602772) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 1062947375842558002) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 8707718984583891894322) (lf 548871)) (node (lf 128105521160329) (lf 7084324435803647606824) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713432342661) (lf 950373882933149752) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1153011674492731412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3342701) (lf 1153052360450097232) (lf 11476787339)) (node (lf 12819193999) (lf 8855446056262632734764) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162629) (lf 6494001586253917896712) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 1098979474886524984) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282224791) (lf 918834390481076278) (lf 12282224791) (lf 12282224791)) (node (lf 11363464596172407341076) (lf 8265042170506912530496) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1080987069898653896) (lf 93469226123276) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443547861) (lf 855774093315112996) (lf 16443547861) (lf 16443547861))) (node (node (lf 1400995) (lf 1080980469741125716) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 14160461836) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 1044949469739221004) (lf 1827023) (lf 1827023)) (node (lf 17249067249) (lf 1044928579018129450) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7674728341350577111096) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 7822257249148155150376) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 1004417079266902084) (lf 13893181639) (lf 13893181639)) (node (lf 16175145161) (lf 7674674278363839266836) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 62126769446957) (lf 7600959378354602573878) (lf 62126769446957) (lf 62126769446957)) (node (lf 129756332400836) (lf 7231916385199915925512) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856946281) (lf 140751448309840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101165808386184) (lf 918841538850160698) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653869361651925158) (lf 9371954901322555981888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 1062939679260966924) (lf 729159) (lf 729159)) (node (lf 16577896681) (lf 8707800041680603316260) (lf 16577896681) (lf 16577896681))) (node (node (lf 10847144912192639614982) (lf 6862963501421172195358) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200686117023) (lf 116008409333780) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 140748226936846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1153051258388316202) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 1071964470836232252) (lf 13221666949)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 140746615259144) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 792723705108496420) (lf 1941613) (lf 1941613))) (node (node (lf 5436219401) (lf 1008895937332641822) (lf 5436219401) (lf 5436219401)) (node (lf 1466419) (lf 8855446061760190873654) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1062924286098374664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107185) (lf 6789167521225479897124) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10738679956) (lf 927847087293972544) (lf 10738679956) (lf 10738679956)) (node (lf 12953526441) (lf 8855365009061525962828) (lf 12953526441) (lf 12953526441)) (node (lf 2023623) (lf 1098971775351734284) (lf 2023623) (lf 2023623)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211))) (node (node (lf 57727649128487) (lf 7084387480700872769566) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738222010417) (lf 1004417077119418404) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 1153018271159943182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 1071953475719888944) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3490145) (lf 7674728344649111994430) (lf 1122313)) (node (lf 129754184655018) (lf 7822284272944942678060) (lf 129754184655018) (lf 129754184655018)) (node (lf 936859236700815496) (lf 1044923083607834632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057627309) (lf 936842191719497770) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295408787) (lf 878304193461829676) (lf 14295408787) (lf 14295408787)) (node (lf 4094058533) (lf 8265060181606887161914) (lf 4094058533) (lf 4094058533)) (node (lf 6510223437) (lf 87970459795468) (lf 6510223437) (lf 6510223437)) (node (lf 8892402629997261095088) (lf 6789203550022498926628) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8191210140077751713934) (lf 1008916278633300040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 1004393985495842824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 882806686598234124) (lf 1826971) (lf 1826971)) (node (lf 16779215084) (lf 1153049059096592422) (lf 16779215084) (lf 16779215084))) (node (node (lf 101716168335525) (lf 8265042151815214858270) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231119024) (lf 116010288382000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 8707800029585975410702) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 1153051258790969392) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1153055656971763762) (lf 1204357)) (node (lf 8560118005452542083208) (lf 8264916056523206393896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377247941) (lf 122608297689148) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040680) (lf 6789194534027151147028) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 909820593553129611) (lf 3457393) (lf 1153052362060709992) (lf 909820593553129611)) (node (lf 16040583335) (lf 7600896327959819272246) (lf 16040583335) (lf 16040583335)) (node (lf 59928551661581) (lf 7674593206973476683784) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 114359947362364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416376981) (lf 954863187500105782) (lf 12416376981) (lf 12416376981)) (node (lf 34638441930775) (lf 7822338327135587500096) (lf 34638441930775) (lf 34638441930775)) (node (lf 1990867) (lf 114359947362316) (lf 1990867) (lf 1990867)) (node (lf 8523800679) (lf 1062939679261163556) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 1080987068958376032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 17181696012) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 140751447654412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067201) (lf 140748897353770) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 1153035866164822072) (lf 2483101701)) (node (lf 1417261) (lf 7822284270745919422504) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 140753462091886) (lf 13893165191) (lf 13893165191)) (node (lf 8855486620552901755048) (lf 882786895388966932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892706439) (lf 774708756708950046) (lf 13892706439) (lf 13892706439)) (node (lf 7583703081) (lf 9371846809433940754486) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 1153018270757289992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 6272640672762163413028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959676955) (lf 954870335869190202) (lf 3959676955) (lf 3959676955)) (node (lf 9076653868811560468630) (lf 8265060189303468556360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 91263491948556) (lf 679959) (lf 679959)) (node (lf 16577798329) (lf 1153049058962374692) (lf 16577798329) (lf 16577798329))) (node (node (lf 127005875314855) (lf 7822194193255813709854) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325087) (lf 122609506451536) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 7674584203072756809742) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1153019372953288752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1062963868517138492) (lf 1006706695)) (node (lf 59926672416781) (lf 8855256905078282829868) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 7010402333927667777544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016382146554406048989228) (lf 936838893184614436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023082331209736) (lf 1144021518340046878) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 102816619585683) (lf 7527136375461634375738) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434573) (lf 7674701293364533772296) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 8560054952304818077732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 8855446073854818779212) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 96761050169356) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 1044926379994873894) (lf 17114816755) (lf 17114816755))) (node (node (lf 31339370061861) (lf 8264979101420431556638) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187619047702576) (lf 1004403883113906214) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 7010591488410552565774) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 1153025970023153712) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004103) (lf 3228003) (lf 9002947961154144174142) (lf 13490004103)) (node (lf 12819243179) (lf 7527172396562072010796) (lf 12819243179) (lf 12819243179)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 855780696961564720) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 918828892922937388) (lf 14295408773) (lf 14295408773)) (node (lf 7852154917) (lf 8265069188806141919290) (lf 7852154917) (lf 7852154917)) (node (lf 7583965257) (lf 78069352218636) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 8560090981101837107236) (lf 16443662515) (lf 16443662515))) (node (node (lf 12953329823) (lf 927853686511222860) (lf 12953329823) (lf 12953329823)) (node (lf 1126004372998013082) (lf 1004403881100640264) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 107756703416332) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 7674638261661448142890) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104984289447) (lf 8265060166213724373022) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027619828400288) (lf 1004410480854859824) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16443547813) (lf 801728704534691860) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 8781478939281100046386) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044936275599523896) (lf 1204359)) (node (lf 10994520700901422022666) (lf 7084369471799921393704) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7822338331541218279556) (lf 129757338239036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404841) (lf 6789203541226405904404) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167489029) (lf 3449251) (lf 5167489029) (lf 5167489029)) (node (lf 1071961176731369638) (lf 9371783759039157452854) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912724082885) (lf 6494019600652427411464) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718443) (lf 936853186835775550) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805747849) (lf 1080963977066709046) (lf 10805747849) (lf 10805747849)) (node (lf 105015777091763) (lf 7822347334334842257472) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 792723697592205324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 7674701308757696561188) (lf 2023655) (lf 2023655))) (node (node (lf 1026915284316102818) (lf 6346436652957855711262) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575611) (lf 116008006680590) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457315920) (lf 792721504877281294) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17248952545) (lf 1153025969620500522) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 936853181466918972) (lf 4630618117)) (node (lf 59926672416811) (lf 7822320299542938452008) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453701) (lf 765686706262343688) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 1098959680723976212) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288457229) (lf 837759151492251678) (lf 3288457229) (lf 3288457229)) (node (lf 12953460909) (lf 9371864823832450269238) (lf 12953460909) (lf 12953460909)) (node (lf 114912858300615) (lf 1153019370268934152) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722499121) (lf 747687702123823140) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1532059) (lf 1080971125435793466) (lf 1532059) (lf 1532059)) (node (lf 35737953558569) (lf 8855365006862502707272) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 828755793682972684) (lf 974871) (lf 974871)) (node (lf 17248886969) (lf 765703200144965670) (lf 17248886969) (lf 17248886969))) (node (node (lf 8486322021408760414342) (lf 6863008537417445982238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 950352990869733412) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 7010510423617259749390) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 8560118009296671146032) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 1071984262045827132) (lf 9597689991)) (node (lf 59927477723149) (lf 7527109346167288709164) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 666607515668217864) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057873069) (lf 140748495519780) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 878301994170105896) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322978) (lf 8855301948771138011194) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436465225) (lf 8560226073697495678984) (lf 5436465225) (lf 5436465225)) (node (lf 141303419347153) (lf 6567833613938326896676) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777367054) (lf 1144019866924613667) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 67624059232299) (lf 9371900865823608832078) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007709) (lf 1044931877552914444) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 140748628918310) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728185999397) (lf 7527136360068471586846) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744825) (lf 950357389318963242) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1044913185855340558) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 8707800048277673082928) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261111941) (lf 3211625) (lf 8560226106682844512324) (lf 110512261111941)) (node (lf 11879637135) (lf 8855355984270085161004) (lf 11879637135) (lf 11879637135)) (node (lf 15772262603) (lf 7010501413119470108680) (lf 15772262603) (lf 15772262603)) (node (lf 62129856897103) (lf 828760198708920370) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3691241495) (lf 1080971124496269356) (lf 3691241495) (lf 3691241495)) (node (lf 7852236857) (lf 8855392020763685584954) (lf 7852236857) (lf 7852236857)) (node (lf 132505178595533) (lf 1071934784021839884) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007157) (lf 828752495416639524) (lf 2007157) (lf 2007157))) (node (node (lf 15101075617) (lf 954876381639639118) (lf 15101075617) (lf 15101075617)) (node (lf 35738222026797) (lf 1004417075240370184) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321749) (lf 130849266171916) (lf 6510321749) (lf 6510321749)) (node (lf 140204578824383) (lf 801734196187250730) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318121808009) (lf 8265096195010743402526) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 1044951123838697520) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 6272631656766815633428) (lf 7449927719) (lf 7449927719)) (node (lf 3391789) (lf 882803388063383602) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 140749836877880) (lf 1335435)) (node (lf 10994736881380117200906) (lf 8855256902879259574312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 17181696060) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 9002812830075578630164) (lf 16175145189) (lf 16175145189))) (node (node (lf 2080497671) (lf 3359103) (lf 2080497671) (lf 2080497671)) (node (lf 1450033) (lf 7822284278442500816950) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 1153014972222357512) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 1044949473497514064) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970997764232) (lf 864793393975787578) (lf 87970997764232) (lf 87970997764232)) (node (lf 101717107859607) (lf 8265096213702441074752) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154714497220) (lf 855774093314916364) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114783975) (lf 1153025969217847332) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 8264898036627138740254) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 950349691261059092) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668512) (lf 882793497424855054) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952513) (lf 8707800044979138199594) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 140750239547452) (lf 10000343173)) (node (lf 33538124898317) (lf 8855446054063609479208) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120437257) (lf 855758700151930888) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1153035863748902932) (lf 15906726059) (lf 15906726059))) (node (node (lf 5436219407) (lf 900827138461597726) (lf 5436219407) (lf 5436219407)) (node (lf 16174817457) (lf 9371873831031705026614) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297862) (lf 855758700152324104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488242360368) (lf 8781397866791225835556) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 1144021520219095098) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 9371954905720602493000) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 936842186350477324) (lf 1728663) (lf 1728663)) (node (lf 140753999036600) (lf 7674638259462424887334) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 22542605918217) (lf 7822239229252087496734) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 1004403882979688484) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 6789194530728616263694) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 882802288551755824) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1099008059235991612) (lf 13355835527)) (node (lf 130303739125925) (lf 9371783753541599313964) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 792721504474628104) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177957) (lf 1044926383753330726) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 900827139132686376) (lf 1220629) (lf 1220629)) (node (lf 4094107699) (lf 8265042167208377647162) (lf 4094107699) (lf 4094107699)) (node (lf 53331750395977) (lf 1153035862943596552) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 8560081973902582349860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191075032088930599054) (lf 918844288233209928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550665754) (lf 9371954912317672259668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 140749299908620) (lf 1007643) (lf 1007643)) (node (lf 17248985325) (lf 8560226090190170095654) (lf 17248985325) (lf 17248985325))) (node (node (lf 57727649128457) (lf 8855301933377975222302) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 1098994318964588586) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 7674701296663068655630) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 8707908134668730171440) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 16040468623) (lf 9371873825534146887724) (lf 16040468623) (lf 16040468623)) (node (lf 15772246155) (lf 8781388844198808289288) (lf 15772246155) (lf 15772246155)) (node (lf 13503584177088541573198) (lf 140749435043890) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1499287) (lf 878304194132918326) (lf 1499287) (lf 1499287)) (node (lf 4093943829) (lf 9372026955618059157562) (lf 4093943829) (lf 4093943829)) (node (lf 132506252353737) (lf 792714901499052044) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))) (node (node (lf 352291) (lf 1080977173353726030) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 116009885581324) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1062953972912341004) (lf 778319) (lf 778319)) (node (lf 9445881521099197104318) (lf 1153022671085568042) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104447385737) (lf 9371954882630858309662) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 116010422599730) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 738671706776043540) (lf 15638257831) (lf 15638257831)) (node (lf 3326257) (lf 1071954575231516722) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 1153025970157371442) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 7379472340983537303592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377215173) (lf 1004417078461595704) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 6494019607249497178132) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3162479) (lf 1153055658985029712) (lf 13624270987)) (node (lf 16040583339) (lf 9371954890327439704108) (lf 16040583339) (lf 16040583339)) (node (lf 44535388872717) (lf 6789149491433807593480) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 140749837697080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 8855337980866691924032) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 96767761055756) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 882795691481989156) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 14965768204) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 1062963868517138444) (lf 2089183) (lf 2089183)) (node (lf 17249067233) (lf 1062942977796046890) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8707746009480191049784) (lf 1089541)) (node (lf 12550758539) (lf 8264979106917989695528) (lf 12550758539) (lf 12550758539)) (node (lf 15503794375) (lf 1099000918584492112) (lf 15503794375) (lf 15503794375)) (node (lf 16175145129) (lf 9002839851673342902292) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 7583703085) (lf 7822320307239519846454) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 7674638242969750470664) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 140753058922600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 9372026958916594040896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 1071946878649925644) (lf 974937) (lf 974937)) (node (lf 16577896633) (lf 1153035864822644772) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282306727) (lf 7084324430306089467934) (lf 12282306727) (lf 12282306727)) (node (lf 12819325111) (lf 122606553661476) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 6272631653468280750094) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 6789203556619568693296) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 1098986069003108412) (lf 13221798021)) (node (lf 59926672416805) (lf 7600878308063751618604) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 720654014831771656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 801730904363253796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023080049508360) (lf 1008913529518686238) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3959873587) (lf 9371954895824997842998) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1071931485487333384) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 765702100633337892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1310874) (lf 927848738507571264) (lf 1310874) (lf 1310874)) (node (lf 12953526441) (lf 8265096220299510841420) (lf 12953526441) (lf 12953526441)) (node (lf 1630359) (lf 140748897206284) (lf 1630359) (lf 1630359)) (node (lf 2056435) (lf 8560118003799113007142) (lf 2056435) (lf 2056435))) (node (node (lf 31338833174537) (lf 7379535385880762466334) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 1044957720103157796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 801718803024461838) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 1098975073886765104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899282953) (lf 3514795) (lf 8560226103384309628990) (lf 4899282953)) (node (lf 129753983303844) (lf 8265006130714777223212) (lf 129753983303844) (lf 129753983303844)) (node (lf 1044945627757707400) (lf 140748226887688) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 1062942981286101034) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295408787) (lf 864785697394393132) (lf 14295408787) (lf 14295408787)) (node (lf 4094058517) (lf 8855355991966666555450) (lf 4094058517) (lf 4094058517)) (node (lf 7583965261) (lf 738668406630367244) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 801730897652367396) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1319071) (lf 1008916280780783688) (lf 1319071) (lf 1319071)) (node (lf 855786745484361882) (lf 950352988990685192) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 936849882931986444) (lf 1728715) (lf 1728715)) (node (lf 17181868268) (lf 6567833617236861780010) (lf 17181868268) (lf 17181868268))) (node (node (lf 92919941079177) (lf 8855337962174994251806) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231119008) (lf 122607358148656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 8781587005880947834894) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 1153052358302613552) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 855785088431390776) (lf 1335429)) (node (lf 8560118009301034123400) (lf 8855211866882985787432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747289221) (lf 116012436029500) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807456308923179341512744) (lf 792714902304587796) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020005387) (lf 3482023) (lf 1153052362329145452) (lf 3020005387)) (node (lf 16040386703) (lf 7822257256844736544822) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114947140) (lf 8560036922513145774088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 129753110380604) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805764233) (lf 954870335600754742) (lf 10805764233) (lf 10805764233)) (node (lf 34638307680295) (lf 8265060184905422045248) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 129753110380556) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 1071946878650122276) (lf 8523800631) (lf 8523800631))) (node (node (lf 95119098552453) (lf 1144037461594194016) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705567) (lf 87970460360718) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 140753058463756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2105585) (lf 7674701312056231444522) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 9003074058645175894072) (lf 4630585349)) (node (lf 26941055131685) (lf 8265006128515753967656) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503777927) (lf 639585914816921608) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 936830091722719252) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892837519) (lf 878296495940796446) (lf 13892837519) (lf 13892837519)) (node (lf 7583834161) (lf 7822338321638029361206) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465358) (lf 801715504489578504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 6494001601647080685604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302683) (lf 1008908582051905594) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 8855355999663247949896) (lf 1515577) (lf 1515577)) (node (lf 778263) (lf 936839987327189004) (lf 778263) (lf 778263)) (node (lf 17248985321) (lf 9003074047650059616292) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282290311) (lf 8264916051025648255006) (lf 12282290311) (lf 12282290311)) (node (lf 17114325179) (lf 127558315409512) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 8707601871202370748430) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 828759092486406192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 1071971067906097212) (lf 2617319431)) (node (lf 33538124849165) (lf 9371765739143089799212) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 7674485120582419595272) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429720636300764741676) (lf 1044925284241702948) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 7600923351756606799930) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 8560145008904202862600) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347177) (lf 8707628904894762926116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638710399027) (lf 9371954907919625748556) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 855780690384781324) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 1062940778772791334) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786647049) (lf 8855274911780210950174) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047669808) (lf 1044957720237375526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 7674674275065304383502) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 7674728336952530599984) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 1153035866567475262) (lf 110512261111943)) (node (lf 11879669903) (lf 7822320301741961707564) (lf 11879669903) (lf 11879669903)) (node (lf 5302231115) (lf 6567779555349635563528) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 936845490254381104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 927848737165393964) (lf 14295408773) (lf 14295408773)) (node (lf 7852154901) (lf 8855364999165921312826) (lf 7852154901) (lf 7852154901)) (node (lf 7584096337) (lf 855761998686830604) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 8781451909986754379812) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813471) (lf 1008918477656555596) (lf 15100813471) (lf 15100813471)) (node (lf 1126002723126591642) (lf 116007604027400) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 114354578489356) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 8707655929791062081578) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128105521160359) (lf 8855355976573503766558) (lf 128105521160359) (lf 128105521160359)) (node (lf 565315) (lf 936845485086998576) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 828750302298963988) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 9002839868166017318962) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1062950674377441336) (lf 1335431)) (node (lf 10994736881380184383522) (lf 7600878305864728363048) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412634141899923931268) (lf 17180549180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 801722101559345172) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167751181) (lf 3187075) (lf 5167751181) (lf 5167751181)) (node (lf 1071953479747289230) (lf 7379562420672666271798) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323595) (lf 765686707470549000) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943823) (lf 1071961175657136190) (lf 16040943823) (lf 16040943823))) (node (node (lf 12416458901) (lf 1080971125167358006) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 8265069192104676802624) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 801730896981164044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023607) (lf 8560145024297365651492) (lf 2023607) (lf 2023607))) (node (node (lf 8412490009117514285188) (lf 6715371534432717832222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405471) (lf 122605076447246) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345375905) (lf 801728704132038670) (lf 141302345375905) (lf 141302345375905)) (node (lf 17248952513) (lf 7674728333653995716650) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 1044939574134423612) (lf 2483200005)) (node (lf 33538124898341) (lf 8265042157312772997160) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259987013) (lf 792708304429219848) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 140747420958740) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940877) (lf 878304192522305566) (lf 5435940877) (lf 5435940877)) (node (lf 16174686381) (lf 7822347328837284118582) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 828737102253850632) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 7010510435711887654948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 1144016568389681187) (lf 10671579283) (lf 10671579283)) (node (lf 4362543145) (lf 9371873840927309676616) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038938879508502) (lf 93462515236876) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140753999134952) (lf 8560054953404329705510) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1384489) (lf 7084369466302363254814) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 950356289404665892) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 7674593210272011567118) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 9002839867066505691184) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 1099005860212703292) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 7822257251347178405932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 7674512142180183867400) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726093) (lf 792724804620124198) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 837761900606865448) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 9371810782835944980538) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192783) (lf 8707800026287440527368) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 6789194542823244169252) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 86441664369572064459407374) (lf 1144019869408149568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 8855446074954330406990) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 1062946276330831884) (lf 761883) (lf 761883)) (node (lf 17249034485) (lf 7674701309857208188966) (lf 17249034485) (lf 17249034485))) (node (node (lf 57727112224777) (lf 7600923336363444011038) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 950360687853895722) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 1062927584633257998) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 8781587024572645507120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490266249) (lf 3228009) (lf 8707800059272789360708) (lf 13490266249)) (node (lf 16040468647) (lf 9371864818334892130348) (lf 16040468647) (lf 16040468647)) (node (lf 13758980235) (lf 7231862342004387381256) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 97867272781874) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237139) (lf 1144008874291871788) (lf 1237139) (lf 1237139)) (node (lf 3825508373) (lf 9371900854828492554298) (lf 3825508373) (lf 3825508373)) (node (lf 132505178595529) (lf 140747017928716) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679253) (lf 7010591500505180471332) (lf 7852679253) (lf 7852679253))) (node (node (lf 15101075617) (lf 954876383787122766) (lf 15101075617) (lf 15101075617)) (node (lf 4094124077) (lf 1044957718224109576) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 134148203708428) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388927) (lf 8707664936990316838954) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104984289445) (lf 8855392005370522796062) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 1044957720908464176) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 6493992585651732906004) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 936846584397135922) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 7674701319752812838968) (lf 1597579)) (node (lf 12550774955) (lf 9371765736944066543656) (lf 12550774955) (lf 12550774955)) (node (lf 5302198343) (lf 936853181668393022) (lf 5302198343) (lf 5302198343)) (node (lf 15638241481) (lf 1153019371074240532) (lf 15638241481) (lf 15638241481))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 35737416605737) (lf 8265006136212335362102) (lf 35737416605737) (lf 35737416605737)) (node (lf 114362968260804) (lf 6789194527430081380360) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114718415) (lf 1062963872007028816) (lf 17114718415) (lf 17114718415))) (node (node (lf 101165808402580) (lf 878307492936286266) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015642841239) (lf 8855392024062220468288) (lf 105015642841239) (lf 105015642841239)) (node (lf 117112082825364) (lf 882795691481792524) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927))) (node (node (lf 10846928731713944436742) (lf 8855193846986918133790) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200686117047) (lf 950352989795991572) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564843680) (lf 936836692953399310) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248821441) (lf 8781587021274110623786) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 936856480001851452) (lf 11074084997)) (node (lf 59927477723179) (lf 9371954888128416448552) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933166948361) (lf 882780298318807048) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846282987) (lf 1153055654958497812) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288440841) (lf 918841536971112478) (lf 3288440841) (lf 3288440841)) (node (lf 106114751766697) (lf 8265096208204882935862) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 882780298319200264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312604388730732592) (lf 1153012775078117412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 900825489529700416) (lf 12550627467) (lf 12550627467)) (node (lf 12416639145) (lf 9372026963314640552008) (lf 12416639145) (lf 12416639145)) (node (lf 1827015) (lf 1044928579017981964) (lf 1827015) (lf 1827015)) (node (lf 140753864818872) (lf 8560081975002093977638) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 57727112241189) (lf 8264961087021922041886) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356260921) (lf 116009483075620) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 792711603769704462) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 936845484885508144) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 140753326932028) (lf 11208417415)) (node (lf 130304007577765) (lf 7379562415175108132908) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 87970057519112) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 1071947981517602854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704425491) (lf 1008913530189774888) (lf 5704425491) (lf 5704425491)) (node (lf 3825623077) (lf 8855337977568157040698) (lf 3825623077) (lf 3825623077)) (node (lf 62127843418185) (lf 8707908112678497615880) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419117745) (lf 8707655926492527198244) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8191210140627843104918) (lf 927851485340483656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550600218) (lf 9372026969911710318676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 97860561813516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140754267570412) (lf 1153035864956862502) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 57728185999369) (lf 9371810767442782191646) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197695649) (lf 140751649718314) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443580645) (lf 1153025967741452302) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 8781695110963702595632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2885787659) (lf 3195245) (lf 1153049061915164752) (lf 2885787659)) (node (lf 12819194023) (lf 8265096202707324796972) (lf 12819194023) (lf 12819194023)) (node (lf 8634004080183119200394) (lf 9002749773083725561864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584177088541540430) (lf 101165807665208) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671546515) (lf 864791194952532022) (lf 10671546515) (lf 10671546515)) (node (lf 7852236837) (lf 7527172407557188288576) (lf 7852236837) (lf 7852236837)) (node (lf 1008921229322191048) (lf 81367887151116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662549) (lf 8781478931584518651940) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 1144027565989544014) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 122606955347980) (lf 35738356244535) (lf 35738356244535)) (node (lf 1040479) (lf 140750239547404) (lf 1040479) (lf 1040479)) (node (lf 9445881518900173848766) (lf 855777391849996330) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716705222793) (lf 9372026940224896368670) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681115943859833552900) (lf 116010825252920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 7010501419716539875348) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 1098976173398392882) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p31836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3540cc85ab043e0b62164c1810bda066400680430592315a1bdc21f221d0b260c08cc105e60b9c65c8cb10dda0d0c16b400586f632c4002886d197100161bd8cb10ff6001412e82c88c971f7c3d1887d0c950b264768ca703f6335466b86b30b92079464685f3036e0b240d090efa1e21f7a164c8ed194e07ec66a8cd70d6617240f28c8d0be606dc1878ccd21de1e8c3ef8285034601446274005a1fe07ec66a81e5191a17cc1bd8cb1036e326489a913105921fb43d387e10346001489b8cd70b92450289bc37b196233041749136a28b120404c47fb86f632c43fd804318ae450e1738cc08ff70dec6588181033617b466d82e919811f8e3fd81a10f571eac3f148eb8302066c2f78cd30bd2335c4768ca71882129424688eb21c9450687986310fe621c62d287ad10e144f611688ed194e0604005819b226731042f4824d19ad1d4e0c082e105c6315c3a98cdaa1f7120424690cf19a521b616e8cc08ea7010c2f6819a86f723b4653818121f6315c02187530336178c2f48cd519ae1acc436837b1027092c660437b836e0ac43fc87a710260dec66050f38c62085a436d0fb18ae06040218753033616ac84885ed19b623b46538cc105ea0f0465c831519991d4e87d8c5701aa010c0db818122663264879913d197207940fd9135191a335418391310be642443f687ef0b7e1bac37687530f4e1eac66d87e110da172c0d190e3000a012c62785a5004a18d409f8cd905220db289ed13d19820bd489b513f8c7218ec2b9513da266326489887eb0f461fdc6608cd7045a06dc4768ca705ea0f1466d82b10d6633543978cdca26323b48988ca6a1e744cc87d8c5701aa060488782d319b60c1c89a90f3197144d689a8c98a26743ec62b80d50302097410f910f05b21bc63788764a1f706dc4768ca701ba43ec64c9101045a09746608cd705e60c0465c8cdb03f63354359913306c233341e082b10ff21e9c409837aa267060488780d90291440688081810336002c006913305b216e4115513381ba0d8c0a450ff988223b46538249198143ee899830721f643fc89dc1810bda1bb40cd800d05ad43ee4768ca7045a43ec65c81fb19aa44ec66b86310b921acc10b87eb0f4621f4858513b998244e6180913799b61d7466e5133836e23b465390fb226632e289ac1b711da329c899c1e503f6323466a85f303421f843d387ed22633104897c07f04660852896c7e1225722643f651298302066a893d0f70f6544961f880470bde105a891c3f1008e17bc20c512182f6068288fc7a30fbe0682888c1810bc6065287bc8970fd523b6476818121ed43d60cd85ed21e923b60c0825f04b2335c6608c41193244444768cd30bde0acc0cc511d87e2106c01284770941446e2148468a23343240a451178c9e43ae04c88830f6f216c3db421b84361fac3d190eaa22b1ed4889c893105123b6620803504be335c24685d307de330412c8c99222201fc318817d045a060415981990b5617b466d864f10fa22043d187ab0fd620a410d83ff069a0d4c2898cb111da315a888c07f0c6205f41168181001a009c023804319a6315c1f785d3091a02643d987b50f461eac3f5882904360ffc1a683530a2632c466d910f8dda0b62886c07f04820262885c181032544260c080470bde065a883c881220b224c3ec51038c86022c11550f7a1ee315c87d8cb903e60654880c5ed21ff336c87ec301198143ee1798cc0a1f317b437682d9001a066a87bc0430326066c0f985ed197243d666d90f385ea3302476c0d505b123ae14e860711da066c2f48cd705121acc3728a748b8f3234303829d038a171c66685f311d623b40068027188243948798c99051233643568a750dce1e5c66083c114c143ce03f90eb0f461f7c3f581a1042a0c1c163834d05a632c2875c7b30131171e0e285f311d623b48758c990b8e066c0238c4121ca334c03f82910b9a336431a86ad04321fac878c7a321df21cc30645c7838a17cc303829d0b8e17a466b86310d66193453a887d0dca1e8c14887df21c6313a876c7ab10da1692875c28521c943a63f5889710f9439e16982d5001a16ac0cd50e5988202d462750e382fa01440d150e18f7e437e44f87c8a1bb31e466082fd18ad436e0c38131026a0b6286cc04f0be6068a419c88f1065435e284854aa1ab07140dc8c7aa1a704bc0ae50bd8b0a42f2868c17b02f205f47564bed88a2152a5f5cbed17d6152a320c6410d411d563aa87530b8904e609b816502720092867c3f10a3617ac20d50cd830217bc0cd46418c8218fc2b950cb88f215cc31f84c4a19304c40998024a18f217c422c89b1095124623784908f5f11ec262452f8aba156c29a85330a5e1db433b88a709561ebc42250c58a6a14bc3b650c38b0a109423984f1097d43063a590bf843e0db285ec425098542ee3a8877ca1731d2c3b250b788e6127285ac343024542ce3b683698fa2219c453436786d215c41b350b18c62192a09bc0ff026e0592857c6570cce1712856c6590cd21712855c13b02bd42a6198837f058e0c42853c545214b01dc233509d82ce4272851c3852135428635586a720a5427e2bd854d0aea164284ec12f02bd426e07a8150a13315dc2728490a12f16f42d490958086066a849c17d06a2085a848c0d505ad347e0bc818c987f347c019802d187d347e68f802918ed) (ReplayFast.packedGroup 6 0x33746208c990096334c246827119b218bc327404b860e0fc45f6822700952fb6660800518f2146c899404b800a31e40bc8045004a012c5f681a50bc217cc66a4cdb800a31e487a8cc1000a31e412887a78f4e0bfc66d8cd4a23f43dc3ea5101830e1bb416b482b90b620aa858c37b0fa91e9e0028c790b9e05e40c690b1037e32322e3c1eb036900de87d800518f205e43d38307062e323401b85c719aa173c2f981bf031a447c3ea45c78b8e336e3998cda806f061c0028c79006e315c06a910f220144ce17f8cda97db001463c817916e62dd420c8bed19aa17cc0df81a0a1ff17cc30850fb9982001463c824f188133761a88217042a168c00181a48bb318c432745a188520092165c07f0131086e1f7851307f90656653800518f206540dc8c8d036e0c5c0c381d119aa17f40da805f00c200545b98b7505ae1bbc2a54195994e17640ca8c99043633020cacca70bb20c5c0c3800518f22dcc5ba828304fe33646668cc1048606543568cd519ba07bc165421b800a31e411785a10faa225c3f5821b0102313c147828b19b23334849c63521251e9e0c3800518f20b5416986ed01aa336c1818c56832b16841e087d7032a0ac210dc00518f2090c0bc82190f4e18d41a8821b19b1176665385d9112e1f5466085a1800a31e40bc824305fe336c2d08cd70baa43d40c645a1830e1bb42d0800518f205e45b98b750bca43e40c690dd0bb6173c8488cd319aa0c6c1f880450a362fb420c50f9800a31e487ac033188117666468ca70fda1fac3ef800518f205e418385d9033e168c2fa800300a2336462790f9043243d287cc00518f208bc87ac28919311fb60c387ed05ae1bb42e38cda8fdb001406a90dc8f4f05e411782148bb3001463c8179060e0c5c64681b90341066e03f800518f233340bc819b042a0d4466045a18632035c16b419b833632343f687a70fc21f540028c79006633340028c7902f2171c66d85d91a3e16840d08307061e32c40c386ed212243722ecc00518f206ec0df8cb90e6633522e3c00521fe31e20cdc7d50426001463c8033030643d466a85fd21f232c42ec8d1f21f6334c0cd8cd7220206dc37686630bba18b423283f32159066e1f7800518f21f540198d1f036e21f44128631033612342e386a307f6336c21985df0c5943ee00290fb04cd44c65f6862ca1f717f40c1800518f243ec880ccdb21ff0bfc66050fd8d8218b22ecc00518f217542ec85db19ae336c66990fb8dda0fc485650f9800a31e41728cc0a1eb1f540028c790066173c68f81d5216232e2878c0610369439e02290cea163060c0028c791982437417282ff1962336c18b86ed212121de4498876a12f04fc09e8024a12b0e541b348ed8fde1eac87147a18f42001a3d2c7a5000d23ae2f888858d5a1832436c8931101204e1f785d70a260ffa3fdc18121291d4e24c85728ca315b425041998302178c0cc45d18bd2106e0c08198859717f40da805f00c21ca42a542c987e2106a146c0610a95086e1468ccc833718c40be82ca832b22643fc41938bda05fe0c08194800b066c00282c919b500160cd8181000a066402190fd18ad00160c9822d033605fc00281810bd217b410d8cdb193233041a982f5196221b465c42cb80fe12343284193833623b46538181032a17a466b88130325066e0bf8005069a06042e8819b19721d4c65881e519b60bec3fd41e5830243e20cdc5d102fe00141a6818103ca17b40cd800d0086443c62b9143196107960fd8cd50ba205fc002818119b607946588cc110da0c0464c888518ad07960fd8cd50b96079464685f30ba206dc0bf800503020b2c16382ef18ae010c0cd85e90bde335c66983ef110a326431881a10b4a1f8444c886a910b425c021817f000a0d340c0822b227a23aa3fdcc57008603540cd85ab05b11e8e0c090e68ba305fc00281810ba232643d18cb10ff632e4660886d869a0d44666831505aa0b4c37680d519b60c0462b47fb8f4632c40bf8005069a060466082f305ea315c66d87e381aa443a3d1c5d1193205fc002835319811946326887d0f461fac10c45d1831e08b40db817f000a23b4653825d19ae330462085d119620b9c43682e9058e315c65c8cdb03ca07ec87d8c8d19aa17cc0d085c90d661f9c32887ad8f5a22122e8c17f000a0dcc0db834d11da329c0c087e301aa315c18082f319b632e437681e503f60b546468cd5060e17423f1c17f000a0dcc0db834d11da329c0c0910f05a6336c18382f5197207940fd8c8d19aa17462f986b30fc60ac21bdc8970fbd05fe0c0817b02fa05fc6468c99196217440f28cb90ff6330417982f518ae336c06a837a8ff705ec64685d103ca32e40bf8cb102fa32640c0910118ae010c87a45d182fa32640c090ff043617a412e819484370b240c987fb19b500164768ca70302001410d822d2266065210dc0050302086c2f481990086330489c8c56843700148728cd30302335c1648cdb21e2064c3fd8c990ba206640138c4100fe123410d45d1800a0b2466d81930ff6326466b85d111da329c2f18cd50d6642c443e87a30fd644c2872c181008e17bc0cc45c78ba21234327419399ae23b46538181221206540c98cd30bc6335462084a50d66123453a90e50b8e0a3c37250f199ae23b4653862f0c62336464c828921c91fee0c08cc105d20c046588c570086)) (q (ReplayFast.packedGroup 6 0x15ca192c6450ec90c8e1918549064942ce85981508fdb0eac3f650ab82a22dd41e7509d96e60f32743d0c902852846096831106ba200c406c89b1019283e28383f90a29200644f8800941b1a545044a0b913e214429b4a098e321c742e24a07858a0c42502c55d228513f62c184fd0b31280e1728e489043208c4104a01914a210e4478842932b16241d890aa90cb219450687911d0d2196743879310c90e76097839c8b1b1544274858c919f0fe424742298e9608a2167d0af0a1a15ca114c3a706d60db4167822890cf17f43164865940a3a1c89a878f141e0abc27788650a9a462a432ce870f1e283c50291791422427489a8a0914021c5c39d88cf132a0e24303857f0b2a219443388910d7e19143b285690e96281c50148cf82ce233a504c8cf140a45e45088387231a45b2503d179142215fc89a8743025a43748b2889f0aea15dc42e8a0b1412165428e84e90802281a467c8cf132a3a1c502917914220e248c68a01213a336406e80eb141615d484f90f110ca219c40f878f141e0b0c15783cf05ea39aa468d0c9028d233e2c4909d119e234407c811f0246434c07180e900aa028c0124e879d0e05c48d751a78e8e1d82743d09d226a28147438a0d0b061ce42ce871702d628048d589949d0f281489a91a7213a45e4508913507063a1c4ca918d23662802743c167213a3a1c84e91350e721c5c1988a00a3671c5c39c43978b120e5a8b9c55109d6163a1cbc39721551f2640b881f113e219c3e4886522e605423e9c8230fa546c673f8e9105f2392a84ed09d0f2642743cf8a0d067a28048bc8a11235e05a44ca8391231946be89a91ad828e46a62b88760a33f0bfc7794805912a20128cec7150e22171284ed09d132a28148d4919d068628028ced17914220e248ce918da2f2284489a919f2286227444f885d231946a6502909d132a0cbc8bc8a11071244d48d291a914060f2c3a1812d102e227c86e51aba2f2284489a91a723131d0c8c48369228546a61b991a78ec21d2c5014bed97da05428d2c74b0ec1468e09a8146a343205c40f889f10ce1f2443281510aae16428cfd179142215fc89a855d2136459c8c6519d8f22283289ec387227a45325b9cb7311394276502917914221624197857f01f20d0c84e8a0106fa1c3c8cd8a030e860dcc8a0519b8b1203e41d6909ca3331a3425e5167a2ce1f228cbc74f0e9a17128cac50d0e9a1bca8b4c78d0e26161c1d19168a3271f448ad83cca3231424290518f880214728c6d09f2317282c8bec50922f9462607a90f8a30f142428e51858e8a1d828c1c86710c94606389917f8b0e1d148b5517d81d614828bdc0d505a5336e30e8cdaa1fb17dc2ee90fca2f344d48bbc74522eb1e0c3b051738a5216428b8c2c7200145be34a869b0b8945ae3478778a2971e2c38985870df61c043a2914a874b1c4c2c3878d074a45a63a2877aa2b30b1c7f9514b8ef21a0c34385c4a26b44d450887130b0e233c46887450f061d8c3bc86370d36334a89ad15914061d0c3818a0b22d644d48a58995071e04b489991691419452e3818a0b0dea4564501916b226a1624097914aa2d745ac8b6c167132945ae3a1838f025a31e4506857522d315348b2c57f22c9459e44f885ca1bb15fc86e439d8b120e74082815ea2cb164442e889f21bb1f2444e90dca2b31c0c50591590dea04d463c8a0d21e2458e06e8148a2c3427c8afc3cb22bb21948adc867103d31e62c1817318f145662ba913502e628328abc6250e791e7e2c1879ea2ab21748a9c89f113945463a5914f8cc21d8a8a6c57f0e1e0e1c3b6514b98f2283487880dd0289452642e909ea28f03ac0a251438afe1c3c1c8876c845308a42e2479f82ea1e7a8a0c76d227b227444f8817079544e607480e3004944d62ba9134a26f160c2ce5135941a44ce2c18c78a1f7109423450f98b020e0409681508f3f1e7c2ce50f5889a20be425889b105d43c6283854d0a32431c84f50dd82a214d43b650cf875e1dea1ccc7510e26161c3c683990ef5337607c811e99b71c4c2c386130b8a1d3c341877899b303f408f4cd38df61c042e24c8d90ce1f4263cc7910b392fb61e58b758f922dce44f881688fb11f42b9459b8b06166a0c6c03b0319180630186010a951fb63a8871f0ef51fae0c1860321e103662dc85bd01b20b623f1c5dd0cdd1f7e6608037196200141728c7880970c2c2fa804a8fb302242b94037806e32e40028c7905e233023d3c1870fc5193e31a81a0859b016c2a541a1810208620cdc717032b18ac39d404b82f206ec0d04037800a437466087ed062e323418a8ccd060e06540028c7902f2012c01b822d04b6326462087a7112e066a01bc04b198200dc0ca800518f22dcc5ba82cd19a61f6464c823716ea2dcc0ca803700960b3466987d919321fb418b8c8d062a33346608307000a31e40bc87a7112e1f5487c864e8fb301142f3836306ca18f43a990cf0cde1b5c3b042cd99821fb418b8c8d062a3334183800518f205e401d82cd193208dc32787d5112e1e9e3ef87eb19b9193e66080050f4e31e2166c7ed062e3234183819521f6001463c803b198205e4138826f19b2313c2fa8051034a1f7c44b87d50f4d012e66087ed062e323418a8ccd006e0b3418d8319060e06540c3800518f205e466b85d504a2336c3ea87d9112e224c3ef87eb1102) (ReplayFast.packedGroup 6 0x2ac8695241825e04141d9815e820f151c2a48467020e1cea91fc56d094506b60d687210c0948f63158621082d48de09a874b246d48060969200a477210c3e75239a3aa15ca91bc7630ec215cc2f2863b0cdd48d63a0874514d619dc3b552338a8a1cf2918c4750b8948be2ac876aa45b15743b6522b844e0db2914d0df22a646665029198a44f1d1438f83b50ef546f604d809f2379487634f84c0905f11344178514a2870e4490e9142a44b46bc8ea8760a3ff107421291fe820f1bd4083522388ee127a910c41f095947fe8ff8a62a43f010420a43b987720ecc1d68a6b148a4744528410787ee1452080c107020148764538c8d02a9486e3cd8598a4331e442cc52178d22130290ad0c70a29484e8aa8590a423145c907c84510be1642906c3f90a2e123c41d884ca417145c422885f0b1d47662bc83f923b2145a07fc0ff004948261dc91aaa1e718ac8798466a40f049c09a812f14a2269c1c581509d0f239c4748e86a40b17ac20b520388e612f2900c743071642ca8ffc46f095947f62ad84aca3f7173c68f51f9826a05128fbc58f218e14628fac731232146863a2877ca2e7069c19547c78f421f1a866c047219944be3a28778a23b11bc25550f38a8a1cea84dd09b23321d1453550f1808a105a86cc4970ae54356315846aa19f0df48d550cb8e2e1cea66dc42508c5324601e80410a3d2fc6083889f80b2152a080c101004921b6394886c9137011488e489997e62fc2428c57d10a11476284851c912f15ec8d047c98af61f2209cc589027122563c58cda912715d4878488f8b0a432a444c301219d221e27b8c9090ff15ec8b9418d8bb606320d0c17b034121ee0e190d490df072c86c486b82fa44ba411c17d21e5054e2c08152833f05ec0cf45958af616520d1c17b034506960bd81a4843305f410c421582fa085210bc17d042d08760be821c87f70fbc1fd43fd87de0ff21ffc3ef07fd12b62be84ac8a33141c28c45158a0e14522c9c57b0b251db62bf876c82af16040ab414f8b02053a0aac58102a91dbe2bf876e8ed715fc3b547738afe1dca259c57d096512c62be84b0895715f425544af8afa12ba408c82310211fa641187e8800f224c0034855913221523d2c8990f49209e44c88268faf22643eb485b913221fa41dc88f10751f0e44787c28f5322543d448539136214a41cc89b10711ffe44d87fe8feb226c3fa455f913e157a405c89f1015205640a888890b3205443d482d902a20b23d8c85b0f611e8644b87a090af225c44345a590de169242ac86b0b49157e42b855e90a721642af453790aa14da3d4c8530a6d001e3d48006a2831d0c09691408b1b15ec2c651f381ea05462c081508b1f15ec2c751f1825e059c8f7c0f902bd1dc62bf8770a14716048514cd9868633628bdc18722f5204e01c88128c9f05f4327419b8682066a869c58921a5443e0c3910ea177161c85d47af8b0a1eba209c3f1082510661f884188de7143437940db8a1e036a0cbc181032d06d60c181b48b3f160c2cf45998b06166228fc5090a3d11fe1fa847e882b0fc420a441787e2105a25fc585097d10c61f984308457061411544c18b0a130225ec5850979130e2c284c2898b161426247818b0e1e023bcc5870ef11df62c3877c996300dc65842d9830e0b6216dc18705b50b5e0c382d685a7061c16942d5830e0b52848c187212142d607e90b482c716240b1415d8b1205720afc58902bd05862c481608ef7161c3bd477f8b0e1dfa1cec169073946ae3a291aaa207061488141378b1204da2e3c60703be072c0eb81dd08d611a488485470852109c77c8edb1d7242d42e341658b1205928f6c4270a9547861fc844690a3053c2ad84ac9097217c44d884b10ba227c42885070a2a14dc37a870f23c21cda8f5c473094147a63c786250e6d479e3298a08a3cb1614212854aa3c7136453150cf85f60c0c77a4bf98b0e1c4c8674beb88b2152a436c72f08be11645fc8bea905321b441451e18f1629aa8efc5e30c59477607e8120a3b7161c867c751219d47664178444932b03e44ca45918af6164235cc7370ebe181c32286b8a3af205c1e64bf98a262fe42a551d58e921d1c2e251d38ae21d92418c895106146de2e28cd30e221cda8adc65d236d1f463e8915b078d46de32985c4a2ff1e148bf51818e8a0ee48db489d913e15fc44e876ca2d7161c8b54f3d8f1e46025f8cbf11e7a1fac2a551d18e8615fc1c6870f0ed945968b291cf8a52149c85951cd8e2e0d0c39e518f8e3e161c33883b50f01167632287628a2f141c28b416f8b1205bc2ce451d8a3a463c203866ea157160485551cb883e112a8e4c73d0bf6152a8e3c783238b1c4c39c51c387f211128c5c78f2315470603291bf855a032a84dc5812332426c535837d23551fb62c387830fd946f68618a62a3771d2c1d791b6a33316041c8909a992310948cc47c590461f1263ecce118fa06fc648483f913e20fa27ec79509f9465639b919519b546de2c391b68a431424290518f8a12463a8dcc86910420f428dbc7850d1e1df2446c88f111946d6330875ea35f1c543098736a357161c3c187130ef5462e3b3918b0e7114863818520a31b205c1e7518b8cba194c8ce46c18d821cda8bcc6770d7945b63c7914e97db16045f64b7587962dd487c5141871e42ce2bf90b2a26b15fc8a050dd88e6))) (q (q (ReplayFast.packedGroup 6 0xdf48b951c188ee128a8ded0c9228d44768c18590a16f03ac2904a678ea21e02055c0ab01d6299a84dc1a70419426621284bc94cf14840554a658ab2124a436c06b01f621b2528c65d23cd11f60748a5106960b3c38085490a76150438a812319a647540359139219211f2531c34b059e29862a4811e94bf15bc2504a518696462a473c09f02a51b0620f911c859f189c1a5873c81570b3c0558a6711ce1b02522c5750a9a13741fc920a91cf037452f8a650aea153447386f50e021464422885f0b1e134426e8a6314c219845348045083123a6313834b0e7d239e3c788e711d2038c8d2918b14a20d2c08c834310ca291416982c700ce32d2743d20f0a3129ae20c85e70941269e0b2875f814602a401246c194ca02ac52f8e8714c20fe453385750a9a13742c7885f108a145437a885d22a6269c167878f19b229148fc8a5123a229ac3a287130ef21b043af4e87859e02ac52f8a670cc23a1c26384d123d6298a743c2cf134e299c53285750a9a163c42e915311ce23a466c9099148a452c53591d11d0d4266330878f19b21d7c522874b0e8a29448e88a6a97c313d42399216934f0b3c0558a5f14ce29942ba854d213e217442f886121be454c422883109d6269a502d23f0ec9269e3c789a7140a0fdc1fc8a610cc229a4531841f0896019403388650c4e0d2c43685490e7929a627a90b6940b1e3c2268a6900ce189c43249a78f1e239c4748607239a291453483f914c219840b389a7140a29ac3a2914b0ebd29a68e68a450a2a1bd439b81670e262f844d348d18f161c4c39e43b98352018a167c2cf14ce02ac52f8a65213629a42ba858d10ba454c1dc80e90a9a29a42ba858d10be211406e85190dea218c44688690f8a2184418885d22a6437c27488e711d24264432834b238e29ac5028a45216a01ac468518f8f061d1488dc7130ef1426e5348a650aea163442e915321be426c1dcc9a7077247c284dccd9148a426c0968e87a3f229425d0c54702410b3e53380ab14be29a42748a650a9a15d42c7885f108a21748a9883f21be239c4748167134e3a1c06e81170282145c28c83f707f21bd4530911b238e29ac5028ba1148a298c38b858508e61ce439d84a30c321d641674e87a31e299c53280ab14be29a40328e8710ca01c403588e711d24462310c6210b892e8620f809f10a22e8429a92349d0f13a42a685750b1e218c44688690f8a21844188e86a31f299c0558a5f14d213a4532854d0aea163c42e90df223621b407880fd148a481c0a4511b94ce02ac52f8a6909d229942a685750b1e218c44688690f8a218441888652133019c743c609055a113422580cb0d7a0fe420e841f013619c45308a6317e711cc262486d86960482083c5ef059102ae0558a67020e2fcc039806d1d0e04644364bf3823621b647388e90c4a1e3c39f91570df61c0438a91d50b8a194c3b147ed8a92048a34dc84310c5171e07c8122820f299434d85c7020e1fb426380dd0aea153447388e90c4a21b423383f72415226e29984ac90db03a42a285390a7e10a421391e9227243243808cd323aa11f2425c4cb22391fb6312846908d6151487391e8820f299434d85c714c2047407c8107134d171e473866109f61fb431285c68fdb13ec08e85470c4a11a234dca650aea153447388e902ce269c34d8a6109ca163c42f8845020e037408b85190dea462a083c4e50a9a15d42c7885d107e437c08384f714c611bc04f84ad0a66053c09381488d37059c4d38a6511ce198427d8625020e171e235911b01c6100c44d41078aea15342bd8625020e11a42c7842523c5041e42f88450c4a041c234846b0686151420e83f7148a03d442540ab94ca21b4055415d871604b48f940ab815601cc03688e711d22342055ca670d3629a427788e711d242d452287ed134e04bc07c815d024604741a580e92216171c28080a5015644e23f6ca6909de15d42a6858f10ba437c8a987ed17c32814535469b8d36269c44cc12f028d171e53481230696219415682c3216a239c3ef8edb0b8e06f47e9872d11311a6e53484ef0aea15342c7885d10d2437c41f87c50d3521b64368a649743494c53584b110a2463c07a8a4490db299c53484ef0a9a15d42c78863111a21a43e2885f108a21748a9883f21be059c4d3869b0fda29ac4368501140a291407e8717068647942b48bf3024201dc43282c3055a2e845f082f317c92fce06e85190dea1cec3b2864524912816502909a90db29a4277854d0aea163c42e90df107e21a43e2869b14c2217c41c9099022a043c03b811b10ca0b0c15691c11fb638447d98bf310da027c7e98a6303aa109476d910908c5426653484ef0fbe42648ff924ea133026c04f80b314c6109425f846508da0fdc84c47ed91ce23a43c187450e26491c34a87788d3729a427791bd0fda29ac926925314c613c434d924ea4a719dc928c4b1095e14cc2ad814ea49f29a492784690c56219416182ad1fb51fb68d5837d02a6055409680f514a21fb4522524f8fbe29a43c18a6b249a1194234862b0e6a21941619109055a3ecc0e98edaa49b10742128a630cee12c2925c4250a014926303862b0d7e0ab4432469b80ee47044324107820e048234ac69b0d2a334a923c7830e8a1c4c3af87370ef217741dbc6370cdd057e1db815ea48b15b43b250f587f215e487a8516a487) (ReplayFast.packedGroup 6 0x4e3e230807897ef2ee45b581d717ed4dce9b98c1ca71b161c2c4891f12b60e3c45d538b813e2e429c4d36513bd4e1e1c78a8a979b1fbc2fa80510f5606925e5cbcd17c62ee40dd8bca979b4e1c5d981cd17994e1e0e081b917794e162fe938380ae06d29c0c63104314dfe0ee8b62a6fb4df45e58b6b037a2ee29bed37d0372070c5b1537d96ca073c5d9537b8c5e19329bcc03d00f14b8e2b192e2a3d31c3c8f453778d5a0ac29afd35f17ce0efc5f1537587120e1c1c189b4a6e7302c1e28bfaa6e315942b185870b124a941dd536f8aea46129b6c38f14614dae1c189a0a6d30e441c689c4a6cf013c9aa536587162b5a9b1c27306514d861859120a6bf0f041e18c00a6bb18d410c535b8d5a17c4307535980a24d529abc057004928ae1c48a2aa6ab17d40d1535380a217cc0d153518b2616542a98525095949a62a69268a69f068c9a6c60f269721643f3511fa23e08629a4c2f305ee3c429a3c1d103ae327a9a2c02d1a3d441e2ea9343220e193297ac5f10b9e4bd49a1c0331a3d4d0622e9124a67f01fc10c4e15a67e385417e8ee4a67f0b9c1728dfaa67b05c40a5533b883e134425646898d1210ac25e533988be17840208418818f133c06353378bba179439b40d381a6020c012476b8aa2165234dc4d70cee4cdc3b585270a62163c34d84aaa66f22944538843230612ac292858ea66b353476c82531f854cce02085e108be105a998c63d0bd20974337532f81d6147a996d32d1df63aec0e38c7aa65b4cb40dd81d3191d4cb665d81bd1e8d4cae4468862a62b179c2f58766990b32140e881c503ba31a2642d31503ae06fc6424e5d9cba4cac7e45315a62a31b2995cee3049e3572994cee1049e356a72ece5d1e2609146bc4e5d848609246954e4f8cce1d8a632cc651cba06f47274d179a2e4ca47ba824f1a654ca611b82391abd345e7618ee7047a345a993d3271da6351c1278f8ca64f4c9c11e82371a554c9e98e8f12a64b4c9478482391add4c9611e82371a414c8e7c18d3d049e3b2a98cd323263234dc11d8d1aa633090498c53239ae63c3411c8f86a6434c8411e824f1d9d4c866a082371a4947de77483511d853e56120904c92e71d143b14969828215ca4b3c3531f29134e269896712d2138c4ae496789d213744b944d3931a259c269897aa06f15348fb4f919f220d5c1a78f849f2340dc1a98f90a63f1f1443451678a9a459a98ecd7904723e32681cd05046e340a98dcf091ade09147df531984a63b1a98bc181030a3b4a98ac1cb1d5d4c4e0fa910aa62317a40bf530f801e0044504530d82d22262985c4af0efb154c2c7471d8efa1dfc38e9196a6131ba425d86e2a60f010c023851ea4ff49fc2c8530589f6198437452b9a572217a981c55909554c060b1856f0a8e131297fd0ad0ec54bf60d58604a5f711ec01252f994121dfa506c77b141a1df297bc5011d494bd630792f390b21f72978c74311394bbe2a38466a4cb49948f952ed8506082a969d2ed25a60bac1738e4aa5db37b473b82fd1c8d3a1e2ba8e86a42f485c1fd52eb845e3ea2974c66d0ec54b9e25d8500a5cb11bc25752e38cc61d8a970c21f06cd040e33b877081ff040c07f52df85ca386296ec39507d14b6e1d0816282c302bc0b052d98b7219ba403cc8d100d4b5e1d1877ea5ab04c40a252d39be20b946f552d1a20a1ed2967c66304d14b2e96592d1259e3da41278d30a5a308bc12282431a6d4b3e11b82391a994b2e9658ed91a2a08f476052cba596344c1248ec6a59b08dc11d8fc2a59708cc1188d1a9ee33f1c6ad823d1ee14b2602192c78bda44a273cc2c71cf14b1627f86e6a587011416452c18aaa164222ac4550a954afe2fd85f90a954aee95d84bea57b15d428c50f589be43d295dc29109794ae641c8492a50f0ddc800519f8bbe4a1a806c23704863dca799cf33201a467c800500d85d20bb47894f339e66403483152ada5524ab2955c70f113b22742c752a9a5520ba495552ad9d224ab473d52b78e960daa95ac3f90a2d4ace3779090a5631bb484852af81020852956c2e51ca54aae17f8e46a55339dc1768e4aa54f155c2aa90b2a01b0b9480652a5843e0dba951cce5188e02fc6ca52a1884a13dc234529f89de164a94ec38501ea225c1e5529b80ee0cfc07e8122a48f04d49235299881203bc28f52978f5a193294ac66114d149be19e871724dd227644e885ca2cf459c93452938cc21272948c0af21854a3e3128462a51b0cf48d9520d8a9e4832945c08500494a261c983e4a50f17743b35285815e29e2941c15d14b94a0684f927fa452217293ec4f5098149ee8488148a4f30104164527787ea15ca93ac68f0efd42ee34790baa4e7019c065527187ee127a937c79d22ad49b615e926b872a0f92934c5750b1d499e34684bca4cb459c84f526381ba498609a8148a4bf181c35e525d87f240fa92dc3a30d3e1dfa92cd1970ef1495e84f838b24ab04b442e90df23e5493e4038805191a228c8cc5185825a0e3c3a191648413069c10446238c36188c2e247898f1246122d2c5a510560fea926c27d097949260059118a48f1d441b552358c561cf2063c09f018d485e41687dca41f189c39f52078d321a4c2e252018bce105a8ffc4310a9547a607a9200815747a489980aaa3d70fdc25151e982e602aa8f3c89b029d478e2f58412a38f)) (q (ReplayFast.packedGroup 6 0x109438dc50d0e36152aa27c2a914795136648812087571c7c1d58a66a88b03f4a22544b853e0f22a24c3a7217d511e07e8077288b0cfc090544188de027ca2051c388da214a26fc4df238520f62738097107a50e223fc64308fd12462678490a887027c0645441899e12b218cc3190a9542ee1d790ba8b430fcc2d0543f854a0de41e8483d81921f1441e543d8f7e032a8edca0923b550ee2f385dd08c550e627380970c8e124a870d0e1019150de42987caa86b08bc78953bf88de4efaa19c389070a2b1aa18c2a9147d45fe2b7814894a31d143c28a5122fd50bea178ad307122beaa17c381071e2c92a16c57102913c0680d82fd1e01385670a8ef51fd20bac710542b8ace1312a14c601036911ee1fa847b22712fc6099856b01fa4f349ed8bf12271509e81a901f05ba400aa12c0fd0655298653080e3034e508e19583230e360b62530c0fd14c245ca1a2c0eb265e05c41a2812500ee01049ea4107808e041aa10c415008a052a108c4150826449402085e10421507e021841aa83b179477f541ba49e0e441884fb79f6e0bfc76b541980864ff2a0bc0d505b116f62d785bd0cdd50563a4822aa82702b40315411826608aaa07c45d1922105a96cc5ab25b1503631e822aa81706040c28260a8130b94780445588aa1412a03c2e71fe150167d782e71f4d0f8e1a382b907c5500e0d4820aa803027c2564321835e0caa18fc321063e152a9ffc2bd07d94ff62f49128a7f7131c97d53f98bda106a9fbcf8d1ee6090c76953f5885a13129f9c21f05294fc60428298a7df02b4012527585fa3c9a1d1c3a324e90fa615e83e894a329443b153bd89ee4ef2265c4cb1631492e233924b08d548562f392c289bb13741fc92150b1d4dd626084c5084a141254ad091220216ac2dc866f0ec927461c283811529270e9ba89c313a14fb615482a310c94fae15582a510c94fa61bc82a307a14a9609a874b25494f9e1c48bed0aba44d29f2c12d070242aa532c55514c94f8e07380ef00494f8609a83a721814f7e2468fcea59b3b7c9668f6ea7bb0ebc3a890bf826a42fa802c133028d3dde7bb8f93200a0d4c81c4f77a7ba3e1c1a78f76a7bb0d5c1a88ffaa7b70fcc285854aa7b3191c35d53d784ee09cc3c053d5a65e48148be53d384da09ac1954d5b9ab6144c67e53d181f6018a9e7c13308f602329e6c18703060ca29e5c53b0a1a0b6419453c98ae2051a9e3cfbd1f8e144c70753c59c5640cc289903a93870e044e153c38bc20b229e0c8a1101a0d729dfc5070af2214a9dec69121314eee1da871f01fa0cfc8b948b3814e1eba458c8b1116600929dcc0fb00da04729d6c0eb02954ad62bc92b48b6f16dc0c181850b7a1a8414a49c386fe0e0c4e1510784a6441a87ac54f21e9450e07a9142a3b3153c8ec4eff8c7a3bfa9b4c38726d14cfe119933ea68f07549a350378aea40da9a4c2fb26914b3611792cc9d7b161c75e435b8bd60d6a989c03f2625057e082815e910f161c443418d82f20632905c54d0aea482a1cbc0f9072d4c0e0b99136991b19dc981876e901f0d74407880d191a22849d653b7a326054a97dc4c3098210b497d53b5825e059c0a2502f8b1a13a4431888d0d7d0e5e0b6839689a3134420f84aa99bb059c66e4f2f80b2114c2184ebd8a160fcc389854a8d371d0c34d4c8f8f261d8a47ac8f5191e0bd417f8efc991f405c82e82f91e1923d68178f2f05e24172477c8ef11f219dc47a4c7d991e31f40e581d71d794ece1a487130f1a1cf29cac3f107ea128a83ec585273d3d8e83d8fd30d5241f2795cffb1e1a0b7c80b4ce183ea065a647cce11ec606f47954c858aea227243dcc85272a21ec75d81cf191d4ec61f883f308cd4c8e9929322a75f142c1f987270a954eb609693ab871e4ea63b693a78a6a05429d2c1892632094499053a38e961d8a975d2eb1dcd42961f883f30c5242929d0c5870a160fcc80cc71f20314e7e1fa850b12db04d43a5857291cf0e3c473496189ea4a4a4aec4c7251e4a4c4ae84cb09ba25824aec96d09a22572949c3f107ea4a4a9cec7450b0e4e6e1fa850b273304bc2b952b98aee132c23792b924d14e5e1f883f50cc2128a92ec4c924b94e566428ca91dba06f479f528f87e20fcc9475391825a3ff28b3c50b07e61c5c80cc0fd0a953ff68b381509fdb027c6cb4eff84b619ba777ceef1fda3bfc17290189fdb0b7c16e8f0e9ddf3bbc7f682f11ff90afe89482bf083545563c5911a99b713dc66d451b834e0e9c195435b8a3610621acc35b0aba0d62310c6190c4118fe2fb863f0b892fde8aa91d0979f156c8b24bc99462266c1c88a14978f2c3c5d9c4e116092e2e34586850b892dee0d3832896ef2f245c38b7b04a22e2a5b2c187030a0dba437c17b10dd0ee629f854307712d8e5b28bb3178e072c5b14b65979e2d940df8b76979f06f40eb8bce96db2db45fb535f830a08ac2dd8024981b15049c84be9a6be30345f483c518054e4e142836e842f18d410b4bb997722e0c5c3824316f52ee69c98bb904922f029c9c245049e2f9a9c2c5e327094e463ae873aa70b07f401f8196a6ff07c49c24bc99792094c1278c1497c716c43374bc9978209545e44bbd84061b741614b6d96da2ddc0e78bc696db07449bf45ff8bfe06d25b5cb6d177a2ee40e98b6a977b07640e68b6296db2f8c5de81cf16d9) (q (ReplayFast.packedGroup 6 0x2d948b690b704ae161486e939f0a1a1a7434b8cd328fd024e0b887a101261c5c1a18585273e04a23d0c12b0ce204d43a58b6502e245b485b80930b0a11cc9cf87a110a22c84593909f09de218c8f5888d01560a9c35d869d0d2e1914561ccd30ec92146428885d213e53dc54e85570aaa254e07a94e290a3454ca97950d0ede1dc4277855d0a6a3ff23d0c1350e9643741be94ed06d504ae3a581710f4245b409587f58e2e0d0c07e83a727c2146c09482c317d24e7a095d0b70e9645b409a812b04af095c84f87f5108e2d5455b8b530e1e03d4953929e8feb0e141c48ac284af2174434882104ae1fd442892292a4e2d6a428cabb156e0abc2a695208feb0e141c48abc84af21a4410885f0fea21743a581352a2e0df41c2838906da0dac5648ac304260abc2a690bf149e498406e80e31d0e4404a1f83790eca0be432282568257161486e812b28c1211e04f84d92a1e16542ab85530a4a054c91d94008f431d2c0b881350126161486e9461273e14ec0958343025104aea76939306d5024e85b874b22da024c38b83430256217484f950b163e2c8458a94c10aae154c33b8595084714a4423412b8256251c094c0fd026a1d2c5b283a706da04a4195412b907e437c07e81350e962d9426c951706fa0db4195812b24a6256c094412b81fa0df419581350e960db45b289530253089c0d7913924c1024e049909f16422c548a18a9c81272174434950d0f8a54bc0498b1b24522a6a049c4ef0aea20fc86f81350902027ca8b925306fa25644aa8aa3218203d40559505029e2144153812b0252108ca21809324c21e8406e8825206e482c37c83faaa5f2c9c9148aa0aa5b155c2c94847813e211c257552b8c8a52faa94c71314cf1a7c5335527855e549619883ceaa430f34a9083cea9ef2c7ca8684ef29ed548e2a6952185e60bd47435467a8ce21a2a8fd22929ed12b620f84acaa3b1994251551ba672010420c85eb0e75546626c83890b2a164c2948527254d545e26c94deaa2b054c0aa855d2189544e275876aaa234fb419b83d0aa1f13642c994df10b9543659092291539542e84f94c10b2554262a8854d1661541e34e84c4aa0b136404f855110fe107c42e84ad107e2142a81c3af23555406198929c94cf0ebc53353a7a1be454c3b787710aba4e9a44bc389102e207c44b915323064b04862513d866244f2817c609205d53fe13285d104c153f621588b2a9f7093468d54f98e2a1cf28a1c391013e13648a194df0aaa53de42e8592a9eb00442e254f38356083aa78c6170e7953be96494190ec9370e67880bf1b8553b6287850d05ad49d693a9050a9d70cd41e754e98ee214c464654e78dea224aa72c74b22d9532623993f4a18f427c86394c8a9c71c3c85954c78a9a531aa70c61d0e7d537e41f90df013e47f60aa81530a6647f28aec4ef22b9537603b92eea2bb45742ca54db86f24f8453954d98a263f3aa6bcad702ba2a8a977d2ef024153560598cd0a9a703ec09054d188ee0232a67c66d04cd49de28592769ee708f47b9527d8d1a49f2a66c115041d532e2778594a99349848d280dd298f1bd495e54c5a19215caa61c4eb09de2c1aa60c4d9162952fe25184a508e6140aa5ec0fd067e2deaa5dc06b288952e619f851aa96f11cc26054b58cda1d92a59c5750a29518623994610989476e32b875d23b552c615782a3149952be27784d9157552b60d493d0a9570dd4a32544389b2510aa54c47309ea128293ec47324f943762c290dca3cf136404f883f21be15742ac91e6a4a7027c92953ef814e4fbaa53c66d294b474c0a454a38ade128a8f5c66d029203748f5920aa9431514031527181ba49c428b5251813e49429ecc2a727b1527e15386be8cd719ac13485ef0945521e033844a94d311cc27890988efb11cc33687630ece128427894868d13198423984f514d21a248a7931523a912b63e790df108621743be84aca93b15b425084fb290f15c42b694870291526e26c85770b1e217486f883f2935201e2ab858e8eff201c0aa439f8e3e0e7c3bf549b88de526604f91e6a6171f3c86f884310ba4c2aa4bc4030939499e23984f524cd52568bf849e9ebb03a40a54cd599aa3c8c0de8f5ca7af0ed49eb832aa92706bc9e843698856152a0abc36902ad524602284648997138c265522ba12e48ac0124207834e081aa47c0dd029552362f382c8a91704d45b25365a70e4d9455154898476398aa43c4a306b701141ad4a9581aa2a52a42c81f23061daaa41c8150fcd28ae1c08a2aa40b147c90291909097107c3b5885d107e212a88ed11d103d5206021910aa8ff42bc3b2547da2ba427a4e8c38913a151ee99586bca8f30e041c48ae0a8ef070c9b35475830e06141b35473a62a0b2290ec04327f146d604d921c8f0b1e143a291b4a8e3107c2648446908f211c3e9814ea8df075c72a546d8ade051aa35d0e509450b3602e82cc94d729ac24f50ab870a03d485550e1a1c2054aa34c5ad0049519e41083cc91cf04b4473546585460f328c9c40f19224c1c0244151a3260542360c4c90d81518e200932ea8c314e42b95247875e491aa2fc1350ae55176091811f065606bc9bc545b840a3a72a2cc2ab07a1515e15483cea8ab0e14549538787224e1a3c3c78726052afe1fc8abe9b8b357465680b31b8947b639091eca8a703ac0a454518b0a) (ReplayFast.packedGroup 6 0x12be25884af0a6248ba211c4d924a22174a96842282a705540a985330a6a156c2ae84b314021dca423c4d92a2e4ad4403c85d100d1fd601485c9091a1e8622083fa8f0b09749fe477da9862c142768b228d73388471382ff1bf51a661a4873c8d271c4c3c582ce8d130abc8dc929e8ceb19dc6d145a5825a0e040a9455f8712157a104c14f041205c40499513213e169433a91e9216e2a7458180fd0e2e0d0c3c246759612518c59045a59596518c5684209829e08242cec7450f061a7c88d44f5815a5322223c9610d110a8607e87171275082642e90df041204b40b88863111a21a43e288611062217c422814f0b0a024c2c5825729ae03f438b83430f0a2c24275855105422c9c85b8b2109ea1bd42238e4f239a1df41fb8607015654aca4f44f582e21544275895712b61cec30385a50ad21d1c3a4854b0c421074a438a3085431e14584847309ea1a4490184c1083a026c1508153238e28c2104c17110c622340a78093123e2474104859d15aa13bc38987450f061df488d80ab0ce21a4c34c82a719a61ae22cec71308e6499c93e88870f160b3c20e809b159613ac2a8930a8413024c0b88ad7123a247c431888d10c220c442f884510ba053c23985850b1648a454580fd0e2e0d0c10487850cea473439c859d0e021bec19490db221e143c95f92388f0b430c534828f05220caa33ac171216e2b442a68ad509de247448f85851596111c39d86070b4a15a43a387490a96188420e94871441169630384ef02e252d40558325293d16760d881a70c5a199c2f094be888f162c37a875d1c9e0fdca5f420986861c5c23984f50d224ef490184c11596107404d84eb0aa24c2c31394bd0576082439d86e50cca0792207c78d0e26496a1e3c331078d053e0a784d909de103c84f8785081e427c049814f09b213ac2778447216e25dc5aa8b53166247a43c78625239a1fd2223c4d90f42518c84f8aea881f053c26c84eb09de1674207838110ba437c0968153017a21a44108446881f21a44108093029e214479e8093029e13643d0946315d615d42a6885109d613bc2ce8171081e2bc493f8a8d0e2e16922cec17101262b3c5808b1928c61894a60914921be057454d834311a219d20a7c14f108e1674473890912a91e1685b897712ea1e145a94955a4d20e042ca852921f2437c40b94ab0e8a42dc3c192e914f124262ce88e7108e053c42e886321be22340ae90f901e23af48d58f3d076a1d143c1911b0ce21c4c4848abb0d2a0abc35c493b86864f32473c59d108e053c0b8893b10ba49a4473493ba1be057454d8673876a46aa2cec8470126167493490b715d516763398093108e05c4567814f0e2621a44318821111a1d143c1911b0ce216723c2d14b0f0916762d28aef055e167435d4847a3b619ce867814f82e2024c0a7840f0ce649a44238937216e2d5249bc12d0e86473c2ca48e7a16e2c52423caeb28c6544c56c4673812605c40a7840f10ba21a441086730cea437c0ae8257157a0d0c4c0897f295629f4336884716b60abc22348478f1e462ca4e914e8ceb095c58d467390c62234434882110ba024c0b8814f081e162c5678af11252249c9148a8d01fa1c5c1a190b715d6169457782af079a0f3c33a81210ce6288c0a4884700e601b4864484795de2b64a8d86092a561afa33ac0dd05ea40da339c0fd024252ec03891188b4b1e3c1678a23066e515a2afd15321be5452207c40f071e0e0458d440f959e0e24578414f82e2024c85b814f24d2211c207447189f6189433086e0881f2bdca8c8ad0829f027c0b880930b02120442e886110d2437ca6f91e724a220c43e2837d0ce604b4207815d11ce0e040a785070a9a15d4551895512b203c4299855f0e2e0d0c195846d08e2069c51882a116124af45938675055a510c065802900ca048406e90370b4a482a150c2a100ce46fc593467390ba537c1be88690f8a494404f8171012612044e880fd0e2e0d0c9d5832b0a9a069c9388433257a4e4c1c48a2b126e24ec57e82a90cea19cca2180cb0052019409080dd24163a1c2d2c5d70dee16929c9cad70cee2b5295ec78f22ad49c642e883f013e024c0b894df257a4cec23689d1275615d42a683430e2e0df407e832b10be211485b858b034e4e4c28192710242546c24f4847908e103e1c7838107162c842078aa2a757103c57b838915a1201e0aa81530a52201a928c83f21be49429c9c85d29be20fc04f841f0aa24cec23688690f8a4c2c51582a924e54c2e43487c510c220c41508a20a57b51e4565440f86861c5c1be80fd06560c9c997917d28c603ac20786fd05b2048400a81a700f127464e8938715ad4ad63e7930b254f210c29284b08847164c2ca85530845111e1b983cc8543019c065844705420fdca8e80aaa4f70e248f5c4d923b7537c8b6c85d108d270e4e889c2a287153495e4e4f8a9a52ca5b2c54f2569298e86d927a88fb11f4531482f8a9e20ba59ac4ef09d62cd21d1c7130f1a0e8a561c6170e6d12b62a884eb013e12b255bc79307c9214627784d915dd1fd64868689156d1e8626c84eb15b1095e096915321be1d0c9d5412b826a1d2c5b2853b0a821c543888573273e42bc23a8ac28127024c2c3939f026a1d2c5b28783234a393c8ed8762825341ac83486a520cd024e3a58171012604a48b687f48253024c09581350e96))))) (q (q (q (ReplayFast.packedGroup 6 0x2b243b589c1068a2a841c488a7032a42dc560909f10ba4e9c338855f013615d48c28a93025604d438887150b16151429d8915122e543c55d888f09861ebc66985c50a0a42e430f8bcf0bce44e40368466914f2b140b9913315891dae3b5939115891dae56481950e120d1455090c7143a04ac54983830e861db44539183213e1dac5609463155528760ca812f156615dc2c9885d22a628743848549015e05941be83ad0eda1d0c5494a1d95660d14550812f032a1c242a491150eda0df41c181651526026c50e939b1bf6293288ac12f032a150429d85490e821d0c2b98a93075a05941b680a308fd431e27584e5295e2aac9488ab29d0f03e4a7b827923e106560ca89c1122a245c532d3b501f253dc07480e30ebd28761a28aa1273652c244bd47d06e6486a0cac195216e2b020cac19518f22b142a690c718f22b140ca834515422a4c1b9812d222a15d448a8917230a1f241e58ac9065e1d143bc86950e7106560ca87831591065663c8ac5216e2b042ba9185152604d45e781951566024c0a34195868a2a8463c8ac5216e2b042ba91851526153406e8e870dea42e432280e301d2427c42e855f01360e2444b8a45155629948d18117032a02d450e8f01866e0f3a532d09f10ba4e9c338885f107215d448a8917257229949fd8aba979f2b1485b8ac10aea46149308a9294cb124c5328bce868b0d1498689c0868b0d14560950d26790d168a58ab302e2245448b80eb068a2874a85858b09ca49f49dc8f00a4fb2aac282927d00ce318a8a5c79f158a546407593b51382518c555914b1526154427585952a2a2172a8cc17115824c344e0879f158a427c42e950d23f22a4ca8ac25722d22b22a86c79f158a15342ba817101ba3a1c37a878923462b248c28a92aa171e7c5624a058cda2812a7dd46d094541ae0c3818306451e862e687a099ab17d431a906a83430dec87b90e30b4606820c4c1891d72072c66a41898312075c66a54f782ce434a877d0ef034532667cb8441193130fe0178c3ea9eb198c3c793a287630ec48d554618b0a5182a71c0770245538675e895aa48703ec92147d9a20618f43ec822aa9af00cca62c63100fe0264a60d12704310dc60c3818506e152ee07a93e4891f143416c415f825e057a222c48f0d4a1112a2ec0fd28b952ce02b9378a93b273c16389c0a8ab341c0598c5ca22b0e04a2a50a1a22a026280cc5872031227e07d889e8107020c09780b09d830904760504fa09e428482586a52099413e82790550d62416a8ded01d1e2606ec7aa4f01a53246f235cc6b911123c02772c2ff1dc952661748a9a9fd33fa417182f91dcd3fa677a82ed1fd151fe0fb9110a8f30354848839305b120be27083f9105d51a6088854aa8b317541299342a8af0cf438b8326a88703f41934e3ba04640f417882f31e3a507c71d541b872650263c983e687d30e841f440d381a6058a407c743025a0e3c40754018f260ad41f653c1858e4f048e8539b82764e6a9f8c551223b44741e6521b87060f2a27cc4f924354ef607a92a5058a430a9d5c3a720794e6e1d690c0a7231e440b75335866e5162990c34b03292dd61b98b74a63f24ec42e522d902e225c3e491530a4e48b21d4c3a923e111f63c7847ca6331e4c8008f1305be0d2480e530b82e2468a96dcb7323a14ad682f8f1304763e328f9c135218124de49b825710b91f4619887d123e549f66489204a4e3177439f48ed91da06826f9cdf31be23a4417d8e7e9be749c46f782f51be549c617983011d09499e116866e863b0c7402f4fff8bfa017e3f581b500be152a70ed2711ffe499c17f82e51c3949c69388ef11e220bbc7734ef185ce0c0477852719bf237f41748e02a4cf3ffc70b82ed1c693ffe18182fd05d63ffa92dc0b71a0d482e98c932104aa08fc68951e78d524dea8e7c6a726f5471e02a91f1016146fe08c811b028946e63f387f320d7068c00182189d2f41ac74b859720e5455607a8154a26f1684012806d08c905861d0816082ef05dc89b514f876647c28a5c0eb02e247e2861c70f2835176611d85d8a11f423c17b82eb1fe1423e71482df1c3d40de0de81cf1e81406e92585049fdf3fbc80d8e0505ce3bca80dc2fd05ca387a7f7cf131c6e0bac8004f43999611048244edf80761f5c413818d0c8e0fea727c6ad0d66423a713c48d220d3886872841b0bc6119a6fdc4e5012e14c46d1d31f0191085610a912d2241034e1a48123023e015401e80d296ab0604a34841a87d70e841f54b3581f205b496d4af18dda0b52428c5cd10de0fec41387e08f8f21443e34abda7e208aa54ec1c126c12a6e54d8ef11ffe0bc47f74a9b95363c4416f901a95370b74a044a8d82e20d249ff4a0181ea4e42092c125024603a429e854301f653124e8c4d916690afe0c094f5057d25fe2c4939a92c30b1c1998f4292b30ddc163818b1dcd255638b94b8927720fc8a984ae92131c5438885c519a65382473c68d0e8a4552468c03f033122460e89342910f3b5c77d81c51d6521464288887048609146b9488790a2355c127933490a3094412982471a991f1e3e388511a2a095499a4851849653ea3e3cedf1a4a092478643138e1e0c4a2aec2b717161b8a070c7c701c114d6a1687628a6720fc86f94988a6315dc27285928957222c448883f2306164c2ca85530a4a12aa259c71f0f01) (ReplayFast.packedGroup 6 0x1dea155cc79055514ae8939380855714bc2c1889d024e226c295899107e6142c80c8913069a008c2df82db1e7a46ac3c1918f131a09ec19882c71fe23eb41a582ab11bd14ae4bb874308de04b42be85790a55226e44e897111364e5c4c6489b913a14bc2c1812d07020d3444d891301ea0dcc1988bec91371a8c09385bb0b7e142c01183f30b6a40648b383430e2e2644350867705b23024a5e8805866e237a297c89d024e242c2979391131a20149cb8970900b4e4407c94f70b12459c9ce8913013626443a193db0e1211bc267876d114622944028843113642a2485c38306fe4e74485452f913a049c9c8852e91c30cd415583c88a5f16248b38913273a26448e888a3100a03e49ed8709267a42a426d852e8b07049c44e88c70f36232c00c801f0022008c2c1916711620dfc1de834d0b7616d490c8787098e233435083bb0cee3a5a3cdc79b26052276093889d07e20044285802307e6007c00c88e1265e230c84f885d22a62574465897b119a40648d588b106fa0dcc198916092f70e0c4c0495d8022008c00f80190f1e3cf4466874307061db48e8870911620b3c8b3834311560cdc60548e18702049c4ae88e11d7a03c487c90df22d925761c08127126e461426b895d0aea260a470c12d0702162c1a683f10b7e008c4bd932f12fa1c5c16c94bd06e6238419b9160913b48241f8932f0b12049c8b380f927b61c248f8897f06fa1d041b9889d0662458489a897a913b246c487854d0aea136444e498387e24cbc4c34833906651c2295c383149a14ac42949818e8619dc3b7497d93222624932891a92f70fc4997898892ef0fc44bb490b9322246c082890a92ef4cbc4c14947825a499224ec3f107ea1272494c13524ed242e38b8e6091831d2ca584397826a0eea093c12712f625dc485894711820e5c4c0858323d224a24bbc12712f6160c8b34929a73e24a24a3c127272225ea1cbc1270f0e25ea093c3f1265e25dc2ba854d12fa49a442e90df024e26041cb88c10b1247c44bf916706fa1d04955890a872f0fc4997897712fa49a442e90df024e26048a98397128e466412b890b125203f41a1916721460e9c9f0895505862fa2851c3430f1e47349b986dd1855049e1cb89470a160fcc2c3939d20321d1493b88c11216049c85154b18b1204ec93b4e618b064f6a1cbc793072e242c8b38bb182e22ec2468c1fd11a10e5e1cb879f12f50e5e1cb8981073224a49a68977074a3af446080f1025a0e2c4be8ffc872f4d344bb85750a9a162c4be94b110ba454c93f91d111820e5c494497d92ba13bc4be4e439cc2390aa5cc7170b1204149ed54b192ee49a44bd54af8ad2158c2a55489834e0b0a33fc9ff013e2d6a33ec67d0b4619fa6e7c38115f9313e6e78dad03a6313aa42c25919c14fee0fc93f8a67f18c499f46818c6a1a029ebcfb31f7e0b741798fab282e38429eac0b51bb54f06236867126e94e6e06e94c6986702d4619534f9de60bc47f85195a32a4d361f8932ea697189c37153178302061c77981811e260d4c98b4f41839a3d0299ec74306e64f02453c4d70cee229a10ac5f304294c7e157838724fa463296ec1bb1f693bbea45922a91df23bc77752b98e2e189c1a0873ca49f1f3c8a4471f8e3e4f5a189c0f5249e0c4a8ebc25723ad49e626d9278a16342c49b3527da2a620fc33b84db29d149e61c48152895f03e4a7b41538cee12bc04f8152a13b42743b750b1a1624d1291ad307258d48be312873d0a8a1cfc23184690e061c0493c522589ca3ff290dc2cf0c4e0aec48486530d0a1b8a403cba1097912b604f84ad2a2e201a8fec7150c261cf2853c549214e01dc8738120993f327c64381b918e10fae15e83ea900747f44014a039cea280c73f4f4785b20c9a3d0c02f0f413ce67a381d11e7147f64229142a38f109c930811921ce119a8cad32f0e064c549125173857a4b72417c0670af220ba8acd31103261d9a8a5c37f22b128461638a10a22b18dc362866e805700ac0344ac18be2183c5608872a1df215c33d50d38396434a874c8790c21434e2f98441005e174c428886f0c8e4d3210dc645156500e601c821aa18f08b486650c5845a42ce01f910a9cc708b49894e5184f2471a682c1bf0be601449a7486783da219a414c8290c912ace5598d091a0a08fc6874e439c86394411f8e4a9cc3398412894889cc3399c11b8e8e8fc71b4c3f14e578be643ba670c03f19c139160209200979f2f3c62e4da38a8a1cda62ecc5d1c86093c7314c5d847a08e47254bcf845a2acca0c814a959307cc9884ac5a6961842560c37b10dd2ace5598e67047a3a3a559c2550482398a555cab315552aee2f487fb23212ace55982490466398a559cd0904623412555ce611a0e08f47354aa1855253aa2ecc5d521d21762549c663274522a638b91728fa703f4a5c47cf87124e9a296d3d5082914ae296852b216512be3e988a90f9e210c04f8677095d293645087cb0e86431487c484190821f2c8fe4a1d8e2e0d0491a49c19cae39140de8c5c922f0e249d3918c8d2b1a545b2419d8e1e20143d48313083a0674302491581d60482453d31f24d1223e38991948f5f52141e7479982ce04bc8a3476b82ce03e405790d289a348bc26846c18cda4e8a34ac849107e1b022c9c62b08d114ee3cc859e868b368c2c941958d2a463a095c1950e26)) (q (ReplayFast.packedGroup 6 0x54c3c983090b8e22da184c7930b16140400c801f0162049c26c83990612027c46584d311990c2626c8de883d306d446081e92302054c49e81e90f1e16242c5812701f2459c9ed88fd0e120fa448f88ef070e2174434915310421dc4550867111b2189c1d182bb258907a609384d90b16054c1f883f30a0224d40f488c31242218c231888d0c0e18ac46c939d055a45e449e41b5861a06d4049830d095a06d444d8127119a5394465867702e2049c26c88cb09560fc41fa88bb055e1aec32284a2836b12b409384d9061a0044011801f00320c2404f83eb116206d445e84b109a24a4c46544d18aa2532c42e883f22a6134444d88cc89a31c3c26841b5824e0c2404f84ad0046004400c801f061a13641f588b10b7616d446f83a3119622ac0da82ad1136233435086770956397c35e81c9263e3a0c1a488ba89630c342c594e50a050fae00885ad0e2e459c1a180fd216a25541d3945d17522eb423088ab175e106c0ea8ba68613006400f84ad0162049c1868b9122ce0c2444d83eb12362e448b384d923b6369421183890cee24043ce812a87d70c2400c801f095a02c45c89167024e13646cf858b0b6a0fac28183a3036a364c8ed8391070a0c2c4ad83491b310fae6d284d90f3a476c1c8838512b50c2600c801f095a02c45c8916707e2367400885bf004622c429b8ebd27b612c429188df07d622f46d08441188e01e41a58d9906120b5c6cb45378032007c25680b11722459c011801111620c34078889b0a47006400f80b1171e049c2be88cd0e1e12c446f88bd083e154429b8a0b1086217499d855310fd12c646681270b7616d446586a10ce912b68cd830d824e054c186893503d224841d184d9118621742df85b50046007c00c84ad127a4e749d080b1116e0b6c47e81b5013e545c0a78fed061e364a256c83f21be494c93e8523116d07a60a98935024e07a442e951283d3107c26c883f095a12c499d867703d2154c49e891f12062352256d153107e026c04f88b7273a52e459a893d11fa22a448f430d82a6049c46f8921120e247c093815309b20fc400f801906924c349978171016222dc496938b013e12b42ba91671b32541418688fc920f237c490855109b24d344968575120622dc9ce91f112fe52e449e837d0e824aac47e490391de217404f95050abe03c475e893c91df1364461c3f11185237e27d928e91ab4e7445b48c3a4d24cbc49641e98ce219dc0f4893c89a319dc26848a9870e3232451c6092395226e3a885871251212e33186e290833e0c7b682431d950fa60b483e88f130abc1e746998e860e0c33b909c888b135c93488611062217c41c85750aa2107c23783f9088a212a2e3c09f1bd1148e1be91f089bb153426e44d3824e16ec2da86a30cee1a842809084857f50b43b041e98e261e3496b4163a74a482a0a9c16302e20d240a9879d27fd054e0b181530d32226c1a4834d004616fc18382db03d22344163849c83d316ec2da816318f2054c34c889b0f121a840b88349069a008c2df830705b616b42e38841058e127415f81e8893b2a6c44e8ee51fd107a60938019003e02c400885bf0b5a44a420d81e907460a5c281825d093a134c29193d720161aa4804489d95360bd47f4489b82e20d241a680230b7e0c1c16d85bb0b6a16b439783ed057e1dee163934f26311a660b1877b0a921e4c34c484187160e34466477b82c605c41a4940902c60df43c9877b0e121a623bdc163261a0d240b881230b764ecc2da815305561a841f8932f069a008c2df830705b631e42d6879307da0ad415c8ce111de1dec09680f5228225f23bdc34d004616fc18382db12b222aa291c98d23b6232a155c79d1519058e0a98c790556049c1f8894f09b2058c45d80f929c21d0c387838d265e252c2a68c8487d7004400c872d0c4e189403c812282c7253c26c838b23b5054e63c82ab069a049c28583f3003e00640a9894f120203f480c9167297253849c688bb01621d0c9c585230412250a0a9cc7902a60e6c0b143a380ee18ac9d8416386fa049c0088023003e006448984d91135054e0a9834918f2049c0088023003e00640b1891309b20e8c3ce8693214a0fac48d890311620e3c25643a3824e31e40a98163122613641a480110b76008c00f85b5003204ac46f88b1074a05b407c891b0d42538c33b85031d41058e1a480fd1151054e1a4834d0b7e008c0a9879d02c60fac45185b5003223540da83a287d705b41f543a398f2244c09380110046007c00c80b111621dec1c783a312351dee04f84d91b9a36d4a8b81c7038250f20b1c1530f3a0d2463c81270022008c00f801906fa0e6c48984d902c6152407c9157116212b4481416382a60e6c63c891306fa049c0088023003e006475e891b0e86058c03c928f09f6241c3bd85238aee11bc26c857d025a027c420949b0a46214a0b1c4d906920044011801f0032048c0b688b1095a240c31293b082a731e41a681270a160fcc0b1898d1226136c80c94b911862644463837d02a5058e1a4834d024e0044011801f00322274461812b11aa136c15688df11620e940b680f90b8e058c48d8065013619dc49d943c91bf476c211838f0ce2246c3c691a091870d242df8023114703f438b8f46913b0df409380110046007c00c839b0256136c44dd1db0ef70e84458458387e24cbc461452f84f6) (q (ReplayFast.packedGroup 6 0x24845f840d38742034a39fc03f270a4b1c39f4d15a19a3452698ca57071e26b268ad235230d2fc65f88d1504a63b0268acd15047634c25d3d08f174e3812692c61319a52e466928b911c31349616f82e11bfd1a8623786a099af0a7406280b91b85316e09a836c98b331640df8c5a993f13bc35f4c8d991a051a623ca03188e31b43d38c84988f311c501ca0319ae39dc64f82f105ea391c90e8e7a99af0b7c17182dd05c23a44725921d1be1280e73f8e7514060b9c1748def243a3a1264fce751cee0bcc6f64c8d8ae24ba2642cc851cfe392c17b8df0990b321472482fd1bdd321617882f31bd531b68d88c6d05fe0bd47244c6d9d0a0bc47294c47987e37cc887800d27f130fe02194170b56106a427d00f1e0a213c17c82f720761e9c715484fa01e3c1416f8ff28eeb15b43ba84c4902319b4a5f416d82da074c0ec8edc82db3ed40e78efa81a705b407c80d323dd1dce408884e82af12f425f86710136055c3b94c0b85aa2bc4377873898131d143c1876298070e1c9554bf192424b325f6cbed17e23b241208d1c97e3094c11d8d3897db35f478c82391f252fa6352937a97c7174c01a83fa97bf39bc63180bf1a192f762e781d71a3d2f6611c823d177d2f5e2d38be297ab01fc0de823911991bce37d86f292ef19b44bb4bd18bc607dc3164bb5997a325c1ab8cae8e9f1d343a7916f25f12ec635c941709392eb681e8bad20012ebe0c1818505292eb61ab8f8c97530a844884ba79e060b847794b9f858e0b5480049c1938232225c9cb9309392e660c085ef224647b42e24b93822e3872438c87123712e4617b8ee8971f003403c4b7d85c238da4e0c9c11e992d9e3988e92966b1cec46886b8965f3e447fc4b2d822e47d2595c04303312a6e19b82a91f5d283e40588169383075c75a448f8a1e123a4c8d07d018d26361d689a69313117490f49878ba62216354862f091a19322e5c1c526a5076e2f885cb03b622124c1c5f5224125fe0ed9376862b0c545e88b7d12b225ec05f8b6692f715ac4aac115028d250e0fd8198862b25545da850d0a1e2f6418a81f317ae250c16c82dd17a9250e4bd8b6716fa15ac2b4894306d90c562b585690a1a143c4bf898305b20b5c18a836c93072f645ea8955176a0b9c1748b9f243a2f724bfcbd917ae25fc17a8bdc92ff25545da856b243a05224bdc955176a07d44ac921d17ba25ec5eb82f517b125f62f6873a92f704644ac4977808252324b8c5cf037e17cc307495d8be218424adc5dd0da218b24aac95505fe2f62017c441005d25564aa8bdc92b315ac0a4495592aa2f5c3988bde92ab0bc45ec4943816602fc5c9827917a124de2fa9359126b520c33d4929846235ca492c925125234c411f8d4c925309541208f68924b355c7b7823d1f8524864908245049a08cc7674921924234941178d40924308d41238d12921714c4a898b2a920f1b7c282490389d613bc59748ef8a9e283a46fc07721f5235627384ef16591dde2a28777097912166b384851ad11ae635c88d5269237f417c8e34893b12747f48a9a890b12146b2449da932127246cd4bf0a09235635c934905e20bd47014823886648020cfc19f225a208a466c63526ce44b410c48cb8e5e1d92463cd5b1aa1230e2208cd69183062c51e48bf8d9a4b9a428c38924590c762a4831c805f00bc42848bd8bb63b7a455c381126d12c601d84b091531e3c8ca489b80d652b2448c2fd1de1221e1228890908f027c42344718f1e11c226ec57709b91aee28786ba8ceb007c33a45838bb6160a43fc065187d212e0b392428073175c01c447f807e4fea045c08b08fd210e2b28bf0907b136c9294805854e20f23b8c4e727b11af607a90c28d7714f49e546a18af2483233ac01d2491171e1c493868b0700ec1ff4537855e05441e6852922b9148e15790ab079e155c40f9183253d134e0d8832a89a307ec9fc44b18bb6485c0c644ad8baa347a255cefb03963aca222c9c10956111472044ab8386070464f4445839a39621f5c44507d6221c0e081c91db911162228f39039a075479f44459d663abc0ed8eba87d706e40df92dc87d305fc88585a9001608aa186c5d526890c2629e8572823b01cc08e41b5886610c20a9ceab1d4a1a9c75440c7818e1e4498180c7818e054c49881b513220ebc06381b5235626420dac0c7036a253c063815312624e7c3c98bb0836b031c0da88c702a624c41c48309026a0ef400885bf004616b43a5939f05ae0dac1b7937104da23cc8948bb886131c5c1d391670fa60d0c4028c0283d3025c6c341b5a722031c0a988c11261049e0ed81d518d9031e0da81e90612006400f80b10b16054c09383f100220fcc2d6878f061a13fc312846700ca031c04f88b7273e4e8c97191290db22ee445740c7818e0fa445b40c78f1e0fc499780c707d31e3c5cd939e818f1364492892d24d2217443492510f8a19c406380cb012e0a7442588e4861b0fc499784d9251e0c3404f8de117324e7c492892d07f22482186c3f1117e22dc2c188bd07f230949cf4309824e13642c5815307e20fcc2808309061a027c45f88b7119622ec2c19503055e111493488cd117a218c33b8463111a497a186c58b0a02006400f80b1024e13640a985bb0b6a2e641868de90f061a846f38677273e24f2186d39f12690c262c585010032007c058812709b2) (ReplayFast.packedGroup 6 0xca431681af08b244e40904f9193b627344fe8383207a0eec07e871713da27ec60c84e720a214148f285009f134c0c8c787130e8a1d8c3b093370df6489c7238af1125e45c44884b9f939a2e7c4df4f738a022d0c26d90509b9f3e447c48dcf164d2ba67b98b1307022ba27c8c9dd13fe0e0c4e74f8987120e3c56a4bcd877609b413d827904e60c1c7c690611bb63d545e6864e9ee70e241c78acc9ee30a1481e4981a24e4d72450c5c91cad15f63a1857d114226027b7c2df20013da66b18ef504723dea7a4cd631dea094c80b472183863afa269c72109a53d1e31d90989e833c3416f8ffa9e7f3c3c6ba82391f11254e1c889529c0b19dc7024f39a7262b3a77dc3dd07b63a4a0b0c3a102c202bc9804ef191a2332a772c3d507ae3eba6dfcfaf048a3bd24c6cca1016636fa09dc13b13193b8690082689dbf045ca664df1801637c21d4c677075137c623b8a6a86270e441894be98bea19ea421c11910852f8e6a292fa97bb1c5c6f84ac98b922fa244ec32f11390c7629e831c805b00b45ee4887891a2f8a379c7110de51a1e12f8ac88d07173c4434675802619d22bfd18f0d061a1c47380c719a506762bf819c94230e2c5084ac183962b02682c5cf1a0906260328188949b0e3c5264c33a546515405c8c3298a302d462847198e3245aa76ec1890fbd3b3e020812086d3161439083689d9711bc7654a0d855e3a5a26bc3f307ea135a3a7c74f141905461c0815096831e3c5a04523870a148a765c4c924413b061dd89c320793af607691929d770abca27437182760eb41b849a7a2be14c21b8c371134d3ace25f80c68dcf184c3734eaf87f24122755c33728953aa614290389d2f0e248eb493b8a8a189c49d90a69d230cc419b8a1a9d0b15ac0b24cdb8c4a336a741c717288539ee8e889a29cef1294250840324611f4e38b87d29ceb09bc7c64e67a566152a470d2db11c12fde5fb909e9c6b38d40954e6187f22cfa433c5dd10cd281e3848a069cbf1824226441f883e13248ec4e59a07a0f0c80e4e538e8a1e02725d12f0cb2282244acde910c9223e1a180c70f161c4c2c386250e662254447850d05a6005407b91fe9c8f1a7c063916e9c6b1bd44f54e1f81ba539a3e8c3850fa138361fc89e6875f1d0c84e413d8ea20ebc860813d2455382e2398a690d2e1a74a2885c5215e525a702c4cd25c9380e04d93c09bef03ec0914df38d663a726f7c4e10fbd2fc69ba850096e70cf4a0d4b4b9ac60f7c6bc4b498ada15bc1b54b0d8ada1d820abc12d0e860e3c0ab4ae38bee1cf2557c25713e9283e80e8e3716fa0bec88790628a531a241e585570aaa283a293c25710ba532c29485272281283e507835c93d70d0c8d9497d96e64532485c90b253d22963c9839b17e1040e26c870f070e49f4081867710ba229495394ca868b0a9c1a2493b89f6211e03b85928cb7178c4be44d7898a031a1d4c4d712750e9632d822304c90a967e483df1cd505a60b48b0d054a0ea20b4c3a513d605a442383a582e20e94557833b054a1e4c38b90b50e7a0fb41018c46874b0a9457183a523d22d2a423c89913d50a968d18171161a0a948cd89ea874b0e944f5884722d22c325a3c1711d250e965a383a516192d1e1d883a995c60dcc1d44a7382d6167a485c2af28cd0ea61d48b4b054a48244f543a9854a27ac4858ae307522abc1c38a73168e05ac1d68e8894e70ea4557913d0e820e1c4858ae3054a27ac5a4886910420f3415183ad217e29ca5a4c3a9155e44f42aa82a513d64a7c5a4878f1bdb059c74943a992162b8c15283a913d5242e15289eb02ce1d0c89e8aaf054a49044f542a598f22d1c4238b4b0712242c5a48def054a2b8c0968536854b211c5a5890b169237bc6f68aaf071204d43a583a727c20db45398717054a3eec6f8c0fd06864f4a6f7c37315c637b4a6d8aae92171e3c6f68aaf18f22d1c4238b4b1bde2b8c12b88ab10ba0d0c263922f121537be4238b4b07121e3c6f68aaf29ea29cc1bc93aa9bdb37b44238b4b23d22b8c38780f506624f9c1bc94f514e537b64238b4b2452205c8f48ae316920cc435e943f058a4a945394847908e19cc5574b418696486a423c3850f0e2d1c4238b490662148a423c385231e239c33888471681321e0df8c8693030e3c4c04deb830a061c84a4de999963c4c0eb90589b9b334c3b34d9789121212694cd291b2e090c1228d769b2f4ca47e34d299e223b841248d289b2737dc1808ee0908321046cb82371b25365e6cb8f0896fb373416e8b7c9b9b40041798e1e9b6b4ff496387669b431d2c1b74925924a3f247b98d5c9aa33ef46a8823d1ed524964928f8d0492351a6cec1b91e9136660dd8f409b2f21041188eda9b273e0c1178fbe9ab74fdc6ad94351f91356e80682311dc535161f983f5097a031a6a0d4150ec52f9e6b58d4f04863472477c57911dd2f4e5c186e297171d1c37f876097071a440638b8a8afb15f49df4b7f9ee22dfc6bb82331f152dfe12482311a8924a65bf89291c192dfea02892992520bcc1708fa89253383c16e8e0a924b08cc1188d78921324245f38b83047a2f4a484c90917b609245bf4909846608c45c34235924a08d448482331251242611a8f870492350211ac24b049a08d469b4739a3fa334c484873897e34a3407e8cd90f4e515a530c0fd14c1086e10d8e669243)))) (q (q (ReplayFast.packedGroup 6 0x4182210cd7919961b340298c19183a1084244825f0bd212c436c866f0fe648dc31c913f0ec2050434381e516fa4072258c25f096112262108ccb1af200d4029843320be174c2468887105620b443c87b9091208b41208f8d04d63d54a3f9059039617cc059860f1bb61a94144906089630fdca3f846a891302cc04c8ddb00fe39d2210cccb1af2014c2198f130842417c0609051005a10de11c8f8d04de0db60598dda805b1dd4050858b06da416401687d521ee02cc6ed88bf04de41849ae8f8c86db1b64050858b0bba3bfc7c680b30a02376c25d836c88433c4c665848d04a612c40de8f5502f702cc02cc2751bb5014e24488e9091201647e48d79084224ec442803f00a6034611693fc80a71a8c06190510da21b0c82c90610b9a014c3da887720b217c401f80b51bb6015403c81b70c19014e01f80a10b1602d46ed805500f213fc0db81e703f2129c25c8f55203a00d42e680a11832305c60d8c1d1d2604540878e370a961c2451980910a6221748a9805326b621cc42c837b10ae1ff44c18be90cfa25fc319914c80a705ec1f78551086e0fe4505805301a20382519c0990006395a442c93b0d4610846bc848900b23f247898e5d0bb620543ee88590186414436886c320b241840e885f10c192056789818d0d0607340dc9059203a3d549bf83170e663cca210cd790912016440a9051127610847e480a10b1613fc9ea803f00aa4c240fe8078884324ec40a8d7900b2122403280a104d2417c2468fc9049a29b42a886a320a2174c2c584ff016a544c2538ddb10c212ec984883120c2181c3178885089621f421090ee9277205482880a10b161412370c5f70dc120566bc80590f77030c7e446e183fa477a366c0bf1f91122602c830d9f9235e405f8cca80b30c343668e4520920c346bc87bb0d9a1b6482884890da641643ba86c5014200d421d85cd016e13641fd8ddb165220b413780590f723e34789823901311b363dd86a3061a35e4050858b20be1b8482886dd0d9a13fc82c90610c5e0164789881511d34124020852c80b307d401f807900b20154262856f028e20a608a8148902b35e471381d5101b40743fac11b0232052a370c4c70fea1b8405b827d1bb51fd60508203091202dc2758ddb1d2628cc02a8275023601e401f91bc8f770c346bc80a10b161414828848912050c366bc87bb061a417c66586d90ef10c363518ccb0142162c06090510dba1b34830830d094e13fa186c62f20b217c466587f5209244947898de904a60c3487787d48feb18bc2e4848d10521fd23f9c14b04be4b248d6477580fe01f43ba47bd8182332a3ddcccb1af202842c585050ef3030482844898912121c82f8e4520911dd673a8dda8c3b12242469051096b117482444a984ea3d521b6c27520c22f547aa43138e5a017a167c2891bb5028698180a0856b3f2405f8d78842f1d2c1b64213860638da108c4b50a950286050919b0425076621984fe8143084c0508135183a07641d39475068647348b391fd0c3a08a20ecc4a9056a04d40ec834b11d20b3c80e893b28a60844824821706622ac455f8aa883b30ad47e484a90eea42ec3bc8313203a47f40ec8e91145d07660e081d91eaa4e0c6654313865e0c4c5178a1b01ea1c3c9f3431385523f1c1898a9e8ef350c4592477589520ad47e489db05462a4c4d744a982e245ca15ac1351832307485d82bd056a12a481e9475034a03f45ee8717068647348b3877489531a8c1a6827904f609b41398ddb20c23e347aa80810c6a17d410e87f3102a19ec25490510db24e8a15ac2b705691dd61b691c90c3a1d5215ac9ed0eea26ba10bcb0f163a0fe458240a184261de49ee80a11f920ad434087bb042e40f43e981a4842f3f2434081b704261de410f8f8d101a129c116834d168e376c148828b20c23d5431a82170bea46e43f788150f562fa4a3b86af0f792d1e7e48681017a02e43de47bb93f60abc4ed46819d762c8c1568a2e856b1de41ca91f281431de409a80a121810696a198b2507222a7a050c779056a087c7c6880d094e08b409a834d04f209ec1398ddb20c24dd47aa8081255e17d431a856d00a21eec3f787f311da0dbc05087ab102a0b140d2868106661af23ded051199601dc28247799832307491b42139bda084a3bac0971af11a3634687750ef11eee31a87bd0f761eac8959355043206dc546c22d058529367a19058901b1404828880d169a133c5ab480d8a0241442738f7284272d1c546930304250d7e7608fb51f59084e5cf8f3d1fd250bc38b89eb239a03f41a192b9207a18943098eaf179a3f247f88a3f147228dc9f684e120a2256c513812d149a1d0c406835f042609927f8c3431fdb0cdc80e4bcd979a0adc13682730da63e34194905f03ca08ec7894b9f93b627b45cf8fe9239a4ae4312899d13ca0aa42708fc90dba41425cfc9db0e261a4c4ce8337203a0d0c8b5874d173d3fa67608fb513b52a365468b4687db0d241f64fc7838a06e40e190591de23c4a7dac3bb26ca40f20a8c12d02a13eb64ef83bb136e4da481e4eaf960a2c3c38191e31d5e2c72723ce4704f6502a7c9c2391af13e464fd91e902553e2613b8f54968f4c0c5a340d981b215ca5a3cf89168e306460e8f91285e40f41dd80fd0542459c38b89eb239a0d0c2a586fb0e024afc66991d50ec644fc09990db297a) (ReplayFast.packedGroup 6 0x2643da80072092126c05b9050800f444c0bc83ef0b06001c06f81191c6d10de03d9061000600b4240822d04b60f966bc8f8d0eea18d4167d4c1059501ee001807b07ca08b4989905f059e3c4a1f2c07b20be084c7c682411af10d7e2218ac08427332c6bc821306d90c3682f82cf84a635e2109c26f000501ee830905f0c5e000c0168481042641642f886a5159221f444090f710ae444c167830d19960d7c7c6864f26ba19ec6ed807b094e39421afc1f5290a09642f685ef20c6412440994811c6d0c36830802d09022b2444187b710fa0dec186886f1ea90c36001802d090209ac7c68d7900fe00a404c42cfa0c200b42408ac910fa43dc1bd80031e260b3c7c6864f1bb609d47aa81bf19a90b2e01982ca859f00b42408ac91102441478981771eaa06fca2c8d788427417c1098ef1000635e4016848100520b3c0fb82592221084e82f802d09023c4c6bc803304260b3ea628f8c848f14ac04c42139e2600b4001905f048e332c6bc8033090209ac1378ddb00fa02643da910528b246f439981190426418a123cf130baa4184001802d059e3e34123848104ea376c2ec864e859f17540bb82479eaa06f4858417784d6000a0b7c0010345000e319830d0006091c01f80d1048e000c2f4830d030200b46bc849b209200d47e48481059e4184361831720b217341f28f8d00fe026425c87b50f6610cc3d590f7043221ac2d1834d095a3d540e285cb2242376c18384bb018e140c0b7817706be0a443a743e5859e41846bc85ff1f910b3e12380030bd20c3401f802d1af2126c82480351f9212041678f8d04ba065c0fc83e5050a4f52167c07f13020262001c247005a35e424d9049061a3f2472e80030f6a441440a400380064184123802d1cba35e424d9049006a3f2424080b50132376c03f82ce8007091c0168e5d1e2635e424d9049006a0c347e48481102a1f543ed837b0f6e02d404c8ddb000601fc7c682811eaa06e49aa42479f92091c30642cf85123e32123d05f086e41642e48fc90d66091c186802d090235e4126848920c212c47aa81c50be60b3c7c685ff85124f52258c05703ce47342ff4489a0be00b41868247086e35e42448fc9049a416435984810c5e17c4564887d0f5a0dec87b88570ffa12b47aa81c50b9633544c186790562376c7c683871ee112b601f805703ce01e2244c30d1f92122425a4437848e2344186431788c210da167c631252e46e2123d05f1f923c4c01684811af209a41238f55062e416435981d1220e18bc318906105063e32123c0331f92091c2ea802d090206e425687d50fba43dc3d6933f059d0c5e1868f131f92091c9bf81f110ca073480e831702323fba167c0b523ce0b3a1f2cfc91cb20f9405544a980f2015c7aa81c9101910de36386e0876f1b0c1db43fd8dba118428240a189ca240a02cc64b28ed014e45e87e0805b35e402983fd209201642f3802d08ba414405084b10f7502861fe9049005a4ccc82c805308ba414402c85e7086635e478980a1045a397411c91151f1a418413786ab1bb609ac6828f5481430ff4824802d266641646bc805308ba414402083f101421eec2e78d7900661dd421b87b5220a347c0ea81bf203a3d540c18057219246fa21bc4e5013100b66bc8ccb0d9a0ff4824802d00b2097c866402d9af2332c02c802d0d99108637690db029100b67898d7919961084060802d20a110867898437199501661fe904900a610cc6bc905f08421174999861d20a201643dd81f521c9115e03f86311c6e193401890ea80b3416482f90510d6235e4789825308ae3d5402c82690dd229d202cc0b700b1115e0df897125e65162210d05f1af2332c36683fd209235e40298421199610cc050858b08ae414422d90590b9212a46ed88bf20c21a945608f5503c64392254c0b31af1115e3de8d788843332c3668f1304a6332c21980a10b161ef4828845b20b237a40598ddb117e418435292f487fb014c6bc842107fa00fc2548fc90912417c0688053084210cc1fe84a91af23f24244905f0c66118482c85cd0142162c31c8f8d00fe02d46ed845720c21ab42f8935d0fde21dc3054639807e1e12319cfc90c1b35e40619050891310cc30e85d3110e093441580c3097202d4441905100fe376c2448f8c89530ff421084a920be13fe2f484b184be3382254c3fd0842014c2198d790c3a12a4828846120b2398c443882b1106174c050858b09722b2403e9061117e376a254c4a904823e3413780b71bb512a6443882b1106174c25c91cf00fe01f4167d061059e3e321fec4211af2014c21980a10b163c4c2ed84b120be0ff47e480c320a2118482c868303a21f7442c80b526b6376c83084578d864b9a1fecd7900a61084258905f1e2602842c58c19183a0ff411c8f8d04de376c05b90510db2115c27f850087fb35e402984210962417c3ba8f130bb610cc050858b1832307425c848720a21b6422b84610a02416427f8f8d0c1a41842f883fd0c6606fc25446338c6a447c0c643fda0c218d42ed81791af200d41f78ddb098a193c2b787ef0292444c87680dd07fa1bdc449460d917e09dc6ed8f55037e06860d087d5031913fe12d923704e222cca0644b9806a42841fd44b19e2600d4219861d110e094c415882d11061ee404c807f00fa3e346ed848920a2030c1378fc88913118414490591592)) (q (ReplayFast.packedGroup 6 0x334405f8d7e837330bc64081b9192530be65690371dc5306e24d8268982f4984a7f804304c12fae78282eb1fe52fa604991a297b31e9c8878b8f02412f461268fbe971f00545c74a93855a2a4a5e6c2ad24e52e7e19e9288965302b459447738ee6450a5cccee520390d1627783449147019c451447188e218943c7827d26092d1e1a58738965310b444d4b1980ce397a473c607111f0d0c865457f8afe1c4c47391c5111e1cda564c3430e2e4af2560c4d916312afe39a887a95271634274860928f529d63528fd6899b142486e42a5a24a3b820f7cefb0549032626680c8813307bc04c44df8a9e137a4c4d40f13111ed628787b489630bc42584987849a261a2a1c3431d050c762a1831c8de71d1c3794a6d89e2382a447c613111d29861f88b9894674e5473b48e187062382508c33f14c11ce63c7873894171c548e449c386f23aaa4e0c37322951d7e05780c70ebd2636965940d0f8d24d61c48934930325c40954851871221424b8d21323a1256e40782c5297a4fb249dc4d9161524d61e68851902e214486f91530aae15549d44805830a4a2c09c47bf85464472299c4eb09ca2bfa064c2a7012e027c23780c9100a1efc2ab85329207314462248ed837e324a474c71701fa0d0c19448d58fa604aa416c9c310590ebe1c183ae848f4f349ab8246917f1c5ca5e48bd84424f3a459c69d25f9221e797836c910b0b144074431a57e1164218457d825a15f2441c0bf018a35ea43ece6d1a1602fc630486b93364db4510482d8b8e4e2455145c78b8e4da44db481586864772323d229102d07a6273864703d120360608ca28fe702f40618c2e8fbb030467547db8fb633d40608de68fb702ec0598d8886bf17241af47ad8f5a34f405d8ce88f5b02cc0608dba897312e43d647bd9b7208e46d447858f0a30ea3ddc4cf09ca2c5a3dcc2f720251ed6098857281af035c16947b3a8be1f623d6d04b1982110481f4785992e08e463947799f0a08e47854397825e0e5a3bbc3f307ea3aca045c4b701151dd60a391a3282109165df8be5048a2e1237bccff1ada144c6bb46e99a9a03047df46e1897a1ddc2159258831b28240c646cd862a2f645c246c98df6469a363c5e524e11a1e7858d7104723e1233ecf051efe08e46b5467b98ba3422319c6691c9501ee03d8ed91942075c7e043e58c66317a0bdc17b07c915262a494a08c9f3e0c7ca8d6e8c7f1d14974463988661412319cd090166366a30ec03f27f1182e392860a8c1b1cb4089860b97d605da297c7130a5e446a2ffd18f04f646aa2fcc4a317e1176628194c90a09175664b8cc5048230ea2d1c767259214d22c1c4ed11a914ae1a68af0897312e48208443197d12e621d843d198512d62588ee705c237f2258c2df05ee385a244c489138112b66eb8ced04a636a2254c2531ad5122624481bf039631ca244cf0b198606f47a64457a09a3c241298d6e886f1d1c8cf863e87cb26346a6436d821e152a189cff71e120bac71742cf81fe059201cd11300710b2e06280bf1add091e08083288427011c25141d181ea28420e7c767243a14d20c6c60524b105ee0bd8c3b016a312a0bdc0b9017e33b20bbc89f00f102662fe831280f701ec63981dd1e1501ee0e881cf198500ee2f885f51e9900b608d8e8e805310cc20b40078bea24d49b34003800600a401d84ff199600b46bc817b005a12040018007005200ec12f84ff199651fc82c827700f63d5201dc007000600a401684811e2605dc0db818d199609dc7aa81bf20b243f4219845f2092026401d85db07f63e3441687b91af208e4165418d9e2606f47c441779e2600a40038003005a12040bb8ccb01323e346bc803304720b2c3da91051a3e06342e7904920b2080c22f90fc82ef05dc82880c11af105de7898029005a120424d90491af2176c04c8f8d04720b2c96893448053000c016848120be00a482c85c91af205dc12381b70426332c1679051094a1ac42f79109290a507c11684571f190b3e00380030426332c0bb803f048e06dc016905f005241646bc848104fa09c46ed8f8d00fa09049c087f10f6e443401a84b50951091e001800720be00a482c8d7904ee3d542f982771eaa09f46ed82711f1a18c412088ec842735e41b6800304fa001a03dc02f209100a682f8007000600b436485f71af205dc5e8807b0006001c1388f8d048201fc01684810052091a0bbc02d1af2417c2408f1304a60264a6b8f8c8133000c138800680f7332c18b845f0949001e001802d090201ec00384ff1996026482c81771eaa35e4017904902f7126c3bc4177800601ec00384ff199605ec6bc4099800601ec003825f28fd001e0018f13000e02646ed826f26390266789809920b205dc7aa81bf02f201ec8308003005a120402893590fc2209c6bc87750066084c05b90511d26126c82483ef0b061e9406f81151c6d05de789800702ee4c72109c0b3199502660038f13263a000c03d8f13086e09bc6ed8d791832307405980b719964144749820308c2256c5de810f0bf20f6c8e440079e26001c7c690610c6a000c01684810131001e789800720b2173c830800304de376c0bb8f55037e4d643f087d7268635e2003cf1320c2000c0168481000e0f9204ccd790eea0b3a003c00300f63c4c21b802d090209bc6ed821304d6080c7aa886500a246f46bc87750066) (q (ReplayFast.packedGroup 6 0x1c5c1a183a10e76462c4d28607136242e41578c92873b059c1ce88ad115e0aac07e83430e020e844d2813507c70e9c26982288743059c45688af075615342ba859110d2208406980ab07060dcc0b083cd13622d049f6439d875615342ba859110be211437a914301ba0aac07e885d01a602ac1c4924f230a157c338809b09ae0d0c150812124c2058452d8ac90f1e2d0439f8bd9174d0aae1f183a101a602ac0b3839d05550f8e0b383ab0a9a15d42c8885d22a6461473d439d87120e1c4d142ab875615342ba859110be211406980ab055605841ce43a182ce0eac2a6857509d2290a0b0c54d0aea16444348821055e0584485439d82ce0eac2a68575025649fc4d842ab8e96522c4c883ab0f1e46949d186f50df6194c8a18a63168e03748ac8fee82c3548c1e740d382e20584069839d05560eac2ba918516e6294a1cec161067603f494d8123216636f41d542ab82c20e7406983ab0a9a15d44d483a1136213bc2c7885f108a0eac2a68575067603f4091811f00e6037415543a182c20e74069926f135105868d1816087371d0c38783a082c305841cd83ab250222644d2439b873605821d0c0f5025a470c0ab439b97ee0eaa155c77b0a31058652183ab0aea461444c89a281a7034c43291a307360eac2ba82ab0b1a21748a9854d02c247441f183a109d349fc4d241618756290c29389a307420f8a069d1a307360eac2ba82ab0b1a218441884e90a9a034c5218a931146149c3388a4702c2268a069c3ab0aea163442e91530a9a474447288e301a649fc44a439ba3460e74155878d073622541f18864912b0eac2ba858d10c62234430883109d21a8c219854d0b160ab43048b19193e0fdc1fc8645297e26aa3c6c2ab075615d48c283ab0aea1634431888d10c220c427486a3086615342c58a1110ca0ab43048b19193e0fdc1fc8645297e295238fcf3327363fba155c2ab0e3e0eac06e80e911261dee1a486f523461e4c4528db51a151c7e1d585750e3e4c344d8471fa3f2296c8c283ab98f20eaa28dc733112912ce55f81b8876b1d2c8808a950f1e46921d5c3ab24121c7a1d5c51b01560eac52c89af06e61dec52583ab14b2146c0558381025a1c7c1da93bb27da4edc04f8a7b0d3e1d14259477b8756296428d80ab070203d41988b748e3f2a1c1d58a590e3e292c28d80ab0ea31d0c1b9913c8e3f1d4438f9241135d1d4638f8167135d1c7e543851b01560eac52c871706e6256c74b451b82e20eac52c83490a3603a4207879312ce36d43bd8a4a8a370d2466c811f01ee035c3c98a0e87574c2c47888f30156466c4d783ab0a36292c1989503150e48a440b8aa1079e21941578b411509146e1d580ab01fa1c5c1a1851b074e21949f6833720463ec43c782c28757466c4d780ab06fa0e241c28a8714961d4438983ab01fa0d0c3e98a670e3e0cac43293ed14f60a3c19b8c608aa73bdc17f902087670cc43d7439f873e31e453f439f873e26b40b391a314ae0e7c4d684af23e203e40b3809b06fa1e3405583b314de154c53c84d914922a041e583cd065e538c9f64a818f1a0dcc0554a49902e207c41f918326a1154e1cf876b13590ece1cf89ad095e4a143c680ab2a26217441f84eb0aa20e7c4d684af013647c499d85590aa62a045418c0307662922540c39f241226b23c6c39f261a26b21cfc39f15061e345248a8123d2295a540ca81261602aa540c39f15061e34524885123d248a452b885d150247a452b83910e9647e4a7783310d7a0f2c16282e5255a39543988e489503024c29881688f1b1e3420780aa8f1b0e7c541885107122fe43c78a810f1a21949f58f008f1b1f4c3c64bf98f1a0e7c5418389068646948e685df0fa60e9c71d478d8e2e0e7c541814d14ae34c420780ab10a20dcc40783cb058a0cdca5e8864881f05c4452439f97f202ac3c68c0b14920e7c3388423081e29e2605cbf901560e6452b82c7060e1e341a48171181639f25fcc67314920e1407a878306622dd45fc8a568d6f0a7435b8dec99bf4ad466f8f31047e3b4a66fc23704a23e9253acce3037a3d92355c6ab0d4e3ca47b081bd19bd1ac63588fd31fba1a9c7ef46b194ea1ac43558fe294eb29d47ea4ded9ec61abc35a90888d6f1ab435b90809b5f165c48340ed81da1482679ccf319ce09546d74cf384a2093c6794de9846233ec2898d3a9b8b092411e8e070a263daa508c39b142136f66428e1f18d9340e12a8fe4973f1e4c5cf4c5d98ba344233dcc5d1a0619ea6ddc27104de135a6dcc0ed289904fe09f82251b41366e3b3825f1a15186630c94f299eb2bc48d382d48963385425882f305ba37e2571c71515c52df67158e1905ba388a59dc1711675158e2b48563257e4752507ca0f16fa33d26b5d1d525fd347e872930727f2461a4a9d30704d115562aa895296770d24a0048a596e62292270c0a109c1160e1c98c5a89c3160c59d84e1169933de04f8e04985f30bc8a349039b8a240c05c80bf19ed32e67a29029039632e2685c49d22f61ae2682c61929f133d6a038e2899d70bcc71f4ce187e60fc42314cd580d637da668c5031be132b638a94f09927191464f4bcd89da2f32630c09f1b79317e2bb857502d12b0e32c90ad233a2b0a617c0eb25324ee48644967a2f64b5416941d18e861c3c0e8472192ce401a0dcc1b9185e40dc3904c519f9a) (ReplayFast.packedGroup 6 0x62c7828eb5061e23ec19d906a84cf06140c383671676024c0c08f751dce099c0c582ab8572235a11dcb3b012606140c0818706ee0aac17183591dce08ec7bb8bad07ba0e763ae849c82eb05d429d435985c62cec0498377030a061c1b3818106ae213c1ee903c85c72cec0498377030a06040c38f751d8e0b7c7bd83dd17590aae59d8093030a060496542678302061c9754229a17e024a103d3110469055e3c983ec82171e9c3789416818f093c76640239676024c7818b99046e3df200fccdf12420f8472140198eba08d2008c0110b7616b408580191676024c89487930eea317200cc2290b7e008c063858522ce042c8d182db22660fc4997859d105a0eec00c891b1cf224f200cc0110046007c00c8157122622c4487936f11f9055e0ab82070ea222da103c15723120aac4984157818e0fd41f988bb1202247c13380f50e1e131c0ab410b82ce05c40854113a7ba024a085c173018e16148b383f100220fd4011801f0b5a00644c8859d02160b8c41683bb093e4a542788811012644a49af83790cf9042e0b980c70b0a459c0088023003e006408583590226081c5aa83a30a0a198c3c786912695081e063859d022605cc2c2916702160d642df802305ae0fc428583f3259e0e7410381150212406c2a587251725081e4c885bf00460b5c41683bb040d0e76063858507e2142c1f9811b28d21cb480d4113818e16148b3810b06b226442df802305ae004400f8019056e17fc1598dbb105a0eec5aa8177073a050470e8113040d0e764c880c70b0a0fd428581490ae6045c3ad87591b350d664c880110b76008c00f85ad0032024c894935f06b217fc41683bb17da1b6433743599322007c4c680928217031c00885bb0b5a1ddc6a2810b051209f43488093225219bc4904235846a0996132809285c7253c10488ba85574a044964267929e22ec480894b1402247a114c0110046170c0cdc75f095d044e063858507e21cc49d787332606044c80d410b87e22cec063869f09764864148828f04fa1a442c291670022008c00f85b50b5a00644c8882d02160d2c5aa819b0c5a01e4270906710f61f7c832844111b9066e063858507e2004428583f319c21834232410b8b7e031c2c2916700460b5c1f880110a160fcc0cd942709c2338423283a30c16042c46882078962213a0cdc5bf018e16148b3802305ae004400f8019093a2d541d184e120da40d4174900282ef099c0b1809282bf408471c82f32075034e1a082068127024c06987450756059c3cc93b502be26541cf80dd29de259c954889281a7024c06988f911ee299208ec3310a4502ae1b98536812702ac0cd811d0756024c0bb89a505560e7c8dd89b1219e05820bbc0ab0126066c4d18331023a1c4c2c383ab06fe0b1c1b9852922c2269c4d8839f13561a4c3c585091a2a45f4a318ebd02ee146c80e40938156066c08e83ab04520aac1cf80931486238c1c2816114b61e0c2bf4093823a066c93080e30756491c8d1809307690aae075926101d645f468a8a4315e23fbc9698331165a3852114c22907020eac2ba854d128e0dcc0b0911d02561a4c9f640ab823a45a4055419b8ce6047606983ab13660aac42f8869108a20841718a770aee139408e8171015642dc1cf854d06b20e741fc8a710336224c06e83a12a02293ca23951110c90e8606982ab10be0b8c53b90b7073e0eac27288450aee0d641ce83f914e2066c44980dd06e6498452e419b875615341558863111a21a441080d30dea066c1b9952314ba42e48d286450f1e2a2415785230d7e239c527419b81a60eac0cd9501149d066e069819b1592219499a8a88873b0eac2a680d30a2e145417d8301253a40441a18a4e86b30eac1cf854d01a629dc2bb83f7020e145c28a888905f60c041a1929d149d047606989b305560b8c53b885f108a0eac08e8a7106b24eb41cf43598a2223bc1fc8a4528420c04745411d81a626cc15582e310ba437c47b88f9185e0e7c1ac80d3277223dc47c91f9028a2974864815d023a03f45274359875615340698a770aee0aac42f88451366037407488930a2e0fdc3bd80ab06b247ac0b08a7d19b62a221acc0d313660e048d18a5c85c70aac42e90df075642dc1cf857505c6034c1d580930412053c52e837307021694485809b17c22a22171c3ab216e0e7c2ba80d30556217486f82e301ba03a4449877b0156468c52e837307023a4c485878f15110b8e0698cd9028a293c09a92828557034c1d5909f0a62544c1cf8a7728c629c2114c39f03e31c0c8bb41ad8c3606b2091c85107120f2a08fd4172559034e06990b7073d034e155822901a602ac1d5854d0aea164442e885f1016454c42283a10e860e0c3b6876f0e121c34385839d01f20dcc44b832f066e047c091886501ba224c28b86f50df20be417183ef0e760d649c281f102fa18d44388e40873b034c055839d07560e0c11488af115a225c19b886508fa05844d843a1873a26941148898873b0eac2ba91850a9a49fc1558a430e2e08a466c8343216a037444986f50e764e146de42ab826a051c114c0d301560eac2a685750b222174155839d07420e2492791850abe19c404d84d707561c5c1a182a10e76462c114816114b508a604d84d7075604d404990b917ae177411443a1873a0aac0b383ab0a9a15d42c88863111a034c05588af115a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c386812b27c2373c1e7952322391c2614e83bd0df221a44108167045a1c2416189cf0fa604ac386c3872a491c2e0b389ce8e130a741c18375079a207c8c186f982e6059c4fd909f216e27da37bc69305ce381c11e8cfc8de30b9c67d43e19676064c1f046e19a0e092c68746938d2635241188d328d27092411e8f6687d30fa4124823118691a466658c9d047a3112344d40d1a810fa661b823d19290f8659d809322b24c4434483e915660f8411a468996764c4485c451396fe1a249e386f7046638242898f808d1337146f488c68cdf4dd45f881751af640d412a906887c71c5c080832a802300441f145638022158a331c0111ad518ce0088ac28c4700449f74621802229b230dc0111009091e0088246886f004421b418d80220632306c0110dc1171600891b68b87004438e42cf80220b3a2e0c0110c6504f6008813c8b7f00446e645bb802234922dbc0110e7116d6008919c8277004409d45ad80221d3a2c8c01122b503fe00880fe8b1f0044777455d80221572092c0110249163600891368aff0044528455380224f8a080c011020114ee00886208a5f004491c45298022425a28fc0110c45065600881948a370044903450b80224752274c011227113860088cd289af004450444d38022465a267c011223112ee00890c8896b00443aa4139802204e2258c011215d11f600890ac88af00442e24025802200921fac14b28324334a7d43dd87ba4c9a1f9c011200a44e21f8ca0318da4ac4642435986b2115a1f6d04b04aa36121acc35904a2095469043d79fba3f0412a8d5487ab364c76c43d387d2081a1dacfb71f5d0e7e1cf900e843f087c04943ab84a2095468c43a187421ae21d1c4330c590e860848c6c873f154c17a82f11e35036624780d8873b1614280817518550dc6768824f1a850d761ae82371f250d76789823d1a550c361868f131a560954798430d861a09441278d9086b33c941278d8685272cec14942e38a3e481422990d685572f0c5e2857285270ae41f4417583a205d426784d91699074626d84e709de2d0a0bacb5709ca2d1200ec03d2921005e0ba801705560a8447f823b123a007445c90b7129215342ba91f1095e0df490489570e1e02bc4a284d925e100863318092803b005c0ba823b05420aac00e90b71291007648e801d025a053447f82c70302061c14982e30042255c1dd874303a23ba41ae82f90ee50b8e14988ff01ea247400e814d058e06140c0818706ee024c171895707761c3c8fb82f105fe200c18842e38b8216bc8d58e47231d0a4e0a688ff123a0b1c0c281810306061c06e82e311220bf4149873323ee3ac4776834b0776236c2ff81c51da90b8e48e801d029a23fc1638181030e00844ab83bb17220742010c1870f06400200ec37d071e46ac4ab401785c605d4010800f003a061c00b83710f1e0d6411d82a1116a22c41bf82c7200e3cf41dd435985c61e3c1ac8093030212bc8f882791cb90d6617181850302198c1ac437186e20e7415582e30f1e08ec0c081871256427c42f88450e3d0e76171834d06e60e043c78f3d029a05d415083bb20790dc6171878f0302061c3818f3286b30adc11742e385c60dcc1ac8181030e0dc49568b671cfd0dc61b98371030a06040bb875d00050dc60c0818717250d660c28181030e22740bb875d1ede4c5a171c35905c60aac11d8939116a21441c4837105420cc447d4371879e0a74131435986b20cf417182ab047624e42578799013602bc49588a7124d0d6617182ab06b20cc41508919070604ac3cc816112190d6617182ab06b20dcc3cc8371112e26121b8c799070613bc15786890f5e1a648b08c5f12c64a444ba435986e6264c15091f112320df41638528867b08ec49942e3a356463c2e085af1c8e1e0c3a2852f030a06046ad809285570cf41558745291624bc1ac82e3030e1e0c8b88ba8852706040c3829286b305d44a6833d8f0e0aaa149c2931c290cee36c8176855731e4155430f86e63a5a159c2b301250b761dd89c0855700440ba8021001e25344c782ab07120e1c1c188c5122224bc082874b06e10aae0ba894d0556263c131829d05ba0b8c5d4897d07910b8e1b9823b125d0b763a08743291624ba155c33117510a4e0c0818704cf12c425a4263830a0604a0592cb012508be1318921012505d60ba81850302061c133829d07ae0f4c117802305e20b7477942679676024c0c281811242356c0c0818707aa0e7211dc74b291508be59d8093030a06040c38f1320023e346ad82df045e0f4c5cc4175830a061c1b3817504ce08ec3cf892e84cf1e5c59d8093030a061c13383771759099e0c2818706ce0a4c3cb8b3b012606140c08f8d04ce337a149c185030e0d9c59d809303020a4c15586611246345c04b82e51a250aae3cb8b3b012606140c08cde852706140c383671676024c0c08267057a2482133cb3b0126060400e86611246263427286d9264905d60c2818706ce2cec0498181003a08ec0ba8267047a08dc14982dd131a34ac1ee8d1885272cec04981850302061c68b42679676024c0c28181030e099c761824303160aac7b34267830a06040c182dd05ca3b147648ead061e0cf447d4175830a061c1b3893323562cec04981810306099c2db8293175e12ec420817509de24ba133c267030a061c1b38b3b012606040c182b911ae) (ReplayFast.packedGroup 6 0x131c26587a9083a0e6a1c9c4af276a02a4274436b82ce277410480f5025a489458843118f220c42049c393012508b6116836a884310840494689845a1a22103c22d040d0fd611683f4827f04fc04947fb917a024a3f1c22d13191f664a9809285bb0b7404947d3a5c2024a3e4cc1701251ece60d80928f5f2cec04942a5854a024a3d1c22d0f651dd611687748c7f18fc0494797845a34521dbc22d076d17062e08092827b04f4049478da5d2024a3c5c22d1b690e961d280928f0f3234049477f92ee024a3bdc22d0fb11dde116940c8ee708b4a44476f845a52023afc22d22211d561168aba8e9f08b43f14743845a44523a0d4f501251cfe50280928d831b040494739845a51fa0c9c22d03251c9611694148abb1574049471fa7e6024a38ec22d29dd1c3611692c68e13529c049466b8cd6024a37cc22d28311a0611692d88b7b08b42de466fa54a024a336c22d270919a61168bbc8ccb08b49884663845a4b2232fc22d0ff5196e11691088cb308b488141e5845a079232ac22d227518ce11687a28c434304049447d88fa024a2efc6590125097e12f8092831f063c04945a3845a44a212ec25d0125096612c809284b7096c04942238446024a110c221012505fe116817e832f08b40cb45998caa024a160c2c101250ade15b80928a3b1994049422b845a08aa134c269012510e633480928323064404944358cbe024a130c26101250896112809287a752d404943998cda024a1c9c343239a27ac65685df0df6198a188c5990a421c0c9978b8b06221d843b380450e92126c90086330a390dd6331809286234c543839186857f1e7c0a8c15106222cec049839307320f4c72e839902a20c4498689fb07260dd45b08b3b01260afca0e93a315f2440c138826f071e09b433742bf82a22cec188839307320f4c3b091a9161a1d9c15f827104d609bc3a482b9028e4dd45f887e3147a04540ba8edc87a74cc42d1439982a20e4c1cc8b3b012624941ae83c785720f821ccc15106220e4c1cc8af91676024c1bb8f8c87332cec3a58135274649846d08c5b25b251e21c9c79302a10dd68b4815086d72af414a40cd887210d4066431182a22cec049831115f20ddc3c98002862305441ca815107322d8498689fb072604ac1c880f50e1e1d2c09a836b18b60b14a7690dd16ae027c1ba83c706220cbc55b43c7872203d43bf439382a24c344fd874b026a2cec049839318b60f1c15c826f04e20f84460946116ae027c3c98db0878f2e7c0a8437582a22cec04982b904de0f844608daa82a305445b0874522ea05445b0898b03290c162a9919085bb19a4319429fa892024a0a8c29f02a105561989229231905460aa812b13f60b7457c8b23066205449de809285bb3e440aac15502a20b0e9f0809282ab27ec5918af906e605543408e9682ab1c5c57c830513f50546591837902aa27ec0a882a305ba2c8c1518379045a0b0c4608ed926220f4c0c990b885bb4eec5b08e970fa62be20aad14f02a305444fd815523362be20aacb2306ea05444fd8b2323e212bc16e827905463f220a8c15516ae04ac07a8b23070a0a8c0a88af9078e0f3440b92292a522d821e3c37916450546151837502a1055609580f516460e14151809f02aa437c40b8379078d13366568617238d0a7e257898b053d11563a587830f221e4c16e83bd24c203a4071832100260e9c2c74321868603f407180e901ba42dc00b814d09d20c846e784cd08aa2bd48c288ab24f6317c2638b530c4211cc53544558e2e15d4927909f11264614338885d0dea157c865927b01362bbca64937517c616142b38454899b2d7c57e857523d604b41b98b5b0f920f2c19b8b2914810c8600b84e90e2e0d0c07e832087e7533c0494321874e0c821dec7910f26005c16e8b23216e1e0c58f8b270aea46149408ad502560b8e09a874b01fa0d0c38b83a700220cac62d87010cb606bc11384e90d71053e1a180fd0242336438985870a1245f46dc82e3113e1c140a784bb06d2134c2664305910a52f216bd10105ae16ac2d987110c5a1cea16ec51705ba1e4c4ee42dd8f0605ce0b989ff095e264c14fd3b501d2038c3af417382e61e4428b88c913f61be414f834b19aa0fca14fc1730ed21e4428b89fb0df20a7c18291a302560ef44e7917b05b90c161a193e1188d0a7e0b987910a2e27ec37c899f066e03a406e809322160a7c1bc818b0e120c143ff881907920e1c09583431de91c261628709293a03f438b83430a864d8c76b4709826a368495b826d1db11be685b89f70aea15348fc8cd91302273a28bc4af014602a400b83b589d24ed20b9c1670df221a4410870902e6024c1da899f0a2e0cbc9f4451786f22a6a1dac76902ce024c1da93e9066223521dac3bd0e16373ca55417382ce05cc4fd90b713ee15d42a686f910be21141da82a9133e0d2c38680dd022a224c28b86f507ee28148798e0d13dd1c364fd834b216e27dc2ba854d119221b421086f50eba1cbc28a83f729ba279c26e94bf13dd108635c818f099d106e2da873a876b05cc384816713f642dc4fb85750a9a1be4434882110be2114386812b0e2e03f41a1842101ba03a444985170dea0fdc8658a0513de0fe44f3862b0c3e106c4cf833707691086090892908422cd2384c16702e627ec3b483bd216e27dc2ba854d0df221a4410829d0e12)) (q (ReplayFast.packedGroup 6 0xcee19d87a8900b34d46a582311ac50eae1d58d69049e3bf2401c23f1b211ffe69a82371a31031e0638d3e895b33cc256470b9f92340c6ae4207840e1ea2373c6dd0da209a227bccdb0c4a13dc87d80411152111ca3945b98e161bec38086c117061b9a2d8c5b10b711fee1a185b68ddf1d8437787668fe70e1c1e78817103e454c8c192c122991f76382917c8b6f1e3c2db91fd0b5216e62dc86c08f9b0e249148817154115763c780210ece1d8c38086fb0e9216ec2ae47c78c7a499a0a7c0eb029d008e3a28783004518fe3c1863e87c741ac1f1441b802e106a350c4ed1631132626486a0814f029c3fd47a9a59609823c3c4bb028d18360c386ed08ad170e30685c289232134419884d1076212441f83f90af212440598eca8e171d843b391af0ddf1d1c2c846c18b22142c3b146bf80421b8a35bc2b70db20c32134c7c704d11ac60df8c8a8cff06142d885b90c7a28ca2bdd2cb0dae05da22ac57b19490e7611a86f92595058e03180248287128432c8162817b050c05e8ce50186365205ec0bd24b5001614b800508aa0e746244601831e09a2207c0671bdd0e6e14b87df073a103c6244297852e0e6a168cbb11a160b4424e459584863c822bdc24318ed134e1218f1e899b361c1258d5289970e642524455881e335c00244218c321382207ccd70fe50fc6991826d1af50f9e7468d0d049e39321e6c19507750f2e1a5873a820b041406b43bd821a18021cfc4d30f0107360e68ca8873b02f405b8c36852f02ec14b439b9b8603143ee41dd82da07740eb8ed687271bbca0b41dd83ba05b20a1ce6f1a1a02d46cf40a3825e12bc0b380a90146050a1c6c4e517650c861b583210ef90dae27284e702a10c86190833d14d213bc588433d85ba2b02190c151161e29a416ec4ef09b62c5a0a1c4e90285036e06d802485af1d2c62d429799ae370c0598d5283371afc995859482bb1ac435b86b31bd9055e2da90d6812708840464023832a1d82008c01102e2468c3c98349081e055c1f3812b19ea0a741a487930f5e0ae413683e12632008c1bb83331451004663c8093077a0042049cc79002e05741bc809282e71c4438a80a18a1611f43b24093812605cc0a8815d014205346e790b706e62bf457a8851249e548c84f927b25020f3c338885d15de04ac14e82a90abe03f41a187171452026c5bd81a716521fec247829709d20da411184e108410286049815108aa04ac0ae90b702e64984074837906622fa462f82d72172066ca4685df08720d2c2da93210a0a0284a8f902516be39845a842d7a56219ba0cdc09302e605440ae926106f2066c5f4845502560cc407180e9070a053485c85df087217442da839f07420fc424e8361022a0b14a7682d70f921af48f28279148219fc0ba8501189d066e09a8117028d057604990b702e605440cd845502560e14198815c8337024c85b817302a205346e7819b13262d7c57e854d0aea427c88e885d05520a7486f8a410b4a026c05a836a8337024c0b98151029a373c0cd90b702ba0cbc42883cd053a0b7419e8af50a9a15d4927909f24fe19c442e812b0abe03f438b809b24f60aa45778a2916521feca5e81a7091e0a5c1b4822309c20c84210436b82f63424194c11500d601c426742dda16e461445591e9101e317c263812b058a0e6425084a501fa1bcc11a82690ace15843218a608337066c4289464833742dc5af854d0aea1efa0aec3cb22c221445af4093a60600460a880170022024c0ae89eb01fa0d0c8e686fb0e02158c3c6819b06f20ddc56a419b983230743b18a0b0961057685b812b02ba066c57a8afd0a9a15d41c3927f0e161e1c1bc87be833704ac0ae8331216e0dcc1bf819b22c22d7a0cdc15d0ea204aa0aec12b216e0572049c01102a242dc049819b02560b740aecb27163e2b54163815d19ea4a1a16ec1510022024c0cd812b216e317c1c982dd15ea2b9c2a6927f139e1c2c25780af09ca4bda16ec1510022024c0cd812b0ea20e4a0cdc01713d603f48e687010ac61d8a049c01102a2005c85b82dd071a0374074836b03362d7c5a88393148a03f41a191cd0e2e0ca42a18b3f0c56066404982731cb9066e1c680dd02a2004485b8c5f07362bd41ce819b139d0e762a6927f1c6a224a1cdc011071a0dac06e815105ba42dc62f838306e646140cd89f713de29144f3839b07765274803439b868628747f6899e8337038c074801703350e360a8801105ba42dc62f838d13d604ac1c9875113d604ac57a854d24fe4ed44e7439382560cc45a88afd06e60dfc4d3438d82a2004416e8393071a2bf21c9d3b502a2004485b8c5f072627bc8c28ae6872700449da8dcf0dea054416e90b718be005c1c98af5139e153426e885115be49fc0958093143a270c51443938022054416e838d86e6000a16ed0b718be2c9c56a8b1105ba4ed48c289dc85bb42dc58f801701ba0dac52286f3160e224c37a82dd0df23cca008c151216e0e345938b1f002215342ba812b233649fc4ee438d871a0de4001438da34a1bec9d18151002e1b0423e839d071a02842828c291d4a498c71e8109022e282a1c6d1a50df64e8c00b847d0d8213321b5d17b0f4e27aa008d1a50e0204d44a880fd068600420aecad502560e341b58951200a1e1c588839313ba04b407a838d0e1e15d42a685070af605747fe87cb0f9a) (ReplayFast.packedGroup 6 0x1c1c22b4805969219623f6c2491885092e1258255186d1eee36d85028f373f0c82986ad20b51b863708e8f1ce2092468746e18f360954370479b9cd60934684478d8ae215942b583630ef51e1e37e91908edf00fc0684727890a121c6cb90268e4b1c9462b80c318611c9606280bf1a0107563dd8b0e83934cb40ea81c8867b361c6c286a51b110b7619e82dd02a11c1665d934718e107fe0ff867c8aaf4dac4cc4555aa3e155c2aa46d98bc244c236bc4d70f01174e01a85d3091a445a369c6d31b22092c6bc46d3849a092482f42e585ca386c17e8eea85cb0b9c1728e0083f707ec3af46c5879619f21d2c177046a198c1d246b7850a0a2472946b183162f4a33ec18b151910be3c68399247d055e00b86fd0e0a055c21784568c8f3e2c11c8d7687bf0e5c1ef45c58c46524a2ddc74b04510f7e41682ed87be19f2174c2ed18e631fc1748c6e85db0bb465982ff195d0bb617282ed199116c685c810a86ef06040c2822e857b0ddc15e45a98e561fb22bdcf111f163d4c6648bd51aed14ce4428d528a0f188c9fa802489ef3d743c342bb92e618dc27042b78eba09a20c9c8a3112d062e15d82b7031619940c944d98b5208aa0c9c2bb056e062c0c9876f294912a63a58724879b1b7c36b835883170adc0c583cc88e3369405b8d10831706143fd818a888f41441f8cf27049e36321e8c39702910f362bd93268317062c3c785a70b5616bc2c885a90b7d0ef60e58eac87234adc1368da0871b0e3479b81bd19350e360eb81bf19050dde1bb8f59037a333a1bbc1d70d610af62238f16834b072c720419d84de05da0c5c38d05760adc0bf818b06f21e3c35b905083170af415d8e87071a005c25482b7034a0ddc0c58a15133603d415e82bb0bfe1e3c4548a31145a16c41c885070a9a49a42da83f10b8a2184345819c86ef069415e82bb100a3a1c1c682b702fe005c25483d106ee0ef450a899b144217fc3c788a901ea46949d18a31145a16c4399872709c21b141c885070a9a49a40ce8860877b0adc15d817f057a3a1c00b83bd0db21b7c1e644479d6e072c63a43cd8bfe1d9c9d1882d079a09421dec78f056e0aec0bf838d100a0f4400b85b1077a0fc636985bb0ecd0ef600b85b10b6a2f0c5e287370b8a1bec5318eeb05ce380408c83bd1db9069615e82bb0f363a1c1c682b702fe276c517818b07a20ddc56994e523761e3c9d18b0f034a1b6404b83f087a33c2436f8f12871b0aec40282b702fe005c254838d056e1e3c4548f130316111c26392190bfe0aec14e83d1147e286c7438387133a191c1e443d18f1e0aec14e84e509d63a4c1e8811b103e332c8c180bb213e376c0b484711469111e2639219115217fc15e82bb145e28545188a2d17ee111a1c6c017057a20143c782b706ee0de42d88447098e48643c78ad329ca4e8c8d28b0f0da613848e3838c888f1e3c27284d9088e2c2c27b8532888f45442238ace89530cbc4024251909e12a412a82511a3912a62548f04900b005c2db47ffa7461a222c1c5831ed11bde1c3838513411bc685c866324c11a4e2998bc68ad33cb475f81cb190107260e481df18d11346138817684cf099c70a42eb85d613445d182fd1775134617382e517390b861c08b74848b0b841228249049e2eda0cac01703290bae5fe8bbf05d62e92210c56b113e12ea1d2c2b324390e76349839d0a12041c2b383a508420e6425044218cc625621d2c6930a120e74083845d09a2060486390e505660e9421044d1873a011c28481070ad214e423f84d108d21cc424d87628d270e748638509020e15a41e9465585664392046c08d00490e762b581490a72010c4bd84670c563882118c315073a2e141188b80873b08f41198be482e30e743ae81ef0cae1ebc0b8822b1159160e3ff823d106508de11b8b7882e304cc0b8814687bf22bc764824f11290f663bd87591cb90e763c991a7176107be3d781ef0c7a05c43ba42e191220912103d42d24c205242b5877a83df229c3d482070f5e198ca16839d05c21a4c0f786f10f5e0b8445382070f52198ca16839d04921bda170c1ef114e1ea410387af0cc650b41ce814b1a6e3e347ba88a507be0b847bd41ef914e1ea410387af0cc650b41ce814b03de0f6444e823119fe0b845a543d983de229c3d482070f5e198ca16839d0dee35321cec7af03ca160c32a41ef8f5e229c3d482070cc6052ca16823d046607bc7e483d918b6079449442078f5e229c1ce88a70f5e2dfc3d48755020e144c0b48097040d0d1e1ca8c5a840f1ebc1038347100a0bd417d8cfe916320641278da6915f19f411e8894915b4c9c3d748a78f261ebc15c88a6915722ac11c823d1bf922ae704824f1be9229e1f09326914b38241198e0e9147354411982491f0122763498d5e912f35441188d3a912b19f469c82371a3922465c0824316f122264448dbf049e092476b48899a96358c1218d18910b3efc1278eda86e33cfc1b8823d046e349a093c1df024d21c6a30937490cb335427447ff8ffe358a427cf191afa093c81c484d82964f243318764909310b405684be9083405c0e48f4e9077010c0a541638a7a14e428781629023361c11e8f9c8f7b1ef440c46878bd2010c0cb43ab87563d22063c687018e08f440848339d8a34d41278f7a903333a4673823719d9204611b8d22901718ec58685e524cd))) (q (q (ReplayFast.packedGroup 6 0x1ea4003834907e5001e1f981770eba1ae424e801f0f52001c33e80d5028a00f484d82dd05a505161f981770eba1d6435c849d003e1ea40038c0d046e19f406a814504061d4c0a08c6c8407005c24f922328da00940d481150419001e003801f07e619f410182dd87e60514991823702ee198400f8759026a316c86e827918f20b741bc82da800f007c1f981770cc21d7435c849d0cce05146858393000e4c8a16dc78501761ef2003c5830cfa080c0f681b70d7231e48be942501d218ac20c827b0efa0dc41bc857b0f0a0be443f8ec7000e3ad20a2c2db07e605142cb867a85b7198436f822e828b007c1e1801707e61ea40bb82370cae199c3ae87590b6a051416d4237862a1b3411e8236828b19f40a2812f026a050436283df040651120a2c67d21ba140c31586c4823f10ac459401f87e6007c1f983470eb239741a3811f0e961d6c3a38bb0823f0d1c2b8874b0eb61d1c1ed811f02890d1e64783f30f520d1c09a83dd02e10d1e3d48147068e0f6c0b843c38bfe1ea21b2c077084e147c2334317802e008a16dc67b07e5086609994d083ff07fc5f58e2a83ff07fc6ff82e71dd107fe17e92de83cf31f43558edc83b7076c77c82f31e11076e17e87b88387135c72941a38a8609cc474419f8b9e06fc87f419da94605220b7c3510616067a03cc5f3220a1eac0b791fa8077360c11e8f9880733e8c11e8d8e80671d3438c40319a5a090479a402d89d2133a000c02d1f86000403c8dd68003000482d8289046a00b6457800120b600c40198d73005a3d3c000905b016e02cc8268e8f198a00e412c81f5062e414c13d803b0236210201dc00120b60c5c82985f31f0e00fc02881a30fc244ac957834d1eee30fc9fc8e3320ba0bec08d901680730004268905a8067000482d867d006633140fa84d0806735cc000905b016600c613e8dd6805b000413b905a800300b47e18001209a030c6b9402d805a3314000904d018235ca016c02d007600ca016c001209a00e40198d73005a030c0608fc3198a3a3c12c82db023609e47c39017207218d403f821904ea1fbc7a787ab26c100b66b98001209a02dc6eb400180023f0c0168cc5017e35ca016c001046a06747a7802d006106766b980011f8602d41408dd6806335cc0008fc3006202d46eb4031800200cc018819d06f61fdc7e19017007e00e43388055050a40e41e182b10f3607f49c7419d9f8617d480b8039153a4d6481c82851bad00c6019803f00023f0c33690530be200c40fc81e7202e3d3c0ce8dd7038641740ed887306f62a7475441c3806600fc386419d8066172c3f3885903b61c3482e4031a18a00ca000c033000209640188cc5007707d445a4031800235cc13781c2800300e40198f87000207d40fb81e3198a414c7a7803b033a4d9c3f388590062410c2e681fe8063431c0194001915e18d433e8d7300fe08643f787f10f561edc1b28cc50002451474788af20be0d946628635006619f46b9807f04321fbc43b859700724d0448383fd208610cc82985cd12b9000601c8001006200d49aa8e3320863d3c22e94b286cb19f46b9819d1e9e09d40e1c0b31bad067601c88cd00fe35ca01cce8f0072375c0ce8d73016e41340c581c3007200cc01f81810ce20d8463c806d0bb10d8625d8828838700e46eb88a71989067601c8dd71f8601e605a8d72807300e466280791f86070c11a40798072331403c82751e9e071c44a40798072331482981cb033900e6019836104ea35cc019803906c206dc457867d04b23e1c03f904d007e015403c8433182630549ae87ef222600b4420905308be410c01a848707f6175c747905d021e182a1b0cfc3046a0a047a781c5110900e66b981b7006600fc02a807908c2414c01c8fc3046a07143824039836e00cc457867d04b23e1c03f8275006606dc457867d04b23e1c02a803f00f21174821846120a610cc420935d08fe04643f7905d007238ca16dc5f5033907fe2208610833b09d47a74007a6ce1f943d88635009e01a426a84ed000d00ce0ff8fc3033a00ca0ffc29d04d105e638b854a80fb0d3488740339bae35cc44b88a504d200cc36e817708c2080c5c7862d115e19a410f8bdd05b6200c795403382ee09a47869053006606fc44840339ae622940bb826904d6227482183ef1e1a414c6b9803300fa05dc13481791e9e01449ac87e10fae1e948fd80cf115e07fc33e901711ea0bdc7a08e33221e00f41b2836100d6163a44ec89d114e00b466248b58cfa22be3c9905e914f02cc6b9489d9ae62274452c0b31989228e219835a913b405c786845d05ee23d41ad8e32912f375c6b980b7209922564019016912309ac7a7488591a2414a401c73520bd070e0e1870585023d3a189c31326350d8e3d3836306ca4362299c6630eba3972189c5330486092469042e585ca0c4a1a4c349069619f2359c0030d663e9412a8d468d6708f440145a38a161d92255c22b0016168a0e4c1c9095507760ee870489574cb42558c8718e112ae0eb84aa8d5310cc87845898d66423484586a91fc10c266ce8f0282cb1624097830902c9196632c90c70945213e5c185b525fa115a359ce4f1fca1a943598fe69067010c4a1481f8b6616ac28583d28e17341427046d38da61c2a408d031060238a2327c64f1022095411f8d3c8c5b16ac2d9862c8e0f11d410946ff8dfe) (ReplayFast.packedGroup 6 0x48e84c8020823b3304666834f196102ae259844480430c5c055802107962cfa064d2b10b6102ae18b80ab18f2095a055c02101562ab4064811d01d62ce419881610a460df48f889e8823b008406480ab155a4ed408e89e88157008433980ab15c225ac17140ab8ce60084055914f13d102ae0648c7904ae0e0409680aa82071e0c15d40218042040c89982568207040c3b483cb0021040e0918017020642dc06483730706005c01082af12160ebc34c8c5f0ce20f7427a84f68207040c4e390b70792452456d41238d46032408183e1024607c41b983fc87c303240818021200a0f841b99523216e2b6a1f0c171002e040c010832f0192311c1c4814d0ed23a241dd886519b100860b3802118f20f841f983f10192005c4e387510ff626e21f9c0c902ce0fca1fec0c9055e2b7a1f9c2af13cd00861f080c9055e008419780170ed2073e2db80108043005c06483f318f2095c1f8812306f20dcc56f85b70ff61e3c0108117069633d40e78fee87e70f8415780c887c30f84081c0c918f2040a1f8c10301910f860b390b7019231e412b83e103e224d41978c7904ae005c3b485b700220fc42938ada87e331e4a91825687c3032463c8257138e0e0c85b89e30a9a15d41b9911c87bf165c0a34345898e4862064c17101920d143cc8b02868b31e412b854d0aea032484f885f108a0d1437a851901ba4ed21a2c17118f2095c84f885d07be2c24064893f068a2b2c8d2878f07922c1a1a2c17118f2095c1ef8b090a9a15d44b88a97229e03261f083f123760fc41f083f3022605c463c825715fe14c442f88390aee141458383f113a6032404b943907ba0d1423691b487e705c463c825707c22fa44e943f182e20f844e98c7904ae2fa40b889d3161231e412b83cb2986155454b8b0707c22bfc2bb853110be218c1618839111a032415394390ee20f747018dfa87c305c44e98c7904ae2b2c1ef8b090a4e46141c78b070aee47ac57f83dd0cc252a21efc171127e008a081c23b05c60f7c3b483cb002208ec12b83e1095e1e64052809b154e040c1ee43e187960f7c3b4801104ae42dc4f18aa709de15521efc25704761da41e58011213e21741ef83c9895e02941e443df84760b8c1ef89b9071205821efc38702c10f2604d83a907b90296257884b276a0294274425782e22c1412b8add07be0fc48cd89e484af25941f08171160a0dcc1e489e52312203c55482c5117e095a1e4c9650145095e0b8834301fa1c5c5828373070628dc154833717fe0f24600854b102e095c4f284af02ce337402e937921690fc659e896507e20b8c55443f186620e244b292612346045c2db922902a2205c3c443e180462cf21efc96500450f761ee8c7916650f761ee89e112be028a1eec3dd07be2b649b790b716610f7e1ef83dd87ba2cda1efc13517d2514c62f9509166249fc55282c302e22c041c482a30f7e548c0f843dd92be008a1edc60909da521a1ebc59719950f5665f848d18750f4601f826887971e3c11643ad83161474134422d831608b41d683cb0cca1b4a1e5c3ad031639721d8cd2905fe0c041ea824919f10eb600b855c872b08843d4434790220bd46754341907606620afc15f05ea0c04711422d8682005c11686c3031616e21a0c22d0d0a1a2c00b85be859f04bc16740db8976036a116c6270316005c371822d2466483c36386270ca61bec427422d8316189c371822d002e1c4438a8590845b05c40c586270dc64cdc39b83411e7a005c1a385330ca61bec36081ab24c20f4411643478316189c35f41d582e20754272893a862b087c3e441f187120d1a095c17118f2286c50a88d3062a284c0f88a1f070604ac4548a19213e21a441094ab0ab904ae095817118f2286c18a8a1303e2287c2938997142a0e0c0b08799143107c60b88c791436285446991ab0afe07c41be83cb02550c5663c8a1b062a287c8d583b10f060df44cb839523d6285a18ac31507ae0eb44cb43d782e228541eb82a318f2286c1bc8934862b05c418a83d70cfa285415183791f750c560b883d70cfa28541518389132e0de418a43d78e960f5c1be822887af1d04095817118f2286c50a90b70797058450c434790a20f3a18ac1671cd50ade1a3831500010a3607d828c80330adc2f6801902fd0ade15b8e5c8033198c00c870d00160f2c930868887971c3401f85ed04c61d7438386fb08ae1cc430c4019803224921e3c10902910e568c7874512e61d842f286fb002e146a15dc0170e8a1d848c78ae305750afe285876085274094815848d090907be07480e3014e188c9fa84e882e31e4c0f7817105260afa0b8d1a302e107be3cf81ee857f1ebc1ed8e5c842f14cc93041ef8f2605c493583c70f5e0a4c0b88793072a04d410b827104de37ac3a586c9079607bc2589461195a140c00183f113a20afc26d84ed16650f2e9d18170878f1e74936817087871d6c2b942b98b6a0f2a149c1710f5e04d437887af0df205220b8c7af0f260f0c1e38689052602240a383db02e20ae21e3c793115a0f1c1e1c7930f5e24943c987af0d12002c3c58e5c8727092c6554347868e2f446b7434784aa133218acfd50492361a15cc7930f5e0ae41f0830c85bb1d943318148846f35c412683d6840720643de823d116105164358a2b0aad03de41683bb05d9007e07b8024800f001c99383f2800f)) (q (ReplayFast.packedGroup 6 0xcfc661835d036e09c410d83dd198e1f84317885b05490d763348058867f0164129873918e5086e13793531895009e02c8027067e086c2ea826f07ca0c8c1eb820284370cfc02c802704360eac1ae8d6f1af2165c68443ab84360cfc02c835f84de0f9419182030b2e35e210dc0c10166086c19f805904de0f9410185971bb5086e06080270002090419f821b0c9e165c359433f804e0cfc863817686bb0004334817703c600c40fb84c705de030413e8d711aea413c1af433f80b2062c02c8669004e0004135827104de0c8c101833f06ba02cc0268d751a5a129c3528d7103ee080422d8d1b07560bdc17c8cff06b635da253c62f036e24dc25385030c5622846b8435d804e431c256433f804e000461d8253218e31ca191c2ef187602dc62542ef81760304676420399820b6c6e941c38cb617bc0f981f70eca1d2420d416b9aea094c78740c78e620832013c2b500b219a406380270a12179c863800705de1d0c34092670c7644fc4b6812f21b605ac07b8689038609e419f832283871e141f287bd05b602cc5f88d370b2e0d720b5c5ff00b1031e01382b50bce01640c2826f0c7a3bfc24d84010042031c136827103860042013c5e7004e448c20c841300160114003863d0e19031e2768cc105b613b46e940699e6a08e46964027856a179c02c843302d6126c22d8eff291a485408380c70f0a009c2558d1b0cd202cc0db820304ea3ad4437804f0fca1ec403444ab80b23bfc2558cff00b23bfc993875d0606191a2c9cbf107ca13ee2cb9326895722ac11c83031f16119e3ae932685df2e1c5ed823917810b6e05d80b31add05ae0b582ef080a119c0c082db0975119e1778133026a1ddc00342ef80061d6402c90c7000e09bc177875316de2e140598b9485df2dc45c380b3172d0b6e21484050bce164c0cb416b856a179c02c874324ce3bfca4681070c760024005909902d50b2e90c817482d74c8c0ba93230b3605ac05882da856b062c02c423788ce0082119c0190ec905fe38285e90c7a12aa0bdc4970eb21e8a02cc233056a0b2c02c823709f6125c24d82330b9205ec00c860f0f5224245558b7f0bd209343ac90d902821e5c28983fd1c1e0bbc7d482fb02fe18cc19f8fae87fb0a8c15383fc8c1f18f4042822b049b25b43828bb8846f01640bd8235010a00640e5c4a90ec90166307817b049a08d411982b505021d6c000823305961b6c02c81cb046d183e0bd824d046a0214254826905961ffc3b2884d0b2e14143cb81070e5e492a126c2330b9205ec165824d0f522ee431e8085011625b4115424d846609342e4cbe5017e2e12126c2cb0bd20edc2e48909049a499c307875d227e1924153918f002119266a68097179e1d540a081070a2605a2307c5c912490936119824d0595172616582332662093636a82b4846705ec1658ca116de2dc461d824d0466000464b863d010a08ac2e4808b12d9172624b896c89f7126c36886d509f6293401043dd8d4a331c7a890d320890e1e863901a854b172432440598dd21b5400086cb0dbe1a8c11a826907ba1d6c15280591f823f1431785c90c9621ba02cc0bf1ae235d42e4862f00b10a960bd86a31942330c66385c90be618bc3b880470c1e0a94219935b050a21cc42c8cbd06f6215c3fe91210cf20e1c158460f8c5e172435184810c1e19323b8ccc70b9232843b8860f910221dc47543dd8dd21b5436f80010d96183c01083dd049b32841268c3a87bb1b7c36a8001046e11043b980bf07ba35b23b9c3dd1f79183e00082370b921a8c21983dd0eb617cc307887310ea0dec42d886f0ee3328465f8c3b130e331a3adcc891e7602fc69646e983160b2e3ad82cb0dd11d6e6508cc1018630ea3a8cca31a9e02cc6e046878e261afa196c781065a1afa26cc2850f5102ae0a580ab1076051c2b8921d0ba21d92055c2630f52051c26c91a304d218f421c875b18661adc3a88687113221f405581448d6f135c35b475b828e136413484390f5218f41318147029600f425d85650ad616d444f4751850a30ca343c2811865136609a813302961f8c41d8687032e136411a474d8e5e1ae23a0c6cf0bba1f1a39bc1011ffd1c9e66390450882415238ccc891e9611047a644b988d612e4010470da4c208aa383c44100411c163a5871d24c11b7607d84bb078e051a369c39904d11b3621280208d93479401046c78e863d1c3a74693851209f43d442938e4e0a4a0b8c1710d2503de0b880f68d8b05c45e4432182e20c822e3c1710b8d1afe0b8882c828b05c40a2439782e20e5a355c1711b9d1a560b88ae88d1705c479c468982e21dca342c171285d19f60b88a2e8cdb05c44a6466982e219f2316c1711545189e0b88b128c3305c4585461182e22752305c171153117660b88b0e8b9f05c44a045cb82e22c522dcc171163516de0b88ace8b2305c44eb457f82e22c5a2bdc1711641155e0b88ad08a6705c458e451b82e2266a28cc171146113560b88a8a89a305c456644cd82e22b4a264c1711239121e0b88956890b05c44ed447f82e226da230c17113b111160b889c4883f05c44ef43bb82e20eea1fec171163d0fce0b88b2487e305c456b43e182e22a7a0d2cc6503ae06921eed0c704d10e76284839d22450f268878a0e875f0cec99142e389921a54352841e857715b43b1425789c21d8203bc0770041) (q (ReplayFast.packedGroup 6 0x9bc3ae81eb02662e6c0598b8c826701d43ae863d0eea19a40c28207022e1c2a03ac66918f200743b1876500ea2ddc1e683590f6a067c138826b094604cc0a38149022e0d6c08a845b041904ce25181850266031c020845d0a0e140a063c72f018d01d600e81f703ea1bc40c590c70cb2406c0294051803a0d6431e82070eea05042b98051181d014e33481f700ea07d401381cd02f6008412a8052828714f4742408981123ae479381c70e6a3be2044c1d3037a3d7c39a8f4480eb0fb483d406f804e01bc0bd823d193101be8258d85047a3e6a00ec345003a008427684eb0316054200ec4c7003a431c0e6401d83ca131c003818504da01bc911849f292a201406a8075003a163203ac4c703ca01bca4a80070cd209b424f880501aa488c0c285a100ea4352037c1e5098e19a40a18667000e09bc0c28405093201bc3bb8089040214e429f84270a5d080626388470cd106b62d9850d0a5d01be135826d030a04d43a59261044e0e4406a858f00de058c1dc896c8287001c33f814314be129485c92610bd609c41c892b10c1a109c0d641ed808a49820f5c027188a093c64041d589fa009c950837903a90796263818b059619a4263842503ca237ca1d86c683cb131c0f581e502ed07ae13782712179079633481f503ee43ea0eec39304961fb20e6c66903ea07dc235419f8dbe1404137827126e905ee6c08c411b0a05b6235870682d7182426f412784461ea206fc73b21964aca067c217234900ce2d680330d1e115c26b842b22d61a342b6828b0b861b440c6408f885a504a034c1dd024e05b40e68c7a80b304d41b74053918641da028cb89049e0aaa026c575242100d61bf838b0a3500c62f4941e805f3f3c2208fd280570b342a94027809a00d4028802b004e02cc6d44027804e00c4029863d00a2013401a802b00b219a406080b304d6080c5ca8b971b9608343a7849705f2376416f83c30f1a371a013c05300a2013401a802700b219a410d80b3012e08040f58db3005e3752029c04d006a014401580b30f7901460268031006a009c015805904de09d4349827906e20bb4334809700a208e40348f81005e1de4100858305f2119c3234051836e023c868887f1e0e3b1c75a83ef0c6a013c2fa93670fc244ac3d2821d019e0d341ab8ee700a2215437582d880a3175c8878f10809b01640288ced04ea01640288ced004e35b40158d1b006a34b40de80531ae2110413e8d75009a4d9a029c02b1a3600c402c805119da09bc33482011ac60be42338d7680a3009c6b6802b1a3600c415a803500b2026c16d866900a200842208d7110ce08046b185dd170a2e1c17c82f705be005c6bb8cff1abe1e9c37692b1074e014c14d86370bee115a029c3631dfd014602c8669086618ac02c8669036e00d40138d6d0056346c2ed8d7100a22094415837b10f221bc696827712ba35d2028c03100b200d4013802b056a35b468d86691ae201446bb85e505b6026c3d08481283a499c1db863b0b2501460db82f91ac607ac6969353009b1f9c42c819e806300d4015805902ee00c41ac826f05dd00c6015803500b200c40bb80b304de12b2018c04d004e00ac0008031056a00d402c8c7900a210cc68d8177000219a40db81ed04e209bc696816b095a013c253805326cd014615a8c79004e2362026c02b02ee0164028835f004e00ac01a800102ee0ad4026805880a300ac01a8027000200c40bb805100b10136135804c80a309ac19f40319ada094c783402b80b200ac01a80df1a5a009c6b68669036e07dc6b8886f088217cc2e68ac48057016401a80df0062014439c802700b200ac38c802700b219a4033808f03e609040bd8dd5202a3e1413e82790e4e18d49b387e1225608741a68b2f0df2079471882fb20ad090601380590cd207cc047844110de086c6e890110fc23e0413e827922561c9c8198635043a0d341ab8ff50df2079471682fb208d00ae33481b7012e00ac7a58db31e9a173413e87a11ea220ac2f890e8805719a40db804f0482375413e905526ce1f943d8802b0df238c2120c04f0cd206dc04b886f005e1f943d8802b0df238b2028c0b3006900c601a80df004e014402c8001006212e415a82a5009b0904334827104de0cfc6ba8ced1ae234b4352804d094d0cfe137817b0166434c6d942a5804e014401880df006a0164137835f02f602cc04b8dd1005e36ca120cd6d043702cc1378dd082f702cc1378dd480a300c402c81f70bc6065c005800309521cbc8e982dc8063016439c8027000205ec06f8031006a434c028417b9ada09047c040df80b2078c33440519f0a09046b84035987605ec64b807f0f0a17540138cbf00b219a404b81b703ee078c0f98cc3191232dc2f98035189609f413c8cc7197a18d418591210fc244ac413821d069a086c5da403580b205ec3c2866903ee330c0f18c890be6009c65f85cd036e30ec04b8c9700fe05f42ea83ef006a438c02887e1104e1e941ff86f901bd086e37c81e518aa204c664417b98762dc45b78059054a09bc31e8c4b02f61d3c33480b703ee08046608c73196e0be417b82df199231541b18cae82f7016433481b7004e32fc66185cd054a016461d826f006a025c1f2826b1912086c3f0882707f610cc6658059004e12e45b88b6f02f636ba06fc0df18a90a9661d802700b200041ea826b1912) (ReplayFast.packedGroup 6 0x10cc20c420788661052010c46900410806231802083f7119401041eb881200820f2c45b0041077622e802083b7100401041d5880a00820e9c4530041073622880208397113c01041c38c4a00820dec407004106b62018020833f102c010419b8c2e00820cbc4590041065630f80208327117c010406d80da0082039c073004105fe214802082f7109c010414f8542053a092c017024905ce00c817282e300641ba41338856541a008c1330021054600c82c282671e0c09987610e8a0042099c195002103de10f836e81a315a453a81d711d9033e29c942a818f18ac01040c5803218fa05dcd7f29aa377a05bc0bb187a02dc62640bb8176030467740b99bba35ec0598ccc81431d4405080b9017e33ba050cc3d016a313204bc019014102162ec82e113d9020e2b2814880df041c29080eb020d0146020852d00da014408a80e3002e40140124051808214b4036803b802e133a01cc1db007238041788e2e8073076c712402f8bd65292013c31b0631006e24e83a11ccd0066013801b04d2213400c83d106ee0454a1684cf0eca01ac2f68196804f00643b7801b0f5218f45dc8019040e04543ba4019803200bc00d82690f5218f401392670bba179c01c901b0036006413487a90c7a00bc01392670bba179c01c8bb9048a01443ac859723461dea013c01b003209a43d48bb9048a0f6400d801904d2009c24b803a804f006c00c82690f5200bc013831307360a24142806f093200e490c80c706420a8c39a8889077e20345f3406f803600643d4839b010a1f8c01dc2450499006600d803b019e00642c280510eb201bc38e820680df00ec00c84730b0a01443ac87b50302006c0378005093e011c311406f803201443ac803b003608c486e812f08e6093401383e90eba195c32280c5005e131c27984f100de0084997819300220fd4220843f054e0504a4f819b0a26222c5798aaf16b9006601d8051030200bc00d8097010630cc2cb80190a0603442f486570b6a4c8433240d18036033e11a86f10cb1020e028801b01061d643ab8235010a072a041c03b019e020c07b40cf803608ca041c0830012034204bc03b012e014401d80cf01ef1c740a440cf8eb21942062c78300a1025e2b790c7093d00ee01d801b005e4cc40288097018a00bc86380970a0a406c315875e818b165c5554097803600ec0179331121208c42f49267227e2aac028875d218e05043aa851307fa05a404b8d530f220daa01dc02f004e006c11a81dd0076021414484a91812033c15b80c1018a355c6ac86a70de20b7409782850d56353a067c01b00a2033c2cb86e0819f006c11a803b010a12a4028802f11960e1a01dc051005e006c0028c330b2e00ec2f185ef203500ee00d8005005e014461985970a0a060401d8386818f006c00c89030ec20214254405180a2006c48180850ffe033c3bb405180362492017c02f003608d413483770f1e1d8c3b38747095217b4360800b032e1854358402f98f2006c3308051004e397436a86cf0eba19741d8802f062601140ea841680a3194c330801b00a20344004800b018e1b5449280cf0455031e863801b000a00bc3ca84f914e602c2017c02708d600bc151824902e205ea03ac2811205014636886cf0302194c32e80270036199486381fb0cbe18a430a802108ae1bbc37689290e4a09241798d671aca10f461c402f88d600840288075005e329a03ac43b08863292028c46b00a2008201cc46b0042009c03a8039018e10f4654824318f5031e2ca8fd080eb11ac010802700ea031c22184d3005d031e22a802680eb10ec22087de80df179c24d926680a33f4c654843d1fa100ee46586170a1500e679182431fa500762c2847b12d1006e00d801d00720ebc0bb93270eb2001c340803b05ae016493083a7212100ee00d8039000e00741d781770b7a028c991803b0a0a19a4993875d0bfe18ac44780f68077006c00e8039264613ec00d867b007319a463c81f303ee01d427f802700de006c3cb8ba1018e4bbc0108051007600e4220869080a30604037818b003a006c03a84ff03ee1e5c0f98ba1018e014497785050cae17a43ae82b8818f041c891849b08d101d6037814b285a062c00d801d0c9e1d8c73185970cd207dc0f990c725de2362037c18b00360074331871d27921be432787671cc6165c33481c303e643cc46c405389365232028c46b00de008200dc01b0ada15bc0a4871d003615bc0a4826b28da15b402887630eca19a408a80c680a3006c2b7814904de09aca3686430ada15842b3801d00a21d7408a805321b219a43a781170419014e08a802700a6348417f8d8a80a7045401387df049e02cc6d640518036062c00e880b092e111a00dc01d00a2014c00d8759088e014400d84a90e9209c41378747030a31e4334818b17e212c424d94fd06ca140a00dc05300a212a400d800b002609b43a58749285a4f243a38745030a0944334830d0eae14ec03a81090c3501d644786be80a701440c5827104de50b49e4801d0cc601d409990c700a504ce3b38597038617e203ac0510df250b2028c07502fe01d431e87750cd206141948c7900ea18f43ba826f04d609c40c58669030a04cc3b0815100a2081c0cf81170282199c1068871035a147c3dd4151a2fa062c13781850a8215942c2834907721cec0a4932109d233443a0413380ea))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce1138567073a128a0f8c4a308e6086a0f1c655046903de11e80f7074e4ac20efcba1046d05b6039816c839f50a43f5806d004105be089801282db01b4012415d843e004a049c50f0ace15ac049802482a71d741d2414f81f60ae205cd19b002502de05b80b8829b006412e40d98b121b8c00840c3802214045a184db009d030602780c11ce6030c68840c181b2013c27684e709de167c26d80c116861b34a36924d08e10306749804f23462264688946d08e2004c802849f018209bc6338e6900aa074c1a880b125763a62027cea5009e393474682ff05e23a8c3988e8082230d4405ec2d70025013e00c80bd009e07d40888e6504be3a7c3188d0d00fe174c8728e9a809f02f412f8e9f022239947468c63029e3a040a98e9d029a077c87282c103c6004472d86a5009e3a840b7827b1d29054e05e81f70681053e0a7814d1066052a0a7c0bd03e643920a6ce9d18c605b474d40bd803202ac08781111cca3a340a68d0d017a2f7c03f8291051e07f40fc8e951cb63a747408351061608520a6cea11cde006405581111cca3a346868bdf00fe07f40fc935d1d3a3a0487b83c50fee25fa088c14f022200440c580bd17be02ac00c82890299053e1f3821f029e096c159827103163a7c750801102a61a9474e8735188d053e1f38e4d1a1a3a340878e6f017a2f7c26c80ab0d260a0474a814f1d42396c1e087d50fae17d41bd87f9153a0ac474086ad28b5053e74686831d3a0bc41028e808223006412c825d1cde2f7c74f80ab03fa04420a6c25d03fa036a088c6b51be5016602c83530025043e0db80aa81b70574372801081970d9c00940c58a16095a038c09f19ee48ec8aa404d840201440104013802631e406540138026145c06d4013809a1c5c1a180fd00ca01c406280090026005402b806d048e1544a8984eb10c220c435d910f05b2227c44785ab0b66161430388d10746472c0c58bcb144503160268071068603140a48115188d040e4aa8958818b1c5c1a180fd002e01942b585650262210c25d854b00e600fc20e85512a2613ac43088310896181c133910f111d01c600b807100d60d8427b408f8aa213741fc86f511ce1132026c04d018a040c07e8343102a245400c80e301d2037438b834301fa14c442e8017011e0f2c3398011055e043c57b927b0abe1f3c575809b0ce216145f180cf042207ba087c3cb002214c4431888d148a224c37a873b0c0e06542b18325193d040e062814d01b7162c04781cf216e0f2c18b8a8f00221afc0b040c58b1614c4431888d002e023c0e780c5014626d2062c08f01fa0d0c85a88150e2e24540b380dd0796272c449801102c21bd4157837d0e760c9c3038c930b6101362c5808f039e031406d80fd068642d440a891502ce03744e5804d1391036e28b89b4818b0c5c04790b70796004415780c501fa0d0c40a871701b61a540b0816881b70374113804d02162bdc5bd81f1066e2892062c58b0796004485b814d011e073c35f8161151d023e1708445021e023c26880c50411023e08180db00320b8422284c90a62139442e808f084616dc2ce83f10aaa4e9c26a837d014e0d0c40a8717065606bc274408f85c20f2c272810301b6006422284c90ce2463c1f8868b0aaa1354053881509d206bc047410385c2043c22280fd022213540a784d109ca155408183f0829f043c08882e1088a040c104410fa91e4eb42ab80db05c2111444986f5216a45dc26a928107e1036e170844509920bb408d811505524cbc64887dd01b613444c4802909ca00e403b8d1e81b732448be8509022a043c10486750b0e053c3898af1113e036a154c557213e2184418885d107e437c2a682ed022a043c170811b00ca11141e5810300220fc410484ef107a155426885b709aa1614154871712b2152a176c4c9200a052c274811900d6311a170c4c901450b7e80283b485971c0c16542dd855e05aa16dca4507f2137418082fb20210b2e2f5820c857305fc2a542a9883a478436641cfa16e005c05180cb060e073c4e583cb062e153419880110d7e0abc15c41cf81960cc4291816b87960042026c893009a1bd41fb824a81b3062c00840cb8596133406c8a27066e133457d80d9144e073c4e690b715e61f3454880fd06861c5c1e5801124f22bb43428019055224bc48b83cf0ce2206c40e80a710621f0c0b58ae50196019403381210d9a03a407185c509d105ae00c822708e613d425181ef1d9e133a065c58500220dac065809b019e152c20e816b0d99036606c89cd039f24bc05140d995f624bc2668685069600640e782af24f22bb42c28155152203f438b8b7b091e152c1b4842d014e13a4a228b350e021384285847901b10b2e497802285871b3426142b98fe60f3ca3e89f8856f142401542b58d9a008211fc021278607ea0c4c6cd097d0226044818882df08fc0b742ab86962192153c54f09210a962b28420834b01940d241cf802e073a09ec019027901362a6804c8547089c2d14079837e01e2150c0190ab90a2e00c85c084ab006436942538032207a128c019085d093e00c84ca849b22a4188424b80321cfa124c2270941091600c877e848700643844241803219ba11ec0190c4108e600c847c8467089c3b1423180320f4a09fc019027d08ae00c85de844f00641cc421d803210e210dc4330a05085e2198412841b) (ReplayFast.packedGroup 6 0x5c2c286970d3a115c28484e10f0e1bcc20d82d7004e45ea006c06f015a03443d4827b02ee01bc118803303ba014c90a82d7001a050a067c6c3045d02b603780ad0bce05da056c0ad00de033c08882790462034401981dd25860b24a16800d045209e40a1c81505a607fa056c06f0462033c0c58501022202b425b803303d6005c25d81ee826f45f48738148822300cc0e5806f0462033c0c58501098a04442f385eb2489044601981cb00de08c4067818b0a0213142b79453021b15bc961814881a301bc3d480d106fa01bc11880690566062c280869f05ae47c40a240d1819e005c037823102ee034407fc0eb242903462f382b306fa01a4a168229045603448c8814900a604bc0a2930f1ca503463ae828b276a0512067c06f0f5102be37b86c480d300cc0f281dd00de01a443d8489015e09c413d80d102220af2057c03303ca07740378069034a00cc0ee806903ca01bc43d80cf04f20af4244826f01a20d4400980af047903461c68c6b077a3b32057c0af0066077403481e500de21ec0678279057a2d8c0e481cb0ad604d4a3487170d0d033e01981e503ba01bc034887b01a21b7c5b181c9021a072c0d293d1019e14040ea82330292061425d40cf819e1caca3440af806607940ee806f00d20694037803303ca0774034887b01a21b7c0578b63039204340e580ff04f6050c395854b02b20522057c26f015e08c428040ff806607940ee806f00d221ec06886df16c607240e580ff04da056c39580070a96033c28040ff806607940ee806f00d221ec06886df0392072c14d8137030a096c110814b0a02075401280ff00c5052e2628731248901ee262850080d301a401981cb04d609dc13a818b021a08cc280917f098901a6034807b045901d603a833a80f701bc03486d504d101a6037803303ba07945b68069021a072c00882ad043601ec771872b28d2052a03dc06f006607740f28011055a01ec08681d705fa314a0ebc06f006607740f2810d00220ab40eb807b05fa384a119c06f0463126c0bb421b97ea2edc0eb8b68821b01140758053046a01bc086821b0f650436118803303ca0774037810d1d4e51bc633410d81d6439c0228053006607940ee85a90e7604341194235846200cc0f2806f03ba0692119c033039652bc3b24231806607940ee806f0462045c0e44231806607940ee806f0462045c0344231808a09ac0bb80eb00a5069663281a518b1086e13581768267082c05540bb8a124b0c4ac4033817604cc10d8231006601bc13492610bce1aa2118c06f042e10d41344033806645f20ecc56f0262141a019c21b18f204cc0ec80bb00de17ac451802902921f644c486e70676098c09785990daa240c01982850502314443d820b0289086e0c580ba826702ec037818b0f6502ee63c806f043618e4239849b0f6605dc0c2821f04da09bc1388223026653245f981ef09760114208804100262e84121860d0e6202ea0f7c1ef0291085603782688427011c014421198562fec3578c2c811b12ec04640e7802a039c267420fa9a6133a104c19b08ad081639d81cd0a9508062248525089901be023806e83fb25b400941ad802e05c205dc0bb0005032e0658bac817702ec1a78dc91ac202cc65a40cb835a032a0fcc11d040602dc0fbc3510f5907d626d84ef1571041e023810683e716ec00941e383c600420f8c1750a021f7a0f1c36b09de0dcc2ec4191832205ca0d6c1e30e41061e0c3818528ea004c5d681ad03c70d441a78f78835b061c0c2947500261c845d6419d80220dac277896e831f35fc78e907325ea41c208fcde71bc61a946f24047808e089c00b84a1049e297c32885670ac211d415d9245029213843918045114605ec0fb854a808f011c00c8221031d011e00b81ad033a4394023811f10da133a08fc017003206b40ce90e5023e17b40c78259114613a40f281e30e6233540d48ede833b00640d681f3023e063c12c8227002e128c0ce91c104a253ec2b08473243a165c08a84e9022e1c8c146814f041e1b6c10d41ad831e089c00b8255035a128c0ce91c104a253ec2b3856108e61b7c2cb821b04de09ac08a84e90a92053a0f1c1f9046506b612a84950032047c0c78227002e06b40a581490cea14d42cb81310dbe088c137827104d6078c0ea821b026613820f1c4cf0a0e086c0e581dd27a106b600c811f031e005c45181cb03ba0884137826b27a213a208fc18f044e006400b8767248a047c0f181f1048606b412a86df043609c40f741f1a1ca092a0f1c22723a60f7c3b3411f844e1d9c8e983df035a089c92284a304621d2400b8253079614ec0f1840d012e05cc08f41e3835a090c11392450032128c022820d056619aa0d6c243044e491425191d3028e08c400b81cb035a04240b994ae823f047c10d418f844e006400381f503c6063c922821303e2064410684a283e3089c003818f248a51aa0c7c007044e063c90e90e50339063e00385ed03c607d400c818f041a089c12887910f1e07c20f1c007044e006438181e3230d07de00b810d0212051ca3682a5024907d60fb800703fa4874113801903e907e600b87490eae142c385817b0e2a07e20fec007044e005c1298231248a51ac3a48019002e064429d809702e6106c0bd81f9821a52ba0fbc243000e089c0fb8047033907de003822700324fe40fac2b30469)) (q (ReplayFast.packedGroup 6 0xb3c03480810b0e022c36b92bf021250b2040c089028901a69e488cb1d49018e02b802900ea00b400f818b0022003427684e709b613bc16181cd12f22d0c2508a5f08ee018a02bc075003e062c008800d00de096c02b802d003e096c006806f0fbe1f6c3d68035011201fa014c075005a007c0c5800d00de00a412d80690fbe3b743ed87ad006a01fe466808100fe33c2034c01100af13b427384db09de0b0c0038b42805301d4016801f03160044159800d00de079c014805709b613bc51d4057803e00340c580110fbe047c059833c805300ac00684c3058652dc053842d040e00a42d785eb060900d66db80b31a5d00b600f818b00220acc006827504e600d427682c300ae004c034802d270631e4041402d803e09d4006818b002200d427682c304d6060c01581af18f205d410c802c8107004427784db0afe07d41bf80b680d3015c009801f04ea00340c58011006a13b41618273030600ac159829d036606c403480f9027101a600884ef09b631e42bf89f303ea3a44a5d405da09e04a41a88f9d1f361a947cf4057803e09ac13982d6806b01bc00f826b02ee179c1398275030600ac006803500ae01a4009804103f1015e135827304ea060c02b81b3016e01740548012808304540274035803e09d4006826b04e600d4015818300ae133a01ac083016d00ae00f818b002200340208045006a09d4139826b016e00ac041c05d00f74984009402b89da0754161802a80bb1f7c0fb8202806b01d402e8045003e062c008800d22fe00d427684e709b613bc0e681d5097a2d0a01ac1ed008a45fc02e80410016002400f82b3001a01bc3ef808900f64ed439a8807006901ee006804500de49d471e4035802602c440a812b006a02dc2ff83ba80bb0114006917f049201142908045285a0174050821680bb011400f82b300de00340c5801100ba0104007800b0012067c03d817b0d9a4ed405881490bfe02b440a8397016d01ee00680410041017602280411dba13b40ea802b0d9a45fc25e402b89de136c2738c791685007e006801f01b600ac006801f00ba01bc057887a8057089c028401f8106003403d806f024e098c00f85090a1a0834104401f80de0174006807b010602ec00f81b90e5e4df409382630b6a1ea411080ab041a4644015839a8157003403d80830156098c037801f00ba02ec0dc872f03360a8a00fc00d00f6017404180ab017601bc09382630b6a1ea411081b703264ce428480cf08ae184c068889f003e4afa068c01117961cd410840cf8b660eb41d140bb80de049c13187a9044200342fe828108ae0e6c02b9339004a03943c340ab8106003403d805d036e01bc0939333059200a4284819b038602ac0c185b508ae1bf405d80110e6a0c7410886d88177060c0db806f16d608141ca87368157020c006807b05924ccc02e806f26fa06e4394872f002e46441ca82b70735020e02e800d00de010402280bb037212cc3a64075801a486202ec06f001a01d406782950442020c06880db05322ebc03d90b701a602ac004805500ba083401040ab8156039c1138217056a02c2073c04106c1034e122820a8107034403a80cf052a088414c8baf001a01ec03781270106034c0f580e7004a16d428482cd0aca514a069c1cd00de09a406982552429034e006807b00de09a48bf84bd016200241cc82c8810701bc13480d100ea033c38f8013052a088414c800d00f6020c10b9339041a043428e80450a8a17ec00883a3285a1e0427680d3023a1afc4418fca8107003403d8075019e0a6414a822101a201bc38f81270222020ca169191029215bc08980b1097a151c2a285fb0c1a0cb40ff411380b6055a088c0450425043610b820d2406002405840d1a3e2033e067805100de0952067c00d00de1ea4142839a80eb01bc00680bb00ea09fc3d440bb808202be3d48281073501d603a8183001a01bc3d48281015e133c02b839a815f01bc1ca8183015e06a427440af80de1ea4140800d0156045405b407586fa47c405781b1035604ac01a8075002502be1be8183001a01ec0378127011602b40d386bf043e1ea2056c37d028a02a625a82288117135c1cf407b8bce178406d4075822602ba034c5290479003663c800c80a753b4175403381d6083a013c01b0d710036034803303ca072c0ee806f001a088c10f807500f61ecc01382810116082c02985e7242a02ec0998083285a4e6414281850d6e0514628875d0b6a51a420d405380f60852013c00d006607740f2806f00f6009c10582830f6601d40e580530a0213142b6810d0143179c2f5876480a700340c282a0804f00cc03a806f00f61ecc034800d043e009c0298268804f072c0ee819f008a09a4481810d285a1b5428084c5050e1a7c0b2802680f701d400680330396062c13782710142067c0ea810d00f50286006826f04d608840c280330396077403193d10975018e0a381490212018c27440758066076c03a850100de07740f28069001a088410f81eb014206140ec813680eb00cc0ed81eb037a003403481e503960774037818b0d46088c110821f0142061413480e70daa009403a818d1206500c0548285028a063a050c18504e20a0c143828904160b3c05086c304d10286280869f004f0514050400d815a01bc11880cf006607940e5800d037a009c13d87a8819f062c06740278a02) (q (ReplayFast.packedGroup 6 0xd0c66c82ab015901c663c866d003a0f8405191e90909017663c801d0a66070402d84610ed6172a02dc0230aee11bc0d5401d80d201e4045804b00b60df416280b900ae01743c894ed015e1bec38880a10c8a021403880bf004615dc05086450a62217c41c807b10c62234045811701be181c00e81d6817f008c298885d22a615dc2ad855922ca1db4387847e803b008c14e864500f2022ca76801902ba036c02b82610926234405f807b0222044c594801c80e3008c04283e1090a42dc03892290d7a14cc2bf8837065e0ccc2bc85850e7619f42b980c708da233a091c21d0e021d92057d09100f50176025805700320172022c1270d92047a017c1e3008a179c01740218042003411b405d80ba004c0a44023804642dc0b24023815e31e40a58105024649a442e885f108a060c0b18157004606120abc0af029600640e0928100ae039c0ab4183815e31e40a58123276a029425780dd0306026c8a181d50dea45dc0c2418ba2fe13020bac7f501fd011602281e4827b04f410985ef0002420c17f8f2482d3536470840ff824e03fa062c22b0189056e17f8fd882b303dc033854f07f220bc0d281d9060620d43f481e082a305440a3c147032a066c15f4151846e368c0bd87010df606b20a2cc051f6640a407b81cf19723d140df8ef900de13fc14940ff823e0034366823681871b3408f40af818602bc0a2837f01fd0516061804b00b60df407f40c398f202bc0a280c3028a056c0a8802302e905461c282dd02a902be057815100f231e400b80c302b619cc0ba82dd061d030e63c8167014a030a0a8cc7902a102be042858b015e05640c5816902ce029408f804e83170c5c0c6838901ff42dc0de40af80f219cc85b8165015e03fc8f840afa16e05940b08383015e062a0dec16102c905ae0968381037903fe1be8160803f007c0b54047808e03fa094c12902d5049e023812702d5047e0b58047023d01c6038816a818705ac02380c283cb011c10341e3808e085a026c0470099077e023823e80a3011c028411382d6011c08941dd87b605aa0edc2e302d505860b0816a83b31a840b541d7993e05aa0eac3a902d5074e817816a83a31a640b541cd83d205aa057c047015d072e2be816a839323840b541c3921605aa0e0c52702d506f629b816a837349e40b541b3a66a05aa040c08102d506ae34d816a8353011c96141a5a1ea05aa0cfd29f02d50676023923c83270ab40b5418f8cee05aa0c6c0471569062e02389f0830b011c3134183808e18620bac047169d05a602389ba82cb011c0b44163808e18420adc04713d90566023890482af011c3054151808e2ac20a5c0470bb10516023896e8247011c2e7411d89c605aa084c4e702d50416277816a81ef18240b54085898e486404240f1a2fe048c3498188810b05ac023811d09de13b427384c703a203dc2ec85850d9a01340a2872f018e1ca40cd81951472025c19b850d0de6152c07881050212021403d4105820a02e20a2c145028f467c37d819b02e105165868761086e048a08ec16b008e131c2cd801700d204745d5816b008e139c27785d9055e13b40e886cd014a27b4506812d169e1f4480c8ab0828701dc0ef414186e601e209fc04b00b504f60238822827700a49e7413982720c247dc41399b323b8c0e08ebe826f1fac9c18236826b09f400841338646080a095c271002100ae1a6802a82531a8c1d141278d4618e208fc6a30a01030e35180c2823b1a8c0f140f78d460672009c0f70025044e35181f082230c54009410d869a0b42082c34d0209042e09e801281f3316c00940e7853e004a072c34d0215036e11d801281af04fc00940d3869a33d2068c34d1761033e1a68d0a81971f4c00940c1869a171a05dc34d0d7d02de1a6814481670d3406b40af869a1a52056c34d188d02ae09d801281530d3424740a1a172004a049c34d2845022e120801281070d3435d40818d46190203cc151002501d6114801280d3468c0094063a3f2004a02ed1a50025016e11e801280af1d2c009404b826a004a019c34d05a900b61a683ba8057000c1e4834680530894009401f89da2f343e080670c1220c4100401198f2001e006801f0316004402584ed0056001c0ba86cd0099001e00f802904de01bc003402b80ae007c0148279005a00ac006806f045200cc80280c10e6a1cbc1f18d0a8067015c00f802904f208a4025826f005a00ac0c58033030e0044276819300ba12ec2b585650282016c166872d024101761e3805c8067007c0c58011009613b40c9802904de00ac03780070065017600980cb0292045c071942322f5015e00f818b0022012c27681cd005209bc006806f0ada12f400381748097007c0c5804b005209e4137806f001a001c02882d7002600ac008803300ba1d748be948c80671cd49e180170065012e00f802904de09e4016800d00de3c9c8288f5f210a41bc7d090930fde1eac03c804b20fe40b439982ff210d00a60068057005201bc0278115023600e202bc057005201d4016802b003e062c00882b3001a01bc27684db09de0b0c0c981d313e628ec4bc80630b0e01b438984f70126181444340638316004427784db0afe139c5a18b590f9a07d45ee800680af3a1c00f402980de015c0bb800d00c61f7c02b80290bc200b4015801f056601bc0c282230442087c1368163016e) (ReplayFast.packedGroup 6 0x50da002c023000e0b7408480010032097c2f48181000a003c2b6850b00ae10ac1c092bb1f95003e021801904be05340c0800f01aa188a007c0070046042416e8f6d1f7e01647d540058046042400c825f009e04540024001800200740238001003a179c8bf80110982062425f86370426078c215800f0dfe4642008c011003204d4000401d82ee004400c812b0001004600080070046042400c82dd0f520144653829705120042000c001003a008c003810905ba3b6c7df8fdb0eba056a00ec2690003008c0848019003a000412d80250fbe1eb4015827b04e60b0c3ed803500ce01fa015c023021207e405e40258046001c084804f0032000412d802504f609dc015838101f20454a16402b804604240278ddd1e2a3e3c8328f57034206ec08d901e804b130408a917e8003008c084802b004a0002015c01f003205740bb401f86e6001a00ec0070046042413c809b05ba160400e8381025a16948328c1f206a43843e5848b09061234429906906aa096c7c7401d84f204fa003c0071d0e008c00f8c79006e007418b90b707e6107c2dc857b025a1534a4d401f862e31e40038037003a0fcc20f801f0c5a1c5c07e81a3005602a4364402b804631e400e83f30a6221a43e28861106215dc003829d0aa20064159851903ba07640e9848d0199001e18b8006804b008c6b7848d207d001e003802b022e0074019810f0a31001e0128007006600ac018801d0a32121c10e822b0b6a04e406285fd0e79009600c8007006600ac0188395003a146410e8487006e1d7406780d1093a04342d9850d00be009408080df035e024c0948bcb02fe0c7a02fc0e9005700740198007006e052402f8065025e04c420f801f0c5a00ac3ae86b90ba200fc40a405f803a00dc0a48065025e107c00f83430c5900ce003821d0c8a008c00e8c7907e60474047805f0af6291426e82fb0065017e00c85210e064cbc077800d027900ce011851106960fe452284dd03c60c04808400798f2008c00e80070af600cc1f9826900de023c1a582da800f00640198601003a121c126932f00de0144003819d25da08ba019c0230032007424380370a3200cc2bd824d0a421c0c9978d1f07e603940068051000e08bc08e82e905060222019c023003a146400c8487006e028c01981230ec61d943c886f50df61cbc13283f30446047493484dd08ae217c0bd88450042450c30e80dd07d6099c0d8852a8067007428c80a3090e00dc2b887490e8e017c056875701a20284872850b0bc6432c3168033026e0b1c19989611fd607147d340ad8b7e051c57180d880bf0074056805e8147007402f801d090e00dc1a1862d0146495c20f40ad8046458c52240a18b4e066c20d408f803a023c85b857a811f008c063811d0aee0074243854d24d2217c422834b011e1bd428a914307ee03740a1408f818e006401b90cb0e7606440674083824e031c07f40698a62008a01bc019006e05bc032c01d00bf31e41f94037803205bc03d8023003a02e420f858b023a012c298885d107e017c01b811f0b72013ca20841d28a6045407481de806f008c025805f003a00dc32280190b1614c4431888d090e029c366806500d2045407180e903be13a407f86231136181c28c819303ad0196025945280bf008c00e853110be211406e8b6528a615ea02ec02327be3f5201bc023023a012c00e80a118121bd4381857b24d2217c4229163228500b609380c2803f008c1c592550a61007600c8065010a1da400e8167010600b4060803720de003481e8187003e054406981150236401c1738b7c806f00640328167003a020c0608769005a31e485b805d006e003402f872b0e521c8c07f811502be4f1202fc0370106007c00e805f032a016a02fc03718f20064041801f00ca00740ba873b01fe1bec08a80770c3a00cc133405b802e31e4397819b012e1bcc28680b3008900de01180650ed242dc02e8579002e007c02d86cd0b0a059c00e8083018200b40428c21009a1cbc39a87290336031c0ca80970de6407c1b6805f015a00dc0e38f5680b7008c85b805d0af2016c04740838046019400f80610e2e03f400b90b700ba15e402d808f0b0a1b3438d94af0106048c0b8405b804631e40328167003a072c02d8484811f31e40328167003a15fc8c2859081070074032801f00c20d0c38b80fd002e31e404294af024601c42a580451822301c026872f05ea309a038c0190686143c2868239012e01f4041854304fe09cc13240618e2e03f463c817b0336006402680ff008a04544ac401f80e203f41a1801f265e36e43ee8212803f008c03883430e2e03f400b8c7900ca0214093801902ce007402e802f07f2309481f8c230a96007c19590650c0601841c78351036a069c242851b1f2e029c26e819317ba13a40b4401f8046019402e83f918f2049c0428019005e01c46c0871701fa308c612854b068640942bc808f015a064c07b801f081e3f3c83a809b022a227c13d818b086102b663c806502ce007433e91850a35023e18381b7034e0acc19c8f5b1f9e202405a837b1bc2260c148907880e3008c3b48c7900ca02140938167003a00b406090b700ba0fe4017906480cb4eb40118109003a01748028071038249a442e886122a620c48e8801700ca028c23f4065804642d466c806501c6023c0b64071803a01c463c866d200a)))) (q (q (ReplayFast.packedGroup 5 0x1b400b8073097646fc603902d0206267436e8023032e23440ae803902a6009a015c051207e409400f81190236018a009c0370a9e010403f804701120c0428a40118032004403c8035033e21a428b88210062041463c83170026047c00f805f1f7e0acc02c80b68027006463c8012802300d428b8317002202ec00f805e800f001c015801080270004053804280230064018806910c62234434882100ae012c073808b00ea0df4008832f00f6004c06480df0c8a181c0eb402b803e0242003cc79000e0c1c07a802b062e00c4030805d00e228fc0278033102e0134400808b140e0112038c007006200ac047405d805601c440b804f147e017451d4071810a00aca6f922916b1018600c8031010a001c1a582b3005e00747d9402f8032049c03b8082800f0c5c00c8017005e00040538043158e001c02b8123008a1c5438881730e4605c2022c01901160004093802d014e161400b807b01c603a427494ed02da188c14693d0800f00c40034043824e00b400b807901fa1c5c1a18045295e143c2b3812302da04940308070805f00bc0188b591572001c03c402f8062017404f8ac700f200bc096801f0085008e0a28022800f0c3c003409182d6001a047c155000d0226153802280ff076c011406783a2001a032c1c9000d017e0e1800680bb06e400340598366001a027caa1000d01369f28006808f49740114043a76e001a020c3f9004500de2bc8022806b15dc0114033866a001a018c2dd000d00be1c0800680570e140034025866e001a00ec331000d00461e780068003008c00086cd021200440fd804100021b3400881fb00e601b401d401180220004366804d020e00042f081a901e1004600080eb00de03c2007c167009d00062ce8000800b45f499780ed0595000600b80a518f2000485b8023000e0064084802f000a0df40078141000e008c08482dd00220fe40b08fcf137e0acc198815913390046011800702120b744fa83b31379003e011800702120b7481f83f913ea15dc9f84005803207cc003802306e640d481f838307f227e2000c00700460b740848001000a01bc0078023000e0004002810900220734037804304b2009400e838101f2032c05382b30ada03544248b54804b09e4021818104f6038c5f140118046001c002800102120044037917f00f60e0400e827904f6130200ec02320ca41a42468d7a8023001c011810905ba01bc007c05d1aa5001600380230002042416e85810032097c0a6806f1f7e2fbc7e78d531eda0fbc04880950916120c0be80051c2245fc03d812d06aa003c429809b013a1f2c0c490f907f203cc070400f800e160409685a506aa) (ReplayFast.packedGroup 4 0x4844a18053003216140bf8021029e07f404c84b70a91002e012807b004a31e400b8023003a007c0058127004d002e0058001016204ca013c01918f2007400f8003004a00340168021007601242f188150e52016a005c00b099d009600c8c790022005c011801d01ba038c07480eb09d227d401280270052007c01581328053006425d808501ae00a409d82c5011a047c65885670ac2077c0bd810b023e27cc4fe8081031e1f6a013c01918f2004400b802301ba03ac4fa802509d203a425d801d0062021c013802b814e047a013c00103be27cc29c853f03fa15cc00f874500ce27f2012c12700fe00044f9402382ce0b7a00ec017003a059c25793b5200a0154274401d810a31e4011801d007a00fc03987f5024e00e2011c01118f2014499789f5010a01b4035812700822674012802a803b006400e801118f2014499789f5002e021425d8103237e008c4f9811f002601dc4ce80252026007c02b80e68047007407e8c790b0a00040168178803b004463c8017137e00742c28001024e01b403b8073133a12ec081802303fa15cc00f874500ca27f2011c01708f6133a00ecc79002226fc00e8051265e27d400b808513e6047c009806d00e612ec8df8023003e404a011c01900a231e4008932f13ea27cc08f801300ee26fc00e8031010a)) (q (ReplayFast.packedGroup 2 0x31e4093800f0001001600580fb002a002400b800d0156000663c81270002002c004801113e600144fa81e5002500360058009003a05fc00690b703bd003600c800b02fe0074010801718f2003408f8585004600bc0cd81510e5e065403c8b2b0e6a006c2868096804731e408f8079003205fc010800901f6) (q (ReplayFast.packedGroup 1 0x21400e800b00120054002800102fe0084006811f0b0a007c001802f0e5e1ca439a819901a214340a7400d83be07ec8be80eb00de01f41724001810a) (ReplayFast.packedGroup 0 0x3801918f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31836 : (runProg 6 (evenMask 217) (s31836,get4 s31836 0) p31836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7704 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1033,Z5315,Z1033,Z1033⟩,⟨Z1768,(R Z6536 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2616 113),Z7196,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,Z7837,(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),Z5495,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1943,(R Z6792 u64 64),Z1943,Z1943⟩,⟨(R Z2813 u23 23),(R Z7356 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u107 Z554 107),Z4476,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1326 26),Z5754,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2099 u72 72),(R Z6911 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7451,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4672,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,(R Z6054 u70 70),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7016 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3263,(R Z7598 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7746,(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),Z5363,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1792 43),Z6606,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u124 Z2669 124),(R Z7248 u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z326 u23 23),Z3882,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u8 Z1213 8),Z5668,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6820 u94 94),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2834,(R Z7385 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4520,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1399,Z5778,Z1399,Z1399⟩,⟨(R (R Z2204 u108 108) u110 110),(R Z6940 u70 70),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨(R u107 Z3045 107),Z7469,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z958 u23 23),Z5207,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1606 87),Z6186,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),(R Z7063 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R Z7777 u94 94),(R u65 Z65 65)⟩,⟨Z1105,Z5414,Z1105,Z1105⟩,⟨Z1853,(R Z6725 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7293 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4228,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1240,Z5694,Z1240,Z1240⟩,⟨Z2046,(R Z6850 u94 94),Z2046,Z2046⟩,⟨Z2867,Z7411,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z698 78),Z4558,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u124 Z1448 124),Z5817,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2236 107),(R Z6967 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R Z7511 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z994,Z5254,Z994,Z994⟩,⟨Z1627,(R Z6316 u94 94),Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z7110,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,(R Z7655 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z7795 u64 64) u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5465,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1882,(R Z6771 u16 16),Z1882,Z1882⟩,⟨(R u126 Z2774 126),(R Z7320 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4312,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u26 Z1310 26),Z5724,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2062 8),Z6875,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2887,Z7432,Z2887,Z2887⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨Z1503,Z5865,Z1503,Z1503⟩,⟨(R u109 Z2319 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7557,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1015,Z5278,Z1015,Z1015⟩,⟨Z1671,Z6454,Z1671,Z1671⟩,⟨(R u113 Z2551 113),Z7152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,(R Z7681 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,Z7719,(R u65 Z19 65)⟩,⟨Z1037,Z5319,Z1037,Z1037⟩,⟨Z1772,Z6560,Z1772,Z1772⟩,⟨Z2647,(R Z7218 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3825,Z7843,(R u65 Z237 65)⟩,⟨(R u87 Z1190 87),Z5505,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1959,(R Z6797 u94 94),Z1959,Z1959⟩,⟨Z2819,(R (R Z7362 u16 16) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z592 76),Z4486,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1363,Z5760,Z1363,Z1363⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7455 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨Z1582,(R Z6078 u70 70),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7024 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3294 126),(R Z7602 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7754,(R u1 Z36 1)⟩,⟨(R u87 Z1083 87),Z5369,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1819 107),(R Z6670 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2673,(R Z7256 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u8 Z1218 8),Z5675,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2006,Z6824,Z2006,Z2006⟩,⟨Z2844,(R (R Z7394 u16 16) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z631 45),Z4528,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1410,Z5789,Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R Z6944 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3083 124),Z7479,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u87 Z968 87),Z5213,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1610,(R Z6256 u16 16),Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z7073 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R Z7634 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3707,(R (R Z7781 u64 64) u94 94),(R Z87 u70 70)⟩,⟨Z1109,Z5448,Z1109,Z1109⟩,⟨Z1860,Z6736,Z1860,Z1860⟩,⟨(R Z2755 u62 62),(R Z7297 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4238,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1258 26),Z5704,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2050,(R Z6854 u94 94),Z2050,Z2050⟩,⟨Z2873,Z7415,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4566,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5824,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u107 Z2240 107),(R Z6971 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7530 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z998,Z5260,Z998,Z998⟩,⟨(R Z1647 u64 64),Z6336,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2523 49),(R Z7127 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,(R (R Z7659 u64 64) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3764,Z7804,(R Z165 u12 12)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5469,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1888 u108 108),Z6779,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u126 Z2778 126),(R (R Z7331 u16 16) u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4332,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u26 Z1314 26),Z5731,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2066,(R Z6888 u70 70),Z2066,Z2066⟩,⟨Z2892,Z7436,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z806 78),Z4608,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1514 u94 94),Z5982,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6997 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7569 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1019,Z5284,Z1019,Z1019⟩,⟨(R Z1675 u94 94),Z6464,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2555 113),(R Z7162 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3515,(R Z7688 u94 94),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7734 u94 94),(R u65 Z23 65)⟩,⟨Z1041,Z5326,Z1041,Z1041⟩,⟨Z1776,(R Z6580 u94 94),Z1776,Z1776⟩,⟨(R Z2652 u60 60),Z7232,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z251 8),Z3831,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 Z1194 87),Z5658,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1965,Z6803,Z1965,Z1965⟩,⟨(R u87 Z2823 87),(R (R Z7368 u16 16) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u76 Z597 76),Z4494,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1383,Z5764,Z1383,Z1383⟩,⟨Z2155,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2155,Z2155⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7459 u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z922,Z4708,Z922,Z922⟩,⟨Z1591,(R Z6108 u16 16),Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7033 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7607,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7768 u64 64),(R u1 Z40 1)⟩,⟨Z1097,Z5381,Z1097,Z1097⟩,⟨Z1833,(R Z6714 u70 70),Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R Z7260 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z348 u72 72),Z4206,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1223 u23 23),Z5682,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2021,Z6833,Z2021,Z2021⟩,⟨Z2852,Z7400,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4536,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1414 26),Z5796,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2222 43),(R Z6959 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3091 124),(R Z7485 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u87 Z980 87),Z5218,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1614,(R (R Z6292 u16 16) u64 64),Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R Z7081 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7644,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R (R Z7786 u64 64) u94 94),(R u1 Z100 1)⟩,⟨Z1113,Z5454,Z1113,Z1113⟩,⟨Z1866,(R Z6747 u64 64),Z1866,Z1866⟩,⟨(R Z2760 u62 62),(R Z7303 u16 16),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1296,Z5711,Z1296,Z1296⟩,⟨Z2054,(R Z6862 u64 64),Z2054,Z2054⟩,⟨Z2878,Z7420,Z2878,Z2878⟩⟩,⟨⟨(R Z747 u16 16),Z4574,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1468,Z5834,Z1468,Z1468⟩,⟨(R u43 Z2247 43),(R Z6975 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R Z7536 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1002,Z5267,Z1002,Z1002⟩,⟨(R (R Z1651 u16 16) u64 64),Z6402,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7138 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z7668,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3774,(R Z7811 u64 64),(R u76 Z181 76)⟩,⟨(R u87 Z1178 87),Z5480,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1904 45),Z6783,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2787,(R Z7339 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u26 Z1318 26),Z5737,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2076,(R Z6895 u70 70),Z2076,Z2076⟩,⟨(R u113 Z2937 113),Z7442,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z4632,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1518,(R Z5996 u94 94),Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R (R Z7004 u70 70) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),Z7576,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1025,Z5291,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6470,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3524,(R Z7696 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7738 u94 94),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),Z5357,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1781,(R (R Z6598 u64 64) u94 94),Z1781,Z1781⟩,⟨(R u124 Z2663 124),Z7240,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z272 u14 14),Z3868,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1199 87),Z5664,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1975,Z6812,Z1975,Z1975⟩,⟨Z2830,(R (R Z7376 u16 16) u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z605 76),Z4510,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1389,Z5770,Z1389,Z1389⟩,⟨Z2178,(R Z6936 u70 70),Z2178,Z2178⟩,⟨(R u107 Z3037 107),Z7464,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z933 u90 90),Z5197,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1602,Z6148,Z1602,Z1602⟩,⟨(R (R Z2482 u108 108) u110 110),(R Z7058 u16 16),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R u126 Z3306 126),(R Z7617 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7772 u94 94),(R u1 Z44 1)⟩,⟨Z1101,Z5392,Z1101,Z1101⟩,⟨Z1841,(R Z6721 u70 70),Z1841,Z1841⟩,⟨(R u113 Z2712 113),Z7270,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4214,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1232 87),Z5688,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2029,Z6842,Z2029,Z2029⟩,⟨Z2863,Z7405,Z2863,Z2863⟩⟩,⟨⟨(R u109 Z659 109),Z4550,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5806,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u107 Z2232 107),(R Z6963 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7502,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z990,Z5249,Z990,Z990⟩,⟨(R u87 Z1618 87),Z6304,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R Z7098 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,(R Z7651 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R (R Z7790 u64 64) u94 94),(R u65 Z118 65)⟩,⟨Z1122,Z5459,Z1122,Z1122⟩,⟨Z1873,(R Z6764 u16 16),Z1873,Z1873⟩,⟨(R u126 Z2769 126),(R Z7310 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4272,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),Z5718,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2058 8),Z6871,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2882,(R Z7425 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z751,Z4587,Z751,Z751⟩,⟨Z1487,Z5846,Z1487,Z1487⟩,⟨(R u45 Z2309 45),(R Z6979 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3186 126),Z7541,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1006,Z5271,Z1006,Z1006⟩,⟨Z1661,(R Z6414 u94 94),Z1661,Z1661⟩,⟨(R u49 Z2531 49),(R Z7143 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z7676,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3799,Z7820,(R Z190 u72 72)⟩,⟨(R u87 Z1182 87),Z5488,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1930 109),Z6787,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2809 u23 23),(R Z7345 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4368,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u26 Z1322 26),Z5743,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2083,(R Z6902 u70 70),Z2083,Z2083⟩,⟨(R u26 Z2966 26),Z7447,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1530 26),(R Z6042 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2334 45),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R Z7587 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1029,Z5302,Z1029,Z1029⟩,⟨Z1742,Z6486,Z1742,Z1742⟩,⟨(R u113 Z2603 113),Z7191,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3546,(R Z7700 u94 94),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,Z7706,(R u1 Z8 1)⟩,⟨Z1034,Z5316,Z1034,Z1034⟩,⟨Z1769,Z6540,Z1769,Z1769⟩,⟨(R u113 Z2617 113),Z7200,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,Z7838,(R u65 Z231 65)⟩,⟨(R u87 Z1187 87),Z5498,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1950,Z6793,Z1950,Z1950⟩,⟨Z2815,(R Z7359 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z556 107),Z4480,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1327 26),Z5755,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2100 u72 72),(R (R Z6917 u16 16) u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7452 u64 64),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1576,(R Z6056 u70 70),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7021 u64 64) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7599 u94 94),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7747 u64 64),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),Z5366,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z1802 43),Z6630,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2670,Z7249,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z340 87),Z3883,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u8 Z1215 8),Z5671,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z1994 u70 70) u110 110),Z6821,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2840,(R Z7386 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4522,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1407,Z5779,Z1407,Z1407⟩,⟨(R u43 Z2210 43),(R Z6941 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3079 124),Z7474,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z959 u23 23),Z5210,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1607 87),Z6190,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2495 49),(R Z7065 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,(R Z7626 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R Z7778 u94 94),(R u65 Z69 65)⟩,⟨Z1106,Z5443,Z1106,Z1106⟩,⟨Z1856,(R Z6727 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R Z7294 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4232,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1253 u72 72),Z5697,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2047,(R Z6851 u94 94),Z2047,Z2047⟩,⟨Z2869,Z7412,Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4560,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5818,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u107 Z2237 107),(R Z6968 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3121 45),Z7512,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z995,Z5257,Z995,Z995⟩,⟨Z1630,Z6326,Z1630,Z1630⟩,⟨(R u113 Z2520 113),Z7112,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3395,(R Z7656 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R (R Z7796 u64 64) u94 94),Z139⟩,⟨(R Z1143 u94 94),Z5466,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1884 u108 108),(R Z6773 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u126 Z2775 126),(R (R Z7323 u16 16) u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4326,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u26 Z1311 26),Z5726,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2063,(R Z6877 u64 64),Z2063,Z2063⟩,⟨Z2888,(R Z7433 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z775,Z4598,Z775,Z775⟩,⟨Z1509,Z5972,Z1509,Z1509⟩,⟨(R u109 Z2320 109),(R (R Z6992 u70 70) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7558,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1016,Z5279,Z1016,Z1016⟩,⟨(R Z1672 u94 94),Z6456,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2552 113),Z7158,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,Z7682,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7720,(R u65 Z20 65)⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨Z1773,(R Z6568 u64 64),Z1773,Z1773⟩,⟨(R Z2649 u60 60),Z7227,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7845 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),Z5653,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1961,Z6798,Z1961,Z1961⟩,⟨(R u87 Z2820 87),(R (R Z7363 u16 16) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u76 Z593 76),Z4488,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1365,Z5761,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6924 u16 16) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3011 43),(R Z7456 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u26 Z894 26),Z4694,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1584,(R Z6088 u70 70),Z1584,Z1584⟩,⟨Z2435,(R Z7025 u70 70),Z2435,Z2435⟩,⟨(R u124 Z3295 124),(R Z7603 u94 94),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7755,(R u1 Z37 1)⟩,⟨Z1093,Z5372,Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R Z6672 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2674 124),(R Z7257 u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z344,Z4192,Z344,Z344⟩,⟨Z1219,Z5676,Z1219,Z1219⟩,⟨Z2017,Z6825,Z2017,Z2017⟩,⟨Z2846,(R (R Z7396 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z633 45),Z4530,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1411,Z5790,Z1411,Z1411⟩,⟨(R u43 Z2217 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3085 124),Z7480,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u87 Z969 87),Z5214,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1611,(R (R Z6258 u16 16) u94 94),Z1611,Z1611⟩,⟨(R u113 Z2508 113),Z7074,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3322,Z7637,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7782 u94 94),Z88⟩,⟨Z1110,Z5449,Z1110,Z1110⟩,⟨Z1862,(R Z6739 u94 94),Z1862,Z1862⟩,⟨(R Z2756 u62 62),(R (R Z7298 u16 16) u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4240,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1261 26),Z5708,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2051,(R (R Z6855 u64 64) u94 94),Z2051,Z2051⟩,⟨Z2874,Z7417,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4568,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5827,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6972 u70 70),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7532 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z999,Z5262,Z999,Z999⟩,⟨(R (R Z1648 u16 16) u64 64),Z6356,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7128 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7661,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3767,Z7805,(R u76 Z175 76)⟩,⟨(R u87 Z1175 87),Z5472,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1889 u108 108),Z6780,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2779,(R (R Z7334 u16 16) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4337,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u26 Z1315 26),Z5732,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2067 8),(R Z6889 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2893,Z7438,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z807 78),Z4618,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1515 u94 94),Z5984,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z7001 u70 70) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),Z7571,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1020,Z5286,Z1020,Z1020⟩,⟨Z1676,Z6466,Z1676,Z1676⟩,⟨(R u113 Z2556 113),(R Z7173 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,Z7692,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,(R Z7735 u94 94),(R u65 Z24 65)⟩,⟨Z1042,Z5352,Z1042,Z1042⟩,⟨Z1778,(R Z6586 u94 94),Z1778,Z1778⟩,⟨(R u124 Z2659 124),Z7233,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z259 8),Z3854,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u87 Z1195 87),Z5659,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1967,(R Z6805 u64 64),Z1967,Z1967⟩,⟨Z2827,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z599 76),Z4496,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1385,Z5767,Z1385,Z1385⟩,⟨Z2175,(R Z6933 u70 70),Z2175,Z2175⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7460 u64 64) u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4718,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1599,Z6118,Z1599,Z1599⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7054 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7608,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R Z7769 u94 94),(R u1 Z41 1)⟩,⟨Z1098,Z5382,Z1098,Z1098⟩,⟨Z1837,(R (R Z6715 u16 16) u70 70),Z1837,Z1837⟩,⟨(R u49 Z2692 49),(R Z7261 u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4208,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1228 87),Z5683,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2022,Z6837,Z2022,Z2022⟩,⟨Z2853,Z7401,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4538,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1415 26),Z5797,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2223 43),(R Z6960 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3093 124),(R Z7488 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u87 Z981 87),Z5221,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1615 87),Z6296,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),(R Z7086 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z7787 u94 94),(R u1 Z102 1)⟩,⟨Z1114,Z5455,Z1114,Z1114⟩,⟨Z1867,Z6752,Z1867,Z1867⟩,⟨(R u126 Z2762 126),(R Z7305 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4266,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1301 u90 90),Z5712,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2055,Z6863,Z2055,Z2055⟩,⟨Z2879,(R Z7422 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1471,Z5839,Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z6976 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),(R Z7537 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1003,Z5268,Z1003,Z1003⟩,⟨Z1656,Z6404,Z1656,Z1656⟩,⟨(R u49 Z2528 49),(R Z7139 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,Z7673,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3793,(R Z7816 u64 64),(R u76 Z182 76)⟩,⟨(R u87 Z1179 87),Z5482,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1918 109),(R Z6784 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2790,(R (R Z7342 u16 16) u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u43 Z525 43),Z4352,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1319 26),Z5738,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2077,(R Z6897 u70 70),Z2077,Z2077⟩,⟨Z2942,(R Z7443 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z4636,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u26 Z1520 26),Z6006,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7005 u70 70) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3237,(R Z7577 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z1026,Z5293,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6472,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7186 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3525,(R Z7697 u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7739 u94 94),(R u65 Z28 65)⟩,⟨Z1067,Z5358,Z1067,Z1067⟩,⟨Z1782,(R (R Z6599 u64 64) u94 94),Z1782,Z1782⟩,⟨Z2664,Z7242,Z2664,Z2664⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u87 Z1200 87),Z5665,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1981,Z6813,Z1981,Z1981⟩,⟨(R u87 Z2831 87),(R Z7377 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u76 Z608 76),Z4512,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1390,Z5773,Z1390,Z1390⟩,⟨Z2201,(R (R Z6937 u70 70) u94 94),Z2201,Z2201⟩,⟨(R u107 Z3041 107),Z7466,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z934 u90 90),Z5198,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1603 87),(R Z6168 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2483 u108 108) u110 110),(R (R Z7059 u16 16) u94 94),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨(R u124 Z3307 124),Z7618,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7774 u94 94),(R u1 Z45 1)⟩,⟨Z1102,Z5398,Z1102,Z1102⟩,⟨Z1849,(R (R Z6722 u70 70) u94 94),Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R Z7271 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4216,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1234 87),Z5689,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2032,Z6843,Z2032,Z2032⟩,⟨(R Z2864 u64 64),Z7406,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4551,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u76 Z1445 76),Z5807,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u107 Z2233 107),(R Z6964 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7503 u94 94),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z991,Z5250,Z991,Z991⟩,⟨Z1621,Z6306,Z1621,Z1621⟩,⟨(R u113 Z2516 113),Z7101,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,(R Z7652 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7791 u94 94),(R u65 Z125 65)⟩,⟨Z1125,Z5460,Z1125,Z1125⟩,⟨Z1875,(R Z6765 u16 16),Z1875,Z1875⟩,⟨Z2770,(R Z7314 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z455,Z4274,Z455,Z455⟩,⟨Z1306,Z5719,Z1306,Z1306⟩,⟨(R u8 Z2059 8),Z6872,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2883,Z7428,Z2883,Z2883⟩⟩,⟨⟨Z756,Z4588,Z756,Z756⟩,⟨Z1488,Z5849,Z1488,Z1488⟩,⟨(R u45 Z2310 45),(R Z6980 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3189 126),Z7546,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1007,Z5272,Z1007,Z1007⟩,⟨Z1668,(R Z6416 u94 94),Z1668,Z1668⟩,⟨(R u49 Z2532 49),(R (R Z7144 u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,(R Z7677 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3800,Z7833,Z194⟩,⟨(R u87 Z1183 87),Z5489,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1931 109),Z6788,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2810 u23 23),(R Z7351 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4470,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u26 Z1323 26),Z5746,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2087,(R Z6904 u70 70),Z2087,Z2087⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7448,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z6044 u70 70),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7010 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3260,(R Z7588 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z1030,Z5303,Z1030,Z1030⟩,⟨Z1754,(R Z6492 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7192,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3547,(R Z7701 u94 94),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7708,(R u1 Z11 1)⟩,⟨Z1035,Z5317,Z1035,Z1035⟩,⟨Z1770,Z6546,Z1770,Z1770⟩,⟨Z2626,(R Z7201 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R Z7841 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1188 87),Z5499,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1955,Z6794,Z1955,Z1955⟩,⟨(R u87 Z2817 87),(R Z7360 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z557 107),Z4482,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1328 26),Z5756,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R Z2101 u72 72),(R (R Z6919 u16 16) u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u124 Z2986 124),(R Z7453 u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4678,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R (R Z6066 u70 70) u94 94),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7022 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3292 126),(R Z7600 u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7748,(R u65 Z34 65)⟩,⟨Z1076,Z5367,Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z6632,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2671 124),Z7251,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨Z1216,Z5673,Z1216,Z1216⟩,⟨(R (R Z1995 u70 70) u110 110),Z6822,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2841,(R (R Z7387 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4524,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1408,Z5782,Z1408,Z1408⟩,⟨(R u43 Z2212 43),(R Z6942 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3080 124),Z7475,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z962 u23 23),Z5211,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1608,(R Z6198 u94 94),Z1608,Z1608⟩,⟨(R u49 Z2505 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z7629 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7779 u94 94),(R u65 Z70 65)⟩,⟨Z1107,Z5444,Z1107,Z1107⟩,⟨Z1858,(R (R Z6730 u64 64) u70 70),Z1858,Z1858⟩,⟨Z2734,(R Z7295 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z372 8),Z4234,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1254,Z5698,Z1254,Z1254⟩,⟨Z2048,(R Z6852 u94 94),Z2048,Z2048⟩,⟨Z2870,Z7413,Z2870,Z2870⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4562,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u76 Z1456 76),Z5819,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 Z2238 107),(R Z6969 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7525,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z996,Z5258,Z996,Z996⟩,⟨Z1636,Z6328,Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R Z7117 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3399,(R Z7657 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7797,Z141⟩,⟨(R (R Z1145 u70 70) u94 94),Z5467,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1885 u108 108),(R Z6774 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2776,(R Z7326 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z489 76),Z4328,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1312 26),Z5727,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u8 Z2064 8),(R (R Z6885 u16 16) u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2889,Z7434,Z2889,Z2889⟩⟩,⟨⟨Z776,Z4602,Z776,Z776⟩,⟨Z1510,Z5976,Z1510,Z1510⟩,⟨(R u109 Z2321 109),(R Z6994 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7560 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1017,Z5280,Z1017,Z1017⟩,⟨(R Z1673 u94 94),(R Z6458 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2553 113),Z7159,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R Z7684 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7732 u64 64),(R u65 Z21 65)⟩,⟨Z1039,Z5322,Z1039,Z1039⟩,⟨Z1774,(R Z6572 u94 94),Z1774,Z1774⟩,⟨(R Z2650 u60 60),Z7228,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z244 u70 70),Z3829,(R Z7847 u64 64),(R Z244 u70 70)⟩,⟨(R u87 Z1192 87),Z5656,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1962,Z6800,Z1962,Z1962⟩,⟨Z2821,(R (R Z7364 u16 16) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u76 Z594 76),Z4490,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1366,Z5762,Z1366,Z1366⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6926 u16 16) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3016 43),(R Z7457 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z906,Z4696,Z906,Z906⟩,⟨Z1585,(R (R Z6100 u64 64) u70 70),Z1585,Z1585⟩,⟨(R Z2456 u64 64),(R (R Z7026 u64 64) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3297 124),(R (R Z7604 u64 64) u94 94),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7758 u64 64),(R u1 Z38 1)⟩,⟨Z1095,Z5376,Z1095,Z1095⟩,⟨(R u107 Z1828 107),(R Z6708 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2677,(R Z7258 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z345 87),Z4194,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u8 Z1220 8),Z5679,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2018,(R Z6828 u64 64),Z2018,Z2018⟩,⟨Z2847,Z7398,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z634 45),Z4532,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1412,Z5791,Z1412,Z1412⟩,⟨(R u43 Z2218 43),(R (R Z6950 u70 70) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3087 124),(R Z7482 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z971,Z5216,Z971,Z971⟩,⟨(R u87 Z1612 87),(R Z6272 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),Z7076,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7642 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7783 u94 94),(R u1 Z89 1)⟩,⟨Z1111,Z5450,Z1111,Z1111⟩,⟨Z1863,Z6740,Z1863,Z1863⟩,⟨Z2757,(R Z7301 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4252,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1292,Z5709,Z1292,Z1292⟩,⟨Z2052,Z6857,Z2052,Z2052⟩,⟨Z2876,Z7418,Z2876,Z2876⟩⟩,⟨⟨Z724,Z4570,Z724,Z724⟩,⟨Z1466,Z5828,Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R (R Z6973 u70 70) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),(R Z7534 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1000,Z5263,Z1000,Z1000⟩,⟨(R (R Z1649 u16 16) u64 64),Z6364,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7129,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,(R Z7666 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3769,Z7806,(R u76 Z176 76)⟩,⟨(R u87 Z1176 87),Z5473,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1890,Z6781,Z1890,Z1890⟩,⟨(R u126 Z2780 126),(R Z7335 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u76 Z500 76),Z4338,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1316 26),Z5733,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2068 8),(R (R Z6892 u70 70) u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u113 Z2928 113),Z7439,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z809 76),Z4624,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R Z1516 u94 94),Z5992,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7002 u70 70) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),Z7572,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1022,Z5287,Z1022,Z1022⟩,⟨(R Z1677 u94 94),Z6468,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2557 113),(R Z7177 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3519,Z7694,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7736 u94 94),(R u65 Z25 65)⟩,⟨(R Z1063 u23 23),Z5353,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1779,(R Z6588 u94 94),Z1779,Z1779⟩,⟨Z2661,Z7238,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z260 8),Z3861,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1196 87),Z5662,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1970,Z6806,Z1970,Z1970⟩,⟨(R u87 Z2828 87),(R Z7371 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u76 Z602 76),Z4498,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1387,Z5768,Z1387,Z1387⟩,⟨Z2176,(R Z6934 u70 70),Z2176,Z2176⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7462,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z931 u90 90),Z5193,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u87 Z1600 87),(R Z6134 u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7056 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 Z3304 126),(R Z7611 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R Z7770 u94 94),(R u1 Z42 1)⟩,⟨Z1099,Z5384,Z1099,Z1099⟩,⟨Z1838,(R Z6718 u70 70),Z1838,Z1838⟩,⟨(R u49 Z2694 49),(R Z7263 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z356 8),Z4210,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1229 87),Z5686,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2023,(R Z6838 u64 64),Z2023,Z2023⟩,⟨Z2856,(R Z7402 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4540,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1418,Z5798,Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R Z6961 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3096 124),(R Z7492 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z986,Z5247,Z986,Z986⟩,⟨(R u87 Z1616 87),Z6298,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),Z7087,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z7647,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R Z7788 u94 94),(R u65 Z115 65)⟩,⟨Z1115,Z5456,Z1115,Z1115⟩,⟨Z1869,(R Z6755 u94 94),Z1869,Z1869⟩,⟨Z2764,(R (R Z7306 u16 16) u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z4268,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1302 u90 90),Z5713,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2056 8),Z6869,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2880,Z7423,Z2880,Z2880⟩⟩,⟨⟨(R Z749 u16 16),Z4585,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1475,Z5842,Z1475,Z1475⟩,⟨(R u45 Z2300 45),(R Z6977 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),(R (R Z7538 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1004,Z5269,Z1004,Z1004⟩,⟨Z1658,Z6406,Z1658,Z1658⟩,⟨(R u49 Z2529 49),(R Z7140 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z7674,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z183,Z3794,Z7818,Z183⟩,⟨(R u87 Z1180 87),Z5484,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1924 109),Z6785,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2793,(R Z7343 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u43 Z531 43),Z4356,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1320 26),Z5739,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2078,(R Z6898 u70 70),Z2078,Z2078⟩,⟨Z2946,(R Z7444 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z819 78),Z4650,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1521,Z6008,Z1521,Z1521⟩,⟨(R u45 Z2330 45),(R (R Z7006 u70 70) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3252,(R Z7579 u94 94),Z3252,Z3252⟩⟩,⟨⟨Z1027,Z5298,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6474,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z7189,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3528,(R Z7698 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R (R Z7740 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R Z1068 u23 23),Z5359,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1784,(R (R Z6600 u64 64) u94 94),Z1784,Z1784⟩,⟨(R u124 Z2665 124),Z7246,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z305 8),Z3880,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1201,Z5666,Z1201,Z1201⟩,⟨(R Z1990 u110 110),(R Z6817 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u87 Z2832 87),(R Z7383 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4514,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1394,Z5774,Z1394,Z1394⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6938 u70 70),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u107 Z3042 107),(R Z7467 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z936,Z5203,Z936,Z936⟩,⟨Z1604,Z6174,Z1604,Z1604⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z7061 u16 16),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨(R u124 Z3308 124),Z7619,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R (R Z7775 u64 64) u94 94),(R u65 Z63 65)⟩,⟨Z1103,Z5408,Z1103,Z1103⟩,⟨Z1850,(R Z6723 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7282 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4220,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u87 Z1236 87),Z5692,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2043,(R Z6848 u94 94),Z2043,Z2043⟩,⟨(R Z2865 u64 64),Z7408,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4552,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u124 Z1446 124),Z5810,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2234 107),(R Z6965 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7506,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z992,Z5252,Z992,Z992⟩,⟨Z1625,Z6312,Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z7108,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R Z7653 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7792 u94 94),(R u65 Z127 65)⟩,⟨Z1128,Z5463,Z1128,Z1128⟩,⟨Z1876,(R Z6767 u16 16),Z1876,Z1876⟩,⟨(R u126 Z2771 126),(R Z7315 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z459,Z4280,Z459,Z459⟩,⟨(R u26 Z1308 26),Z5720,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2060,(R Z6873 u64 64),Z2060,Z2060⟩,⟨Z2885,Z7429,Z2885,Z2885⟩⟩,⟨⟨Z772,Z4592,Z772,Z772⟩,⟨Z1489,Z5856,Z1489,Z1489⟩,⟨(R u45 Z2311 45),(R (R Z6981 u64 64) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3195 126),Z7552,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1008,Z5273,Z1008,Z1008⟩,⟨Z1669,Z6442,Z1669,Z1669⟩,⟨(R u113 Z2549 113),Z7146,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,Z7678,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,Z7834,(R u1 Z195 1)⟩,⟨(R u87 Z1184 87),Z5493,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1936 109),Z6790,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2811 u23 23),(R (R Z7352 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4472,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u26 Z1324 26),Z5749,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2092,(R Z6905 u70 70),Z2092,Z2092⟩,⟨(R u124 Z2975 124),Z7449,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4660,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,(R Z6050 u70 70),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7012 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3261,(R Z7596 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1031,Z5306,Z1031,Z1031⟩,⟨Z1755,(R Z6498 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z7193 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3551,(R Z7702 u94 94),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z7711 u64 64),(R u1 Z18 1)⟩,⟨Z1036,Z5318,Z1036,Z1036⟩,⟨Z1771,Z6548,Z1771,Z1771⟩,⟨Z2628,Z7215,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R Z7842 u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1189 87),Z5502,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1956,Z6796,Z1956,Z1956⟩,⟨Z2818,(R (R Z7361 u16 16) u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z558 107),Z4484,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z5757,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6920 u16 16) u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2989 126),(R Z7454 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4680,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,(R (R Z6068 u70 70) u94 94),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7023 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3293 126),(R Z7601 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7750,Z35⟩,⟨(R u87 Z1082 87),Z5368,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1818 107),Z6668,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2672 124),Z7255,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3885,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u8 Z1217 8),Z5674,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1996,Z6823,Z1996,Z1996⟩,⟨Z2843,(R (R Z7391 u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨Z618,Z4526,Z618,Z618⟩,⟨Z1409,Z5785,Z1409,Z1409⟩,⟨(R u43 Z2213 43),(R Z6943 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3082 124),(R Z7478 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u87 Z967 87),Z5212,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1609 87),(R Z6236 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),Z7069,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z7633,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R Z7780 u94 94),(R u65 Z71 65)⟩,⟨Z1108,Z5447,Z1108,Z1108⟩,⟨Z1859,(R Z6732 u16 16),Z1859,Z1859⟩,⟨Z2750,(R Z7296 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4236,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1255 26),Z5701,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,(R Z6853 u94 94),Z2049,Z2049⟩,⟨Z2872,(R Z7414 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4564,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u124 Z1457 124),Z5823,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2239 107),(R (R Z6970 u64 64) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7526,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z997,Z5259,Z997,Z997⟩,⟨(R Z1646 u16 16),Z6332,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,(R Z7119 u94 94),Z2522,Z2522⟩,⟨Z3412,(R Z7658 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3763,Z7803,(R u8 Z160 8)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5468,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1887 u108 108),(R (R Z6778 u16 16) u64 64),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u126 Z2777 126),(R Z7328 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4330,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1313 26),Z5728,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2065 8),(R Z6886 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2891,(R Z7435 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4604,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨(R Z1513 u94 94),Z5978,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6995 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7567,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1018,Z5281,Z1018,Z1018⟩,⟨(R Z1674 u94 94),(R Z6460 u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2554 113),Z7160,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,(R Z7686 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7733 u94 94),(R u65 Z22 65)⟩,⟨Z1040,Z5323,Z1040,Z1040⟩,⟨Z1775,(R Z6578 u94 94),Z1775,Z1775⟩,⟨Z2651,(R Z7229 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z250 8),Z3830,(R Z7850 u64 64),(R u8 Z250 8)⟩,⟨(R u87 Z1193 87),Z5657,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1964,Z6801,Z1964,Z1964⟩,⟨(R u87 Z2822 87),(R (R Z7366 u16 16) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u76 Z596 76),Z4492,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1371,Z5763,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6928 u16 16) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7458 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z921,Z4706,Z921,Z921⟩,⟨Z1588,(R Z6105 u16 16),Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R (R Z7030 u64 64) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 (R u124 Z3301 124) 126),Z7606,(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z7764,(R u1 Z39 1)⟩,⟨Z1096,Z5377,Z1096,Z1096⟩,⟨(R u107 Z1830 107),(R Z6713 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2682 49),(R Z7259 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z346 87),Z4196,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u8 Z1221 8),Z5681,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2020,(R Z6830 u94 94),Z2020,Z2020⟩,⟨Z2850,Z7399,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4534,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1413,Z5792,Z1413,Z1413⟩,⟨(R u43 Z2221 43),(R Z6953 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3089 124),Z7484,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u87 Z979 87),Z5217,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1613 87),(R Z6276 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),Z7078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,(R Z7643 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7784 u94 94),(R u1 Z91 1)⟩,⟨Z1112,Z5453,Z1112,Z1112⟩,⟨Z1864,Z6742,Z1864,Z1864⟩,⟨(R Z2759 u62 62),(R Z7302 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z406,Z4254,Z406,Z406⟩,⟨Z1293,Z5710,Z1293,Z1293⟩,⟨(R u8 Z2053 8),Z6858,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2877,Z7419,Z2877,Z2877⟩⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1467,Z5831,Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R Z6974 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R Z7535 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1001,Z5264,Z1001,Z1001⟩,⟨(R (R Z1650 u16 16) u64 64),Z6384,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7131,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,Z7667,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z177,Z3773,(R Z7807 u64 64),Z177⟩,⟨(R u87 Z1177 87),Z5475,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z1892 45),Z6782,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2783,(R Z7337 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z503 78),Z4344,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1317 26),Z5734,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2069 8),(R Z6893 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u113 Z2934 113),Z7441,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z810 76),Z4630,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1517 u94 94),(R Z5994 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7003 u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),Z7574,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1024,Z5288,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6469,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7178 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3521,Z7695,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7737 u94 94),(R u65 Z26 65)⟩,⟨(R Z1064 u23 23),Z5356,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1780,(R (R Z6597 u64 64) u94 94),Z1780,Z1780⟩,⟨(R u124 Z2662 124),(R Z7239 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z263 8),Z3866,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u87 Z1197 87),Z5663,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1972,(R Z6809 u94 94),Z1972,Z1972⟩,⟨(R u87 Z2829 87),(R Z7374 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u76 Z603 76),Z4500,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1388,Z5769,Z1388,Z1388⟩,⟨Z2177,(R Z6935 u70 70),Z2177,Z2177⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7463,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z932,Z5196,Z932,Z932⟩,⟨Z1601,(R Z6136 u94 94),Z1601,Z1601⟩,⟨Z2481,(R Z7057 u16 16),Z2481,Z2481⟩,⟨(R u126 Z3305 126),Z7612,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7771 u94 94),(R u1 Z43 1)⟩,⟨Z1100,Z5385,Z1100,Z1100⟩,⟨Z1840,(R Z6719 u70 70),Z1840,Z1840⟩,⟨(R u113 Z2708 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4212,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1231 87),Z5687,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2026,(R Z6839 u94 94),Z2026,Z2026⟩,⟨Z2859,Z7403,Z2859,Z2859⟩⟩,⟨⟨(R u109 Z657 109),Z4549,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1424 26),Z5801,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2225 43),(R (R Z6962 u70 70) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7496,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z989,Z5248,Z989,Z989⟩,⟨Z1617,Z6302,Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z7089,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,Z7650,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7789 u94 94),(R u65 Z117 65)⟩,⟨Z1117,Z5458,Z1117,Z1117⟩,⟨Z1870,Z6758,Z1870,Z1870⟩,⟨(R u126 Z2768 126),(R Z7308 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4270,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z5716,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2057,Z6870,Z2057,Z2057⟩,⟨Z2881,Z7424,Z2881,Z2881⟩⟩,⟨⟨Z750,Z4586,Z750,Z750⟩,⟨Z1477,Z5843,Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R Z6978 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3185 126),Z7540,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1005,Z5270,Z1005,Z1005⟩,⟨Z1660,Z6410,Z1660,Z1660⟩,⟨(R u49 Z2530 49),(R Z7141 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z7675,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3795,Z7819,(R u76 Z187 76)⟩,⟨(R u87 Z1181 87),Z5487,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1925 109),Z6786,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2795,(R (R Z7344 u16 16) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4366,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u26 Z1321 26),Z5742,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2081,(R (R Z6900 u64 64) u70 70),Z2081,Z2081⟩,⟨(R u26 Z2956 26),Z7445,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u76 Z822 76),Z4652,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u26 Z1524 26),Z6012,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2331 45),(R (R Z7007 u70 70) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3255,Z7584,Z3255,Z3255⟩⟩,⟨⟨Z1028,Z5299,Z1028,Z1028⟩,⟨Z1731,Z6476,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z7190,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3545,(R Z7699 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7742,(R u65 Z30 65)⟩,⟨(R u87 Z1070 87),Z5362,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1789 43),Z6605,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2668 124),(R Z7247 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3881,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1212,Z5667,Z1212,Z1212⟩,⟨(R (R Z1991 u70 70) u110 110),Z6819,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u87 Z2833 87),(R Z7384 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4516,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1398,Z5775,Z1398,Z1398⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z6939 u70 70),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨(R u107 Z3044 107),Z7468,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z957 u23 23),Z5204,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1605,Z6182,Z1605,Z1605⟩,⟨(R Z2485 u110 110),(R Z7062 u16 16),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u124 Z3309 124),Z7620,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7776 u94 94),(R u65 Z64 65)⟩,⟨Z1104,Z5411,Z1104,Z1104⟩,⟨Z1852,(R Z6724 u70 70),Z1852,Z1852⟩,⟨(R u113 Z2718 113),(R Z7292 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4224,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1238,Z5693,Z1238,Z1238⟩,⟨Z2044,(R Z6849 u94 94),Z2044,Z2044⟩,⟨(R Z2866 u64 64),(R Z7410 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4554,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u76 Z1447 76),Z5813,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u107 Z2235 107),(R Z6966 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7507,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z993,Z5253,Z993,Z993⟩,⟨Z1626,(R Z6314 u94 94),Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R Z7109 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,(R Z7654 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R (R Z7793 u64 64) u94 94),(R u65 Z128 65)⟩,⟨Z1134,Z5464,Z1134,Z1134⟩,⟨Z1879,(R (R Z6770 u16 16) u94 94),Z1879,Z1879⟩,⟨Z2773,(R Z7317 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u26 Z469 26),Z4296,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1309 26),Z5721,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2061,Z6874,Z2061,Z2061⟩,⟨Z2886,Z7430,Z2886,Z2886⟩⟩,⟨⟨Z773,Z4594,Z773,Z773⟩,⟨Z1490,Z5859,Z1490,Z1490⟩,⟨(R u45 Z2312 45),(R (R Z6983 u70 70) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7556 u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1009,Z5276,Z1009,Z1009⟩,⟨Z1670,(R Z6446 u64 64),Z1670,Z1670⟩,⟨(R u113 Z2550 113),(R Z7151 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,Z7679,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3811,(R Z7836 u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1185 87),Z5494,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1939,Z6791,Z1939,Z1939⟩,⟨(R Z2812 u23 23),(R (R Z7353 u16 16) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u107 Z551 107),Z4474,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1325 26),Z5753,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2097 u72 72),(R (R Z6908 u70 70) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u126 Z2978 126),Z7450,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4670,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,(R Z6052 u70 70),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7015 u64 64) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3262,(R Z7597 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1032,Z5309,Z1032,Z1032⟩,⟨Z1756,(R Z6534 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7194,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3564,(R Z7703 u94 94),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31836 ok31836)
