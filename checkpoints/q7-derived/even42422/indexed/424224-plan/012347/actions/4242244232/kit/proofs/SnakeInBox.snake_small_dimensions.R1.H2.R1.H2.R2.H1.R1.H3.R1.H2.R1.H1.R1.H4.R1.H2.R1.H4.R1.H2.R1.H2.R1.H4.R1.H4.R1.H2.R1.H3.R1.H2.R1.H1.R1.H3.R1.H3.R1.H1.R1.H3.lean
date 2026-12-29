import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27173 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214345) (lf 3589) (lf 3589)) (node (lf 20003) (lf 17061789064208) (lf 20003) (lf 20003)) (node (lf 30791799493) (lf 16521157978158) (lf 30791799493) (lf 30791799493)) (node (lf 6489413298765205544) (lf 7330463102296078) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 4758337233296296964) (lf 13421542128656) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8174891678910600) (lf 7471614250740760) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 32132931275) (lf 8953897401511990) (lf 32132931275) (lf 32132931275)) (node (lf 29679153) (lf 16380778830910) (lf 29679153) (lf 29679153))) (node (node (lf 10876100105) (lf 44074536) (lf 10876100105) (lf 10876100105)) (node (lf 46486161) (lf 33317483548) (lf 46486161) (lf 46486161)) (node (lf 111315) (lf 14525078206472) (lf 111315) (lf 111315)) (node (lf 33484826840) (lf 13081961856060) (lf 33484826840) (lf 33484826840))) (node (node (lf 41758343) (lf 16518487007296) (lf 41758343) (lf 41758343)) (node (lf 42429610524) (lf 15415736556584) (lf 42429610524) (lf 42429610524)) (node (lf 30257295568) (lf 8384069322156040) (lf 30257295568) (lf 30257295568)) (lf 214297))) (node (node (node (lf 99979) (lf 221527) (lf 99979) (lf 99979)) (node (lf 7394315783) (lf 7050087903559696) (lf 7394315783) (lf 7394315783)) (node (lf 5912387943877872708) (lf 50364474) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8742248285587624) (lf 12116141563924) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 7048439726935172) (lf 26212326424) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 49632909) (lf 7895888303269912) (lf 49632909) (lf 49632909)) (node (lf 15187877393) (lf 16522768597050) (lf 15187877393) (lf 15187877393)) (node (lf 16593398636720) (lf 6204154091426854) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 28089589385) (lf 26894700590) (lf 28089589385) (lf 28089589385)) (node (lf 24474633362) (lf 17482429013020) (lf 24474633362) (lf 24474633362)) (node (lf 31765077) (lf 28364587050) (lf 31765077) (lf 31765077)) (lf 125116)) (node (node (lf 14864921996436) (lf 16522790363232) (lf 14864921996436) (lf 14864921996436)) (node (lf 8471207455) (lf 8738940997632040) (lf 8471207455) (lf 8471207455)) (node (lf 124647) (lf 6697968228399112) (lf 124647) (lf 124647)) (lf 202021))) (node (node (node (lf 43324037) (lf 201065) (lf 43324037) (lf 43324037)) (node (lf 6587436581) (lf 39860248) (lf 6587436581) (lf 6587436581)) (node (lf 31327621769) (lf 28506630216) (lf 31327621769) (lf 31327621769)) (node (lf 25028950545508) (lf 8386957150813204) (lf 25028950545508) (lf 25028950545508))) (node (node (lf 3896777221) (lf 83484) (lf 3896777221) (lf 3896777221)) (node (lf 14914708015) (lf 22560657436) (lf 14914708015) (lf 14914708015)) (node (lf 63283913) (lf 8458843629594688) (lf 63283913) (lf 63283913)) (node (lf 65399509) (lf 6626779413372970) (lf 65399509) (lf 65399509))) (node (node (lf 13380115) (lf 54101582) (lf 13380115) (lf 13380115)) (node (lf 25683650215) (lf 24469072926) (lf 25683650215) (lf 25683650215)) (node (lf 56988313) (lf 14526160865322) (lf 56988313) (lf 56988313)) (lf 33342017)) (node (node (lf 81439) (lf 8736188997316624) (lf 81439) (lf 81439)) (node (lf 34141732510) (lf 58769454) (lf 34141732510) (lf 34141732510)) (node (lf 30722629) (lf 6626088192068620) (lf 30722629) (lf 30722629)) (lf 198961))) (node (node (node (lf 43848327) (lf 203659) (lf 43848327) (lf 43848327)) (node (lf 7663276553) (lf 39869464) (lf 7663276553) (lf 7663276553)) (node (lf 27970341004) (lf 34150087776) (lf 27970341004) (lf 27970341004)) (node (lf 34288819919) (lf 16378094476330) (lf 34288819919) (lf 34288819919))) (node (node (lf 4866635141830415366) (lf 12528863702046) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6589010449) (lf 47737884) (lf 6589010449) (lf 6589010449)) (node (lf 15725791765) (lf 8458845508642894) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 6909079831214128) (lf 64874167) (lf 64874167))) (node (node (lf 28494080658) (lf 13770115551286) (lf 28494080658) (lf 28494080658)) (node (lf 16255315481) (lf 7261196016713758) (lf 16255315481) (lf 16255315481)) (node (lf 128667) (lf 31197024312) (lf 128667) (lf 128667)) (lf 198921)) (node (node (lf 21650813585) (lf 8455126335372304) (lf 21650813585) (lf 21650813585)) (node (lf 25953925296) (lf 14182002491438) (lf 25953925296) (lf 25953925296)) (node (lf 62771943) (lf 21512089614) (lf 62771943) (lf 62771943)) (lf 201023)))) (node (node (node (node (lf 4650039322884967428) (lf 213327) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85667) (lf 25807585296) (lf 85667) (lf 85667)) (node (lf 101959) (lf 17072526508078) (lf 101959) (lf 101959)) (node (lf 33481412297) (lf 12938336301070) (lf 33481412297) (lf 33481412297))) (node (node (lf 22722974343) (lf 51191824) (lf 22722974343) (lf 22722974343)) (node (lf 7931188747) (lf 17475181245464) (lf 7931188747) (lf 7931188747)) (node (lf 32132402831) (lf 16518473613370) (lf 32132402831) (lf 32132402831)) (node (lf 29678161) (lf 6626366291203108) (lf 29678161) (lf 29678161))) (node (node (lf 10884489741) (lf 13426111840296) (lf 10884489741) (lf 10884489741)) (node (lf 63267473) (lf 14594320924700) (lf 63267473) (lf 63267473)) (node (lf 111255) (lf 15352396292104) (lf 111255) (lf 111255)) (node (lf 128635) (lf 8387374836385852) (lf 128635) (lf 128635))) (node (node (lf 7656975881) (lf 14595423774792) (lf 7656975881) (lf 7656975881)) (node (lf 8740697647) (lf 44069928) (lf 8740697647) (lf 8740697647)) (node (lf 15491735330976) (lf 6625950216243208) (lf 15491735330976) (lf 15491735330976)) (lf 212253))) (node (node (node (lf 68101) (lf 221531) (lf 68101) (lf 68101)) (node (lf 5299825684777029154) (lf 8738937776406544) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31325523653) (lf 58769466) (lf 31325523653) (lf 31325523653)) (node (lf 8742248285049000) (lf 14315164835860) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 3938827) (lf 13770107686936) (lf 3938827) (lf 3938827)) (node (lf 49629837) (lf 8459662894612504) (lf 49629837) (lf 49629837)) (node (lf 15192072721) (lf 17488066179130) (lf 15192072721) (lf 15192072721)) (node (lf 124531) (lf 7330466323521574) (lf 124531) (lf 124531))) (node (node (lf 23794621065) (lf 32263430190) (lf 23794621065) (lf 23794621065)) (node (lf 93751) (lf 16522768597020) (lf 93751) (lf 93751)) (node (lf 25473561) (lf 15348108648484) (lf 25473561) (lf 25473561)) (lf 6885977045520137278)) (node (node (lf 8141339) (lf 17074673999939) (lf 8141339) (lf 8141339)) (node (lf 17062194735) (lf 8459665042096168) (lf 17062194735) (lf 17062194735)) (node (lf 120515) (lf 12937543579656) (lf 120515) (lf 120515)) (lf 197927))) (node (node (node (lf 51714693) (lf 199021) (lf 51714693) (lf 51714693)) (node (lf 7663276583) (lf 16513104885784) (lf 7663276583) (lf 7663276583)) (node (lf 8177645701663880) (lf 34143796296) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 48884669028) (lf 12116681580580) (lf 48884669028) (lf 48884669028))) (node (node (lf 72331) (lf 42759196) (lf 72331) (lf 72331)) (node (lf 14910510631) (lf 16515252375580) (lf 14910510631) (lf 14910510631)) (node (lf 63283857) (lf 8741143242129472) (lf 63283857) (lf 63283857)) (node (lf 126583) (lf 7331291494119466) (lf 126583) (lf 126583))) (node (node (lf 47000211) (lf 58803808) (lf 47000211) (lf 47000211)) (node (lf 33201942183) (lf 30106239006) (lf 33201942183) (lf 33201942183)) (node (lf 47643) (lf 28364560426) (lf 47643) (lf 47643)) (lf 29672001)) (node (node (lf 10069198377856014) (lf 37763088) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17071677) (lf 13218583964718) (lf 17071677) (lf 17071677)) (node (lf 61196997) (lf 13075507343372) (lf 61196997) (lf 61196997)) (lf 197939))) (node (node (node (lf 52240007) (lf 201607) (lf 52240007) (lf 52240007)) (node (lf 23800925861) (lf 17062862806040) (lf 23800925861) (lf 23800925861)) (node (lf 54626444) (lf 13218583966774) (lf 54626444) (lf 54626444)) (node (lf 17487022118118) (lf 14317315465264) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 27824824975) (lf 13770109259806) (lf 27824824975) (lf 27824824975)) (node (lf 15179472401) (lf 54041628) (lf 15179472401) (lf 15179472401)) (node (lf 32940337861) (lf 8953900622737486) (lf 32940337861) (lf 32940337861)) (node (lf 8953906156129462) (lf 8386823469955120) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 77335) (lf 17068650459190) (lf 77335) (lf 77335)) (node (lf 10981929802813464) (lf 8950045889560606) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 24422941) (lf 29979891772) (lf 24422941) (lf 24422941)) (lf 203021)) (node (node (lf 30241275537) (lf 6766963657297936) (lf 30241275537) (lf 30241275537)) (node (lf 25953394848) (lf 17068231524398) (lf 25953394848) (lf 25953394848)) (node (lf 64872167) (lf 16376747580430) (lf 64872167) (lf 64872167)) (lf 215361)))) (node (node (node (node (lf 83589) (lf 211285) (lf 83589) (lf 83589)) (node (lf 20079519484450) (lf 32250060816) (lf 20079519484450) (lf 20079519484450)) (node (lf 52792967) (lf 17488066179118) (lf 52792967) (lf 52792967)) (node (lf 32407669417) (lf 7331287736023054) (lf 32407669417) (lf 32407669417))) (node (node (lf 22722974341) (lf 16518884679696) (lf 22722974341) (lf 22722974341)) (node (lf 10492233332311050) (lf 8457463871340568) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8389164252630158) (lf 17069305270330) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 29676081) (lf 13078728568868) (lf 29676081) (lf 29676081))) (node (node (lf 9575653213215752) (lf 16515265781800) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32397157009) (lf 17480549957660) (lf 32397157009) (lf 32397157009)) (node (lf 126687) (lf 14522663851022) (lf 126687) (lf 126687)) (node (lf 128755) (lf 15968179900476) (lf 128755) (lf 128755))) (node (node (lf 9857679021583380) (lf 17481641819208) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8740695583) (lf 30108860456) (lf 8740695583) (lf 8740695583)) (node (lf 58983) (lf 7330049980126216) (lf 58983) (lf 58983)) (lf 210207))) (node (node (node (lf 5511685) (lf 215393) (lf 5511685) (lf 5511685)) (node (lf 31048683143) (lf 8458424870280208) (lf 31048683143) (lf 31048683143)) (node (lf 31325523593) (lf 26893914176) (lf 31325523593) (lf 31325523593)) (node (lf 29152811) (lf 6203876797598740) (lf 29152811) (lf 29152811))) (node (node (lf 37558923) (lf 17068642594840) (lf 37558923) (lf 37558923)) (node (lf 25277581452) (lf 21218475036) (lf 25277581452) (lf 25277581452)) (node (lf 54894225) (lf 8458018995867712) (lf 54894225) (lf 54894225)) (node (lf 64874163) (lf 14315952304166) (lf 64874163) (lf 64874163))) (node (node (lf 28097979021) (lf 34142485550) (lf 28097979021) (lf 28097979021)) (node (lf 8470687271) (lf 17486992433180) (lf 8470687271) (lf 8470687271)) (node (lf 59093717) (lf 14522670142502) (lf 59093717) (lf 59093717)) (lf 17557085600958)) (node (node (lf 41760395) (lf 17488075881592) (lf 41760395) (lf 41760395)) (node (lf 5733016363414871070) (lf 8953345766645800) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 8530729332999330) (lf 7331836686534664) (lf 8530729332999330) (lf 8530729332999330)) (lf 208167))) (node (node (node (lf 69127) (lf 209261) (lf 69127) (lf 69127)) (node (lf 14107824679) (lf 6766277536267288) (lf 14107824679) (lf 14107824679)) (node (lf 106187) (lf 33340059726) (lf 106187) (lf 106187)) (node (lf 15195741743) (lf 12116950016038) (lf 15195741743) (lf 15195741743))) (node (node (lf 72325) (lf 30115938332) (lf 72325) (lf 72325)) (node (lf 8468057615) (lf 24441805852) (lf 8468057615) (lf 8468057615)) (node (lf 32405562001) (lf 8953898743689280) (lf 32405562001) (lf 32405562001)) (node (lf 33353319) (lf 8386960103603242) (lf 33353319) (lf 33353319))) (node (node (lf 76309) (lf 62971971) (lf 76309) (lf 76309)) (node (lf 16929599868054) (lf 12528166399006) (lf 16929599868054) (lf 16929599868054)) (node (lf 63003) (lf 28366106672) (lf 63003) (lf 63003)) (lf 201987)) (node (node (lf 25677872791) (lf 14175560022032) (lf 25677872791) (lf 25677872791)) (node (lf 8740172337) (lf 17479207775278) (lf 8740172337) (lf 8740172337)) (node (lf 60132005) (lf 12938080450572) (lf 60132005) (lf 60132005)) (lf 198969))) (node (node (node (lf 70153) (lf 213375) (lf 70153) (lf 70153)) (node (lf 31319216807) (lf 25809682456) (lf 31319216807) (lf 31319216807)) (node (lf 14918915655) (lf 15417615610934) (lf 14918915655) (lf 14918915655)) (node (lf 17486886587598) (lf 25274906680) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14177456430730) (lf 17063668106782) (lf 14177456430730) (lf 14177456430730)) (node (lf 15183667729) (lf 65073180) (lf 15183667729) (lf 15183667729)) (node (lf 16796599297172) (lf 8953351672225876) (lf 16796599297172) (lf 16796599297172)) (node (lf 31779385) (lf 13081949796408) (lf 31779385) (lf 31779385))) (node (node (lf 14433815) (lf 30115938362) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 8951420279105566) (lf 8471737907) (lf 8471737907)) (node (lf 48671) (lf 7327988395808776) (lf 48671) (lf 48671)) (lf 211217)) (node (node (lf 30249665177) (lf 8737288508952592) (lf 30249665177) (lf 30249665177)) (node (lf 102083) (lf 17069305270318) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 11426506755086) (lf 60657319) (lf 60657319)) (lf 222127)))) (node (node (node (node (lf 83591) (lf 210263) (lf 83591) (lf 83591)) (node (lf 60117669) (lf 7893825645210640) (lf 60117669) (lf 60117669)) (node (lf 102985) (lf 30112530486) (lf 102985) (lf 102985)) (node (lf 33483510441) (lf 8175850111400974) (lf 33483510441) (lf 33483510441))) (node (node (lf 27022144137) (lf 21917349912) (lf 27022144137) (lf 27022144137)) (node (lf 49636011) (lf 7895063669542936) (lf 49636011) (lf 49636011)) (node (lf 15187877449) (lf 17070110579770) (lf 15187877449) (lf 15187877449)) (node (lf 32409232049) (lf 7331290688813092) (lf 32409232049) (lf 32409232049))) (node (node (lf 23794622093) (lf 83502) (lf 23794622093) (lf 23794622093)) (node (lf 10770410849977362) (lf 17481623703580) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8670640303869078) (lf 28361959444) (lf 8670640303869078) (lf 8670640303869078)) (lf 128244)) (node (node (lf 21649238665) (lf 16521179750484) (lf 21649238665) (lf 21649238665)) (node (lf 17062723103) (lf 17477328729128) (lf 17062723103) (lf 17062723103)) (node (lf 120549) (lf 7330599735944200) (lf 120549) (lf 120549)) (lf 218399))) (node (node (node (lf 18098693) (lf 221537) (lf 18098693) (lf 18098693)) (node (lf 15828072088710) (lf 8742236311314448) (lf 15828072088710) (lf 15828072088710)) (node (lf 31329718981) (lf 32262643776) (lf 31329718981) (lf 31329718981)) (node (lf 62772907) (lf 15962810118164) (lf 62772907) (lf 62772907))) (node (node (lf 44906123) (lf 26213891100) (lf 44906123) (lf 44906123)) (node (lf 14911036971) (lf 14177439071260) (lf 14911036971) (lf 14911036971)) (node (lf 32405562063) (lf 8458431312731200) (lf 32405562063) (lf 32405562063)) (node (lf 25579782195284) (lf 8175715893671974) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 7330463521249416) (lf 99898) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5586648824694721558) (lf 21221628958) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 59093705) (lf 14523744937002) (lf 59093705) (lf 59093705)) (lf 33354337)) (node (node (lf 9998687764228108) (lf 20438855696) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 34275683999) (lf 50364462) (lf 34275683999) (lf 34275683999)) (node (lf 27576869) (lf 8599298724896776) (lf 27576869) (lf 27576869)) (lf 207147))) (node (node (node (lf 10235399) (lf 209263) (lf 10235399) (lf 10235399)) (node (lf 14105727525) (lf 8947708622027800) (lf 14105727525) (lf 14105727525)) (node (lf 54892229) (lf 33341632596) (lf 54892229) (lf 54892229)) (node (lf 34288819947) (lf 15965240741926) (lf 34288819947) (lf 34288819947))) (node (node (lf 10615529999) (lf 34134096924) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897855681550) (lf 30089960476) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 108227) (lf 8951425916250184) (lf 108227) (lf 108227)) (node (lf 66974455) (lf 13080339181616) (lf 66974455) (lf 66974455))) (node (node (lf 28628560531) (lf 66649123) (lf 28628560531) (lf 28628560531)) (node (lf 8739122713) (lf 13215362741278) (lf 8739122713) (lf 8739122713)) (node (lf 128723) (lf 12942908880944) (lf 128723) (lf 128723)) (lf 209815)) (node (node (lf 7824008820896918) (lf 17474107488272) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25954187953) (lf 32241644590) (lf 25954187953) (lf 25954187953)) (node (lf 29150791) (lf 11291506264078) (lf 29150791) (lf 29150791)) (lf 210235))) (node (node (node (lf 9808650761) (lf 221567) (lf 9808650761) (lf 9808650761)) (node (lf 31317117577) (lf 30104666136) (lf 31317117577) (lf 31317117577)) (node (lf 6020121941324106766) (lf 7895067696074806) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195757105) (lf 14318926078012) (lf 15195757105) (lf 15195757105))) (node (node (lf 2285640201) (lf 17476666063902) (lf 2285640201) (lf 2285640201)) (node (lf 10703754299202576) (lf 17066889341980) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 60999) (lf 8953903038656608) (lf 60999) (lf 60999)) (node (lf 33485089513) (lf 16380497262648) (lf 33485089513) (lf 33485089513))) (node (node (lf 40185479) (lf 13770118172736) (lf 40185479) (lf 40185479)) (node (lf 5660817894048289818) (lf 8953894180286494) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114335) (lf 6624850704607240) (lf 114335) (lf 114335)) (lf 220433)) (node (node (lf 15418974878872) (lf 13213483686928) (lf 15418974878872) (lf 15418974878872)) (node (lf 11406618186253316) (lf 16520352668718) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 15194165801) (lf 6626363338413070) (lf 15194165801) (lf 15194165801)) (lf 206149))))) (node (node (node (node (node (lf 5639) (lf 216393) (lf 5639) (lf 5639)) (node (lf 22051) (lf 17474107497488) (lf 22051) (lf 22051)) (node (lf 60140229) (lf 17070915889198) (lf 60140229) (lf 60140229)) (node (lf 6489413298764681256) (lf 8385994272825358) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 4758337233298133510) (lf 13422884311056) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15965644998792) (lf 7893826718952472) (lf 15965644998792) (lf 15965644998792)) (node (lf 32132931271) (lf 13769684058170) (lf 32132931271) (lf 32132931271)) (node (lf 29678185) (lf 16386415975528) (lf 29678185) (lf 29678185))) (node (node (lf 10884489743) (lf 51204136) (lf 10884489743) (lf 10884489743)) (node (lf 63267497) (lf 34124362780) (lf 63267497) (lf 63267497)) (node (lf 114393) (lf 15349711927304) (lf 114393) (lf 114393)) (node (lf 17144231350488) (lf 8386962519522364) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48053911) (lf 16518897262656) (lf 48053911) (lf 48053911)) (node (lf 99005) (lf 16515252378664) (lf 99005) (lf 99005)) (node (lf 15491735330976) (lf 12940772145160) (lf 15491735330976) (lf 15491735330976)) (lf 217369))) (node (node (node (lf 83603) (lf 210267) (lf 83603) (lf 83603)) (node (lf 13838868007) (lf 7261194137665552) (lf 13838868007) (lf 13838868007)) (node (lf 5911824443228325896) (lf 52465722) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8460291869348008) (lf 21513662484) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 7048439728771718) (lf 42807320) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 49636005) (lf 8458838260885528) (lf 49636005) (lf 49636005)) (node (lf 15192072777) (lf 17484844941370) (lf 15192072777) (lf 15192072777)) (node (lf 32408969392) (lf 6626366559638566) (lf 32408969392) (lf 32408969392))) (node (node (lf 23798817423) (lf 30107549742) (lf 23798817423) (lf 23798817423)) (node (lf 32528492194) (lf 16521157978140) (lf 32528492194) (lf 32528492194)) (node (lf 23374361) (lf 28366159920) (lf 23374361) (lf 23374361)) (lf 130687)) (node (node (lf 14863981684872) (lf 17072546181216) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062196783) (lf 8950047231737896) (lf 17062196783) (lf 17062196783)) (node (lf 118467) (lf 6909074462504968) (lf 118467) (lf 118467)) (lf 204069))) (node (node (node (lf 51712645) (lf 202089) (lf 51712645) (lf 51712645)) (node (lf 7661178405) (lf 13214557419544) (lf 7661178405) (lf 7661178405)) (node (lf 8177645701663940) (lf 30117249096) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 25028950545508) (lf 8177087867297812) (lf 25028950545508) (lf 25028950545508))) (node (node (lf 18418970661892) (lf 99868) (lf 18418970661892) (lf 18418970661892)) (node (lf 14911036943) (lf 44060700) (lf 14911036943) (lf 14911036943)) (node (lf 54891153) (lf 8740318608402496) (lf 54891153) (lf 54891153)) (node (lf 33484557013) (lf 12942094397482) (lf 33484557013) (lf 33484557013))) (node (node (lf 13383187) (lf 55658068) (lf 13383187) (lf 13383187)) (node (lf 25683650199) (lf 41448478) (lf 25683650199) (lf 25683650199)) (node (lf 65385113) (lf 14527771484202) (lf 65385113) (lf 65385113)) (lf 31777377)) (node (node (lf 10069194215795726) (lf 10877012555792) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 34141465758) (lf 62971950) (lf 34141465758) (lf 34141465758)) (node (lf 30722597) (lf 6626363069977612) (lf 30722597) (lf 30722597)) (lf 201009))) (node (node (node (lf 52236935) (lf 214393) (lf 52236935) (lf 52236935)) (node (lf 14107828777) (lf 13764315339800) (lf 14107828777) (lf 14107828777)) (node (lf 27970341004) (lf 33348972656) (lf 27970341004) (lf 27970341004)) (node (lf 34288293583) (lf 23664291888) (lf 34288293583) (lf 34288293583))) (node (node (lf 4866635143709463558) (lf 13424767036446) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 15179472425) (lf 29724) (lf 15179472425) (lf 15179472425)) (node (lf 6128983214411523140) (lf 8740320487450702) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973415) (lf 7331292299425840) (lf 66973415) (lf 66973415))) (node (node (lf 14588969297028) (lf 14594749278262) (lf 14588969297028) (lf 14588969297028)) (node (lf 8739115545) (lf 7472302250819614) (lf 8739115545) (lf 8739115545)) (node (lf 17209720673434) (lf 15971287879740) (lf 17209720673434) (lf 17209720673434)) (lf 206089)) (node (node (lf 25946308249) (lf 8736601314180112) (lf 25946308249) (lf 25946308249)) (node (lf 25953925280) (lf 14594320924718) (lf 25953925280) (lf 25953925280)) (node (lf 64869095) (lf 12940773718030) (lf 64869095) (lf 64869095)) (lf 209815)))) (node (node (node (node (lf 69253) (lf 215375) (lf 69253) (lf 69253)) (node (lf 87715) (lf 27686640656) (lf 87715) (lf 87715)) (node (lf 20746823) (lf 17484844941358) (lf 20746823) (lf 20746823)) (node (lf 33481412265) (lf 13075775778830) (lf 33481412265) (lf 33481412265))) (node (node (lf 27017941639) (lf 13424763366416) (lf 27017941639) (lf 27017941639)) (node (lf 14376787499) (lf 7050088977301528) (lf 14376787499) (lf 14376787499)) (node (lf 8389164252632262) (lf 17068231524410) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29678129) (lf 6626778608066596) (lf 29678129) (lf 29678129))) (node (node (lf 10884489737) (lf 13770111881256) (lf 10884489737) (lf 10884489737)) (node (lf 25950507665) (lf 15418957791260) (lf 25950507665) (lf 25950507665)) (node (lf 108231) (lf 15961199519240) (lf 108231) (lf 108231)) (node (lf 33355371) (lf 8177093236006972) (lf 33355371) (lf 33355371))) (node (node (lf 7656974857) (lf 15420057501768) (lf 7656974857) (lf 7656974857)) (node (lf 8740697631) (lf 25813876776) (lf 8740697631) (lf 8740697631)) (node (lf 52837) (lf 6626087655197704) (lf 52837) (lf 52837)) (lf 215325))) (node (node (node (lf 3412485) (lf 207763) (lf 3412485) (lf 3412485)) (node (lf 5299825134215644166) (lf 8950044010512400) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 27030030985) (lf 62971962) (lf 27030030985) (lf 27030030985)) (node (lf 29153899) (lf 15964432289812) (lf 29153899) (lf 29153899))) (node (node (lf 11278859) (lf 14594741413912) (lf 11278859) (lf 11278859)) (node (lf 25279157412) (lf 8952244107526168) (lf 25279157412) (lf 25279157412)) (node (lf 54894281) (lf 7261750335934528) (lf 54894281) (lf 54894281)) (node (lf 30729779) (lf 8385997494050854) (lf 30729779) (lf 30729779))) (node (node (lf 28089588361) (lf 33328787502) (lf 28089588361) (lf 28089588361)) (node (lf 8470687283) (lf 17072526508060) (lf 8470687283) (lf 8470687283)) (node (lf 31765065) (lf 29973573668) (lf 31765065) (lf 31765065)) (lf 34291441343)) (node (node (lf 15481371) (lf 17074693664880) (lf 15481371) (lf 15481371)) (node (lf 17062194719) (lf 8741140020903976) (lf 17062194719) (lf 17062194719)) (node (lf 120483) (lf 8386818101245960) (lf 120483) (lf 120483)) (lf 200999))) (node (node (node (lf 43330181) (lf 200045) (lf 43330181) (lf 43330181)) (node (lf 6587436553) (lf 17062862796824) (lf 6587436553) (lf 6587436553)) (node (lf 104011) (lf 28508203086) (lf 104011) (lf 104011)) (node (lf 122479) (lf 22053679140) (lf 122479) (lf 122479))) (node (node (lf 38083205) (lf 26222821404) (lf 38083205) (lf 38083205)) (node (lf 8468059663) (lf 17065010286620) (lf 8468059663) (lf 8468059663)) (node (lf 32405562057) (lf 8952249476235328) (lf 32405562057) (lf 32405562057)) (node (lf 33354359) (lf 8175716430542890) (lf 33354359) (lf 33354359))) (node (node (lf 40709779) (lf 58820192) (lf 40709779) (lf 40709779)) (node (lf 13081309170838) (lf 32253730846) (lf 13081309170838) (lf 13081309170838)) (node (lf 42571) (lf 16383600024618) (lf 42571) (lf 42571)) (lf 26404414603328)) (node (node (lf 5155429569463331854) (lf 19342571536) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740696625) (lf 14592978742318) (lf 8740696625) (lf 8740696625)) (node (lf 61196965) (lf 6697968765270028) (lf 61196965) (lf 61196965)) (lf 202035))) (node (node (node (lf 43855495) (lf 213919) (lf 43855495) (lf 43855495)) (node (lf 22726658697) (lf 17475181239320) (lf 22726658697) (lf 22726658697)) (node (lf 106063) (lf 13768341877814) (lf 106063) (lf 106063)) (node (lf 16524813913294) (lf 15966582919216) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 10877042234502) (lf 14594742986782) (lf 10877042234502) (lf 10877042234502)) (node (lf 8737018385) (lf 55617564) (lf 8737018385) (lf 8737018385)) (node (lf 32939281045) (lf 8741145926484052) (lf 32939281045) (lf 32939281045)) (node (lf 127609) (lf 8597929704060976) (lf 127609) (lf 127609))) (node (node (lf 6565395) (lf 17479217511478) (lf 6565395) (lf 6565395)) (node (lf 10985779033828392) (lf 7472852006637598) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 49759) (lf 15971293122640) (lf 49759) (lf 49759)) (lf 206093)) (node (node (lf 30249665183) (lf 7048438636105744) (lf 30249665183) (lf 30249665183)) (node (lf 99907) (lf 17480549957678) (lf 99907) (lf 99907)) (node (lf 62770887) (lf 16789064443918) (lf 62770887) (lf 62770887)) (lf 217409)))) (node (node (node (node (lf 99973) (lf 212309) (lf 99973) (lf 99973)) (node (lf 10280713976038404) (lf 33323806736) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 60661447) (lf 47739958) (lf 60661447) (lf 60661447)) (node (lf 33481411241) (lf 8175712672446478) (lf 33481411241) (lf 33481411241))) (node (node (lf 22722978441) (lf 17064345530384) (lf 22722978441) (lf 22722978441)) (node (lf 10492234942923786) (lf 8738938850148376) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8389164117101710) (lf 17481623703610) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29663793) (lf 14315683868708) (lf 29663793) (lf 29663793))) (node (node (lf 9575653213214728) (lf 16518890971176) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 16518490706064) (lf 14183076237340) (lf 16518490706064) (lf 16518490706064)) (node (lf 114327) (lf 14523469160462) (lf 114327) (lf 114327)) (node (lf 128747) (lf 8389848737566780) (lf 128747) (lf 128747))) (node (node (lf 9857679021583368) (lf 15420862808142) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17062723127) (lf 32256352296) (lf 17062723127) (lf 17062723127)) (node (lf 52803) (lf 6626774849970184) (lf 52803) (lf 52803)) (lf 213279))) (node (node (node (lf 9705989) (lf 217441) (lf 9705989) (lf 9705989)) (node (lf 31052353159) (lf 8739899849088016) (lf 31052353159) (lf 31052353159)) (node (lf 29180138181) (lf 27699223616) (lf 29180138181) (lf 29180138181)) (node (lf 28087851) (lf 6626364143719444) (lf 28087851) (lf 28087851))) (node (node (lf 44898955) (lf 17476664491032) (lf 44898955) (lf 44898955)) (node (lf 25279154316) (lf 41434140) (lf 25279154316) (lf 25279154316)) (node (lf 30253883081) (lf 8739493974675520) (lf 30253883081) (lf 30253883081)) (node (lf 8813030826419378) (lf 6697972254930982) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28093784713) (lf 47793718) (lf 28093784713) (lf 28093784713)) (node (lf 7664848407) (lf 17488066179100) (lf 7664848407) (lf 7664848407)) (node (lf 56994505) (lf 14523475451942) (lf 56994505) (lf 56994505)) (lf 17557083503806)) (node (node (lf 21247108234) (lf 17488084270200) (lf 21247108234) (lf 21247108234)) (node (lf 25954184863) (lf 8953895522463784) (lf 25954184863) (lf 25954184863)) (node (lf 28627557) (lf 8177086256685064) (lf 28627557) (lf 28627557)) (lf 197931))) (node (node (node (lf 3936775) (lf 197999) (lf 3936775) (lf 3936775)) (node (lf 14103629321) (lf 7892177451498520) (lf 14103629321) (lf 14103629321)) (node (lf 120523) (lf 34145369166) (lf 120523) (lf 120523)) (node (lf 17074789935) (lf 22322114598) (lf 17074789935) (lf 17074789935))) (node (node (lf 73231) (lf 32255041564) (lf 73231) (lf 73231)) (node (lf 14914706983) (lf 15227932) (lf 14914706983) (lf 14914706983)) (node (lf 8459670569717904) (lf 7473269960645704) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 33353271) (lf 8389846321647658) (lf 33353271) (lf 33353271))) (node (node (lf 11416119827) (lf 63014512) (lf 11416119827) (lf 11416119827)) (node (lf 16930540702870) (lf 6767927609027614) (lf 16930540702870) (lf 16930540702870)) (node (lf 6237280849675981850) (lf 29976719408) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 203659)) (node (node (lf 25677872783) (lf 15412515321872) (lf 25677872783) (lf 25677872783)) (node (lf 17070649) (lf 25786610734) (lf 17070649) (lf 17070649)) (node (lf 118375) (lf 8386818638116876) (lf 118375) (lf 118375)) (lf 201017))) (node (node (node (lf 3359904263) (lf 215423) (lf 3359904263) (lf 3359904263)) (node (lf 31317118601) (lf 26883428376) (lf 31317118601) (lf 31317118601)) (node (lf 14918915599) (lf 17066889344054) (lf 14918915599) (lf 14918915599)) (node (lf 123505) (lf 25543343160) (lf 123505) (lf 123505))) (node (node (lf 14177456430726) (lf 17064349200414) (lf 14177456430726) (lf 14177456430726)) (node (lf 10700453750263824) (lf 66649116) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 45639) (lf 8953901428043860) (lf 45639) (lf 45639)) (node (lf 16271069753) (lf 14318905096248) (lf 16271069753) (lf 16271069753))) (node (node (lf 14429703) (lf 33328787514) (lf 14429703) (lf 14429703)) (node (lf 8471737899) (lf 8952244912832542) (lf 8471737899) (lf 8471737899)) (node (lf 115423) (lf 6624438387743752) (lf 115423) (lf 115423)) (lf 213265)) (node (node (lf 30249665169) (lf 8948394743058448) (lf 30249665169) (lf 30249665169)) (node (lf 104131) (lf 17481623703598) (lf 104131) (lf 104131)) (node (lf 119401) (lf 6626088460504078) (lf 119401) (lf 119401)) (lf 198981)))) (node (node (node (node (lf 99975) (lf 214359) (lf 99975) (lf 99975)) (node (lf 15690632610948) (lf 13213483693072) (lf 15690632610948) (lf 15690632610948)) (node (lf 10890807817) (lf 32260022326) (lf 10890807817) (lf 10890807817)) (node (lf 32407655081) (lf 8386956345506830) (lf 32407655081) (lf 32407655081))) (node (node (lf 5921439234722948) (lf 26212317208) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 46487181) (lf 8739488605966360) (lf 46487181) (lf 46487181)) (node (lf 10892382737) (lf 16521157978170) (lf 10892382737) (lf 10892382737)) (node (lf 32407659185) (lf 8175715625236516) (lf 32407659185) (lf 32407659185))) (node (node (lf 28089589389) (lf 99886) (lf 28089589389) (lf 28089589389)) (node (lf 10774259678340642) (lf 14596199980060) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 111193) (lf 14522665423892) (lf 111193) (lf 111193)) (lf 65661116)) (node (node (lf 29167530645) (lf 17070935568468) (lf 29167530645) (lf 29167530645)) (node (lf 8471211567) (lf 7261197358891048) (lf 8471211567) (lf 8471211567)) (node (lf 124645) (lf 12937530994696) (lf 124645) (lf 124645)) (lf 220447))) (node (node (node (lf 18106885) (lf 197987) (lf 18106885) (lf 18106885)) (node (lf 8104935117636742) (lf 8953342545420304) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31325522569) (lf 33336389696) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 8175713477752852) (lf 65918635) (lf 65918635))) (node (node (lf 53302923) (lf 22591328284) (lf 53302923) (lf 53302923)) (node (lf 8468586023) (lf 16513910193180) (lf 8468586023) (lf 8468586023)) (node (lf 30253883025) (lf 8739906291539008) (lf 30253883025) (lf 30253883025)) (node (lf 65399539) (lf 12941570111526) (lf 65399539) (lf 65399539))) (node (node (lf 7330465535302796) (lf 50415168) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 5588619561984091174) (lf 13215362735134) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 65389273) (lf 28364533802) (lf 65389273) (lf 65389273)) (lf 33354305)) (node (node (lf 9998691925767188) (lf 10464703033360) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25819966622) (lf 52465710) (lf 25819966622) (lf 25819966622)) (node (lf 30726757) (lf 6624438924614668) (lf 30726757) (lf 30726757)) (lf 208171))) (node (node (node (lf 4722237929827078151) (lf 218023) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 7661177353) (lf 11565285265432) (lf 7661177353) (lf 7661177353)) (node (lf 54892173) (lf 34146942036) (lf 54892173) (lf 54892173)) (node (lf 32409245391) (lf 16377557605414) (lf 32409245391) (lf 32409245391))) (node (node (lf 10615537167) (lf 34142485532) (lf 10615537167) (lf 10615537167)) (node (lf 5444222897855679502) (lf 32241638428) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 124627) (lf 8742243827507272) (lf 124627) (lf 124627)) (node (lf 65400551) (lf 14317294481456) (lf 65400551) (lf 65400551))) (node (node (lf 28628560517) (lf 66668158) (lf 28628560517) (lf 28628560517)) (node (lf 16257413687) (lf 16513910207518) (lf 16257413687) (lf 16257413687)) (node (lf 108187) (lf 15349722413104) (lf 108187) (lf 108187)) (lf 215971)) (node (node (lf 7824008820896910) (lf 21244165136) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25954187937) (lf 33317483566) (lf 25954187937) (lf 25954187937)) (node (lf 29150759) (lf 11428945218574) (lf 29150759) (lf 29150759)) (lf 212283))) (node (node (node (lf 9808654857) (lf 201089) (lf 9808654857) (lf 9808654857)) (node (lf 31319216777) (lf 32252157976) (lf 31319216777) (lf 31319216777)) (node (lf 6020685853485732878) (lf 7473267544726582) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29679209) (lf 15968193531964) (lf 29679209) (lf 29679209))) (node (node (lf 6581132813) (lf 17480961031198) (lf 6581132813) (lf 6581132813)) (node (lf 5480322201191731216) (lf 25786610716) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 36375) (lf 8953905186140272) (lf 36375) (lf 36375)) (node (lf 33484559065) (lf 25529711672) (lf 33484559065) (lf 33484559065))) (node (node (lf 48050839) (lf 14182024780864) (lf 48050839) (lf 48050839)) (node (lf 5660817893911712794) (lf 44063784) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 115297) (lf 6695219449309192) (lf 115297) (lf 115297)) (lf 198933)) (node (node (lf 15418974878864) (lf 13763241597968) (lf 15418974878864) (lf 15418974878864)) (node (lf 5840189336398889988) (lf 17070110579758) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267907625) (lf 8385581955961870) (lf 16267907625) (lf 16267907625)) (lf 209221))))) (node (node (node (node (node (lf 9735) (lf 221513) (lf 9735) (lf 9735)) (node (lf 26147) (lf 24465402896) (lf 26147) (lf 26147)) (node (lf 55937669) (lf 17483234322478) (lf 55937669) (lf 55937669)) (node (lf 33483510503) (lf 6626913094231054) (lf 33483510503) (lf 33483510503))) (node (node (lf 4758337233298133508) (lf 26210229264) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 15966585310344) (lf 14588952212504) (lf 15966585310344) (lf 15966585310344)) (node (lf 32132931215) (lf 14182002491450) (lf 32132931215) (lf 32132931215)) (node (lf 15195230801) (lf 6626091413294116) (lf 15195230801) (lf 15195230801))) (node (node (lf 6581131785) (lf 13424769657896) (lf 6581131785) (lf 6581131785)) (node (lf 50684561) (lf 13769684058140) (lf 50684561) (lf 50684561)) (node (lf 111303) (lf 14311926571016) (lf 111303) (lf 111303)) (node (lf 33484820696) (lf 8176268602279996) (lf 33484820696) (lf 33484820696))) (node (node (lf 6414433838244998) (lf 17068653080640) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 97855) (lf 17477328722984) (lf 97855) (lf 97855)) (node (lf 30257295520) (lf 14315161690120) (lf 30257295520) (lf 30257295520)) (lf 220441))) (node (node (node (lf 99987) (lf 212315) (lf 99987) (lf 99987)) (node (lf 13838863879) (lf 7894512839983120) (lf 13838863879) (lf 13838863879)) (node (lf 5912387943877872648) (lf 54041658) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8741766846058664) (lf 12940775290900) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7048439728771716) (lf 51195928) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 46484109) (lf 8740313239693336) (lf 46484109) (lf 46484109)) (node (lf 13040390673) (lf 17074673999930) (lf 13040390673) (lf 13040390673)) (node (lf 16593398636720) (lf 12116922753062) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 28093784719) (lf 30115938350) (lf 28093784719) (lf 28093784719)) (node (lf 32527697042) (lf 17070915889180) (lf 32527697042) (lf 32527697042)) (node (lf 25473609) (lf 25543353918) (lf 25473609) (lf 25473609)) (lf 33353327)) (node (node (lf 14864921996424) (lf 17484863044704) (lf 14864921996424) (lf 14864921996424)) (node (lf 17062196767) (lf 7895065817026600) (lf 17062196767) (lf 17062196767)) (node (lf 118435) (lf 7331286930716680) (lf 118435) (lf 118435)) (lf 207141))) (node (node (node (lf 39131781) (lf 207209) (lf 39131781) (lf 39131781)) (node (lf 5513169417) (lf 13764315330584) (lf 5513169417) (lf 5513169417)) (node (lf 7614145052117128) (lf 32264740936) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 48884669034) (lf 8388194101403668) (lf 48884669034) (lf 48884669034))) (node (node (lf 18420581274628) (lf 24470383644) (lf 18420581274628) (lf 18420581274628)) (node (lf 8468059687) (lf 13216704909340) (lf 8468059687) (lf 8468059687)) (node (lf 63292113) (lf 8951424842508352) (lf 63292113) (lf 63292113)) (node (lf 64342741) (lf 13079533875242) (lf 64342741) (lf 64342741))) (node (node (lf 39660179) (lf 55674452) (lf 39660179) (lf 39660179)) (node (lf 33199842983) (lf 25811255326) (lf 33199842983) (lf 33199842983)) (node (lf 47699) (lf 15352405205034) (lf 47699) (lf 47699)) (lf 31777345)) (node (node (lf 10069198377858070) (lf 11564209944592) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 98881) (lf 65073198) (lf 98881) (lf 98881)) (node (lf 26511909) (lf 6626775386841100) (lf 26511909) (lf 26511909)) (lf 203057))) (node (node (node (lf 39657095) (lf 215971) (lf 39657095) (lf 39657095)) (node (lf 14105727497) (lf 14588952206360) (lf 14105727497) (lf 14105727497)) (node (lf 54629516) (lf 34154282096) (lf 54629516) (lf 54629516)) (node (lf 34288291535) (lf 12942925920304) (lf 34288291535) (lf 34288291535))) (node (node (lf 21378702987) (lf 13216058474526) (lf 21378702987) (lf 21378702987)) (node (lf 8737021457) (lf 50364444) (lf 8737021457) (lf 8737021457)) (node (lf 6128138514200037396) (lf 8951426721556558) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973367) (lf 8175717235849264) (lf 66973367) (lf 66973367))) (node (node (lf 28493292676) (lf 15419383005238) (lf 28493292676) (lf 28493292676)) (node (lf 16257413657) (lf 8457464676646942) (lf 16257413657) (lf 16257413657)) (node (lf 25475669) (lf 15972898492476) (lf 25475669) (lf 25475669)) (lf 208137)) (node (node (lf 30241275545) (lf 11564211523600) (lf 30241275545) (lf 30241275545)) (node (lf 13288409751712) (lf 15418957791278) (lf 13288409751712) (lf 13288409751712)) (node (lf 61198023) (lf 13078212672526) (lf 61198023) (lf 61198023)) (lf 211265)))) (node (node (node (node (lf 71301) (lf 216399) (lf 71301) (lf 71301)) (node (lf 91811) (lf 28491950096) (lf 91811) (lf 91811)) (node (lf 54366919) (lf 17074673999918) (lf 54366919) (lf 54366919)) (node (lf 33483510501) (lf 14312731078670) (lf 33483510501) (lf 33483510501))) (node (node (lf 27022135943) (lf 13426105548816) (lf 27022135943) (lf 27022135943)) (node (lf 14376785419) (lf 7261195211407384) (lf 14376785419) (lf 14376785419)) (node (lf 7825252091006094) (lf 17480549957690) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195218481) (lf 7330466055086116) (lf 15195218481) (lf 15195218481))) (node (node (lf 9575649051678728) (lf 15415754145832) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 32397157033) (lf 16518473613340) (lf 32397157033) (lf 32397157033)) (node (lf 126675) (lf 14522663326732) (lf 126675) (lf 126675)) (node (lf 33355323) (lf 14318912446524) (lf 33355323) (lf 33355323))) (node (node (lf 9855475836790792) (lf 16519569137736) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17062723131) (lf 26887622696) (lf 17062723131) (lf 17062723131)) (node (lf 54885) (lf 7329775102217224) (lf 54885) (lf 54885)) (lf 217373))) (node (node (node (lf 9703941) (lf 211297) (lf 9703941) (lf 9703941)) (node (lf 5299825683971458054) (lf 8458012553416720) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31327621831) (lf 65073210) (lf 31327621831) (lf 31327621831)) (node (lf 28628523) (lf 21513689108) (lf 28628523) (lf 28628523))) (node (node (lf 19667467) (lf 15419375140888) (lf 19667467) (lf 19667467)) (node (lf 23666968716) (lf 8742237385056280) (lf 23666968716) (lf 23666968716)) (node (lf 59089615) (lf 7472856570040384) (lf 59089615) (lf 59089615)) (node (lf 64875251) (lf 12941557526566) (lf 64875251) (lf 64875251))) (node (node (lf 23798817421) (lf 33337176110) (lf 23798817421) (lf 23798817421)) (node (lf 7664854567) (lf 17484844941340) (lf 7664854567) (lf 7664854567)) (node (lf 23368217) (lf 14525085546532) (lf 23368217) (lf 23368217)) (lf 34290392767)) (node (node (lf 15482395) (lf 17487002139760) (lf 15482395) (lf 15482395)) (node (lf 17062190623) (lf 8952246255009832) (lf 17062190623) (lf 17062190623)) (node (lf 124611) (lf 7331424369671176) (lf 124611) (lf 124611)) (lf 202023))) (node (node (node (lf 51718789) (lf 203117) (lf 51718789) (lf 51718789)) (node (lf 14105727527) (lf 17475181230104) (lf 14105727527) (lf 14105727527)) (node (lf 28089931) (lf 30118821966) (lf 28089931) (lf 28089931)) (node (lf 17075330639) (lf 12941315307556) (lf 17075330639) (lf 17075330639))) (node (node (lf 38083205) (lf 28496930844) (lf 38083205) (lf 38083205)) (node (lf 14914706987) (lf 17477328719900) (lf 14914706987) (lf 14914706987)) (node (lf 30253879953) (lf 8742242753765440) (lf 30253879953) (lf 30253879953)) (node (lf 31780407) (lf 12942106982442) (lf 31780407) (lf 31780407))) (node (node (lf 47003283) (lf 62971939) (lf 47003283) (lf 47003283)) (node (lf 16930540709030) (lf 33327476766) (lf 16930540709030) (lf 16930540709030)) (node (lf 42523) (lf 16795916888106) (lf 42523) (lf 42523)) (lf 199555)) (node (node (lf 21650814607) (lf 13213483677712) (lf 21650814607) (lf 21650814607)) (node (lf 17071673) (lf 15417615608878) (lf 17071673) (lf 17071673)) (node (lf 64342725) (lf 7331287467587596) (lf 64342725) (lf 64342725)) (lf 210231))) (node (node (node (lf 52252295) (lf 210303) (lf 52252295) (lf 52252295)) (node (lf 31317118629) (lf 24467500056) (lf 31317118629) (lf 31317118629)) (node (lf 14919441995) (lf 14180660311094) (lf 14919441995) (lf 14919441995)) (node (lf 17487022118094) (lf 16378899782704) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 7258857692533894) (lf 15419376713758) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15183667753) (lf 58769436) (lf 15183667753) (lf 15183667753)) (node (lf 16796599297220) (lf 8952252160589908) (lf 16796599297220) (lf 16796599297220)) (node (lf 16271594041) (lf 8389847126954032) (lf 16271594041) (lf 16271594041))) (node (node (lf 8139287) (lf 17480967322678) (lf 8139287) (lf 8139287)) (node (lf 5624718865320136728) (lf 8458839066191902) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 48719) (lf 16385220598864) (lf 48719) (lf 48719)) (lf 197903)) (node (node (lf 25946305169) (lf 7892863572529168) (lf 25946305169) (lf 25946305169)) (node (lf 35395) (lf 14595394670638) (lf 35395) (lf 35395)) (node (lf 62770855) (lf 6625951021549582) (lf 62770855) (lf 62770855)) (lf 219457)))) (node (node (node (node (lf 71303) (lf 214357) (lf 71303) (lf 71303)) (node (lf 20079518696452) (lf 34129116176) (lf 20079518696452) (lf 20079518696452)) (node (lf 54365831) (lf 25817546806) (lf 54365831) (lf 54365831)) (node (lf 31332864681) (lf 12938348886030) (lf 31332864681) (lf 31332864681))) (node (node (lf 27017945737) (lf 17068640497680) (lf 27017945737) (lf 27017945737)) (node (lf 31451858058) (lf 8950045084254232) (lf 31451858058) (lf 31451858058)) (node (lf 107089) (lf 14596199980090) (lf 107089) (lf 107089)) (node (lf 32409244369) (lf 6697971986495524) (lf 32409244369) (lf 32409244369))) (node (node (lf 19499129481) (lf 17065021599784) (lf 19499129481) (lf 19499129481)) (node (lf 91699) (lf 16519547359260) (lf 91699) (lf 91699)) (node (lf 126663) (lf 14525079779342) (lf 126663) (lf 126663)) (node (lf 66975475) (lf 16380497287228) (lf 66975475) (lf 66975475))) (node (node (lf 9857679021582344) (lf 17070121873486) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8740691487) (lf 33330098216) (lf 8740691487) (lf 8740691487)) (node (lf 6381115388755739682) (lf 7330462296989704) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 215327))) (node (node (node (lf 18094597) (lf 218465) (lf 18094597) (lf 18094597)) (node (lf 12529537205382) (lf 8459661820870672) (lf 12529537205382) (lf 12529537205382)) (node (lf 31327621829) (lf 28504533056) (lf 31327621829) (lf 31327621829)) (node (lf 65920747) (lf 6626776460582932) (lf 65920747) (lf 65920747))) (node (node (lf 40705675) (lf 17480959458328) (lf 40705675) (lf 40705675)) (node (lf 6589011495) (lf 13215362726940) (lf 6589011495) (lf 6589011495)) (node (lf 32401366729) (lf 8950600208781376) (lf 32401366729) (lf 32401366729)) (node (lf 125557) (lf 6909078489036838) (lf 125557) (lf 125557))) (node (node (lf 28097979017) (lf 51211318) (lf 28097979017) (lf 28097979017)) (node (lf 15986880039) (lf 22590017566) (lf 15986880039) (lf 15986880039)) (node (lf 65385173) (lf 14525086070822) (lf 65385173) (lf 65385173)) (lf 17556546632894)) (node (node (lf 8194894349) (lf 10464695169040) (lf 8194894349) (lf 8194894349)) (node (lf 34276212407) (lf 47737902) (lf 34276212407) (lf 34276212407)) (node (lf 30724709) (lf 14311933124616) (lf 30724709) (lf 30724709)) (lf 199979))) (node (node (node (lf 10228231) (lf 201071) (lf 10228231) (lf 10228231)) (node (lf 7663276581) (lf 8455127409114136) (lf 7663276581) (lf 7663276581)) (node (lf 104075) (lf 30120394836) (lf 104075) (lf 104075)) (node (lf 6597710796861000750) (lf 12941583743014) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 6316368399) (lf 32263430172) (lf 6316368399) (lf 6316368399)) (node (lf 14910508559) (lf 25786604572) (lf 14910508559) (lf 14910508559)) (node (lf 43603) (lf 8458844703336520) (lf 43603) (lf 43603)) (node (lf 31247927) (lf 6626917657633840) (lf 31247927) (lf 31247927))) (node (node (lf 11416121877) (lf 65095288) (lf 11416121877) (lf 11416121877)) (node (lf 8668436843023510) (lf 8738252460682270) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128735) (lf 12942905735216) (lf 128735) (lf 128735)) (lf 206083)) (node (node (lf 25677344399) (lf 16512031143952) (lf 25677344399) (lf 25677344399)) (node (lf 17068593) (lf 28476208174) (lf 17068593) (lf 17068593)) (node (lf 29151847) (lf 11015017736206) (lf 29151847) (lf 29151847)) (lf 202041))) (node (node (node (lf 5509489161) (lf 217471) (lf 5509489161) (lf 5509489161)) (node (lf 23800924809) (lf 27688737816) (lf 23800924809) (lf 23800924809)) (node (lf 14918913551) (lf 7472305472045110) (lf 14918913551) (lf 14918913551)) (node (lf 15195757161) (lf 31180509240) (lf 15195757161) (lf 15195757161))) (node (node (lf 14177456166022) (lf 17063668123166) (lf 14177456166022) (lf 14177456166022)) (node (lf 10703754299202600) (lf 13218583964700) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 45591) (lf 8742247048732768) (lf 45591) (lf 45591)) (node (lf 31773241) (lf 15968178829368) (lf 31773241) (lf 31773241))) (node (node (lf 40185491) (lf 33337176122) (lf 40185491) (lf 40185491)) (node (lf 8202774059) (lf 8742238190362654) (lf 8202774059) (lf 8202774059)) (node (lf 114383) (lf 7328125834763272) (lf 114383) (lf 114383)) (lf 215313)) (node (node (lf 13215790084240) (lf 37772304) (lf 13215790084240) (lf 13215790084240)) (node (lf 100933) (lf 14596199980078) (lf 100933) (lf 100933)) (node (lf 16270021193) (lf 6696457205206030) (lf 16270021193) (lf 16270021193)) (lf 200005)))) (node (node (node (node (lf 75403) (lf 217431) (lf 75403) (lf 75403)) (node (lf 85543) (lf 17061789070352) (lf 85543) (lf 85543)) (node (lf 14112033289) (lf 33333768246) (lf 14112033289) (lf 14112033289)) (node (lf 33481396905) (lf 8389842563551246) (lf 33481396905) (lf 33481396905))) (node (node (lf 7047339141565572) (lf 11222520970264) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 49632933) (lf 7473263518194712) (lf 49632933) (lf 49632933)) (node (lf 15192072783) (lf 17070915889210) (lf 15192072783) (lf 15192072783)) (node (lf 32408981712) (lf 12941301676068) (lf 32408981712) (lf 32408981712))) (node (node (lf 21647138441) (lf 26220194862) (lf 21647138441) (lf 21647138441)) (node (lf 10774259140674578) (lf 16520352668700) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 25473621) (lf 14523470733332) (lf 25473621) (lf 25473621)) (lf 128188)) (node (node (lf 29167530633) (lf 17483252431956) (lf 29167530633) (lf 29167530633)) (node (lf 8471211551) (lf 7894516061208616) (lf 8471211551) (lf 8471211551)) (node (lf 117443) (lf 14311925772296) (lf 117443) (lf 117443)) (lf 198949))) (node (node (node (lf 37032581) (lf 207203) (lf 37032581) (lf 37032581)) (node (lf 15829951136902) (lf 8953892301238288) (lf 15829951136902) (lf 15829951136902)) (node (lf 31329723081) (lf 34141699136) (lf 31329723081) (lf 31329723081)) (node (lf 61707947) (lf 12939154192404) (lf 61707947) (lf 61707947))) (node (node (lf 72205) (lf 26216517660) (lf 72205) (lf 72205)) (node (lf 6589009423) (lf 17063668104220) (lf 6589009423) (lf 6589009423)) (node (lf 32401366673) (lf 8951012525644864) (lf 32401366673) (lf 32401366673)) (node (lf 64349909) (lf 8386822127777830) (lf 64349909) (lf 64349909))) (node (node (lf 7330465535301768) (lf 51216448) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 5588619561984091158) (lf 16513910201374) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 59093657) (lf 14525087119402) (lf 59093657) (lf 59093657)) (lf 33350241)) (node (node (lf 9998691925767180) (lf 6765864145661968) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 34141732534) (lf 54041646) (lf 34141732534) (lf 34141732534)) (node (lf 28625477) (lf 12940773193740) (lf 28625477) (lf 28625477)) (lf 216367))) (node (node (node (lf 37556871) (lf 199029) (lf 37556871) (lf 37556871)) (node (lf 14107824677) (lf 22588444696) (lf 14107824677) (lf 14107824677)) (node (lf 54889101) (lf 32271032416) (lf 54889101) (lf 54889101)) (node (lf 34288819943) (lf 22858985514) (lf 34288819943) (lf 34288819943))) (node (node (lf 4865508142411944966) (lf 26213899294) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 90673) (lf 33317477404) (lf 90673) (lf 90673)) (node (lf 108179) (lf 8953350061613128) (lf 108179) (lf 108179)) (node (lf 65400503) (lf 23650660400) (lf 65400503) (lf 65400503))) (node (node (lf 20440228996) (lf 66684542) (lf 20440228996) (lf 20440228996)) (node (lf 7664849433) (lf 17063668118558) (lf 7664849433) (lf 7664849433)) (node (lf 128715) (lf 14527773057072) (lf 128715) (lf 128715)) (lf 222127)) (node (node (lf 7824008820894862) (lf 10877019896848) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25954181793) (lf 34124362798) (lf 25954181793) (lf 25954181793)) (node (lf 31247911) (lf 11703823127566) (lf 31247911) (lf 31247911)) (lf 199997))) (node (node (node (lf 4757210232804084740) (lf 13420736819216) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 12117354301576) (lf 33325903896) (lf 12117354301576) (lf 12117354301576)) (node (lf 6020685853485730830) (lf 7895480012938294) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195755057) (lf 25274931260) (lf 15195755057) (lf 15195755057))) (node (node (lf 10876100109) (lf 44060707) (lf 10876100109) (lf 10876100109)) (node (lf 10703754299199504) (lf 27669328924) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 60951) (lf 14522662278152) (lf 60951) (lf 60951)) (node (lf 17144231350488) (lf 7331431348993084) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41758355) (lf 14594751899712) (lf 41758355) (lf 41758355)) (node (lf 96829) (lf 13216704912424) (lf 96829) (lf 96829)) (node (lf 12391577405141072) (lf 7328538151626760) (lf 12391577405141072) (lf 12391577405141072)) (lf 211225)) (node (node (lf 15418974875792) (lf 15412515331088) (lf 15418974875792) (lf 15418974875792)) (node (lf 11406619796866052) (lf 17482429013038) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 6489413298765219880) (lf 6626775655276558) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 211273))))) (node (node (node (node (node (lf 9739) (lf 210255) (lf 9739) (lf 9739)) (node (lf 84643) (lf 37778448) (lf 84643) (lf 84643)) (node (lf 8036632260609156) (lf 16522768597038) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 32407670441) (lf 8386131711779854) (lf 32407670441) (lf 32407670441))) (node (node (lf 20573393543) (lf 42803216) (lf 20573393543) (lf 20573393543)) (node (lf 15966585309320) (lf 17062862812184) (lf 15966585309320) (lf 15966585309320)) (node (lf 32132404879) (lf 14594320924730) (lf 32132404879) (lf 32132404879)) (node (lf 15195230769) (lf 7329778860313636) (lf 15195230769) (lf 15195230769))) (node (node (lf 10876099081) (lf 13216730873896) (lf 10876099081) (lf 10876099081)) (node (lf 63275697) (lf 14182002491420) (lf 63275697) (lf 63275697)) (node (lf 126681) (lf 14311929716744) (lf 126681) (lf 126681)) (node (lf 33484296408) (lf 13494278719548) (lf 33484296408) (lf 33484296408))) (node (node (lf 78361) (lf 17480969944128) (lf 78361) (lf 78361)) (node (lf 8740697655) (lf 24471694376) (lf 8740697655) (lf 8740697655)) (node (lf 30257291424) (lf 15964429144072) (lf 30257291424) (lf 30257291424)) (lf 211229))) (node (node (node (lf 6836920372497540) (lf 215387) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5298136284355380230) (lf 8457462797598736) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5912387943877871624) (lf 55617594) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8742248285573288) (lf 13490531108884) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 71179) (lf 13426107645976) (lf 71179) (lf 71179)) (node (lf 49635981) (lf 8951419473799192) (lf 49635981) (lf 49635981)) (node (lf 15187874321) (lf 17486992433210) (lf 15187874321) (lf 15187874321)) (node (lf 32407396528) (lf 6626778876502054) (lf 32407396528) (lf 32407396528))) (node (node (lf 21647137417) (lf 32255041582) (lf 21647137417) (lf 21647137417)) (node (lf 16654588003474) (lf 17483234322460) (lf 16654588003474) (lf 16654588003474)) (node (lf 31769177) (lf 14522669618212) (lf 31769177) (lf 31769177)) (lf 33349183)) (node (node (lf 14864921995400) (lf 17074673999907) (lf 14864921995400) (lf 14864921995400)) (node (lf 8470158879) (lf 8458015774642216) (lf 8470158879) (lf 8470158879)) (node (lf 124651) (lf 8175711867140104) (lf 124651) (lf 124651)) (lf 208165))) (node (node (node (lf 43326085) (lf 209257) (lf 43326085) (lf 43326085)) (node (lf 14103629349) (lf 14176633763864) (lf 14103629349) (lf 14103629349)) (node (lf 8177644761352328) (lf 33338486856) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 48883881060) (lf 11429486808100) (lf 48883881060) (lf 48883881060))) (node (node (lf 38083211) (lf 26220194844) (lf 38083211) (lf 38083211)) (node (lf 6319525391) (lf 15415736553500) (lf 6319525391) (lf 6319525391)) (node (lf 59089553) (lf 8459668263321664) (lf 59089553) (lf 59089553)) (node (lf 17075377129684) (lf 6697972791801898) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 40708755) (lf 58769443) (lf 40708755) (lf 40708755)) (node (lf 25683644055) (lf 28495620126) (lf 25683644055) (lf 25683644055)) (node (lf 47691) (lf 15971283161130) (lf 47691) (lf 47691)) (lf 31769153)) (node (node (lf 10069198377858062) (lf 19339425808) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740698681) (lf 66649134) (lf 8740698681) (lf 8740698681)) (node (lf 64344805) (lf 12938067865612) (lf 64344805) (lf 64344805)) (lf 208177))) (node (node (node (lf 43851399) (lf 199555) (lf 43851399) (lf 43851399)) (node (lf 14107824649) (lf 16513104895000) (lf 14107824649) (lf 14107824649)) (node (lf 53053580) (lf 34156379256) (lf 53053580) (lf 53053580)) (node (lf 8953355324476622) (lf 13080364874800) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 21378702983) (lf 13426109218846) (lf 21378702983) (lf 21378702983)) (node (lf 15183667759) (lf 52465692) (lf 15183667759) (lf 15183667759)) (node (lf 6128983214411523092) (lf 8742244632813646) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 12942912288816) (lf 64868023) (lf 64868023))) (node (node (lf 28494080644) (lf 17066900647990) (lf 28494080644) (lf 28494080644)) (node (lf 16255308313) (lf 8738939655454750) (lf 16255308313) (lf 16255308313)) (node (lf 25475613) (lf 28369279036) (lf 25475613) (lf 25475613)) (lf 198925)) (node (node (lf 25946308241) (lf 22586347536) (lf 25946308241) (lf 25946308241)) (node (lf 25953919136) (lf 16518473613358) (lf 25953919136) (lf 25953919136)) (node (lf 61197991) (lf 21512116238) (lf 61197991) (lf 61197991)) (lf 213313)))) (node (node (node (node (lf 75397) (lf 221519) (lf 75397) (lf 75397)) (node (lf 84517) (lf 30102568976) (lf 84517) (lf 84517)) (node (lf 60658375) (lf 17486992433198) (lf 60658375) (lf 60658375)) (node (lf 32407669449) (lf 6697969033705486) (lf 32407669449) (lf 32407669449))) (node (node (lf 20573393541) (lf 15419373043728) (lf 20573393541) (lf 20573393541)) (node (lf 10492234943714850) (lf 7472301445513240) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8389164252632206) (lf 14595394670650) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29676113) (lf 12941289091108) (lf 29676113) (lf 29676113))) (node (node (lf 9575653213215756) (lf 15419379335208) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32392958609) (lf 17068231524380) (lf 32392958609) (lf 32392958609)) (node (lf 108183) (lf 29972569102) (lf 108183) (lf 108183)) (node (lf 130811) (lf 8388199470112828) (lf 130811) (lf 130811))) (node (node (lf 9857674860046344) (lf 17069324955720) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740695599) (lf 28498241576) (lf 8740695599) (lf 8740695599)) (node (lf 54887) (lf 6626362533106696) (lf 54887) (lf 54887)) (lf 220445))) (node (node (node (lf 18092549) (lf 213345) (lf 18092549) (lf 18092549)) (node (lf 31052354215) (lf 8739487532224528) (lf 31052354215) (lf 31052354215)) (node (lf 28104298121) (lf 66649146) (lf 28104298121) (lf 28104298121)) (node (lf 29152843) (lf 16376749153300) (lf 29152843) (lf 29152843))) (node (node (lf 11279883) (lf 16518886776856) (lf 11279883) (lf 11279883)) (node (lf 25279157388) (lf 8953893374980120) (lf 25279157388) (lf 25279157388)) (node (lf 63283919) (lf 7895069038252096) (lf 63283919) (lf 63283919)) (node (lf 64349875) (lf 13078997004326) (lf 64349875) (lf 64349875))) (node (node (lf 28093784717) (lf 34134096942) (lf 28093784717) (lf 28093784717)) (node (lf 15986880051) (lf 17074673999900) (lf 15986880051) (lf 15986880051)) (node (lf 31765017) (lf 15972892200996) (lf 31765017) (lf 31765017)) (lf 17557085609182)) (node (node (lf 41760403) (lf 17487010528368) (lf 41760403) (lf 41760403)) (node (lf 5733016363415923758) (lf 8742239532539944) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 100003) (lf 8386955540200456) (lf 100003) (lf 100003)) (lf 207143))) (node (node (node (lf 51726981) (lf 207213) (lf 51726981) (lf 51726981)) (node (lf 7661178377) (lf 21246262296) (lf 7661178377) (lf 7661178377)) (node (lf 20747787) (lf 32266313806) (lf 20747787) (lf 20747787)) (node (lf 17075330607) (lf 15964972306468) (lf 17075330607) (lf 17075330607))) (node (node (lf 74381) (lf 28505319452) (lf 74381) (lf 74381)) (node (lf 14910510607) (lf 23580) (lf 14910510607) (lf 14910510607)) (node (lf 32401363601) (lf 8953348987871296) (lf 32401363601) (lf 32401363601)) (node (lf 31254071) (lf 8386822664648746) (lf 31254071) (lf 31254071))) (node (node (lf 7400970914441363) (lf 62998128) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16930540709014) (lf 34132786206) (lf 16930540709014) (lf 16930540709014)) (node (lf 38427) (lf 14523746509872) (lf 38427) (lf 38427)) (lf 201607)) (node (node (lf 25677872795) (lf 13763241588752) (lf 25677872795) (lf 25677872795)) (node (lf 17071665) (lf 17066889341998) (lf 17071665) (lf 17071665)) (node (lf 64342693) (lf 8175712404011020) (lf 64342693) (lf 64342693)) (lf 214327))) (node (node (node (lf 6977933276680327) (lf 211867) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23800925833) (lf 39875608) (lf 23800925833) (lf 23800925833)) (node (lf 14919441935) (lf 14592978744374) (lf 14919441935) (lf 14919441935)) (node (lf 17487022116046) (lf 16379168218162) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 14175577117830) (lf 16518888349726) (lf 14175577117830) (lf 14175577117830)) (node (lf 15179469329) (lf 62971932) (lf 15179469329) (lf 15179469329)) (node (lf 14872050501780) (lf 8742245438120020) (lf 14872050501780) (lf 14872050501780)) (node (lf 31779433) (lf 12943180724274) (lf 31779433) (lf 31779433))) (node (node (lf 14430743) (lf 30107549754) (lf 14430743) (lf 14430743)) (node (lf 10985779033821208) (lf 8740314044999710) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 65119) (lf 6624300948789256) (lf 65119) (lf 65119)) (lf 206095)) (node (node (lf 30241272465) (lf 8455813530144784) (lf 30241272465) (lf 30241272465)) (node (lf 101059) (lf 16519547359278) (lf 101059) (lf 101059)) (node (lf 64868007) (lf 6203875992292366) (lf 64868007) (lf 64868007)) (lf 220481)))) (node (node (node (node (lf 75399) (lf 221525) (lf 75399) (lf 75399)) (node (lf 44386949) (lf 12526287350800) (lf 44386949) (lf 44386949)) (node (lf 8106588688450694) (lf 28501911606) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33483510473) (lf 8386818906552334) (lf 33483510473) (lf 33483510473))) (node (node (lf 27022140041) (lf 17480957361168) (lf 27022140041) (lf 27022140041)) (node (lf 46487205) (lf 7472851201331224) (lf 46487205) (lf 46487205)) (node (lf 13040393801) (lf 16520352668730) (lf 13040393801) (lf 13040393801)) (node (lf 32409244337) (lf 6909078220601380) (lf 32409244337) (lf 32409244337))) (node (node (lf 21647138445) (lf 17477338463272) (lf 21647138445) (lf 21647138445)) (node (lf 7933290003) (lf 17069305270300) (lf 7933290003) (lf 7933290003)) (node (lf 126615) (lf 15352397864974) (lf 126615) (lf 126615)) (node (lf 66975467) (lf 8389851421921360) (lf 66975467) (lf 66975467))) (node (node (lf 21649239689) (lf 15421668114516) (lf 21649239689) (lf 21649239689)) (node (lf 17062723119) (lf 34135407656) (lf 17062723119) (lf 17062723119)) (node (lf 118501) (lf 8174887233413128) (lf 118501) (lf 118501)) (lf 217375))) (node (node (node (lf 9710085) (lf 220075) (lf 9710085) (lf 9710085)) (node (lf 15829951401634) (lf 8952243033784336) (lf 15829951401634) (lf 15829951401634)) (node (lf 28104297097) (lf 30115151936) (lf 28104297097) (lf 28104297097)) (node (lf 62772939) (lf 14313536385044) (lf 62772939) (lf 62772939))) (node (node (lf 44899979) (lf 21918923804) (lf 44899979) (lf 44899979)) (node (lf 6589011471) (lf 13765120637980) (lf 6589011471) (lf 6589011471)) (node (lf 28105872017) (lf 7473268886903872) (lf 28105872017) (lf 28105872017)) (node (lf 25579782202468) (lf 7331290957248550) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 28097987217) (lf 83514) (lf 28097987217) (lf 28097987217)) (node (lf 15986353703) (lf 12528165346334) (lf 15986353703) (lf 15986353703)) (node (lf 56994457) (lf 14523476500522) (lf 56994457) (lf 56994457)) (lf 33354353)) (node (node (lf 9996488740972556) (lf 10464699887632) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 34276212383) (lf 29742) (lf 34276212383) (lf 34276212383)) (node (lf 27576901) (lf 8388192490790920) (lf 27576901) (lf 27576901)) (lf 203051))) (node (node (node (lf 10231303) (lf 205711) (lf 10231303) (lf 10231303)) (node (lf 6587435529) (lf 8736602387921944) (lf 6587435529) (lf 6587435529)) (node (lf 61710027) (lf 32267886676) (lf 61710027) (lf 61710027)) (node (lf 6597218146260130862) (lf 13079022697510) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10611335695) (lf 33337176092) (lf 10611335695) (lf 10611335695)) (node (lf 5442533085787212814) (lf 27669322780) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 109267) (lf 8740319682144328) (lf 109267) (lf 109267)) (node (lf 65400563) (lf 12942899703856) (lf 65400563) (lf 65400563))) (node (node (lf 9716662896174084) (lf 65111672) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 8739122729) (lf 8949358694788126) (lf 8739122729) (lf 8739122729)) (node (lf 108235) (lf 14525088692272) (lf 108235) (lf 108235)) (lf 208131)) (node (node (lf 7821947101064334) (lf 17061789054992) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 11263474171670576) (lf 30089966638) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 27577895) (lf 6624851509913614) (lf 27577895) (lf 27577895)) (lf 205113))) (node (node (node (lf 9804456457) (lf 219519) (lf 9804456457) (lf 9804456457)) (node (lf 31319216805) (lf 28494047256) (lf 31319216805) (lf 31319216805)) (node (lf 6020685853485732934) (lf 8950049110786102) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29679213) (lf 31985818680) (lf 29679213) (lf 29679213))) (node (node (lf 74257) (lf 17068644167710) (lf 74257) (lf 74257)) (node (lf 10703752285147152) (lf 14180660309020) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 42567) (lf 8953353282838624) (lf 42567) (lf 42567)) (node (lf 6777679273082794040) (lf 25261275192) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 41759383) (lf 34134096954) (lf 41759383) (lf 41759383)) (node (lf 5660817894048293914) (lf 8953344424468510) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 130783) (lf 11015016163336) (lf 130783) (lf 130783)) (lf 216337)) (node (node (lf 15414813339792) (lf 12526286298128) (lf 15414813339792) (lf 15414813339792)) (node (lf 13578310213) (lf 15420836846638) (lf 13578310213) (lf 13578310213)) (node (lf 16270021161) (lf 8385307078052878) (lf 16270021161) (lf 16270021161)) (lf 202053)))) (node (node (node (node (lf 83595) (lf 218455) (lf 83595) (lf 83595)) (node (lf 7394316839) (lf 17474107503632) (lf 7394316839) (lf 7394316839)) (node (lf 14114132489) (lf 34139077686) (lf 14114132489) (lf 14114132489)) (node (lf 8742248285587656) (lf 11291507836948) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 7048438653193348) (lf 13421544225816) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 44911245) (lf 8739900922829848) (lf 44911245) (lf 44911245)) (node (lf 13040393745) (lf 17483234322490) (lf 13040393745) (lf 13040393745)) (node (lf 32408981680) (lf 8386821859342372) (lf 32408981680) (lf 32408981680))) (node (node (lf 23794622089) (lf 26222821422) (lf 23794622089) (lf 23794622089)) (node (lf 10774259677545490) (lf 17070110579740) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 23374409) (lf 15348104454164) (lf 23374409) (lf 23374409)) (lf 65661116)) (node (node (lf 11015690987656) (lf 16522781974624) (lf 11015690987656) (lf 11015690987656)) (node (lf 17062196791) (lf 8457466018824232) (lf 17062196791) (lf 17062196791)) (node (lf 120551) (lf 15961199505416) (lf 120551) (lf 120551)) (lf 199973))) (node (node (node (lf 39129733) (lf 199017) (lf 39129733) (lf 39129733)) (node (lf 86569) (lf 20413167640) (lf 86569) (lf 86569)) (node (lf 29180138121) (lf 27701320776) (lf 29180138121) (lf 29180138121)) (node (lf 17211874710698) (lf 8386819711858708) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 3896777227) (lf 42753052) (lf 3896777227) (lf 3896777227)) (node (lf 14911036967) (lf 17475986537500) (lf 14911036967) (lf 14911036967)) (node (lf 59089609) (lf 7895893671979072) (lf 59089609) (lf 59089609)) (node (lf 65399525) (lf 8386959566732326) (lf 65399525) (lf 65399525))) (node (node (lf 75283) (lf 52528712) (lf 75283) (lf 75283)) (node (lf 5588619561984085014) (lf 17063668112414) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 65385161) (lf 14525355555882) (lf 65385161) (lf 65385161)) (lf 33350209)) (node (node (lf 9998691925764108) (lf 8454714018508816) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17480567057566) (lf 55617582) (lf 17480567057566) (lf 17480567057566)) (node (lf 28625445) (lf 6625950753114124) (lf 28625445) (lf 28625445)) (lf 220463))) (node (node (node (lf 39654023) (lf 202101) (lf 39654023) (lf 39654023)) (node (lf 14103628297) (lf 8455814603886616) (lf 14103628297) (lf 14103628297)) (node (lf 54629572) (lf 33344778336) (lf 54629572) (lf 54629572)) (node (lf 32409243343) (lf 12942120613930) (lf 32409243343) (lf 32409243343))) (node (node (lf 4866634042318787590) (lf 51199006) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 8737021481) (lf 34124356636) (lf 8737021481) (lf 8737021481)) (node (lf 109141) (lf 8953899817431112) (lf 109141) (lf 109141)) (node (lf 66973427) (lf 6697973597108272) (lf 66973427) (lf 66973427))) (node (node (lf 14588969297028) (lf 13426115510326) (lf 14588969297028) (lf 14588969297028)) (node (lf 16255315497) (lf 7050089782607902) (lf 16255315497) (lf 16255315497)) (node (lf 104091) (lf 15972895346736) (lf 104091) (lf 104091)) (lf 220423)) (node (node (lf 7824008685366414) (lf 6766276462525456) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25953657505) (lf 13769684058158) (lf 25953657505) (lf 25953657505)) (node (lf 27037223) (lf 12253578945550) (lf 27037223) (lf 27037223)) (lf 203069))) (node (node (node (lf 4758337232222555140) (lf 26210220048) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15966585310372) (lf 34131213336) (lf 15966585310372) (lf 15966585310372)) (node (lf 6020685853350202382) (lf 8951423500331062) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29679185) (lf 16380510395452) (lf 29679185) (lf 29679185))) (node (node (lf 6581132809) (lf 44123688) (lf 6581132809) (lf 6581132809)) (node (lf 50684585) (lf 32241644572) (lf 50684585) (lf 50684585)) (node (lf 6165082517612825622) (lf 14523467587592) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33484826856) (lf 8175856285416508) (lf 33484826856) (lf 33484826856))) (node (node (lf 48049811) (lf 15419385626688) (lf 48049811) (lf 48049811)) (node (lf 8740173341) (lf 13766462823464) (lf 8740173341) (lf 8740173341)) (node (lf 30255981217) (lf 8172963088050184) (lf 30255981217) (lf 30255981217)) (lf 213273)) (node (node (lf 18979) (lf 16512031153168) (lf 18979) (lf 18979)) (node (lf 55939781) (lf 15421642156078) (lf 55939781) (lf 55939781)) (node (lf 6489131342348980264) (lf 6697144399978510) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 213321))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3db8e9a3a98f823a8814e1e89b4a1549eea6b8827e0a4815600480626be42c714e9b22101840e14881561919ae23578552390414f1fe853a0629ea211f9b2a17a8d166da40b31fe9b1a0629b3a14e9ea26c8840611f9b2a02c8006055844e6b88f521548e9a6d29b6a3e09eed02cc7fa10b9b1a2e98b262c78b166ce814e14e818a7a89b22101847e6ca840e14985226cc8f663da8e9a3a78f823e88fe63d5844e00080a202b9aea0ab9b5a1e580b217a86d61b49afa3398dd60c382920b19eaa01389be20c87de1fd42af053853a0629ea21fe847e6ca976a1ea85e65dc81ee1d981d502cdb1a14e818a7a89b2210187fa11f8b1e1488f6a3a78f5611380b202b800a0008fc23d98e9a3e88f823bd85266cc8bba2ef850a2e59b3a6ca9a0e682879617a86d61b48a5e27f90363ad8f2a3788dd66839b723578d8e39b89be1d787620ab83560e1452714e818a7a89b1a6c884061fe847e2c78b221488f6a3db8e9e3a99b3a3d58f9619685261135f0f14e9b2210190bf42f85217bfcf6e3d69ebd7bac40e190414f6ce87fa053853a0629ea26c69b22101847e7ba9b321969b6a31685223da8f6e3a78ea63d58f96114844e2c885257badeea1fe814e00e853a0629ea26c69b22101847e1039b6a31685223da8e9e3d5845219486417bac14e14e818a7a89b221018b1e1489a133d98e9a3e09b6a0629b2a1ea87fa11f818a7ba9b291a4cb4e334458316085e914ec7fa0629b2a14f9ae214e816e6ba9efe09c81f66c684da6d98d221a4453b0629b2a14f9ae26da87fa7c39b1a1369b66343853a6ba827207d8693353942114ec18a6ca9b6a1fe9f0e6c684da6d98d0e6ce853a6d287a21039a120338cde6db8d425e198721609b5a7c58b3e31e847a1d9869207a89162828e0a37a98c57c5c40e14a5f0f1038cde7c35f13100865a18d5f0f0629b2a6db9e3615f8d465e15f073e085e57bfc53e6b8818a6ca9aea09c81f615e93e93efd0c23ef5efb0ea81d533eccfa2fe4f9343090993c2d0ce3e44ebb3ae8f091fec7fa6ce5b632ae88c935cc0da28c47fb027818a6ca9efa6d287a235c9b726da9efe7c19ae21039b621fe9afa02584357c2cbc23114b772f08c411fec06a1f68b760da89c21c087fa7b28fbd7c1c40e0239efe10d5f0332085ea7bcdef24255eff6da818a6ca8b966d98d0e1318d4e5c95efb02785522345ec70559ec57bdc0ce11c5ef34348f85428c46a11b802a2cf852935cd0a214f8b9e1038d7210d50a32e7818a1039ef66c89b6a316818a7bc90a210185520279ae26d881562de9ec77b185217bdc55e0238435428db220629b2a7a8856e42880ce6ba50a36c8818a6ca840e7a8857211c8bda6db4eb33ac90a12e8d0ce3d4409f103809e2e884357bcdb6a3459b293d6cea63d649134248c85034c7e203489122f5882d7bbc7a27bacd1617a47f71fd9b617b9c5ea7b8cf524338f81147c51e42fcc5a6da4ecf4348f6935cc09e2344c8f1f7809e2e8880d231d0ce3d945270028639062c40e151854a14b9b6a6d29ae26c88c5a0558ece2319b622e8843613484ee6c69b3a6d9818a6be85260b28b6626f89d66dc8de635c90be3a9909a3234527101827e0a49b321ba865a1498f6e4308f9618c5edf22a88c9062db662d99ae20629b49427d09e323418b018836a0558c5a323818a4278ed74158ed57b2d0c23fb48c71529ae201a9b6a2de87da1519b4a14b9b223b38156316840610388c610d8b362e79b7232390924268e9a3a98f663fb85261fe86ea2709b327b29af9231c54a6da8b7a151852e6c88c5a103847e13484ee1809b1a6d98bae2318e9a243d09232348c76da9ae22de87ea1f6815631684066d28f523d990767af85221498b2a6ba85921ba8d526db9b32192802e00e81de24388c53b3c1563168406103801e014809e0259b626be87da2de836a0628ece3b48e9a3a98f663fb85261fe86ea2709b327b39b717b6cdea6ce5ed74269ed34308f417b3cd5e1925ecb0a486497b1cc867b0cf6643390917afc40602b858e1155ebb3b89eb74378f21079c9fe3ca90ca40d41e3078802a0795eb35ba947206b99cd7abc0aa2eb84557aac50a13e8b9630f5ea72b98afe3978aba245500742d90057a8db1a6ca856a6c84c5300d80162e6880d313cc522cb8c4d7a7c5e217294cd7a6cae629d8b0921ccae625688a2246485321c885228c5e9731c8cd57a4de8a3335e5379483be7a3c3620135e8b31b8c6a2b15e8722b8ac631a89257a0ca820d15e7f2a08349301d0d64094c033018b163005e7b40a90ca3c55e772b383722be9e733c490d64175e6f36d8dae3898b6179acaea20688a22558919799cae625f8b01798c8a222f4cdf31c8529336ccde2cf8cd9797c326796cf224378ef93ccca860d2434f3cc906e43b433f0d38a120cf5e573168c81794c2fa0d783bd793cb8e30f5e4b2b883527905e474ab92aa2d85e431c89e3978fd4fa61d86b260e5e3b0b8838978ddb6e6da8cf26ca5e330ff8425) (ReplayFast.packedGroup 6 0x37fcaf21dc8dfd248caf233081d23978a2a2485ff326a89c97fbcae62c28b0226883e97facad27f9c2aa3f05fe33c48fcd7f7ca7a7995fdb7e8822240090ca3ba5fd720588493ded0b63de85b57f4d00e3b849e329a89e13e9cad23e95fcf2a18e017f2ce0a2f28a317f1cdb23804eab00490563aa5fc31be8e397efc2da0c85fbb03a832578ecae21d59e397edcae21d39e397b6c81a7b64ee73c48ee53bccfe23bc5fb33c08ee97baca76799cae67ba500f437900d0caca72799431b0ca89ea0c65f931d49f917d8cae60f29f617ebc9822345fab3c08fd1278c9ae2785fa724a8d4d796c9ae7964e9f26b8e9d7e8cbf629580f220589362125f9f16f871e1eb5f9b2848a2e3805d5736d8c0a37e5d4328c8dfa30b882d276dd426f7859e755480320089d97e5c5c210f9d49278cd822785f4b2919f493dfcfe23df5f9310f867d7e3d0b63de5f8b0aa83757e1cbea2125f8335a8e411a6cd7a2d846971a58a2e1a65f7f3729b197dec2f629b83417ddcae62638b0d7dcc90a0785e7f04a9e7d7dbcae67d0410f047810e0135f6b18887d17d9caee3878dca1da8e613edd0d63ed4f9b4378f997d8ca7a2c25033437903227f5f5f36f8dc62d85f5b2b9899629c8b013f7cfe23f75f5743a901b42d90197d4c9922325f4f03b83257d2c2aa0c85f472b98b097d0c9a22c35f3f05e821d7cecbce311492325e89217cdcdba3805f3303b831d7cbcc1a3029f2b7c78b623888e317c9ca4a2528af97c8cc1a2d89f1f3898e313cdcfe23cd5f1b2638b057c5c12a3114f9f4328f9d7c3d0623c0d0ca3c05eef36d8dae2d85eeb2628b017b6ccc22455ae32bb876e0ec8ac23984f236b88f217b1ce2e38a8b61359c9b638a8d657a9c59e7745ea326b89e1796c7fe2765e3705e83796dcc9ae276506b41b90696dbc3561bf83756dac3766d6cf123bf5b3b0d482da3bd83896ccde5a0c8414b0b69025051c14600581496c2cdb22bb8d7635f8e1e6c25b2b0aa8fa726a8fa56c8cdb26c6caee3878e616c2ce5e6beccb232e8b616baca860d05ae343790593dbca863db5a130d881ca0eb4fc329189aa3f05a0f36e9a0b29f8c2e38250db41690bf43790d942acc2e353508707c837140ac81a22450272b887160d683893fcd0264358ffd3e8ca863e84fe743290293f0c9ce0c88fbf40990d63bf4fa7273902a4328f160dd4fa30f182ee0d04f972f08e5d3dbc2f60d04f6b06b82213d9cd7635f8b613c4d0d63c44f533c890de3f24f430d49e4a3bdc3763adcf224378f0d3a9ca6a3804ea32948af9109c0761094e9f1ff89dd3a6cbe22f78a31383cc723344dff3728e612dacb6a3778bf9318cb562cf80c211c4bbf3d090c24268c812eecdea2fe4b273ef8f411feca7e28c468b2a183450abc41a358868a0ab84751fdcc62167815e148464f106864d1e8cbce1389ef51e5cd5e062464b02b858e0ff87961158b162c7842219286d51e5c3fe3d48f5643390d23ce8f6a1088b1a1b5476307580ca28c475f2828a0e7a946e70a4864310686411b5c15e16385211a4c3a61dd464b2318f3914ed0563fc45272e88f39147ccea053451b208804d0abc02e193418b0a481571068649053cc5632040b32998a31018c18a6ca87fa11f853a6c8840601884da6ce9b6605582ae6d287a202c9b5a1b9851e3d98e9a3e085ea3439b6902cc18a6ca87fa0189b3a0ab9b4a1e881561369b6611f80b20558062103814e6cc8682190864600b8b4211e42af05587fa01884da6d9853a6c884060629b2a1549b6a6b88c5a3438b667b141571fe80621369b666ce853a6c8847e05586520ab851a14985166da8b661a486d63e98e9e4258c851a4c7fa01884da7b69b65149c18a0ab87fa01884da3539855146c18a6ca87aa6ce444b37f8a0e38340b33d98e9a3e080b10b1d0c24214157018853a6c8818a6ca840e05542af018818a6ca87fa1368d226d9415715c856e6db9aea2f680ce11e40b334885e9018c53a0629ea26c69b2210187fa11f9b3a01880b26cc865a1148f563a78f6a053c53a6c884061479f0e1ba81566d285526b840b30189b3a14e818a7a89b1a6c884061fe847e02c9b5a19884523d58e9e3da851e1b99b4a1549ae26da8156316852102cc0626ce853a0629ea26c69b2210187fa11f80b26db8c6205384521159ebe19480066ba85223d98f6a3a68e9e3e090aa0ab878a6c283a678d877e3918ca90abc53a6db87fa0629ea211f9b2a34085e9053c53a6c89b6e31884061fe847e0629b2a3d48f563a68e9e3e08f6a14881566b885526d29e361e885e902cc7fa018818a1429b3a14e9ea26c69b22101847e2f080b219484523d48f563a68e9e3e08f6a0539aea05790bd053c6521fe853a0629ea211f9b2a10382ae1ea977200b85ea1da864a339869102cc18a14e9ea26c8840602c851e053851a0b1414f14e818a7a89b2210190be02cc18a6ce853a7a89a11018c18a6ce853a7a89b1a6c884066ca8b1e2c980b2194865a1129b320b18f66)) (q (ReplayFast.packedGroup 6 0x87bc5ea3b3cece3e160c77d6898a8318e3987acf120de61e70b6a0f23ca8de23c09f490b3cf2286e42c30b3801e0b05f2f7cb8449878ca7e30b8885877c99209c61db29d9f35421c2da0d48a460aa8ad27c389ce408902e7ad8f1e421838505fd03e3c3401305f87f23fd8011875c5d208861d383488f97eec6ce7ee61cf3e68ef9872c0c281261c718687c1870c0f208861bf0b4869d86ecaca2be61b7330891586cdeb6416907586bce1e6c887b638e61ab17481aa08861a73988e6a7f18e0a38b8e2a2f08b8e2d861a30d6a19f1d0838d866deb683c60ff06ba0fe23d619730e8e09864c1ae0e160f30d6a0f1434c0ea434618f3fd8f4d862ccca3318b6185fce5e3988c961c2a17e23e5e3b0d49e39861c3520e2618320b8a3185fd01e3cd838d85edeb60e361773878e3185cce1e29b9ea2810a152397616f2298c7d85ac8aa2336147360a145859c81a24561630d48375857c1120bc8689856ccc239761572648d4d854ca2e0d0614f024a14b2e6880d851ca867fe614306b838d84fca8684ecc323826137033847984ce0de38f5e632579e6184bcf222be612b3e58c45849ce1e848cdb2397611f0498349846c39e2b161173098b61844ca2e0d2610f4069065842c2ee0d261072738c064178af9840c92a2be606f1ce835a81b60ff2a7838583ec98a2c360f71dc83b183cc74a80660ef0b681ae0c7a0eb3c0a0ad839cc3211260e320581ae838a0ad7c3df0e27360e34008849837caba2335eaf7ab8319836c0ba04e60d73988e5e1c28c960e488f6834d01a3cb60cf79e8ac5832db2a22360c72ae88ca830c8be024880d82fc9fe401884982ec8ae32d891582dcc562d98bfe82ccc863fcd056420484f2138ff227160af3ca901643160ab7d78e5d829c81a24660a379e8e39827dd5679e8e35826c2de1b08325825c81623c60931fa89c5823c8a62b1608b0b683520e160872989f45820c28e0eb5f872059f8581fc2fa01350e73af90e6394607b2f98e0581dc8a2245605732888f980bca9e23c5ff70be829d211cff22115fdb2f684797e4ded278c5f273878e65411ceaa4115f2329c8b017c3cfbe0c75edb2988b013a7ca663a75eaf37889cd7a1ccc279dce1e3975e5338789216cecace81a5b2b28a8e09437ca762c050d779e8e5d434c6ba7c350cf0318a31201c8066dc50cb3029f21431cada81550c329ba02d42dc9367f649232489ff542ccae26ce50af2b49b29429caf279450a32b59e75425cda67e4508f2ba9e8541ec96a7b650772b59f25109cb8a109506f10590a1147cb6614746d710086d53f8c4a67ab438f2b8838d113c402113463b102863918dc40a18d463f102863d18cc40a18c44571008455114c402114452310185211fcc7da1fc44230ff842110ac3fe10a48f32b688f1273c9aa27349c726a89c50e5cae20e543872b883850e4cae20e44e532b78e5123fcada23f48fb2b688f923bcada23b48f72b688f502dcfe202d4eaf41b8ead3ead0c23ea4feb4348fe93eed0d23ee4f3f4348f3d415d0d24254eef42d8eed3afd0ca3af505343290c540ed0d640e503f437903d3ecd0de3ec4fc73f190b1413cfc64234ff73f18ff53b7d0563b74ec74158ec53ebd0ae3eb4b2b4338b29412d0ce4294edb4338ed92cad0762ca504741e8b292a9d0522a950434138aa540fd0462a9503b4128aa527fd03a27f503741089fd3afd03627f4eaf40f89fd02dcebe02d40133ab801181ccbae116c402116606f0b8838b2b8838981aca522becad62be5e5b2999e59819c2ee0ec5e432b89e413e5caee3e55f1b2b99f197ffca867ff4b0b2bb8b090abcbde0ab47f710187f57bdc4127bd5ecf1069ecd818cbda7a54cdf1058cdd10dc40e10d480f1f7880d0a7c9ba0a74477104847511ec41211e4b0f2b98b0d2c0cae62c04473104847111bc41211b446b1048469277c9ae277491b2ba89192c4cae62c4482f1f8882d14ac41614a491f2ba891d245caea24549272ba8925397caee3974e672bb8e65191c41a191605f0bd8f310eecaf20ee43af2bc83ad0eccaf20ec43b72bc83b5398caee3984e6b2bb8e692c1ca722c14d6736f8d651e8c4121e843bf2bc83bd816c81e28c60570e18a9e23c5f0f0b78ea32948ad60c99f0e3a8605322888c9813ca7e30b8df9812c07a04d60472d08c41200c9ae36288013e5cdc63e560433628d7a6be603f3878dfd80ecbc631260373878e3980ccaea2068a3180bc3420d282b20435a132bc9a11218c86228c4fc31ae82de3f04b072b9897e2c14fef36c8e093e4cc863e48fed80ac2f60d1602735a8e01072c1ca073804d808db6a0c6601f25688bd806cae20b68389805cad20aa9b6d804c92e7f5600f0a8834179ece263888b61400d0ca40049cb26a82aa6db9e7a272600b7f887ad3c7cfe23c760072b482aa0c69b5a6db60031be8e357e7c6ae7e75fff36e8e097fedd56380844a36b9f217d0cae60f49f417f6c0f27f65ff72bb8cc23978e663728775728c5c210f9ca1) (ReplayFast.packedGroup 6 0x82a645b18387c1915c76a1f064531058555913c1ae85f644b030813d5d3d3de03b974d896cb32896644706a838d910c01600681d590fc7e226c8a31854ca0e854643b0bc80dd61fd88a326987d90dc41a10486a190cca1a26d9dd705586a1467ddc277589c271a519b02e807a04f518f466919e013410b463918a0134107041800204251c70bda11d470d1c2471804d88de2360ee62cb1afa2c97eeca5e7ee631b1c9a3198a9c07e8a961072b2a105826ca5e82661632b3a161908caee908639f2e6a39d872c4de872629b0bba2991a3c0d61a3642f29d9fc583dc30683d507b2bb9079109c3fe109642b29889dd0f8ca7a0f8624f0f5a24d200ca6620061af86b9e9936fcdc636f9ec66be8e6502cc9ae02c48ef24b881623b642703ba1d5043c3c20bb834a684810d908c9b21f88a8636c8a31907c7121c39239905c73a1d09239807c12631149771f787e680748871f98b521f88b4625da41504bc7de1f88b462ce8a722668886222812e310641b36c9a51905ccd224564133348925903cac238e640b3288c9a49863d7267a3d5901c7de1f88a822235f1713d8b462ce86227c564031868c3214263ff1c1860a1f463fb30d8d3d8fdc9928f6619b86690218fcc61a1f463ef0b892c98fae2c615563e72bb89b21f8a3c7372a3c5850c74a85063e3257a3d98f7c92a8f6c7de1f988bd8f5c7de1f8812a2a088898f4c97a86d63cf8f38e8e3a093658f3d30a39c930d8f0c7de1f988cd86dc7e61f8a1b5878c7de1f8a1e179ccaca79c9abd8eae3aa3a48b628f092798f2ca8626c87e236ea3c70bd8a318f0e2c239e92b98efc2ee6ba63bb3878ac50b3c2ce0e263b71f7a2d18ecca7e865600b802a0158ebca867f163ab4a58b618e9ce863a292fe39ba2c24d263a33878aee8aac7e626c804a010a2a98e7c9d62036117305a11542bca4642b639b2f08c6a2d861a729d8db2869639729e8b098b9d30e4bf8e724c24fe302ba2e5100c4023f861cb094a1c98e4e26a2fe638f09181e18e2cbce11b63873a09755806c35a80663833d28ec603e637f03f8ec63d2637b2209f098ddc88204f53a74eb93b239c93a57b0dec27956373585961e39c96218dbc1ae68763138c496d18dac74a634636731685218d8d6625948e72597635f5f297d639c97d18d6cbda11b635703384698d4caea2bc93fe59e81ae5fc634f5f081ae4fc634b03084718d1c0c211a6343030a33f2f384718cecaaa38e633707d85f98ccce72563632f07c80a603e632b0d38e518c9c5268be632329299598c7d58e3a095998c6c7561cf96b18c5c0aa8ba63131ce99198c3cbda11c630b165815e148630702a84598c0caea2bc80ba07a62ff2ba8aee33662fb02b85aa8bacbb611561bb2c58b1e7c05ac305b8cdd6afca3a86e5aa74138f61697c15e179c56e8ba85e5695cbda7bd467719d9ac26a984b26955a532a18e0919dc6766af84ba694467712a84c6697467319d89fa19c62f70169e318bcc0da03389192efcb7e2efa2ef0199e318bacece14862e715e85ee7b884558b8cb162c78c858b7cff63b262db29e83de7c662d7205892e23c468f28b8e5e3988bda1a384798b4ca6a3609b7121dccbe20989150a3c8762e48086203416b0a3816a01362cf27989f62be8f220e262cb3668bf637b62c714a816615962c3387a2bf1c18e398aecb9a39062b75c98bea5c662b32468cd58abc39a05a81d58aac3662b162a70cc81354c9d3424c589324c9610728ea1058a8cdea6e3629f3bc90718a6c3c60ec42cf28e82cd8a5c95a2c043e30f89f458a4e21631061eb87a8f258a3e12e0e15e7379c837984dc08a0b2437f2f6a1350dbc36e2a4837d8a2cd8a38c628723da2832a38af989fcd4e2428d3d352c95e352627b8108d457a3c9823535cc33cb901a3ca8ae206b88163af8a972a588f16ffdb727a8809a0ae43b706c9bfd0c0c56e1619cc1072c2fa07282fa0ee83b60c09e8d89ddf5e39a50d705881dd352ccc22288d4a2458c0e3088a2a4354ea32528ea189cc96a3308d4989bcb36191626b4138f4d899caba22f626322f8aba38c625f1498455896cb4e36342fb0d782fa0ec618f86387f17fdc35e7fd40130608011422cec64225f9317e8b7e7e48f89895ce6e57962530b782da5a0607f0c0a07d893df462838a126b8624b1db8e6182fcada205a0bd7f9cad20b79fe5891c352806624329780ee826623f874839521ec81621e623b7b48ed188dca127d160ef8858c3e2d08d8d6ccc2da6cca0193a8c0ee3a850e720590e52f2d54639b954d21ec0ee83b485b21e885a28c4bc72f28bc628c62332b289cd54cca3a2918a3e54c622f0b69b3188ad4fe39b94f5889d69639b969d888ce3a3908e22887cb9e363621b8859e79884e212880e2026338e7a63162172e38e41884d8c262e8e6e62f620f5088e6e50a620b616985e39b98552c9c4222c98701881c1d20eb62038808e8639c98c9880d8ba39b98c187fc2de0c861fb25c8b0d87dc1b668761f315c9f01))) (q (q (ReplayFast.packedGroup 6 0x1fd81c23b78f71994cb7278c6637196a6353d8c48678c45233d88f76115800614861ff2b083bd7d3c73242c5f231aca1fd266c99a7c8451b2969f4d045ca82146804e0458889965c0ba43559f30bb834a04382420d783ad176c5da17585de5f345db4ff85da4fc59eb96599ea39f8e9267c59eb67a8e8267d664f67b999e39c998d67bce763a28e8e67b65979659991992c60a1f366478e99341990c706390663f3358e5d98ec16e14a628f0d48a4e2b3a28d735c3da8ff57635d8975a39b97515d8ce723a19761724dcd672466372e88f0a8c18b2218e62df2db883a041a2de1fc66332908a4e62a662f5cb8e725c85ae30f182ee36c9ae198aca8605ac34a0d080ba01f8169989c082988cb9610d661f10f97218adc9ba26b82c92fbcbee8ad8bf66224d5f3578645986c35a0b8873a0e5469b8a2869a38c66172d98bae20f8d0a2ff66133c7836d960c9ea27d8849879ca5a27d8312212619b2918ad2879a19a94d4daf36d8dae2d88f66960660f330a125982c152061660702b857a1155c937249c961319c9d735dcd612c84aa73a5cd773584ba73166033a6a18197fc78a9319e3d909cda619f610f253a42527bc94a84348e327b88e240e65fb372852a31d8e5d2a8c3920e389f627e8a9e2a888fe7d58e5197dc93e96f89e697cd05a8b365ef20e87f195ac642191802e2d08479657c1ee95a995e253998d97acdb284f5b330aa9b31471c3da47165e7048804d978c2aa42c65df0d687160e365630bd8dba90d655330b9ffd953db0a85d65472608c2e34e594f3a4994d8b3c3920e389ea95362cb4039eb695461c3175a1c1279cf2e951901a27988f983fc1ae7ad900e95f870a39a8c9683f48073618a6a2016233295a2c9850ca3a88c519b28ea56131ec22a466417731e8175750dd567505cc324d9cc1213ca3e2135f0f2919f0d23cc74a0d681ae24fa1428b388f1976cc9639465c3292a5c127cc9f239465c325281ae9705e5b3609e59975ca6a3609f356caca0a6ca65d39748e823a49475974d45639e944d973c1ae06a97f5972cbda3834f7b06a85c210f8f7a3cb60d7398870a06b893e2a489ea279a0d62a7a23d971c4e218965c320588f196fc93e95f65bb06d8a91431c93e06b8a4a41d881641688f240390c596dcbda33565b336d8e0996be11614365ab3048e09969c9ba26d864d93ae4ea35b65a36068c9a5fd659f62881b65e2659b61e8e7a61c65976688e7a66650971ae909520ac8a220a659324e81b6328a5460e4658f03aa58d434c952434658f1ae8325962cb9a22f658700d80421f881d62466583306844995fd00e7ad81ae80bc3920e389f680b64af92b94e195ec6ca53f65772f48dd195cc742634656b95a9442254996195bc8ce23488a226964e30bda4e195ac94a251944d959c98222f5e830459e81958caca271655f228895e232655b0388345955c80a277655306ba0ff83f89f623e628306aa425867c35a867610f03b822123ccf2e7ad901a416a28223c45b30e385b27e38f2d2a4ce5e3988c961c2a5460e38a922a78afa84388f5824e092234654f2a48af9952cdca1da8e69951cf2e7ad901a416a285867c1aa867507b2289079950c25e0968d4d0d3c34e0e5653f7a88e360a886fa8584d67387a28a8108d666be6113283a11194ecc9a58365370aa89cd94cc02201182b994bce1e8a28dbf36f8e6194ad73a39c9745949c05a948cb7e78c409702582c9947cba2115651b2df8421793cf967938e318e7c09a8e74fc73f18f61936c19e93665170b887220e446ab10684121aa65132648d45943cb0a2839b19942c4968c550277ad9025941c09689c650302282bd93fc93220581b61d08ca288f6057205a055797c2da797838593ec0ba01364f710e86a193cc99209e64ef7f8837993acb2a42e61fb87e838d939c99223464e31e0869d937c5ca08864db228896223264d70d6a141934c0ce0755e9f7a7936e173937d7dec2a27de64cf17385ca5084b1329e8b1185ee17a3f264cb2678d4d560d582175938d931c6b61b294d9930c7161c898258dac7568da57ef6038cc25fb605b373a05992fce1e92ec77639864b706da17d92cddae14d9d85146c7e214664af1b0982992acee208861fb7ae821d1d7ccc225ca1fa1d78b01929cdca39764a3928980e1769701928c5be1739751927cd8a7a8649b1ca87225e66497023a271914c40e91464933a68475923cb462d68dd290f648b2ce8b4630f64872f18c3d904cb461f88b521f9a411920c16291f42eb0ba804d91fc0ba0754dc31a9869637081557ecc5fe1f44c4f3e5a2911bddfb2088440b2208c4d101c40610286f591ec162075647711a846e0358e9905dc17614a4bef3398bee8ad647353f86c260f482318387d1046c822046888d91bc1ae23c646b02e81350bfc6961a982fe05564670b6a191918cdca39a4a072818ac5917c6221f362732e78435307ccc23075fbb3ca8f027ee482b20a892582ac556389a2c5307d07a89c8aba22b8c1e) (ReplayFast.packedGroup 6 0x5db977e0d582aa3e98e7a35a8abe5e157775e38e725e24abf8398ea60b0977e5bd82aa1ae9c45209c7665da423f2af89be0bb83ce1d997765de8f322a19aea209834a047a3469e899f208f96f6743a62289c84499e8c04a0b2577b5e2977a0f897815dec76e39c978d5ddc76e497a7a201180222af89be0bb83ce2d5c2ca6ba4abf5df83ce0bb9a121d9876e2bc8a6e2af92324304abf1f7a2d2923491f6089e9a60548279e983ce0bb9e7e209977624b9779209c92a0bb83ce1db81d20eb8abe0d7891a2478a0a1f888260438b56334862206782759e9d78224a8b1189be26e10d67a34958e7239b92467d0924d3ccc2ee3cc6537187a4eb30c8d4d793ce1e793613b9c29ff22e0a4e9838c2aa7cc5fd736ea1397abc0ee29582da8388dea83a4ddf0aa8ad22959eae7f58dea377831a3efa5357abcffe4028c063ae9ead211cad229688467fc679f06ba4c19e6c81632681ae874a1919e5c0ee06ba0e282b8be63828d922a6dcc23af8a9a8645f332969f317d3cad20aa87327d387a66cc677f1ca9b31918c77291860eb06b893620582da83a85190e5c2da06aa77e0e5678f29680ee8386517366a78e94567779dd9fe59e4cad27e2678f0b89cc19e2c1b21bd66036cc87a697865f30e981e11a3c68e35ccd7298065c36e98cee6e861631ac9fe53adc35242b438b0d4a1623ad8389823c19a67b4a232888a1a8235f2b22988cd758c2f672cc7961a85c8f72c84ba7235d530bda34a0d25d2706ba5c296fa5f1746cdb63028e09743dd0e76d9d621209d25743dd5274684927435d5312184aa75450970b790953a9e2d236089e21128ea61f78b9294c8db67ca67872d08dce055869d9e0c6220f387cd9dfdeba843677b29a8d827fe677735aa1757edcace0d4a12e7ed67731ac82de6d6e0166d69f499dbc3da847430b00d804a0c2a43d7f4c0ee20581b224d82227f488f99dadfaa14667679ac9b159d8c38641689ea2be4f531eb8f52792675f7539bfa1639d819d6c0d20ef67570b785196ccc3522919b31963c2de963609f8b48d828aea09d9d4c46e8d68dc679d617b85e87ad9d3c1ae8b2a4a98a1ca5203a85c224f81b20888ee23bb900e419a285978cad2978607b03ba0791bdc0ee1bd85199d2ca767fb674724b9abd9d0ca0e7fb508b029883a03f908a300673f5f3980e3a38e82606a1266075e932b18e1e7a4673b2eb84a202b858e6a966372ea8bfe41f8ba2164840197bc28298d5f3b017a5ed3fdc4e27ce4ecb3fd8eca04067372eb9aa53ccc1263cc5fab7ea87ad80bd0123c9a02d8e1e3865d960cb29fa0c9865ca7e36ea1959ccc0ce07760f783d8ac237f672f2b482aa1c586fe42c658303b89360864eeb81f8a310e4c94e86a81aa3b88eea7ad90029608391930c2e23698756930672b205893623e62d7225a2d59c9c5be5e067233a08e7662f64df39c98756a8c0e29375a9f6a89a9e1969a657fcc2aa7fc671f3608e319c6c3e67dd67170f49f759c4cd8229a9fc59c3c3e67a6670b2b4a5350dccad20aa83719c1cc3a9b6670329c83d67d1609724da0959bfcca6394417f2b78ad226a83568058e1a05f66fb360a2d27f3844a36d8b927ca66f70f79e999bcc7ea95b66ef06aa53f1d6838d79bc8023608ea679ba53d9bac3ca8e566e70f7a3959b8c1260d164471caa4459b7c7463298e1a39466db29f88919b5c90a336469710684121a565ef2dba5ed003c00e001865a18ea6d32c884591b5cba22319ebe2c786d59b3dd9675c858e7095aa71159aa62fe66cb1ff88bd639c7221c598e500fc03200f81dd9b1cd9a0b8873a29581ae0d6a4c373083955a8d81a172947159cd8a2328978959be4c259c96a21c4966d59cc70e1c796718f1caee8f150cf0bc90cd217c85e031882d9b0d7a659d873a5e466bf0bd82ee1dd66bb29da6b72638b0181ec8162b68a5a26a82aa2b49f0e0c78d6a3be8f0640c9006364a07a7f550372629ed9310c9aa8058f1e40d47fb3118c4236e87f9820c25a08c83ad08fc2ee0d2810e08fa0819acc4b61279d099abdd6e1219d31313ce1e313616732da16588fc81624d81ae88f502727a90263c34b130f28b119aaca8686566a72b38f418e3c3a68e34527016a3061499e319a8cb7e8bb669f2058a5e82f903637a8eba146669b36e869d817cf6e817807e0b2662b98a83b99a5c3d67a666930b283459a3c706916667f99fa0f99a2ca0e3259e759a1c0da11c668329d8fed962e05e3db82f62a18db23879fc68489ffe35d8d7e1e58bc22d886a21398c610c8c2de1b08321831c98a38e8e428318aba962667f1e283827f783e999ec192068804d99dc5ea3e28f5a8be66733418b697bfdefe1b54e6b36c8e6999bc56a15c856e7299cee6959bc199acbce7bd59ef2e4880d67ac8361fc599767a99ee9938e8639b9995999d8ce61e8e8e630442b7b58429998c43e6ed63278c99e31997c02a006813d996ce72576662f98b9729053ccf2053665735586393dccb8601b9e31070c15e)) (q (ReplayFast.packedGroup 6 0x4af838206ba61a437a2aa24a8e12387930e1df9eea4c151370f8830b4a0814a0c291368a7915a454a69644f515b9a591d5454d2820c2814a44da29e9c3802601282be2b987e626c80422d180367ba832a7a6813a0f5836645c91028aa91de47482aa38780ee7a491f63269b0144dca76473914e5f8a29e46592be4be913644683d27c651370b79eea4c1894229d90de25fa07a4bc49f30f49e990c2d0de0c2898e444430b4a0835a7b5832a0c282da8648f2a3c089f29eaa7467cc82aa46a49f3437892a2b9835a0b6a1923ca8f0206b83828aa8e12387877e46da7a683893211dfcf3643c8f2e4068c9a1d289f223e430b0ca9ed606b90de24a83822b9915e45488168aa8e1e45a8c9a874a4d5052c14a452830a44d8ae68f6a3ca8aa8e1e4b68e7e7b598350c2d282052a3da4cb91360c286522b9835a1e2a6f68aa8e1e1df915a7d39eea06ba7464d7a7aa28fa4c1456cae68aa8e1e00d8042076804a0d987164a087e626c8b463398e7e7a4912e06ba40a70d430b1948a762b9830a36c916a39fa42144dd1362d48b5a2d78b462ce915a8ea9341456e3da4cb913646886fe052915a0d687161e2928201080368fd83f6076911e06b838e6f29a1e7ada3ca3f292ca1dfa5ea48786ae17587ad8f6d136052a3da90fa09e4a55f4f8b69f4d90fd15a908deea45763db44d814a8f6915a39f980245a63db2d48b5a2d78b462cea09e8ea4f330f08f31827c3ca7a6532f44d91da2b99eea477a2aa3878e7e47d51578b491d544dd136455932e2a1878a26c87e23a091f636ca3c692f532f44d91561c5835a3a0a3de827932e9e9609f0b382d290892b94cbc7e226c8a868f192c736c878a92f5157052913644f92821f7a3de8b48e82455916a28e8db2387a5ba45051373a091369e991b68f786fe0d592c544dc14a1f788e644da2d28f786fe0d591564b1de723c6c17a8f048e70bba421052cb5a2d78b3a2d48b464a0814a827a3aa2bca47e0b489fa0b7a7024b193424b297e28048a7e4cb93168058f1a3bb8f0e42f86fe0d590ae35aa03e8f68e328f0934a2648e1205e871a05f8e5244788e696052c7052a09e91f82de9c082d23a092c68058f12417a3de6af52c72bca7a636ca43e29aa03e4b1647f91fa3b64a267471f7a2d24cc647f2d68b5e2ce8b522d19282052a09e8ea8a4691f86525f88a7e9c086fe0d590ae80582aa2b49b5a35a8f163c489ca1b18f02417844a0c7a7b630c93429d193199edd21e48588366af67034688e829c091b591fcb5a2d78b3a2d48b46052a09e8eaa62646186fe0d590ae6d68d6a1ac86c68399209827c30e29d97e28a79eea9eda47e827a62746aa62660d609f2bd8e7e60091b6989a09d91fd33239f933a600cdb291f98019edca765f88af60b482de600983636c8e7e82767ab7ba832a4c65f4f7ba9121052df4e9ea814a2b9a2aa387a7a69cb91b5052c14a9e3a72e468414b0529eb6416a7b6463a7bb8f79b399edc35a1c582da9eb67b31f7a2d2506a7af8f782cd9eadf4e8e891f57d3c30e1e28e8239f9f4e476a74a4775f4f39f830e1e2a7aa29da29e9eb9f4e7fb93319ebdfee46a67ab3a091a27d3a78d267c99e87867a71f7a2d24ce678f1f7a78d827d34a4b6830682765a396890ad9e3e2d24cb518f1f78026012804200da2d24636703009804a010803604287726c85b3f03d9b3d989c6b26d665a335aa42d91fdb220e89e998a7c7de009804a893c2ba90a621b0d49b6a7ef609f36e9801804ca6a36ea43d7b5c98a8f65d0f893981f387a2a9600cae629da43d5fec1569a657f78ed80269e857f313ca6255f9c3ce2d1803636e83061d986a61f3861611c57e336e97df2bc830690f57bb2d68b5e2ce8b522d1a3a95e8cab22aa8a315e7ca4a804577b24b98a55ddcc565dacb7e3209ed68bd49ef8a789ed5bfe21a38e54d70b6a78d08ec7c21f4823a533c3a691f54c7346821217e50e71db882643983d65e0977a5e34abf2af980d491d25e39e9245439c8265e190e61db978d439ce7a5e0891f2c190e624788261db97de39b97e5439c91e7a6a7025f8491f2bd876e439891e1db90e653183e253554c71d9876e43997a236688266078bea08f940625396fe28f89aa0b780ee82f97fa2568b0d439d6fe26a882608f87662b790e660d93fe3699e9a60683e25338b0e0b780ee24a895a9a797f1439c76639b976a36994c63868ade5bf8a3e26a88261c29e9a0f894d22c382de256a5a243997f55dade9a5e756ff82188261db98026028e6e7a69805531c76e5ee88265ec9f4629d8e6e5ed482720983d683e54b753194b603b96fd531c0ea03c94c5209d782208876e5dd83c653087665da959e0f18ea61ee87b62098ace7e08e3a3898e425df923248da1063f08f6624a96f63058d4d208c70620859f38ed99f1209c2aa5df423f08f97820f39f7508fc23e53083ce1db88265e39f6a5de59f329aa09d5dece7a5e14abf39c8e866074827209823e0f3876e1be959e29497763a9978e) (ReplayFast.packedGroup 6 0x7b592fd0d2c0724c2928224f8a4e0c291960d58afa4178f1280da3c21be9e350c2cace46543031dc8dfe0c1a1fd052d05a403a729042c1ae38689421df40730c2929601c914a4a0810a0c2814a487927a24f87de8b4928a81a905e3018f1229491860d583729c2817a35a870684c423f0d6a465042c10a4aea2c2052911a01c814a453830a4bf92822d48b5a2d78b462ce919608f92f2267913508fc7de24b823d042c0720c2814a1f7810a4bf914e465a3de08fe2d24be8aca29487de0d582aa6ce90a2841905e05e8d6a3c483761bea131042c5f2101834a0c0810a39180720c292820098b520128b4608f8cce19b911644090fe44883065f88af224e8c9a8048a7e50682be26982aa722466f19b97e648e423f442868208f91b91a0e78246f45f30c084060d2810a444830a2d48b5a2d78b462cea3aa4a985f245c90e69e045f30c292823868a52369873e48782de2b683568f7a06a416905e42f8e52238903226a85f20f390e66924407042830a492434b0c0810a83c9eb6416830a487924a294a3de2be4303042807245041db42f89fa394410b0428e462d18b52338804214a9282329874600d81da07a834a0c0840670d9bf61ed87ba70b9c061ba856a70386826fb440706d91bd0d2cb52010852a2d1803611e878670d9d7e1639da10c0cca62d4804214a9bd20c0860a73641db32987460f381da1d99d01076c3ce3298b5a0128b4600d864e11e926a73b9cde1969cb5042c1da0429101076c30a447807243e87460d682da9ec410b01c8e462d18b52338928232987460428af243e802601283061d9a01243f941a0af82aa720410b0c2911e01c90fa4a09116369a6de43b906a9ee90fd01cc10a01c83c65fda3bd02de2d20b240730c28b522d68b5e2d18b3a01c840601c80b60d281da0c2915a2d48b5a2d78b462ce82e28ea93429eba74501cc0b60d281da0c28072456810a4a091be0b8873a9ec911d1ced21e07691be06b82e2456860e4a5893e431a5f60b38c964c48c2e34f466f2d48b5a2d78b462ce84078ea91dd0d2e2c204241db1ce873e47d410b052927902dc0722a1830a0529282010803602d911a4afa3ca5f891ce07683f68db40b701c8a860c292822d489b21f880422d1803602d810a8f1a3ca36e97e284f81da14a8ce210189a60d2932624b893e24e9459101c13230ea4050d2dada68b9a8a902859e8d4410b2d48b5a2d78b462ce810a2d48b4630ca5ea1868ce234f40b701c8b5a01280b619b84062d1803648284760d2466f01080360f182ee07783b90d2d1160c292ca4a08026012804200d81da470a41606b893e7059bea96f849e124a4a902dc0b601c830a4a08026012804200d870a19b92ca445893e0d28a2e0bb9a0a4709d264b0434b01c80b619b91160c292ca1c2928200980360d2813e260a1e10d2c93e2a18026012804200d834a0f191c274992c230ba40519bca860098b4600d82f636e9a0e7cd813e11c865f758834502dc30a2d48b5a2d78b462ce80b6042e3aa60d40b72d6804a2d180360bd8dba11c9dd501cca860c2814a4a0804200d91520f6932e4878eae01c80b6197810a60da3ca5f891de49481ea87d410b1c283da009804a0108b4600da3d66c092c20428a4a24b866e0b482ee47087d784ba18519bc3da1f780266baa2d29e8465f0f6a45e2d6804a60d84070bd97f902dca864719a1e60d4073052830a45483da9928eae4cb9282052830a454807202da3d64ae918649f9ae2292892e46f9fb648d40b7475935d01cc0724cb80b64c4a3d69d140b7052830a454932e4878eae461807202d86520f68b4600da74618887d21be9a1e11d8da64a08a4a205892e10185f284b9e3917cc7de45544073868e461c292822d480422d1882614a8ce2329a6de43890ea3ed901a1bc88fa069856e16389d902dc356463407301c835646140733ab870a0c2814a454921e01c8e1a02d80e226f802601282ca28e89aa0f692826baa1520b49a529eb8be623692d902dc9be0f6802601280b501cc9be0c2814a45483da009804a01c80b70b2833d01cd282052830a454932e1948eae48783da0108b4600d812604a847601c92164c89ae247481ea49081b6998407326f80b60f68be61c2802601280720b48b5502dc3da009804a69482ca854407324b88161948b4600d812611d80e228e89aa0f681ee1f5979e82f8ffa3ff900a3648c066949fce7c58d6a1f4a14221386fa0a880721fb9aea8ef8a2602d8e128aa40b73ec8daa3678ada40f84061bc86ee226889e2ca862e197866e4118f8275280b615b85f13abc30a4a548db36988162b6a0be3ab8ebe43b90422368e516c0ca8636e8f6e7549d627cd5a1f2a1a13e28ba76d487d21e4688ad29e3532f0c297b94c4c7de8b493114b6c3da0cfa3be04a91d1487cace2b2918d475ce1e36c8b522d1a63d456c35a0d59171454cb522d68b5e2d18b3a8ea913f8fd930544de3aa4c1430b05292820c2913644fa6f6446513f44fa09e473513f2b9a3ca)))) (q (q (q (ReplayFast.packedGroup 6 0x90d9a72698865a499515326b89ba940514f68e831667f4a072808a05452c48a01683168e08f6132bcbb68be8fc632b4b2f2cb8b3233441d700d80420754f233c8a19d450ca2a396891544fc89e0fd513700b803a075512f2e38d8d091c3a609187ba0fa83f629ea2968e3510b3d6909930fc77692987812c4c4269489e0d259c4de2c4485f21785ca178980d217d3fa1739469215c81e215885e22f48c3862a125221c0728f8807244b895a2c3807244b895a1f787e623087e221c88862ba89b200d822e8aba3b9221d12e01080364288886075913648f83d67a6807244b87e21f98b522d18cd224589664908886442913e45080ee00d802604e804242881d644d923e0f592522ce925a30f8bea6c3513f44b91360f8923d44dd25239f926144bd7ba494512b0588236242a731070c59e070511f59ba6c1445c05e8b74b2b01d8b29440c0568cb4323297832121eca5a21e50fb2919ff143bcffe95350eb2de99e9438c1ae97d4f1b26e8f19247c3d6247422b08aa481431ca469c248af22ba1653abc7e63ab50a39048071221c88601c509f86d807140ce3d201c497725d80713ffe3e201c4fd701c9d41004c7da0044f1b287a4313abe58601c4de31cca369377df569ca4dc336d8bce6944dab26090a91f5cace1f54d9f3b88eee7ad90668b3438b0b88389333d4fe0aa95e52fdd8b639c98a91e7ce6e3a29879160c79e1604b570c581012cdc53a4274b2b2e2a18e1094b13030a30d29cc94e3214a4b1de90e61e14a2715b815e8d941fb07ea23a9a841fb01981fa061429b0a69ecd27ed67263143b32bc8ac628783b1279d7625d749db0c18dc1267c5ea7b88451265cb3681148e32a183c684248db06d872a0e3487b24d8879227cb0e2c08a7a0fa489b2839e75213cd9a0b79031209c3520e347571d58da68ca9e391fbc1b6329875a2798aa11dfc2a2956473b06ca10d01cc07249c46bf28ba13d19bc70a86145e706da53d177c2aa7c84477325a72904bcace0d4893e06b89e68b2a76101cc0724ab812e17785e611d45f32b39f89179caf62d48b5a2d78b462cea3aa39ca2c24d74477177812e01c928217983e211d915e46a87de009804a8a785f20af93324d7a19a47783d62c38b0624aa48a4c682aa7139c5620e8ddd11dce6e11d85f246d44778a78e6e009804a0af85f245a933a0aa84762c1a48a4c88bea71544770aa8a5e17c8ae60f583e611d912e421823e378a22d17ccae674345e799185df7b5929604b8e728b092b911dd81e47d41433a2983504bc14204b87de1f9a565101c3c20bb9e7d04bc406050812e01c85e617785f226c87e229c8e8a19b86be457a3c611d46bf9cb8e76477935e37297dd19bd83639d935e19b915e0b7a62517cce8a46a45e7101812e1798e8a4cc45e7050812e10180720098a661f789de01282ba39d85e63a2935d179c66e177440701c8b522d68b462ce9e45050c40601c814204b85df5ee93563a39341101c072050812e101866e1778e8a2b987de009804a46b9162387a2aa37f92d21ac82de6d6a24e4cd45df922931a4d5866e46a83561bf8a56009804a45786ca8a793320af8ad20aa89ca801834a20d883a448898e721440701c814204b84064d5847739d935d101c12e01c840639f9365101ce8a04b41437b581410d2c6ca03ba0210c2c99206788d1050c12e01c9282050830a3a38e764c5934a80f91a2907924a4b286b61bf8e8e8fd911e24d85ca06c87ae3f58eee7cfa3c10c2d3464c78a4a24b91ae1bf83562b38afa4178f123c68379050c12e01c92820c281424a0807204b830a3a3a3f6447430b0c28e8e39d9316476934a3878a5620589361c5835a06b838e85f8d92372a3ee730430b4d191ee4c7893e1c59d25050e3f644a412f01c92820098b462ce80364c2834a484812e44681424bc813e31289362fd80f27e89b664009062101898a4bf830a41d440704b911a0d2921201c930a05092f203c8b3a2d18c4a2fd802600d813e4c185de1899b2d050c14204b834a01c930a10193060caa3a5101d11a484930a4a080422d1803610192fe17992be11d923e07786be06c843e6f844071f780261f8803629c89962c481362224143473807205092fe8e8a3cd050c0724c2834a484812e446928206b911a7b5832a4c192f217790b504bc34a48480724c280262d18b3a00d84064bfa2da45386ce04b92f231281422fd9b3d04bdf5a04b440701c930a2bda3f68e993050d2c34a446840644f45e780fa3cd101c5f2339834a446847e01c92822d480422d1840620c8932922923e14a8cd63289da678b8516144860277685e670e824a74146830d6a4fd101cce601c930a0d2840644645f3339834a44680724c28bea101d2f204ba3a50d2c0724c29282009803607b834a4c189421018aee17c866e4538a5e387a2aa37f92be36682de0caa48a4bc813a03b8bea685a0bd19bcaee3879f628aa45f30d2930601ca3a64c244074c180724c28e6e4c3434b01c834a7b5a2e50d2c34a) (ReplayFast.packedGroup 6 0x60440cb0329ef926ccc6a38e498726197ce3a39819261ce863a497d1224c1fe15b8a263b385ed223ce2a38b9afa89d488b35a90ad1f6cf2218e47b70d58ef6867441f1079b151e3c4be72646d329a86d11b8c7e201c90320758cc224946d31b48d8637e449b1269f351b4cb922e39b711a4c9ee18e4657007813d193c0f20e4463b2b3907518dc3a670446331ca87125a1453b93393ea1789785143c0ae2eb857a6a9449b2e38e09107c41e75c445b163859e75e442b10c8555107c4be74243ff25688a2830a0510ccca867cd43172df842a32142bf0e9824a0fd42832868a1e1a7410782c8bf9026c49a0a0409700a8cdd022c3a67dc400b0029a4e02297f20029a4e26d89ae2868a020259a9a2e78e0a36340970259a820229a420cc9a362708d6a6a389ae2868a0269d8e0637998b1025c00a693810615489ae0029a4e323808a21b8635022da7667e800a6938a1e280809668d83460c583fe6a3809a68682be02294e5026c3fe6a399fa0029a4e0259a360c58a0228783460269a6e26b8a16082841e323889226089866a48d0e4df441f0269a6e67e820a0ff9a8e0029a4e0259a360c584c24459a810ffd9fa0029a4e0259a360ff9a1a10784da0029a4e2ab845302788cd107da6202a80560269a6e08284c20c580fa3b087be97b9a710ffc00a693855204143b326b89ba2878a029a442bf2858a0222388ba224409726b89ba025409b0029a4e26d89ba0af99fa15285466869a7a0ec84d217f86026989a760558f1a69c809a1968b1650243b30029a4e1518ab238f9a760af99fa0029a4e1529a1a1519a7a2878a029419a360d1836a0c594810afc00a693808213a854689c8ab238f42832eba60508dc57e942400b0029a75041cab238e409b69f878e2868a1e69c869e1b88656634408b20e883e6a088ba6a1407720c8b29014e2e22fe400b014841e0029a6201d99fa030841226c89ba156807a064804d014c07667e805268d806e0029a622599a960229a8e2dc84ba9948baa3d3904e6a48cea2ee408b137a34101dc05268d800a69889ae2878a0203884b60c5834652e94ee01d9a9a3dc89c23d29a823b1808a1389a6e026841e156409b26b809267b88ba20c9a860858105022da9a2868a026a38e0637994f901dca020148a1e038834668d831612d94ba01b800a698841e6a4a5263d2853a3b18076686808a68880a604080fa08081fe6a19a6e13888ba6a3883a6a0408b6a480e21048ab22ab89b226e8a1628080ce058804e0249a8243a9a8644a8c7e02287a26a3888e20e94e5022c9b626c89ae143a5ae44b407712d9a929498f4a3b18a020148a1e038834668d831652e800a698841e05e9102688855a18187a253d8d066a3405326b89ba00382ca0268aae233400f022a2b5002c45a002865a69c89b619489ba193400b0039a1a01482be6a080763d28ec63ce8f0a2e883b2121843a107828269e800a67e80aa8c1844e2ed9a9608d9a2215e845108dd9fa6a082360ff84531539a6d0ffc5ba13e84520ff9f71114d9fa6a08a162809a86222883608593d508dc1ee08d80fe20d9a85002c54e69b8632114844e2c8800a02b863a6889a72106915d18cc57a688822a0ffc3a66904283690800e68680520af9a8201d8f463eb8f3a2e883b212187a61b4830e4549a36455831667e824e4579a2202ba32681c844e6a59a8e15e9a6e1ee8d2e13d8625003c4860ec80523ce8ba23c28f4a0af9a8201d86320ff800e0a09a360da87a62c9428301fa2b5003da7a69087da1ed833268d87be10e8a1a28786a269c800e0a08eaa02b869268847bf26d89ba055433326b89ba01f833118cc0520af9a8201d8f4a3b183b212189ae67e80aa2c5914a03e9a360c382c10afcf4a3b186326868b563d3904e12189ae1ef82be67e828e21b9a8e8528bae6a6a6726a442bf01983b212189ae26e80aa2c5914a03e9a360c382bd2c5c1f22c54b570ec8486021809a67e9a3602a831645291022c5c20a6889a420919a6d1efc63218dcaae23246333d3904e3d28ec612189ae02488ba6a186326a3828e67b99fa20c805a02a81022d5830e4549a3518cc9ae6a480922eb8d0a2ff8bfa20c8de68529a99014c45a01443b30ec845b2df9a910ecc3b23d58f3e014cf62014805a01b99fa68d915a69043b369f866212189ae0ec8f0a3ce863281c845a6a38b163d880760169a820a399f918cc48626b800202a8f6299499fa2e29a8e0a39a810ecda7e19884860ec845215d9a6e18c9a410ecc63669e9a7e1988a1a287843a1a984862ad8ab22ab8b224589a7218e9f12002844e15d87461c4874269b982a1ef8e620ec96ad458ca1a287843a1a9a5a518cc63669e87be69f86622868a1e10e86a612189b626e8452116800a18c864e69c463369f86622868a1e10e86a62ac86321d1871239898ed18dda7e1988a1a287843a1a9848626d89ba1939a721b8863218d800a9b4515f01e89b226e816293e515b26b89ba0ccc3320af51572868a1e1068412)) (q (ReplayFast.packedGroup 6 0x205893685f51cf2579e628ae8875377e6de32981b237751432ab98a9405ccf63b34ee747097e93b3c94e205a72a405901e4008ef22128d220884ddb66c91c26024dbf1d987c1350c32a7a69f462c39f7683e8a3624a895a50695465b699aa67799c20b694d608fa0ea3769cc1024cd4e22f8092232488f2238dbd089c36e3b98225314d9ae47098052abc04657541eb3728aee387a1767a181ea398489b0bd8ffe2a1a56236e8f72746a13e7f38e26229829a1a8920a00b8471011c89a01191cd052c14a18e489b01191f904bc2ee264830a06783c204b4853228895e3309e864509f250a3c01a14a412f1849e7e04b889907ac992184819e0c288ca1f28d4e2ab88aa07a8852314427b36ca4bd09de5623ff920504bc27a09d828e6b08d41011c04604b489b32385591f2c9920c2828e353412b04aa01d011e2c23b392161f28fa2238807e2a19d1a2bc8ffe8ad82ca011835e7fe8f7235f88991f2c7ca485c60e475e2be1c18e263888e42887a3e91f2ca8674684369588dba1268ffe1c1a0a110dc7869a3412f10d91ce10d812e7d98ecd10dc12e6138af610d87ca4758e1e80f8dca92983f27a18c96486941a48792165b1521f8359895486c9920c2819e184a1560a382791f2c7ca10dd77e7d984364879a0e065941a48687669a3521b0d58ace62d9882486968d04bc12e473a2c23b3412f04b91fb1f298b23a398691f2c7ca47e523b45485591f2d28643b412f04ba2c210dcaf610d45af1db83ed04bc19650685ae36c8e1e8568e5e8928c965a3812e62545af065941a1f28ffe2b3860e1c1a2be36a8e422ae8e2635fa3ea1038c8e46e85ae7bb9e6222f88ce34f892a05e8192068a4962f68bd681fa4025e8a68e0388a364398afa41c8ef208681b262547cb2bd87860fb860e1c187c9481cdba6828f724819ffd48dc1b6815521f1da9b21486e1b29bb520b2a19d1a84f9201474d20a47452173a396dd483c98204ca705288ca223dc52072299205482ce8e3a499dd47bc99247b52072649f5282388bd480c4728d280169a451fb61a8e8262d4927249807147dd0ca11251d747d8e8247551f76618e7266251ef7d48d4e38c88a616b51df0b6872a86151db7bb8a31475d98a3a399e5474d9823a19985473d8ae3a49869471c9367ab51c325381aa8a09eba82251bf023a62146ecf6639051af761858e7044dd3374a385463d18e3a38e82608518f6058e766045187999a722937986d45cd72e5c58e825c851633a08e8e4d8515f483922e3a09219456e52a5d04dd33a38e765d64d5b3968d5a374515776785866fc508b0179089245cc0e828466f1f887e62458071188c2da43190221f09eb619b4197065870618887d20f391171f0a0361e141971888706065a0aa8af4f1b3518bc23534bf73888d7a38d44372fd98b1065c40e8ff87067d986228cea40e3908b9e455a54208b825e0658d4610d8bc21368f1a8af9e8a2ae9e7a33887e244551571c1862215781767d4515309c9ac235148772ae887679e514b15e9d45447c2c294c9045445c97a24650d700880460b2504779e86993dcca867468f6636b9fcd3d8deb686797853c8c02e00582c93bddeee3804ecf62d8e7a62b4e0762ea08662b4d535df959e0aa94c12e1d83260f8e7260e4b4f36e9f9a1a9489b229a0cd1f5ce7a61546eb35a9f35191cbc6312429b1ef829916bcc0a3d9451339c95b10a6c29a2b1409302499ed0a5c02e0a5a1810aec2ba7239ca50aec2ba73a848672742bb12384a2725427f2269f4501bc2da29487d5007ce0637987b2182860e17f85ba1c297264f396f65c4966a86781aa3cb9f8e3b3972e1da970e007806e910913609f851216b82ba59a970e0b897120d6870a5c882ce5c796f68679eb64168f263c481aa47f920629b958618ea28e5c69e6e5ca45af82182c9144e19e3cb8eee09fa1aa0389eb6416833e56194ba8a09b3a5c6832a5c8427f25389525c68b065c8406f6ef9bc26f186ea19685ad007d7264f396f65c4966a3b3972e1da970e06a920247e8ef6190864695a8d5e00e801e09f91362d38d5214a9bba6f59bb66ea85121458442111806e89b9bb101bcb8601b90453bdd7261b9876a5cb8ecf39b8e7a5ca9e9a5c84eab39e983538fe5065fc8449381cde61db860e17f972e5c98e065c88e6e7a69729381d72639e972d379c7061f14d8739e9709358d74e52f4d0f343975e5d58e7a8b09765343e2c25d842f30bc9e81342caba395892533ace1e3e54c7f29a9b712ffc3c60bba62a8194bbb3a495910d3c9162468c96069834e3944b931918d5e3589fcd1a2c68a0cf82ee0fd4b5729da2952cdc6c65274b2735c86a1287cb7a2cd8a1d2c8e4ee1eb4b1757886fe6164a1b63996aa1c396b9280d5e262f969a9a998391d3d66e4478a021cd874e5ac4a0395c96a5090ca1a7a29eed02ec0ba24282422804a1f2de806a1fc4a1733aa0b5280c16e07741eb877827a0e981e927bcb7212f9e31270c232435498726197ca6038e8a) (ReplayFast.packedGroup 6 0x35f8d7638288e6217a6aa8498bc26c88aee5079292621a116230894e31b89a67349aba0e79e91236c6ae5c8412b0738a862bb8ad22c28ab638789fe84992c60bda5628f29ffe0cc8f9635a8d7635f812a86283460a8a142408902e7ad8f1e6db96b664b97b20d488d9332c6fe6154cc71ab97252c2ce922adc1ce2a1878a3879b229af866627f87767ff83323e58d6a35f812a0d182a21aa4a972ad83ad27fce1e8eb8d7e27f4a8b75c8d0675d49ff3cc8a8636c8e0a101a12927ddb6e7f89f9d1aad6921aa985123fe0263e946ab0d48ad20dd90263e9466b9879831199c6fe61441cf07389f629d878a2a288fe1aa9e9e60086661bf94dd199e1266c8870a90b8d7635f94da32589aa4dc94c2451a18a53a8ada06c832a5398a3e9ca8816407901a3f78f7e1eb85b6199866a27f48ff29d878a23f8a8b0fa8b0923fc6aa38788fe2a286fe6094a8b2a286aa6094a8b0d5a5a11aaca7636c83061dc97e21aaa1a527dc9f60738a963a48a8a9cba6021ca97b12a2c1ce2a28e1e3814a972a296929cba6021ca97ad2a2c78a0fea0f62a28dda60d4a8b0aa8a463a4885e3879b22849870a2a28cca3318a9680583561bf8f163c490ae4008f023f38d6a7c887ae50c9fc61128a7e2f998f27cc894e8794a974b892de3d98e312a2e1263258e1e0aa8a462a2a0160d586fe3c38f1642b900e3c08d6a7c8979a63e943206c9fc69ca8a7e63c4a8b63888ff1ac8a967f941cf2a289f22a281ce23f94f2073cdb20738e923768ee660d4ddb1aca775073c2aa2918db2376933e650934280583561bf8f1642b8f0235a9f2260d83061dca46237f8ac238a83be1a9844a0738bda11c8c268e64ddb36c8dda3b9c3061dca46237f8ac238b83be1a981d296d4ddb3879b221c28ee637698e13b9c2aa29182de1ac9f227f99b5a3c08d6a5eb8fd2173a0021eb4a8b9ae8a8a3878e0652a8e925294e075a48e925ad8ddb0d586fe42b8a9735a8e312a2db221c2a60227dd4f223fce9253d484b62c884a27d884a23f83de376810a1a09fee284898a07a889d23fd8b221283de37688fe54294ca2a28e8e5504a8b1c486fe1d7953a80f9f427d69502506952e1ad85ca06c881624d87ae3f2900e799a68a23e48ff0f7884a2a288fe21289f73a398a923fcdda1d7a03e7d09f5a50688fe64a98de2f2991d23fdf425069f5a387a03e1d7a0fa7998a0e6c69e760e78c96281889662085ca1bf86ca1c487ae3f48f023f2900e204851a63d89f606c88fd2a2c84a0f78dda5ea8a8a3a397fd2a2c75e5fa8ada80f9f427d6979650697da0b78d9a03b88128908a9624da69e3bf81f62a28f121d34ddb39d98b52f2c1b22a5cada297a24224d88163be900e2a5884d212c10a61a48131bf86ca890870e7ea46839d0a4bd0f7d8ae1a0810a0f799862048bca9ba8849350c1b29ca4bcb60196de661835229e8b0224aa2da506a4463cb832a8a5901a66b9236671481304283de20499850f7ce8a0f7474f0d586fe0de43df0428d421a0810a2f28a7a8e583ca0f796c60d496c650697c606a8b02387897e8a5995a793996e0788bea32891fa70e8dca396874e70c4d4339b99891a0c68262b4c531bea0351a0c68262c484b39f99e51a0ce8a1a048134748e8a675468304299866608e6e6628bca1a0951e0ca9e4e661832a6568bea3878ae663a8a5e6438c52506a24203b894e3be8f067ad900681b8b5621296c665b881225688a221c8b0e6b5839a2b14c532639f762c083d2283a4bd2ffcc9609f4bcb04299866608e8665f46830429982661951e4748e6e65f998a80f97c664396c62f282da266995a1a0a4da65b4bcb042951e50683820fa8b0665691c25f14b5729780ee7e14aff83d87720c18dca25f8afe37fa4622b0a75a5e84aaf8f28bfd207c81e338491f963a1ce425434f3dc823f3898e39042caae04283e262a410b450834e7a6a0fa247810a08f491f8b08bc908fd6465928e6e8b0964d042d1420d38b0e2569f4628d9f76506a0fa7a6832a2ab810a8b0823e38198b639b99ae67180ee3268ece06981b2247a23508fde9a3148d41042c34e4509f765068b0e2569f46283a0fa7a6832a0e083523508dda3b98b5664e99c6679810a08f4ee738791fa3b94ddb64790166694d4383e8d4264d4b5747192050d3c706450832a0f983d6831941a0d3991e54b99aa5b590166698b5666b8e6e376501708f810a376e2c266c434f1c1914283183d60f9832a405895a2288b568a58a0a8b08bca0d396da314d20a5b74bcb2f295490d3d41a0b68dda314834e64d8e6e64e434f0d68e1a1d2834d314d41a36599de3149649376d64e37699e1405d1421c1a0c60f59016437892a5a383e6506a1ae486950a551954e54e921f042a4d5486ca7662582da2968ae2205a795405d1420f9941a1c1a0c60f5921a677954a5b799c62538a5a03b81ae40594d5486d1420f9941a1c1a0c60f5a2c22f2920647196da482ce6e5b852076708e6e6724ee758d99c23b9953947ec1ae))) (q (q (ReplayFast.packedGroup 6 0x53c469f95190be97646330eb95120d586fe5558a3a111c44635a8cce3e9444745a91667cb43af0eb8e820eb831b11189220c68d6a42b8356617431b2488dba2918ad238ca0e68138aba0c6a0162728f121fa905e84088bd0c6c2aa2b4973264986c603d831a3bf8f023c48c06418836e43e907605e87ea939943d111c922111983d154cd6a89843af19989be0b086320eb8d6a42b835661443af1e2869e0c18dba0aa8ce62b48e328138aba2b086ea3c58fe643190fa1fa8b820c288ce0fe855215381a271683ae70f9c428368c926bb909a12b9ed28bd46eb38c8e223ff9b6e4b791f51a7c2aa38e8e427128aba35a83fa4319f5240b817a98446331999832111c2aa31742871cb871a5eb418b003878a1118ae629d90de18c82861a7a6f61e098ca1d5818a60d469f0a188fe111467b1e285df9ad83e90a1c00e11186321778a767d8978653d98560a183561bf98361ba90ad0a1d4f64a692a20a14633111800e19e8e7e23fa6f6437978e1e287825a7942a18c81aa2568cda07898a63289c35062cdba0bd83327ff869e1a98d761ef818a18f84e60d148ff7a6878a9ae83e919ec4460038e7e177df6229d85de2488cce53f985e60f8a460d58dba23f45df2488e05111c00e40098ca3a0900262e42871cb8da617786b285882de9dc8efa3bf8f0233a8f9a42f8c062e0a42619e84460a142930bb8af22a183c204382920d7a205400c00e214ce7e3a498c11d5d42236996966159e4a0b88e1a1d5895a25f989e214987d385c2aa53d4e0733394fe317c5de1aca1620b78efe33a8d6a3c487ea0db8b2705ea0de38c49231bf985d1e4c922555437798087920d48ad20dd8f163c08a4642c879a7ef49235b9a72e651485328f9cc11dfc95a81d463f28c8e9a9a142873558a462b78ad226aa13a35b8e1642e8e523c28c5e18f828641044070bb8a868429aea04790d61de81c90a4c2ee2a18dba3dba05e10189ba0a48b25177ca46177400f381885229e9e660038922509985a2148e062b498c6178a6ea5a6900260e82f61df5003214800e2489426381a6ea5a6985a0d58a7a3879e420b8a2960ca98a2400988d248ce069b98853405800e5a6835262f89225098e1e3a498c65e29fc22144923409800e4058e1e1e2969a0d4978a1ca8e926318922967838e3c98c0685d8d6a46687ea0c2502700398bd30dcc36932501700398be5e28e926319016509985a0d58b16214ce1e38c8d6a4098852628502728e8ad224f81b22be9e72416905e05e900e301919a1fa9fae233a2d6623501700398be3a498c638189be04b50070caa2965178932519477f1c5835629e8b028a5892a973838e3c98f2e3c48eee6db877e088500328f91fa3649cc13f7c58e72f4f075a885ce1789401381c00e38194f924cc1b6205893285f4e07381800e2c5a03e3c18f0e7ad969a9cb91de5ed4fbf59f87125ae4f070aa8ad280583760d496b93b9c93248d4e6760da7726524e0700394fa003a5fe9dd9839376c7aa1e69ccd33acad27d28fbe43e4ccb2b483762cdc2aa53e4b0b3998e2e98e4a9f6fe9ea676046e385b9f5d008c35247e400f00380221b84a93337801a89c4023387a12232c8cc226f802201ca5623dc402336c9a0a1e28e1e8488cb23309b2297a8a8692ea6be2a4803200890d60d19aea0f0813d2a4c0723dc47731dc9ce123bc556925855d1b8c00e1b88e1e8488a763fb8d2a43747731ea9cc91b8c00e1b89b221c2a602387a1223308db2682953253c94c253a94e606d892e2a446e30039b221b887721e283f2239913a43b48e726f82c20aa9c462cd87aa59a860671046e300388e61b8a176387a12233080724519b09239ce1e8488cc201c86fa1bf926e6c28e411b8c2aa36c9a0a54c8e1e8488cc23258ad285d8d6a2738fa6408902e2a783564038eba7c898da63888ee635455b1f986e1073c2aa3f0412b7d89695003c9be073812a7d88a8636c8aee1e28e1e6c88e5e23981ee437868a8aa87769afa5627ff833233a8d763d988c231c8c6e0a686a2971885a26e920213984da0d1800e1564ab73449dc5239c1ce04a9b2236c878a3878e5e7d88a862bb88e69bd90de1a2a2aa1dda6be7dca5627ff833233a8d763d988c231b829a1a8a5c614e93ea50581b6689885b2168d71239df629bd93b51a2cd7e38c412b0738aee1e2812a1a28ab623983f66c88b0a1dd4cc77b1a121311c5ca59e48e7332942214e9b2236c878a2398fda41a9abe18e893e0bb8a86622989e9aaa03279a86260e99a45239ca3a508853a6c8877260d870a84988e60bb8a8636c87ae4a798565e18cc60d59fc63fba6aa35a8d7635f988a3e9a18a25282a262789a60d0834606c83a613d9c012adce921a2d8ba04a81ce2bb878a1a283f62ad8b0b958a3ca9624ab74b1868b80f983236c878a3878a863808e0a38e8ab6189854e13da6aa1a2a39e95b4ab70bb8a8636c8e022bb885e8498e0a2f08d7e2e48ab69d488da3119a9e76e885a3449db52adca8636c8e02) (ReplayFast.packedGroup 6 0x60839a9d1929e9be439b9c4a2d21f7a6fa39f92b5060c2260d7818229d878a177a0850d7c226060800e0d798ae29d9e9a4378dba19e968e1e2a6f650685e20e683ae0cc892a39f84468a599c9111c78a95f81ae3b88222038a02a1e5a4e10ebc72a1cc98090e6c33235d8d7e9bd941a7ff8ae68f2a5620bd8dba4378a768498e1e3e588c27dc8f6631b829a1a8a5c62169a2606a977d0d7c18200398ae4b183ad089c182111822629a8d82278a2d27c79d561f7839a36e83320d7439b0e68ace1468e829c489e20a8983e4ad8f421be99f1146c39a9c4851a3a091f1146e2d21f7a7790e6e2d21f78399089c00e089444700382269c484463a08e9263244479c498c239f98b9101c7223d443630ada5550b2c62a938418300381820b283627d88ea50d8c36280f9eea62b83af39f98b50d8deea4379f620eb9b221c2836250694ee60b853a1ac82de1eb8fd23c0851a25f98810ebd41a43783ae39f98ad0ebd9e263f954e64f85e21c386b20b786fe1eb8fd23c0851a25f99b10b2c00e0b28e829e398aa39f98ba0e6d2929de437770485aa77c42cb060800e089a7120b283762b389e20a88e9250a839a6db8f1241790760eb8d8229a9d567c7a2d21f792b6624880241143af79699b90e6e2d21f792ee851994d0ddc2269c498c10d7c6d244742cb8b487de3608af220182ca38c428b2f58a31060c9f2060800e0d783763a0839a2bc828a0bb83c2684831a60c428b0e689e28b487de3608a6a26b8af26ffa532541802e0a28dba39f95523f586d29c7897a21d439b3a086521c98e461e28ea63cc83c2236877a739437700381820d7830e3a943631bf984d0d7ce8262a431b958a3ca430428760d980e10f9751072c91a01c418300389f22bc828606089ae29a8806360a2d29e9880a38c82ca3cc83c20cc81c90b2ce262788d8229a89ae6ffa5320a29e7a7bb8bc637e42879c489f2089c04662a41cb2bc878a1de8a2291d81ca72b92d6497843e48b418301199d9003c2ca0898a7a7998182003817f39f98c5003c18205f818a0b2800e089a2da29e96f251e982267da4463cb832a8a5901a0d799bd089c17e0b281821e2822639f831a227828626295590c6c2260a1818254382ca266953628f817e52b835239f955a2cd86fe26f8fa635a83190a1c17e0908399089c36205fc2ca0eb82860dd9f6206082ca26f832a83186fa101817e4e0950e534953654f835606c8ca69ca90123c48cc905fc2ca7998a360ca898a060817e50e97b664899321728225101e0c60ca898a0fcc8a20ede052153809105fcad205f43770b29f620eb8182003947a60885ca65486fe0a182ca2b4955e29189ca1fa947a262832a66f822679899d1089c0ee0aa881624d884608987ea05e88d10a1c3ae0b29f620ed8286194818239f994a4d393520dd95590edc2ca0ca800e0608f062b4995267d955e51e99be0d586fe0aa8a4627280ee25390ae1fa822635a8b250ebe7160b2417f272817e0c5c7ea0c5439b0d8818247a91e252b96ba9dc837705f871a38683561bfa0163c38fb21bc8c6642b86ee3558f163f990be2b48a462728b822b78d6e84e90ba3688f0a394a6562ec82d63104363060800e654955e9cb96f10a1c1820a18e7e39995590a1c18200399520a1955d0d7cee6674431722588bd0b2c2ca3a0818262f42cb060800e63342879dc990109dc71a1cc96b9062c3520d596b9060c18a7ba83160a181820628e8219983622b489be1e282ca0cc8d6a09d86a90b2c6661e298327928f427ad82a23f282ca0d797210d8ce825a4435f7e797810c5c286060818a0039eea0c5892226f878a5a783520cc8d6a6308a3a3e982770a88f6e09d83f50c6c99238c8aba18480910c5deea630969e0c58a8674683610c5ca3a84f8a2a0e6983e4ad92ba5e3989236b9fb618c892a82e42cb1af8a869b883f66ba42870628182003878a9d282ca0a18e8253c42870b282860d4878a9d287925448a3a1bf84450b2c2861e2a74a9cb82ca3a098510b2c78a9d282c90a1c78a9d283160a1878a9d283f223943171e2a74a52c82cb0c687910a1ce8252942430aa8375060c18a0eb8af226f889a003818a0eb835e0b29f62339878a1de82423a0828619985d623f9de276c854e15185326e49df67489d8a0608c5a0c54243003818a0eb878a1de835e0b28e827d8872e090439b28a920d090df628398d7e84f8c322bc97824a592921728f721819db23768d3e0908cb60e683b6626435f2bc89be22689222a19d1a0d7836311b878a1de972e60f978e28886ad0d7e0e635f8d6a2a19d1a7d882ee61798c24ae92b60d58a3a79e8fa610182a20d8835e0d1a15e9794a23617870e60f48ff23698311d5c60634f472f1cb87263a09799101e13e4ae92b628842cb0b284067d886eb3a0941d0b2c9be1e282c9101c9be1e2942a0b2c3c20bb8a860d0a10a435811e0b2804a0a484051abc6ae1b1c43e75745d717585ca5c046335de98c10ebc18a7ba818a00386323a083ae)) (q (ReplayFast.packedGroup 5 0x20b802a0d942b306aa17909dc18201182267d88a623a79e6609d80468b680460608e7e8a5981a5ba99b67ac99ce0d4a53e329a0d29ca427739f82b5089c2b20898046298818209da2da0eb844751e93c651c94023878dca0d490050ebc2760ac82260bd804629889ae2b981820caa2960eb839b0e698210ebce1e3728e3235c9cb10e6c18267d96f266f99d20d4a4468348ee509dc2b20118226298a2da06082760118e7e60696ea51c81aa2098f2e0caa29640699b604399cd0ade2da51c42b37d88045089d036011410f3298d41011c18262f800e011818261681820c9810e0ac82261118a6e7a88d5e27787de9278af226b839a0608e1e4aaa52e3599e767d788a6846a171043c10e3a0822611182b20bb8af229b8ace0e681820a882b66db8f124179076175a48e45883ad175c10e2b382a26db8f12417907611186e61bf839a060862a5e292ae4aa988e27d8d66175972918ac1821119839175c6068fe410f04385d5151c5ca46344470aca03e15143af66f811726081169b242b30ac82261e2810e0fd8a6e151a4be28ba00e0ac81822c58a010acc1820e6862a0898a6e043839a06082b28f98dca7a185321119e76479932a4498c9643842b30608b16060878a04383f62b382264638e825bc947a7de87b5043c00e01182261aa82ee0f09a12060a4da01c810e4b990c1043c6aa08983c20bb9a12936807204381820899256430410f06082261aa863229b83ae0f082ee0aca4da01c8b1684781820eb82a22b3810e4b389f648a46ab1e286321dd81820e6854640c92aa94b46330038632011462b4b992ea14c862918cc2260bd839a18c903219ecdca90d853118cc1823a098cd18ace8265445df2649edd175c182509411722a8e9e1ff89820ac8115089c226151c1820c9c78a46142270e6800e060884a0c9822615692aa14ccdca79d8cba32c8e1e1a6432780f8227060839a003884a14c822615185d6177862a060878a2c59e3e2b381821eb8fce3f48fda3c48f0241aa06a60e8a522b381820b78326509985a083874d177c1821729425175c1820e6800e2128532089854617585de18ac18253e45df0038182212983a2948c522b381821ac87ae3f6906a2be892a4aa861240ca27a85d45d70e6800e060884a3878e324aa85ba40c899289e45471c2871e4b492ce94b45330609789146c7e21f98925111c7163ef43af0bb83c20d0439b08981823a498c5089d8be060c2267ba81810d7cd820cc41830d7800e) (ReplayFast.packedGroup 3 0x62882e227ea23d0a5c3660118a620ad9eda24a81820caa2960e686fe1e982950e6c17e060878a78f8046298a2960ca836607b82b67b6892a0a5870e3c187ae3f48f0253ea7566234297543994a64882de17882961bd43670119eda060898e50942b7060817e60e429764c81b25ed417f0118182003817e089c3de7f7884905fc2260118a6205f80469ad80461e282770fa9f4505fc17e060a03e633417f0118a620119e66060817d089c04629881827d882768b69e6611180462989e660898e9e09d81827d8a42a2c0a29622c839a29889ae2b98e1e372a3c69298ac62f58296))))) (q (ReplayFast.packedGroup 2 0x3d945d7250a79908ec16e08e4447129a6350f2c57a99d43af427a2790e6ca5e213436729189c90adcbaa285429724d94d5089c5e2311418b39d800d05fce8a0034047050800f05f800e0608226011417f0118a627998046298a2960ca81820ad836682182960f2818a05f8a1a5a6988e) (ReplayFast.packedGroup 0 0x18ae12632c8cba9838072)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,55399466),(3,31490589),(4,472901975265379155712518),(7,25950502952),(8,2356472129819516877329),(15,27691655311),(17,16517119110173),(20,3363796834714441271336),(24,14315832778760),(27,3418389980396057),(28,105667),(29,26995871781),(34,8423452977733775),(36,8494030172819632),(37,62740103),(38,20217631886863),(39,51728549),(44,8670639898856598),(45,17137495516292),(46,16452051345033),(50,13145724755594),(52,32130567823),(65,1108826099450576947240),(66,55673428),(67,11760318273576465),(69,4348978150735688324),(70,8177644760814215),(74,16522913570846),(75,16589889811089),(80,16517133795894),(81,13766483845257),(82,1985002158779802126),(83,25028816324657),(85,63530642),(90,1995748864155709680783),(93,104107),(95,29655581),(96,33451704861),(98,33325597),(101,63275665),(112,3910831196610054),(114,14320815146638),(115,2092913037880343065),(117,26213949583),(118,14539889449663511),(120,27690344591),(121,5174290599591316502),(122,8988604778753169),(126,1966422125421795850),(137,8455115715656721),(138,21243959945),(141,20218437193225),(142,6803526741991049),(143,120508),(144,5849887816217),(145,25682068111),(157,7931352938262672),(158,17556937206942),(159,34288026272),(160,28369841842),(161,4331349471146328103),(162,4439967002313991318),(163,61429381),(164,2300445528026483864209),(165,3664613341934097),(166,17212810826931),(167,12252775786643),(171,33198788775),(172,307526753290352192140305),(173,7642519212072),(174,15965241819177),(175,7895687538492047),(176,55652501),(177,203625),(178,4584325795685151283),(179,1750392832935080982),(186,3500503713500957828),(188,27017947271),(190,25543392915),(191,16937521868454),(192,34273574542),(194,63277201),(197,54564421),(198,1177920686343361721344650),(200,19257708261908),(201,34156429377),(202,115401),(204,33484271257),(207,21515020424),(210,292995180542371919839897617),(211,8777496131617945),(215,33476144793),(216,29046944389),(217,1660320016163944985),(219,19524392069132),(220,9998206727893516),(221,4294051273442876967),(223,32125832847),(225,19657937923086),(226,1749582217047980564),(227,19662099985422),(228,1044117110335662203400),(229,1043558275920834343441),(230,7444210364093853209),(235,4602308381116555426),(236,28360118404),(237,4348943449155276989),(238,13078217174158),(239,13078081645710),(242,2021522502997528079),(247,17074698102813),(248,59081369),(252,8494030174130365),(255,15698295365320),(256,20217631100425),(257,1173050821126929949),(258,8742248280051849),(263,2143214871364120891942),(264,39217811493),(265,39209685029),(266,15762039329961),(269,17487144250526),(273,1035020967602979360265),(274,65399016),(275,10347922430381574),(276,27156105868),(277,10351220965264902),(278,4294052922707957263),(282,24471752326),(283,30917873831),(284,30914203270),(285,11768014854955534),(286,30917873286),(294,17144227410103),(323,1108825958293239254543),(324,15410240183324),(326,62490254),(327,48884406889),(328,7317582353863036967),(329,1840990801406741001),(330,61429386),(332,8988604915871394),(334,32250036785),(337,8953903022629393),(340,54626421),(342,34288797342),(352,10703760611107368),(363,4601566207802683536),(364,1015689508846934176782),(373,1173406660298212387857),(374,8457462781074473),(375,32384555147),(377,10071468406488602),(380,5119507910001701913),(392,1783503710465117927961),(394,17556951130786),(397,3447375862455889934),(398,24202294082065),(399,4439367835573112470),(400,47802002),(401,1173300048544921586585750),(402,2960316451343),(403,1044117110335664832017),(405,7048439057683078),(407,2273370661123453693064),(409,15406064761373),(410,7893828866432551),(411,62496963),(412,10911423485731878),(413,15972895377449),(414,8988604915871382),(416,4602166541291175064),(418,65663717),(419,1206513735508808806535335),(420,1749968417015996942),(421,49901219),(422,8812204305777826),(423,3813746729713249348670),(433,3428580590706515497),(437,26737658318351),(440,2356472175951132316834),(442,15412523467280),(462,4903897667274027537),(467,9998692604721676),(469,32408981673),(471,34288812751),(472,1163753641890538370178698),(476,12942925922876),(479,32002907846),(483,3392488166030070281),(485,64317077),(487,34141696625),(488,31319215759),(493,849633170413145303057),(495,108211),(498,16589894263433),(501,32245596730),(502,1749969175347739153),(507,4475091802676767),(508,22278551144964),(509,40026002959),(510,581386830296207356271087766),(513,65391317),(515,15696547383940),(516,572080823601484560347665),(519,8953285926556359),(520,63275680),(521,19662099986958),(522,31998155911),(529,785430348292074779144),(530,17070924277789),(532,34150081089),(533,14183376981641),(535,8459661816660529),(536,2273154701721233337481),(540,30253354126),(542,2784586084132881),(545,99886),(546,8626020377965593),(547,8988606929140898),(548,2021451102655880713),(551,15489849965712),(555,16592989691593),(560,4602449189337400482),(561,199467),(568,17137095488136),(571,16861550957736),(572,1173118888356141088273),(573,11759150178276366),(574,11759150178274318),(579,52105106532),(580,26678217987172),(581,4349683693610160802),(582,14321487285390),(583,2290928621338243601),(584,17471675595293),(588,1206513731664279250943514),(601,32124522121),(605,115395),(609,17074701303854),(613,17075108172456),(615,1034857392292956229671),(620,62772924),(624,14180006304390),(625,11970670340647492),(627,11970670340647444),(630,13081306021522),(632,65383060),(633,4584399468469739560),(635,20080189772292),(639,8989158286373521),(641,33611420826),(647,7504668953101),(649,20493046666767),(658,34141465646),(668,6561083451716702737),(674,8175715896031270),(676,16868394750117),(677,14521326185614),(678,1018473647945519507741355025),(679,2198555455842092605487),(680,5156593958729039374),(681,7786519121491432474),(683,2300625637311062294169),(685,3753621661748066352),(687,8953353281527854),(702,24202299093072),(703,17553720438431),(704,59093200),(705,59085472),(706,17555460281999),(707,59089056),(708,5267113429023345156),(712,435058354614027574064140),(714,9681784869),(715,34154340069),(723,17143948734118),(725,3027449751650240311825),(730,12674429190720552),(733,8742249091680424),(737,17488091900982),(740,33468016281),(744,199463),(750,8455807209590812),(751,3948154334497293),(753,8213862748890262),(754,2182526808958448145),(763,16519562064489),(765,63810236),(767,34284585071),(768,12674635349135400),(769,213845),(775,4602165305551708322),(781,16588417880721),(783,17211863432862),(787,8989089586313384),(788,130621),(792,31585291913),(798,13766481484425),(799,33484286660),(803,28506688165),(811,1035021001272032513551),(817,4602448914733434018),(819,17475181259285),(822,34154340046),(823,62740106),(830,3322579573783420494376),(834,8989291306385038),(835,8742247067897896),(850,4602165304607462050),(852,28494027797),(854,4476278238667701942),(855,64318643),(856,2217218089986270711817),(865,8948390574709800),(871,9612010123181582),(874,33483494064),(879,13288140005535),(880,33480855193),(884,8953903049638440),(887,2291985805262741009),(888,13218600484383),(889,50691232),(895,34291150495),(899,17487022116011),(901,8454709716466197),(911,17133741615753),(916,13449173917031486),(919,34291182830),(920,34291182782),(922,34290916542),(934,8142874722520726),(935,55939732),(936,1750638641696484369),(937,65383064),(938,16517135385142),(939,27968486544),(940,208749),(941,4087236379032089),(942,221977),(943,7588219999861902358),(945,207625),(946,5857215542374697988),(947,1044225725664017521672),(949,207629),(950,199439),(951,207631),(953,11759356200902175),(954,595841864647958121852769412),(955,217873),(956,221969),(957,4494186326666609826),(960,215833),(964,213789),(966,32407134384),(967,221981),(968,55650951),(973,221983),(975,201509),(982,203559),(984,14547653394972177),(985,8777776389260450),(986,4902736579635454472),(988,8777501501899929),(990,2649091543630323400209),(991,221999),(996,22348890952804),(997,34291176167),(998,211767),(999,215863),(1000,17137095488148),(1001,2092772301059929108),(1002,203577),(1003,204601),(1005,213819),(1006,201533),(1008,2092913037880341012),(1009,188199),(1015,3392699266219396623),(1016,2021204811648344079),(1017,215893),(1018,201541),(1019,34290913496),(1020,187241),(1021,8460291593560743),(1023,123587),(1027,211791),(1030,217935),(1034,8177645703238280),(1036,34288797329),(1037,63292117),(1038,7516303143849202714),(1039,7444245549811274778),(1042,199535),(1043,208745),(1044,215929),(1045,201581),(1051,24472539303),(1054,34288803529),(1057,4087232486191633),(1058,1108825956161721212425),(1059,8282786366043278),(1064,34154317454),(1065,1792762621681473227908),(1066,17143550808752),(1067,4087236378506265),(1068,1659510221278818836),(1069,2182526808017347086),(1071,211839),(1073,23380213643801),(1074,4494186878171710626),(1075,4439367835569164935),(1076,2039046245248676369),(1077,55658133),(1078,196449),(1079,65389264),(1080,3876957338484241),(1081,25954172462),(1082,11407237869474308),(1083,34290918050),(1086,11969020128410137),(1088,9291426235685385),(1090,187175),(1093,13288139743390),(1095,8248979201011861),(1098,16452050296461),(1099,17075377132244),(1101,21245010063),(1103,14319463251088),(1106,1737062235410834150415),(1107,3807240723739467801),(1108,4348800507796854920),(1109,2198555242800705986090),(1110,4584398364663119912),(1111,8952249487279656),(1116,17484862279720),(1121,34156429504),(1123,17488091841070),(1127,2254040225876890908720),(1131,3392698029271178791),(1134,8777019928705186),(1135,31316855437),(1136,2038198724717720081),(1137,4262747667444241),(1139,8847866622212258),(1141,33341670064),(1142,603152198860711980064916630),(1147,2310337087231471723148),(1150,2356472129819516875793),(1157,33349281985),(1159,4476191174835729),(1166,4348800506857330824),(1169,17484854649390),(1257,8953903043328016),(1325,7048439703020041),(1329,5480217818320621581),(1331,6731298269631625),(1376,5920878852594716),(1435,24469078591),(1471,16042559109282),(1498,3948154334497289),(1501,3948292176103945),(1512,17281662946454),(1531,4602096093067516974),(1532,61164169),(1533,65373845),(1623,4331350711309991953),(1637,17488096116928),(1659,16040144767620),(1660,17143552112802),(1667,33483494071),(1668,11016496292491),(1684,33484820633),(1685,32122162831),(1687,1911781414854991887),(1704,4904742159849890318),(1711,47270111824),(1712,62740111),(1734,66972862),(1736,66974398),(1738,65392839),(1740,2994939759442457),(1742,24202295917081),(1750,1533514919464677910),(1752,65904780),(1754,9893138809500692),(1755,9998692604721684),(1828,15966583996457),(1832,3176385745946169873),(1845,50672273),(1862,33483509464),(1877,17143962128088),(1934,19670830431773),(1935,8738942885097529),(1937,8742385858758776),(1938,19662508932637),(1940,17555867402385),(1941,25028950542379),(1943,1587239527471389704),(1944,63282884),(1945,63292120),(1946,54366862),(1948,1750392832666121228),(1949,66972910),(1950,17279518606498),(1953,34290131663),(1954,16455554409626),(1955,32407392944),(1957,16524812852395),(1958,65389216),(1962,2291727826955402562696),(1965,211743),(1967,10351220562611727),(1968,20562184554539),(1969,8989294401258658),(1970,203589),(1971,64317074),(1972,203557),(1974,59091664),(1977,10387094950403112),(1978,65397473),(1979,8777913827689634),(1980,187185),(1981,30914203279),(1983,3736558609911311),(1984,1034984973989260319784),(1985,13655941005725712),(1986,8460704588861608),(1987,2092913033848825864),(1991,125163),(1993,66968766),(1994,61704332),(1997,33484288183),(1998,43514104329),(2000,32405536401),(2001,59093152),(2006,63292105),(2007,8989020060222626),(2008,59063961),(2009,66945719),(2010,16587347280017),(2011,32405536913),(2012,16452047937679),(2013,59064465),(2015,66944183),(2016,96373),(2018,5119331988141257753),(2020,1034983492737714888708),(2021,3176378599120589329),(2022,65398935),(2025,32407380049),(2028,25953391264),(2030,10106235355671569),(2032,128061),(2033,34290919640),(2034,4494256488447059094),(2036,1984368424414622225),(2037,17143552896681),(2038,32125832838),(2039,63292057),(2041,4087235848452633),(2042,4087235841634838),(2043,8494924597116056),(2045,23932512403),(2047,33481125529),(2049,1533514919464677896),(2050,402001789234147294722585),(2054,19662107328025),(2058,14868009003144),(2059,14642206966562318),(2060,8670227180917398),(2061,130748),(2062,8742729321386152),(2063,66940575),(2064,4602308384607536290),(2066,5921439235773062),(2068,54632076),(2070,4169151857939541654),(2072,16524806543015),(2073,13078217176217),(2076,10351428197436934),(2077,31998451398),(2079,6836922120737924),(2080,6238580965450381),(2081,59091616),(2084,6132223478938513493),(2085,11757019067589134),(2086,19257708261896),(2088,15836132243618),(2089,14321487286926),(2091,7568867561991580686),(2092,24822792115300),(2097,32405563580),(2098,17142341011592),(2099,2125490676725617083546),(2100,171807),(2103,65898636),(2105,33484300969),(2106,2784589441151505),(2107,4476207525516120252),(2108,19670831480345),(2109,34273575071),(2110,63292064),(2111,7448935515048132113),(2113,7984500744212),(2114,14864923570824),(2116,33193800328),(2117,4494115958587740834),(2121,66974446),(2124,32800602252),(2125,28493292685),(2127,17144230531737),(2131,16864778488461),(2133,32407380113),(2135,17133872687239),(2138,51452043),(2140,2356308847063371690644),(2141,130804),(2149,33472999081),(2151,19661701529105),(2152,19661701529102),(2153,8989156282301602),(2154,4903897732499644936),(2158,2021454816328571944),(2159,16930540708887),(2160,4902736169602916878),(2161,16587347818665),(2162,12185801661065),(2165,4903897732495973384),(2166,33484292791),(2170,10104245042033676),(2171,10527832438758440),(2172,529930807683352669476392),(2174,738988346639628114956),(2176,17488096116833),(2178,34156437562),(2179,17486997156368),(2180,34156437728),(2181,61196988),(2182,850137609374258180628),(2183,17075377121445),(2184,33341667493),(2185,17487000826398),(2186,17486999253528),(2188,13237654550507049),(2192,9859949053882897),(2193,19662099986969),(2196,24469058071),(2197,34123080220),(2198,33350342356),(2199,10316036593176070),(2201,65904836),(2202,185125),(2204,32927468164),(2207,16592586760335),(2209,1985002155293291025),(2210,65653461),(2212,8742248285567144),(2213,59093199),(2214,13288402138265),(2216,6624298947344396),(2217,5922058382938758),(2220,2217922979065431166094),(2221,55388804),(2222,60132028),(2223,128193),(2224,130753),(2225,16105636714148),(2228,65383108),(2230,59060881),(2232,48884669031),(2234,10351839440555526),(2235,20079519484429),(2236,14321487269511),(2238,20218434833935),(2239,63037151),(2240,29968110729),(2242,20492647683599),(2243,32122162822),(2244,4582423495455047223),(2245,10351839440555529),(2246,13215379258935),(2247,8952246238990364),(2248,3826102565609973824),(2252,7892861297381404),(2253,5480322201190145549),(2254,114364),(2255,31316856454),(2257,24471752329),(2258,30914203273),(2259,3717731396601003535),(2261,24471752335),(2262,32125833383),(2263,8953903055929390),(2264,8953905211826204),(2265,20493045880330),(2268,8953903055929372),(2269,4204719950711295108),(2270,4331880749499502729),(2271,5280754788997532676),(2272,5279627789579062276),(2274,31320527015),(2276,5282448598629926952),(2278,4530145099213014178),(2279,32935873173),(2282,4367733418503521393),(2284,33484804777),(2285,65383107),(2288,99980),(2290,17140997254809),(2298,31456321700),(2300,16587347284640),(2302,16593390493865),(2303,50675857),(2304,8777495992421512),(2307,96411),(2310,34290913433),(2318,6977933679333511),(2320,21244223109),(2321,10067203499766801),(2322,7048441742037636),(2323,1206513730503194565162001),(2324,49373347),(2325,17549419966128),(2326,32397163708),(2330,5921439236297348),(2331,6019629290723229201),(2332,8949357889516089),(2333,7825802244214951),(2334,10877042236038),(2337,1173364702432691474763926),(2340,2051487103507484191878),(2341,32927468173),(2342,7893819194637855),(2344,8459665037886001),(2345,34291178679),(2347,6767926818668601),(2348,6624359466688554),(2349,1206513730503194569358874),(2351,17556534553758),(2353,12527377613369),(2354,16592585187473),(2356,11497396838026),(2358,106129),(2362,17143550795945),(2364,8491549814233224),(2365,16929599859751),(2369,32927468181),(2371,34284600480),(2372,32408952977),(2373,572219426876885858787854),(2374,39220170789),(2375,13693736313703942),(2376,20080727443972),(2377,20080727443977),(2381,17143550792337),(2382,3717730234963623964),(2385,33483513033),(2386,34288009911),(2388,17143548964505),(2391,63282828),(2392,33468270233),(2395,8459669359108236),(2397,8953906156134070),(2398,8947292814213689),(2399,14536653850295825),(2404,1043991538481925733910),(2405,14175577119369),(2406,17487009727040),(2410,17144227934409),(2412,33481150168),(2416,8386818638903308),(2418,17487022085799),(2420,8953348992582160),(2421,65383095),(2423,19662509981198),(2424,2994940296313369),(2426,17556950045337),(2428,14181890072719),(2430,17555458446986),(2431,17066897736249),(2432,2995146723179033),(2433,10351221367918095),(2434,18418971187716),(2437,6489025786398395913),(2440,31316855428),(2443,17488091893800),(2444,30120407641),(2446,61429391),(2448,125121),(2450,25953910929),(2451,8953353300144752),(2454,30098125340),(2455,13766481745545),(2458,31316856463),(2459,5921977156263467),(2462,13353360104070),(2463,16591630664223),(2464,34290913505),(2467,63275710),(2469,33479295647),(2470,17136699139222),(2472,20080727443981),(2474,17144220045977),(2475,1921853942472090087977),(2476,3392558803611570697),(2477,59093137),(2478,65389201),(2479,25819951767),(2481,2182526809497419281),(2483,2143215012239865051183),(2485,17487022105231),(2486,8776879538801800),(2492,8459669345474629),(2494,17139789022361),(2495,6885977045511994415),(2497,8775229331034760),(2500,66974421),(2501,59063953),(2502,59081361),(2505,15406064755241),(2506,11759150042456590),(2509,1108825958292836601350),(2510,1108825958294313782799),(2511,8460634651942958),(2515,1984404021099373064),(2516,34273317031),(2519,1737170469836129591343),(2521,1736990112672211292710),(2522,345333391439504313953297),(2524,2995146326817305),(2525,8977863568800281),(2527,1533514712098814489),(2529,15899748543634),(2530,378519282045204023225361),(2532,9998210889430041),(2535,1172956300338697876497)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27173,get4 s27173 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27173 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fd80f64f242b30aca34e06a81b651142b34ef96c206c96750a9c0ee5d2427706a81ae56b418b06295f61d2962107ad39a06b960d062c7321c59605060c9aa1b983162a9416b05a83b9050c9e261a41178eda6f9039cc9e329989d011c7661a58af22ab401373f859272f400f0118142045800e00486ca0c380e60608e8a3a397824a592925a498ba9df8532212414303981820c941171e28182039804680f9185011c00e3a380e660c800e3a38e8a004804606286fe0c380e6060a77221298ba1c382de29786ca5e098c24a5929285d8d6a81081161eb85ba17283ae264941d045cd9a3f28fd23e6905219f8dee19a8be61d540470038e8e10140131aa800e39d82e6314801201182e611d80e600382a609d82f6045855a19e81e9049dd9677f858a75c404700484420b980e6050847604980460ac8349049c27604980e6045861e60c878a92f8d921dd855a039a49a00383660b89e4a3ca8f9e19f843a4a4888e30884321404477039941d050c0e6003941e11da4a20d2814111dc78a039a49a0038366045877618497229c99db10acd78217398b9004c00e04580e61e281ee0fd84420d480126308e1e3728e8a9298e62325870a0ac88263c98f1230197824a4929661498ba17285b214c8e327a1851698c98aa35a81e26268ad22719bce47e8a1e1d342b306a81ae5fb40130398442630835200380e60d9866604581ee09d966e004979a17282b1004c0e6199834a004885d110c0e65a481170038e7604543636c981f26fe42a73a298b90a1c4563f18ca9045c6aa04542437e0a105045c11680f82e505fdde218d9ce1045c276045800e3a280e663098ba0f0800e3a2817e00380e60d9a75272982861849cc65e0a66e15e857e72e9bc26b09ced05fc126090411709d82e604580e660c41170038e8a03998ba004c0e65e080e61018012172941d004c0e6507800e1ad871e36680e619987ae3f28f9a05f8fd24148fce3018f12403811618183624a392924a598aa98ca1763528ad235a989a1d39b6e37b89c606c82a62f98b6e34f8476004436300386b603986661eb8fd24148e1e366a28a85d8d6a35e929218ca3fa34f98862f98a5637b41170398fce3c4800e1ad871e3668fca3e6817e3f4905230181164a3972219a98aa98ca17619c8ad235a862e1d3a2322718dee2db8011045cfd241480e6003a17635a92924a597220d8a2320459885101c0e661443671ad98310b9c0e6630417f110817d09dc00e3a380e653c4243184819e93c417f0b9867d039c00e3a2800e39d817e06080e609da2da21282420e0878a53f94f61a09fee28481e909dc00e39d800e3a282750b5cb2e0ff427703983520e0878a0b58276387889e14e8dca0d993fe24a895a101a4b6518453b03983821e2889e05f941a0038a4226a8ae20d998363669e4a0b88f2a3af84070ca895a516881651842d70b582763879fc203983821e2889e24a9f7e1c2898a039817e06083de9788ad20d4978661594f606aa4461ed8a7a0bd8f2e0a883463bb9aa10d9e67e039434b00386b610142d7039838259b80e600383821e2889e0d4817e060898a0f79856980832a53d8a7a1e9427703983821e298ca262889d039c18a039412b1729705039c00e04a80e63a29695039e716039412b039817e1e289a27d08b022838a1204a822707aa4bd04ac0e67d0969d039c0e6089827604a800d09ddfde089c2d608983561bf817e060836621242270b58226003817e060884a09d871214e42770b5822605f81822128ce64dca77209d42d7089817e060884a387800e4dd93ba1b28dfe9dd942d089c34a1bf82d605f8182212800e1ca9f7e80f870a08988023a294a91cac17e060884a003872a1c4e772050434b0b5800e3a298550b5c17e060884a0b586fe0d5834a0d9ce1e80f8e3235a90ae527434b0d586fe003a4c61d79f5a05f81822128e1e0038e3235a90ae53094e653a85ca06c893642d94ba262860676d42d70d2875e7d682d6003434b80f96850b5d4de5db98266118bca61240e700380e60b58e8a7d896ed0b5dfde039c17e060884a2b4800e290985e24894fe4ac978e50a8cce95e835680183660d29b5a1c485ca3e980e62e082d60048b211f2c7ca0679239200c6ca802472f225a09505fc00e39d817d09dd6825029f4260d417f0038e8a0ca8a6209da2da05f9e66508417f298800e05f83521cb87a7799a29662298ca6278e1e1e4e6c647e8dca60d472f2989e66615412b3a2812905fc17e09d9f6240d969509dca629ad827640d800e3a2942114ece8a4df42770ca8a621e281ee09d853a40d800e80f8e8a06298c914ec00e07b90361cb8e8a60d9856622853a204472f40d872b05f94f5177c81a21545271228525063c18e17747271878c351c8cbd2356449b36e849907ec15207e43672b483651c6c4a698546f70659e511bcc05a27b46e72b490f91b4c05e43a46bf04296110d8ca6e0d846af25a88ad1aace8e0034183375818118cccba32c8cc201c8b61) (ReplayFast.packedGroup 6 0x77084d620e9b25144e3b225a80727bb442f0819dce05b842e199a036144a3623418d127729dc62f088569b58e0e22b492380d999522bc4da9d747733419dc90d8c3626e2442f80d866610b82066ab9ab605b851239081964e987726e2855e31c88ae353895e3388bd22f59e8e1e5852a6b0a16a00a801a6fe89d207c8a326c99cca0cb813922bc16e31c8e422e7a4522f088ad1dcce422e781963398206773a45205b853e3ff9d8231687727728d4e2d9895e82888ba2f68c86770a75e426a5967b29f3a6c947733908b9e2f0a0a1199c55a05b442f80d8665081c77210b820623fc98a353442f10b8773081884e577442f081877220ba15610b48778c7958920bc8ee390442f390842e360877205b887620b88a91dce452390842e05b862a0818772065a3f2871889a3ff88fe29247739148e4210b816e18a82061dc88da85588ff2488bda32f892623f855d249ce42360882f20b8797156817614f8795248e452390891735fa0a1236d5b256f8e8256a442f80d842d172e2720a388ed10bc66606593a6144842e17085c910bce4205b842e2e7855910bc5121998196081816e10b855e2368bda32f88ff1d5a59614248db3ff885f914a0a110bc66606593a605b855a2368b422f48bd631c8e4238e8ab22aa852a217842e00a8d8e1f087d223983ee04e83a202c48e70ce832e28c48db05b8c720818d4e22cc95e33848af38e9e7a0108529199e3721998e8e3a09665199d65639d9659081e03608185bf151816d081c20605b8bc234a866616f90de009855622b903222a40272f091be988855e00988a922bc19605b855622a877346591a23a091b516fc1968858bc23129f5a1dca03617285be8dc466780d86651dcd5ba56a8e8e56c466730c8206065a21605b8bc222b8556157840e13687727db8e3a199888679e47738dc918e199877122bc16e34a820622b84f214f915122bc2060678565081e036081485f6b0853e1bf420705b8206151cbc226c8cd1081c5468b0a21605b8bc23908206217887623b88ab1058c7246e487745e90fe1708885217cc4a7d693a617285c2144d5ba14495bd172d5968cc9599081e21605b8bc2081841617290fe8284207151816e34aa2162f0855610384da13c87c21f482060e9862f3aba0a1172cd2a15684f214f8211151c16e34a85ca30ca0368858e4221785467b68e3a3888d8d151c5468dc434b0d2862d172c87656085ca16f938916be5ea16b489b36f9ffe0fb455b1568555199c53e08b8755084c66608442071d582064e3487756a958a1709399217d3ae4ec8e764e645db14287c253387d111dd18e8d743ff0ca8cda2cb895a7b683fd04ac12a11d85da170944d04ad3de04a973d216cd163499e19215cb962dd484f3458d22788482f29f9d19204c2b26f1477f2bc8ee91a3ccc201c8cba32c8aee18c9f5e7b189b61a3475715b9bf215a9be515bc56e4524667085820a6e642071999b4a0819ae5131c4c66f1467f109a51a783416f173840e1df9dce7748cee05b867e25d874e58e8e4238e8b9e3878e2679e96623938ca676f875629d9eee1148c1638247570ca962a1a0965e0f8a71a4398756524467f05b877e7739dd23158cee173840e19f8dd646a8e4235f8d7638e84523899e7a11fa1162e99dca2d9810519fc16e1df9dce7748cee597867e594480b4c1935e3a09341200c95e1ebc07282847ab2ed8c5622e853e7709d822de859232190923ac88c614887f61279bfa31e9b250a1cbb60a147a783a95751e5cc8e233477f18d816e577475f36da0a11d5d3aa47195751d3c77e282a29519fce7219f416f1738d3e351895e05b84533908e3a2aea496114458343983a617b416f01c8b96103891503fc16e160405701580fd1ccc0be04d832e1f44683586868259745871619d7a15e9c2d1cade7666540cb05b80c91c7d3e24f98e724f647133139995125c6fe99a80720829b826e39b7a12587aa97c888e45642136b7821201846ff1ad9ade07d9ae51adc1fe0829b751aacabe606469704f81462a190cd1a0ce7619fe03659844cb51a947239c94750adc83a0ad423708d857e7b944c707f9b05130c4c66d384c277a44c713284c66cd45ef455857215b9c2d12cddca12e9dad124c49274744af12b9b121329d3512bc4b212b9b4d160c3a6934414f1609d65000c14e424909a2e89ed2109a52275a800215fa2e9139c8ba1399e1275e842615e8f3e3e185ee17a458715f85866f9467b75a9be610985863cf8f8617a87aa75646737899d3e784866b20e8b29053cb7e053466708581fe70846373458d0278a462f4ea95b61729619187dc2e5dd9c2917bc7aa77c45cf155a2c631d8e3916cc58a113c662113455b31ca3e914ecd1a081857a3f885ee7bca2e1139c0c2139851514ccf927ce451701e82568dd45034238ac63428cd111dc78a16f85d9110d3be59d85d25b244072429e950a9c0ea0a9436794e96210d2c34a56a85e24e3434b17485ce4e6432731da6390c5c7960d142e7)) (q (ReplayFast.packedGroup 6 0x203c5561599b267739d1633981665da8c563379dd11a5ddce3398e3a3ff86665dd9dd1191e03627244ab37c8df62188695124ccee7744487051833a191448311480321209d4e74284aa756448300c84821249d15120c4861209dad015c0aa015477f8ea9225177c082068452b36ca41a2cd41a389c8e4100cc452390877e17781a200c8562105860a38ea3c2389a0de14a801a206a2ba2a98d0e3609eee203886621a8e09206c86e99747fb75d8d1275b477f00c8545177c60e068c452068448f177800e5cf43ab08188da9cf800e5f58e7a5f2426f73c8d1273e41a300c83aa123826e80d81a1177d58a2ee958d09bce3a2ae826e232448f0ea8625021ce3a2ae88ca233886e021848a04f43ab0ea852e80d917200c854634d848d151db6238e45176e09b160839d6d11dd4525158e7251243ab00c82eb11485610adc08289c403314d819e00c40bf663800e5944033151807a0ba854a02fa40e00c816231ea59691a822a8c08e3a206a2c2255a0762a0a29a0ea8ab2389877e2f18cd100cc2ea02f8032343801e1ee9b2211d40330baa2c215182ea15280be17787fa27c978612390a22bb82b600c85151fece4235f82ea02f90a2151854a1df881e08182b649187f9207e37a2b747fb081924e0ad45df17789f21aa8a422cb8b7612345df1df8b7288586aa2dd8205151c0be15282ea177a2c22a98d0e15197262afa6d628b45470ba8e4202f854a8b08aa63438d7e35d87fa1518abd1fed2224898a1e8e68e39177e2c22a9801e1ee847727c970a5c18e7a5c042eb02f86250adce4237c8d7e01e8e3a8288ab22aa8c121a541a321d800e5cf973a39e974502fc5361528612183a03602f82b634c8d2e3908d7e06481a238e87fa3ff8aba3898a7e11d85de0baa0a2123915d11dca7e9b6902a20742b702f8d2e12389c9031e0a238ea2ba89940bf183861211d8b8a34da33a2608e4235f8d82339a14e0ad807a04f81463ff8e3a00c80be0318a862ac8e264764b8b11d8d3a30b87f911de03611d482b79da21680e447726684751fece3a3908d822aea14e22f40d703587f9122c82a269426f09b826a1224b732bb840a2a94a432908b252dbcbda02584712cdce0a29f81452cacb2a2a24b272c99e2233b9e25290ca2a1028a412cae6ce3419d9a1639c292c9ccf63419e292c8cbda695a35a11c876a37280da3988aba31aa2b12c5c25201ea4492bbcaee3449d3a75d848677b4aef9ab9de52afc01e1ee85fe2af8e6a36197012b7cbc23368cd22cb8c6e8299f09287c5fe0078a1e5c14abf22b8a422af448b72a9b061229c992afc7ba007477f1ee848e00747631df87612abd33e4c08e824d64aa72a9a7667564aa72a9848a9ac9d1d2a9db121219b35290ca4233b9d3a75d848a6d44a4375e9d3e1229b5528bca2e7868d067854a2f3448d1e7884a2b28a9e1e33b9e1928accfe3449e290bacb4a2f497a202f82ea04d4a23228a2f1287c7ba22b49f76caa705237db1e1629b41123c8de1239dea1219d35270de2a75d85a6780496b37aa7390b9d4b60b9936d147d09242688c67b484461479d1276584be109451f14786f274f87f66f6451f78987f6709444725a9b55107c0ce27042b710782b61119e0e78497766d1444710784262e28f4e3ac851e27d9e2220e844527dc8567959d9d27cc9f627c4a1b46b9d5907ede2274d81fa6e74a172d98b7274e4a030029a2a1639a6927edae61639b1d27dc9f66f9858a6fc49f7168859675149f37079d661639d8d27bdd12742858e6f6448f12388dd147db526d5851e6d342b774e9d3e74d9b120ad9d2d274c9d274d9b121339d1d274c9d212d84ba6d349df5be970a3a09701274ddea12f9b35128caaa2aca1ca8d1a34a030813e0bd887e816448f128848e74749cb3749159116c45a6e0499b081801322b8246004497f25f899926ddb7a1299c9926cc9b626c848e74f85a674a49b778985a677f49b326c85a674f84a66e949b374a84a66e549a32ea8979266c45a16f88fe129cbae2dc8bfa89aa2ed107c4a6107497f16f848e23fde2616a9c25129c8fe12384a66c4444778a9e2274e9d9a6d49d762dc844525ecb7212fa3921bc496b6c787f66b949276c79b561679ae523fdd366d3848a75c40130049ca922bc8fe22b9d7a1629d9d23fdd8e781859275948df75c9d0a12e9d5922bc5a61669d45215cc56320851e2df9d3516fdd3e16a9bd9116dba616a9b75070c7a22f3a34a70a9b5202988de08081c10ffdd6e6c582026f942070819d7a751859e6f94207081845a1649c2d081dd9e16a9bf105bc16e0818e3a16f8e1e0ff4667388a2168e645bf08188fe05b82067d68e3a2ae8d2a7b6809110bc4b61219b268d29d4d081e03610b820677385be7728d0657745bf16f842f215816e10b8452156442f10b8e423608ce63758206773816e30c855a7728d4e199855e31c892622c485710b816e32e8cb29148cc201c91b9199c47e2d9853e7609e5642682c63008bfa20c8bae8539d4e) (ReplayFast.packedGroup 6 0x13b860617f8536766817270a81c7169858a780824673e417374e847e19240fb0969cf9002c00213d84ee11f860617f860203e8d1233b800a158817202a801a071820674f820677c860217f847e9498f463eb9cfe09183fa2c29e060c399961e6866237586d9081cbc210141c713b85626b08a29006c56233b800211f81c608183fa0fd830e0e0801a74f9bda6df8bc27a5815207c910223581bf06f8eda3b0401b0bb830e1058cee000847e016a5262068f4a3b1810220c89a60ea8bc2383890600643ab97081f270b420716f9c9a9498f4a3b5805a6f1a60a6de41c7344847e1c79d32206826e0c383f905cda026819b126b79b4a6d5a6a22f08e0e7a589023ce84062358eda6b980ae0549b060fd83820718cde16881726d08e562b1400b03e8cee344800218085fe18184f613b847e14d800a08180aa0ea803e74f9df29499cfe3ce82462e888ae1139e0500fc6022f0803d0eac0aa34484ee11f9d927799d329498f3a2e8826e09185b277e42076c49b4a6d588ba2429b4601dc076269400b344800211f845a02a82062f087aa22e83aa0fe83f60bb83be0029a5a74b9bda744805e1b58ec2121400b02a805a9498f3a3d28ec61219a2a1b580090efe40e0ef481b016a38294943ab11f9cbe6f183aa726480f4fc800e4e347ab7649c2274c83ab1b58f3a949420708183aa8498985116db126b99b1e6d286d622e8f3a1099b4503ec00218085fe18184f613b80fa158845a6b0877f13b85fe158841619982462c2999620287733058c26828466711f9cfe6de9c9a3158bbd187e6a23d38eb22df8c91116c40a1588416169800211f86661c7845a2f08e0e7a5890616f83fa0fd82ee006e43a337801a010852642945bf6de81f26f1445b16f845a07c861d1c7c71e6e681f2708471f08382026dd46671699ae616a85a26d59b422f08e0e149ce5638e40fb00085fe181853603e8526199403f2428072269803e30aa0a1149c1a614d860617f85a618084ee16e847e1c782460fd817e1d59d127638b7e94986623d385263aca2e11d5c58a316976a74a417f92c858a05f471f11f86b77269cbe3169769199c5a613d85df23785030919b0503ec00218185fe18085361208bc216984f613b847e27b89f228080fa27e80aa016a5263d28ec617784878bf83fa0fd830e0e7810220c89a6240890614040fb2df85fe16984f613b847e121805a9498f4a3d38ec63ac80fa708858e76440fb02a85fe169860211f85de0fe830e03e81020808a723169bf1177cfde6f145a756d800e5f344876c49ae66c78b7e31686d62444483266a73d102d3aa003944d018c1fe697403333c8235000c032120848600086465c94003000848612080321994003121800212080321028646018440b10285a614ac85a2ad9dcd121c00200c86b635387561c786b6121800214a80321ad848600085de34f8d4e1558c7236a895e0518ce236d9a511d5c0321ad8d3e1218482914816e003921245c8cb232e91b91ccc7569d746b712180321ad471f0999f691adcc0a125448700c848634f800239082b615646977739d4e7729dae6fe9d8214ecb6625a448714e800200c8d46220882a0008032351888212089ca5fca216065856601e8e3a1cca33a2ac84861f44647213877277344531d59cbe1a59d8d000c0320008e4211486451a5e27e97c464700c855a000463737a8979114ca9220b4003000848200c8d3e1914063120a036279400312080320189d767538d1600086661694003114803212080020188d2a75b816e0039b1675d9d4e34582160098635114c03212080626c59d4e0008d2a75b821611446377539d762079d09114cbc234aa4522069106031400301880321208d461149d7a75d9d4e1599d0a22e8001018c48200c806218d86671918bc29148e4235d8d7e20b8c721df88a9191c4925c9463700c806218d802615646371148032351899200c84820188646914816e003866618d46476c99d16914869518dcc1a30292128284063120803201885a61248bc28a4449318d849277345a731389e5018c062120881915fde762724063018853b2f08032125e452219406301885a62038b961208032914816e0038d4614e84961f087d215f895e97c457f1ad85864f2449748489ca4f4882a307849514ed1be2034063169880e339848200c816e0039b526cd857e34a806246f82124f4871e14e87c21f48cc297c9ae515fdb526d5857e2ed8c5617a899e3e08652198904a6d08caa3918a49169c5a600c880e1918d2a46f9152157464700ca511169c0326c9880e12085a634a91be15145a776b80aa7738ce67748d4631585a676f86461f487aa6e2895e97c9bfa07c85aa1c78e460a147ab33989821ea486788588633ffa0a1169cc5639385a60a1481b0658645199c7d21f0a45205b800e199480f00c848220386461f0881a1f4481f0169f91206c0321208646914816e0038196199e2163398e3a3ffa0a247386662e9a5f216185ea3e28f5a115a60602a9ae5))) (q (q (ReplayFast.packedGroup 6 0x8ea8b5a46e41c70678172046800a05b800e00081c6124864614a8c3a2698aea241890a13e808e07780120fe83f62a182ee07e83b228c41fb37c8e41077d44a80da5d1071c17205e811a002816e000840a14280be2b3800e30e996218e905e3c4837a0d5991105cc922046c11a0498992151414b05c9e29046c00a04985661578ce6914816e000847e05f8d4e34f892a31c811a02e814a8398d6a2e7895e01c9eee382a13e29a83fa73281f207181f66f141c7003944a4de941a0aaa105052cd3e1578d4e02e8c96339816e003898225781c607781f207d9c267048dea6649966052997507cdb9e6e89b768a88b6614341df512945239ca03651541c77739dae7729bfa2d98dea02b94529cd81b265d411b002817e04641bf003941105fc00200281263088c0e91488021514127067812505ce1ba1154127339800a05b800e000847e019811214f8126001809b89fa595001c7321a585ea3e28f823d688c602686d670a9c268d98bae0018455026dd960269bf1049cd4e339816e003807622e812605c857615a845105cc0aa17a8f8a3e18f5a4158402115a2e278841277739d827729dc22d98c5a14c4123002811b1428001044c00a13f8001041c6e239740776c99b526c7856a17a8f8a3e08f863d688c6415a366001a2e211540670008c0e0028495006c00200284f9004c4c6732400b00085fe000860200280122a281be75c8e427569caa37a83fa05f9a5236c8db62028aae2454013000860200085fe00481be00280020068b266b08b2614b853611f80760199e226e89c2a74e8a1602b85a28bb9e023ce8ba281c86521498779019c52e14d847e3419c266e79d36054a6a20198f4a3b5810606140772c9888626188aa2e980767889ba270a9d3a28580ae897a2ed01dcd067099b9e74d80ae897a6a1006c01206f800a000847e006852e01d9e226e89d3a129a036993407700481be01d852e169801a002800211f811205c82466b08b0a99389b1044c52e11f9b9e1879d3501dc01a06f8012002800214b811a10285a614b8106105847e04981720fe83f60cb811204880764298042337407701d852666540776948db601d417f1a0800e666417326d8dea738412725f8dea0dd411b1418001041c47e6b19aca7099b9e23f81fa73d81f21689e160fe83f66d39dfe04c82ee0ce89a62418a322f480773968e0d006c536004c1be002801a0048a2e05f8b25004c00217f801a06f817206f840a006800201d856213a800a11f85a600481262eb85de0418246046817f80da6d5046c11a1629b860839d91046ddfa0839b95041cb667389cbe37a8c5a041401b00085fe000807615884ea002811a2ca801a6e89c2a05f9b51006c56213a8d060069c266e7817f07c880d046c00201d856213a81be102811a6e89c2a07c9b51046c1be102800201d856213a800a11f801a169a6ce2868bae2d98dea2fe9082415811a7959bf1046c1f21639b8501dc00217f820615281be002800211f811a74e817228b8b2622e890a01d9e0d05cc1c6766411b000800a06f820605c8162069817a16e8d0610285a602f817e24a88ba0878eee4199abe004890a26981de0468a7e29983de1a0417f34185a61528a1611f817e0ea86b609187567449d92949a26a1c6417f34185a606985ba11f822a3418bae05f8dea0ffcbfa420905632443ab17785a505cc54a11f9d3605c8a2e2c988ba24280767824173169812705c8125081c1be00280020819c2a17f847e7669e222eb9ebe3d58fea0ea84ea6d49f3a78388ba28b9e1a08084090eac47e7669e222eb9ebe3d58f3e1639d3a1698a2e22e8426783420700085fe1528205006db4e3418019081c1be002800211f82063418bae2d985a627b8a1a37a8bfa4208f3e108420711f9d96709864a74d41bf181800105cc24673d415f1409b4100fc5aa9cd401b6d39b1e6b9853a6cd400b0008602002800213d815e006860600f853605c82061fe8516102417300f815e000800a006860614d9d7605c877d00fc002002815e006860613b9d0a13d9b1675d847e7518c5a06f803e1fe976906fc0020029d760578606120817333b9d79057c5fe000401b00084f60029b166f980a675d84ee057817214d9b8200681f21024173000800a057841634d8d2e303866e031415f13d9b166f980a613b9d0a0169a6a75d847e751a52205786063ce8f4a2318ec61fda36675e89f22f081be05c87f906fdb166f980a669a840a0ff81731219ca9002c00213d84ee0029b5205c85626e8860617f860206f9ac2000800a13d9b5213b81721589ba218185fe18081be1059cfa09189c2221877226141bf10580aa11f9c2a07c83aa2f09e962359cfa07c81520fe83f60c3838206f91010eac40a70a851a78a85aa26183aa3058c2633143ab4fe8e7a501417300084f60029b5202a84ee74e805a77b847e18185fe1808536766817270a83aa1139e1a22e803e2c49e2a3ce8bb6164a51d113dcfa0919e021e6858a4fc89525f243ab0028002) (ReplayFast.packedGroup 6 0x87b8a2500fc00675d800a7538d16000847e13c8556742823a0f79be622e8d2a19e84e500cc00a0019d4e05b800e000803200f855e1599b8224884f275c8d4e34f9d5a02e8dea6f981f6264945100fc92205e8032038800675d800a7538d1605b800e000847e0199d723538b6624a8256044853e7569d4637a8c5a514999272a83fa04c996618e90723bc821a15b9f0100cc00a0008032142403b17e8f86415805d00cc066248400700280060468032052803900cc00a001855e00c9ac2000800a914803a00f811a1f4850a00c824a3098c1619ba0a100cc03e000811a002850a305a4021f0803a07b8006157816e11f8042124803201540433058cde01088a900cc00e00c405709c870a07b855e6ac9aaa7739b2676b9b8a6fe805677489627a5405705480aa16aa2fa3158f5e32b82863b18ede23a8e4a015910206e8a5a0c481e6891403f00e800a001811a00f814b1f4813b099854500fc00a000803e14240af0c98e3900fc00a046800600e87d200f824a151405f3228b1a324403f00f800a001800200e855e09c813a12480020028006157803a00f827204e81ee05b800e11f805e00cc58617d8f8a3d6803202b83ca052405f7739b266fe805e774413b2f09eaa25b9e95017c0aa11f85aa315828639186a900fc11a065803900cdc2a6b9803270b403b0028006159855e046800200f87d21f0803a3398492191852a2f08c7213c8406334801a1da876e0fb8b920178d1677b9c2a777857a19693ed017ddae76a865a502403b046800a000803e1f48006159855e914847e017808213c823a226844a00e8b9e07c813a60d816207d9c121968d5e7024163000800a914811a001855e00f805e159808213c87c208e803a1128b9e04e87d2448816203283ee1d79a51032d0e60328585058c002002a4520468006157803e017856602084f21f0823a00e844a2e7813a44887d28ec813236d83ee22a8586439413b1f487c216b8d4e34f8c7214480ca0fb833a74688b1032c3c60258139017c11a002800200f87c21f48006914a4021428c16309805e0e981d6828405f914801a448a0a100fc00a0018566157a45200f84921918bc231c8b968ea8b5a828403f0028006157811a00f823a058403f05f805e0028006000847e108803a03281f100ec47e7739dae7729bfa00e8dea2d980ae00f9dd105fc05e0028d4e001855e34f8566046816202087d22578072260a4523908e3a1e58d8a79e8cde2ac8aaa2f58bd200a88e604e403b157847e7739dae7729bfa2eb8dea2d980ae2fe907e2e8a072194865a76a8cde00e8641058c05e04840cb07d9c2670a9c122eb8dea2d983fd017c00a0018566157811a00084f21f487c205f8422006a5f203283a60fba44201782122559eaa034cb3e98e405f2ba85661f48b9613c9aae6c99b8a0839dc6255a48629b8336042a0ee67b919d006c6fe0d84007046800a00087d2017824e00684f2001807705885d9001c00a000805e00684f2191853e05b800e11f8005006c00a00680631568491006c00a000801a13f8c26305a452113805e046800a000801a1f4824e155823a1f08dd605b800e11f806201d808b156858501dd0e617a83ee3e2830e7b48faa19f86de747406311f9d166fe9dc21098f3a2e8a2fa1569dd1017c11a002800200687d205b800e11fa40213e850a30e805e124852a22e825e269853e242873207f9dce7609bfa7708c5a1b58b7a243405f067801a000811a002850a30584fa2e5808e90087c21f4816e003a45211f853e064807601883a60fb83b21138c3a11f805e269808a2428229017c3a60fb8a8630e847e01780d291ea2fe3ab91361d8a15e37c8c7e84d40631cc80627739d820dd9bf9018c0aa17a8f8a3e18f5a41584562c7a2e2018401b046800a05b800e000847e00681c619181121f4824e14f8401071c01a049c00a00084f2173401b0678019018dd9a0189c29006c00a000850a049800a91480020068b9614f81c608181de1244207000847e002816e003811a049801a1f487c214f81c622e8b969148076022823608181df2f09eaa25587ad022ddce76081de0dd808a6fe41ff3459d9a6d49c2a07f86d67c141c7002852a000801a049816e003847e01d81c62f09eaa88887fe8998e39113c7de82841c714a81c608d9e1e085842380d84c9071ddce7609dd23168bb616485223ac8c89017c0aa071858208d83ee78a9e12787830e01786d220d8ec9100c19217680050f7c55a35143ab002800201985090ddcc5a1b59efe424a2e108ac236081de2a7849d9e2de856a3169f01077ddce7709d827748b7a31685928c5910a32141c77739dc67709d822de86d23168f9105cd8be1b094f1046c00a05b8002046817215981c613c864607e41c70468172248800a157a45200081c6124864631c8bc230981dd071c11a248800a05ba452000850a00393061dc4173002a45200081720718206124864613c8c16309855631ca3aa2d688a9081c00a05b811a07ec00e61c41df)) (q (ReplayFast.packedGroup 6 0xc9e2234e8baa0229b5201480c28d28c622f88bde00f402b00080062db802a015c0322c98056182848e001853614b89d209a8545015c002001805a2c98006189807614d852e02189d1010cbce8a4402b00080062db80420148006019a5fa00a8055019c0e2001860e00c852e2749171016c0d27bd4043001853600c8ce6000852e016a34a010405b184800600c805234e80022cf8be22f78466016803f0a3813e04d887e00f405b001853600c8ce614b80436b79b126d5805a0108f4d016c00600c852e274a6a1014c00241b8007000800615884d20ba403f0bd80b9001c00603e8006000854a74e803e11f84e213785fe7889dee6d486f237a805a3d28f4e3b1904e014806644a9c2a026883a22e9e0d026c0a6040830e0fe9cf9019de2228b9e1a20f8c01014de2278a8b26268403f001854a74e9d9a000806601489666d4862600f80be78888ba12f866a78340530019d9a019854a74e80327888b26026805201d40671529d3a000806634b8bda2598d326959e2211c9b527869c2a02886f201684be20f82028df40671838ce61529d3a6b39ad20009e2a0199e2234e8baa0229b528728b168d2a3460bd887e3a6408b12f897a37589ca15f8dca9d4406734d81c2786405312e9ded001c002014860e0228006185826202f400715280020228966001805218385fe695a35a02f88ba0198d067659b4e70989d20078d0e1ee9ffe8329dfe16582e5019c00217fa35a25980662748d0e7ffa0ca35840bf2f684722c88a22336408b152800201485fe022a1ca2c5a34a8d18a820bd8be22f780bb5e88e39022c052001860e2c989d201dc5fe5c940530018002014896601d808a18980c611f84d2033912a0dfa47a28b80be10280ba1ad83fa02aa03e665408b098825a28b8602123854a0229b05031c07600080522598bda001862611f84d203180ca3419ac674d9d966d39c26016a52631680a63ce8f4a2318ec68c29dfe1219cf5032c0022f6841280d880a2cba0a1031c0022f6841228b80be10280ba03180ca0fd830211e80362888cd6044cb3282840cb6f1820273c40c73348cda6658c6e6ca891902edb1e6c49b4e6d29b363168b7e37a894a3218ff23004077181805234c80022f6841211c803603140672599b1e6c48c5a2df8c864269ed2274a519014c0060008b26014809a13484de01982329cf807602e9cf673f9c9a7388baa18d40bb03383fa09180aa7c9999502adffe370847901ddb1e01d9b55019c006014809a1808006014800202684de134847e2c9840a9cf892602a88ba019867102ac06670b8202787409b0268252189409b2c9848e1898232096a73e1528926022c78e73d4053181800634e8002014895e1074077166815d014c00634e8262000854a014807a1288e39014cd3a2c9a0360144057000846a11c8dce79d405301488ba26080560199e267679e122d98c5a1478c85019cc5601d859e70980666f640777449d96019c4be5da405720389de23680f200397bd014c4466d58f76010ceb22154007000800600c803f13887a234ba35a7d98b2e3369e6a7c2403b14696fd001c0021388bce8d2800213880063398626098825a09b400700084e2001803a00c8d2e123403b00c854a00084e234b86260969c9a12d9ce100cc0021e8851a2f384125bf400b0008bce1048865001c002138800634b86260969b05001c54a6c48b7e6c780021e89ec21114003000847e002816e003800675d9d4e3458032375803e00e9d7214280421579b8208e9be6014a335010c4fe14287d27538d1611f804100ec03e002803200087c21c287d20019d767538d1605b800e11f8c3230e803a05e805613c9b1601981a608b83a614f9d4631680760859d6e22e89a675a890a2dea1f275e407751a93c22b3835287a8825019c47e0264057000800a001803e00e803230e87c21f49d5a3759d767538d1605b800e11f855613e807a08e824e02280ca17a83ee3e2830e3ea86dd00fc032375800675d800a7538d1605b800e000847e015855e6e0803e75c8052531a33617e9d6e6f9820a6c59caa02e82be0539d79014cb6601440570019d760029d4e345816e07e806600f800675d800a7538d1605b800e000847e35382560158111019c12200fc002002816e00c8c320019d767538d1600393063098c1621740330019d760029d4e345816e003800211f803200f855e6e0803a75c8b660199d5a08e8dea6f9a336014cf8a3e182c64158051019c006000800a00f850a00edd767539b821598d1605b800e11f84f26c5820a00e403f00c800675d800a7538d1605b800e000847e00f806602a87d2010c24e14f807601040ab0448067049803f0019b1600f803275d800a7538d1605b800e000847e13e87d21f0806608b809b14f8041019dd767538d1614f9d460108c5a0e984220859d6e22e9d6a2de8c863ac8f8e17a85727dc9d7900fc0320019d760029d4e345816e003800211f83aa00f8d4e09584fe015c53e02680437539d466f98732) (ReplayFast.packedGroup 6 0x53840bb0038e6e54a405700e800e504803a015800e61d405700e800e026805680f80ba07e9866253800e2d5900a3ae8ef2890873a5e440bb00e80af003832a618405700e805602ac00e39b9879015c09a07e803b026832a00e960e58294864e6961e586805624d8b5603b8e6e40296223aea03e82695e900ec09a031803a026832a02f889e24a83ea02a962e005963e55e80ee1788e7e9d38bfe59940ab1b280aa3a287a658e40ab3a2962900ec09a031809a02f80ba7b6892a026832a02b803a005963e17880aa80f95f256e86b20b7a78902ac09a02a403b0ca9eda02b892a1b2803a80f8e8a58e98360b7834a9e285a502ec09a031809a02f809a1be80ca033801658085e202e966680f95f2034c6b20b7870e9da40cf03b803a80f8e8a58e964660d8ada20589aa0e68efa82640cb0ca80ad031d496030ce8a52440bf4ea8e8a4eb40bb39f801500ece8a00e40af58a8e8a58b40ab0058e7e59940a739d8e8a598409b0ca9e662628a620fc898a7998a620ca86fa026802a57294e20aa80a640b8f1e9e4836e0d5817a641990a23487ea50d881603b893621140a71b990c61fa8551028cd96377409b026800e578409b003a0fa262913e7998a0e0ca809a4da948a523893639d949a80f9b1a0e9947e97f81b2706409b00393921b2800e83e898a44f9e66283832a0269b1a0e995ce5749e66298898a24d82c27069c6e06c8d51026ce7600395e5025d452659997621e96cd015d60a521939a587960e586805655a408f0d99619022ca460aa831d021c9423da408350d800e4e5407b4ef800e4e140775af800e55b4067510800e4e7406392b9e3d016c35220983861c2a1bd00dc6fa2b48035015cbea0a540530d6a79d013c04e8c498ed013cde28c696a500dc0367e24043250a57d00ec00e39d966100dcf163c78fe6060402b21286bd009c02603a80f254d402751780f64e0401b8d28bde030a33e02a8b35005d99a003965d004cf663bd400b1f887e60724007001a5d25128e7e51b40079749469000c002001800a004805a0058492191852a1368b967c2896e46fa062157401780d805a0068012002800605b8002009802a972801611f84da11287d20f68dd6360810a0b08e1671d9c7a71a9c7e3158b662eaa0b233e401700297260168006005800100ac026016801a00481ee002800605b8002157802a11f84da135844a1f483da08b825e27d8d8204282c23238e160149c6671e9af22249bad00ac05a001803e1574027016801a004800a00180021048e422e78026972802a1f487c20f3878611780ae38e851a79e402b0028e4201689e692580020028042006801200187d204e8029009c05a0028e422e7801a0048006000841215787d208b86aa42880662f6a0a1006c00a001800200684921918036136802500dc006018801b002800607e816d004e0360018012159855e002816e000a5ca12481fa00d84d61f487c203f801a5084037001800a0008012157a5ca124972615980170688016020a33e00a40130018002104801200e8bda013807614f80561f0876a00d9fd9015c00a00180120008076136864605b800e3908b9e4c1803a2f6805501dc08600e404f000803a2f6800a1048b2e3348b52828403b0138006124800a000805a14f87d21f0803a5e1806717b8a9d016c006173404f001816e002849207e401300080122f6800611c80162db81a215540270098711004c01200fc08e068403b03383a691e402b1309dca76b84ce6c940130018002155801200e804e001849200280021f4803e5c9889a8d18029013e54a41b403f1aa89e613285c212c9d1500ec0021048bce99a803900ac4ae7459b2612f9dc9004c00a001849205b800e4c1973e1558166000841200489d27248676030807a812832e8a983f6013833a26e9ff692482ae7ff8729004c006124800a05b800e5cf80022f3812a745842e76b400b0028196000802a2f68412022801210c886100dc03610aa0a1004c0060048d4e000802a2f68472257803611b800a104a45600f401302280021368b9600a8d2a2f6800a00184121f0a35a1d9862d002c0060028d4e2648011014db266fe9dae7709dca37a9089004c02a0148cc200180022f6816e00380126b0805a0c0809611e401300a8052330807201980060028d4e0008bda05b800e104855615784d644a805a10a898222d9ec6223868e281839e00481bd014c052001800a8554053001800200a80766b080662f6816e003808a135853e006911a014408b00a8087001855901dc002001802a1558bda1048e422e78861019c006000802a2db882d016c3f6204405322a847500fc112338402b001800a34f4007000800600a803e2f6a036383402b00a86020144057104a0a1014c02a17f800200a84e22c9800614b8536014866673e405300f800200a84e239083fa80d999636080aa3c8a15d00fc60600ac0020018b6e00a40332f3a33e03680d500ac05600080062db8612183802a78a8ce6000800614b9d3a)))) (q (q (q (ReplayFast.packedGroup 6 0x86a8f2e038901a0d188f60a88a8e1ed405701380220108016003802a29ea2962c0892a7999f620f8a2da0ca807609e91ca36c807229e83320bda1a60ac844259d870a328a72a4078ef23df822216d80e210e865d013c022005800e00e802a7d883e20ca991665996ce06b80be5f44023010801600e802a29ea2967999f620f8832a387800e66696ca658997236c8021010c016003802a0f8a2da5048016003802a29ea2960f898660ca802a0f89f6229e9e668a5803a00580420038056021835206b808e016804e0e38f2e406a72a3269879016c00e0cc8dba61e82f606b835232685d69ca89ea4078ece3cd80e20c58059023d96a4879905021c02a0f89f62005800e5a2405764599a248796cd010c00e66796ca65899720d485a6043a0d2179401700e802a29ea2960f8a2da0ca80960108016587939a582960e36c95f60d6805338791f9005c042025803a00a8a7a8a59e660f8a2da0ca80164e7840a4e893ae4e58db20d68e1e0314017010809600e802a29ea29601c8b0224a9e667d883e20ca801658f95fa58e96260d687161788e1e6c8868a09d95ae1dd8e3287e9ffe05e8be63e583920388011005c042025803a00a8a7a8a580722c0892a7d883e20ca81ae00585e20148db283f80863b880e2087817a3879b221a28e323fb8f961dd8013958a02a004a39e7ca405306b832a58b960202f95b9005c09606b804200e802a29ea29601c8b0224a9e660f8832a00591a658a95fe36c835a83f91fa3b88e2a38ba1c29a0a1165644043025802a29e8b0224aa29679983e28b6832a010960a58381ea588808e20588fa4078f362a8875a56a404300a8a7a79983e28b6805600a83e27d88a7a799a29600e80962c0892a0ca86fa014809a1be832a00a83e27d88a7a799a2962c0892a00e809601485e206281ae39f804259991b258c96063fe8ee20458816977821e5938f2e05e8a3e406a46e9ca889633d88421fa88cd014c18a5988016469962a58e95fe04581ae0d68e1a591a02e28f8fb601486ee36e82c9015c056102409b39f9641025c03a00a8a7a8a580722c0892a7999f620f8a2da0ca8ae601e807655e956a45b957655c85e2205809636c8e1e6c8a1261a28e321c28c9655887769af81b27ff88fa3e5901e0048f7e22985b60a6a4f5025d57639f957d00ec02a0f8a2da00e800e504809600e809a003802a29ea2960f898660caa2da0f88a7a799a2962c0892a003835238780c206b80ae47e80a637298d202f9791031c93220340c3102996265c8792644409b00e800e00a9f620f89689025c03a0038dd600a8a7a8a59e667d883e28b6832a02580c239b809a515997a06b991a02f97d5030c03a00a83e229e9e6607e409700380965b2403b00a8a7a2c0892a8a59e667d883e28b6832a00e939a55a960a586960e07a8e6e5888e1e02995ea37291fa0d695f5029c8162958ae20b88d9a2a6a0ad00ec02a29ea2967999f620f8a2da0ca803a3878e8a102957658a963a029983637291fa0d695fd029ca5606ba515021e0fe3b8808500ec02a29e9e66029402b00e9f769ad83e629d802a03094960039525030c02a00e9f760f980c200394e1030c02a00ea6b62848a0e7dd83d20f9898e7b6948639d949a08980c100ac03a9ad8a7628d9f760f483e62639eda1be802a03280c60038ad20aa96ce88690b278f870a7df99a21d697d1031e6b629d95e100ac03a9ad8a767dd83d20f9898e7b686fa00a800e212819e6d88e3235a8eb642b83565ac402b00ea6b629d8a122839f760f483e62639eda06788d26d888ca38c88a62e68d8e2d080ce034802a26a80c5034ce7657940cf9369e760898cd5031df760f483e655a82da2b8832a58295f69ad8a3606296228068d963868f2a3cd8ebe43c881639480c658340cb2129649031cc961d340bf3b9a0d2868409b65a8e6e659409739b96d100ec70600e405358e966255d95fe014983500ec03a025809a5388a768a59eea0ca86fa387a71238c8d6a50480be6189872031835642b996e02a97c5031d90a02a97a502fd61a583960a56a80ab1748ca27f4409b00394820039392003803a0258db229d8b027d183ea2bfa2967ba832a1be9e76325834a573809a7f495fa03495ed026c00e56980d2568409700e809a5389eea0038095026c09a00380aa50440af003986102ac03a29d809a02aa29602b80be003986502fc0ee296800e61e8c9a3b380bb06c977102bc0ae02640ab7ba81f9026c03a026939a0ca960a03b8a5a29da2965839eea58683663b381b256a409b00e809a39f95e5026deea57740975268e7e524405739f93b100ec7060ca809a00e874e256a2962c39eda44f8a0a28388720e99b1a0b5403b026832a00e800e015889e0fa892a7d18a0e025937a5489526545951a52880ba2058352387a44d025c03a00380560faa08600a832a0aa809600e800e01583ea821802a7d18a36026832a1be81fa02aa50e09f870a325a5e24ef96c25af80ee0ac8ecd015c03a0038056) (ReplayFast.packedGroup 6 0x85c4043003803600a80069c4804900ac0160018af600d805a4618d828b49f1e1f78f71001c03600180620108356003986a00a8a3a2b3800e85da03641e898235a86fa619893e6af9e72417817a301a09100ac00e618863a4178c06416900e2528a3a07b8ace003a17680d8d6a1be89c679c87ea05e9e62233986600a872d010c036003804a3878dfe00d80160bb800e2a19b2236c80429aaa75207b862661c982a5dc9716174843e7289a660e9a03200a9bdd010c35600380422b38af66578afa4178c063c48e1e07b986a2b38af680d8e321be8d6a0de89c605ea6f1018caf600d918600180360058ace003805a018a55261a927a61e982a28e8e1a369873e01e98661ab8f7101ec93e2be869e4164063001805a00d800e0d58ace2b5986a618987a26a863a386905a40f900e2258062619807625783b5018c10e5dc405b00d800e966400700d800606f812e00540572a1862a7f1404f18480c9012d8723a19875001c03600380063a19871001c006012803606f404b00d801600389fe61d40072bd8036665801600180562a183c20bba10a0d0811e012877a013404b01287de02d40570bb83c26848af2020a3ca01e40378b0803500ec7361b1403700d80160f1882100dc03617f80160f1809900dc0f200e81ee00d80160f182ee2bc8a863e888e201f805a015a2b638f8062026c7061f440631ec801e017c2ba12a8e41016c0160f18de5015caf28d58a9691d403b00580da0f1a3fd00dc76600583c60be89da0bba7860ee87ce17f9ef5005caf6015800e01683fa2b39412538803683d984260a83560b7805e61c809a61d80623a89862005a0361be803a0a88e9d005c00e0b0986a0059c45026c00e49d90ed017c00e3a1895261d80d29c4986900dc05a003987a39e98722bd918649e803629a8d8227888067559f1e4474037003805a61e8e7a61c94e22bd918602f805650483fa610835638692762bc8ad60b0986a68c9c5a02e9772017909a0b180ee7a2809a01d895e00d409b5dc987a39e98722bd91866198ce224f809a2e98c0a8418b6a71540ef717a5463299862619894a2579c5102ecac29038e321be8889016e2c201680ba0158af22b38af603e80ee2e180f20b78706183a68e1f48e421c290e60e880a603f8bf6362a2be3848e268fa840e04092ba6338b6291c8c0e3a88d3e6248bd61c880b1040ce723699e463038f1a34f892a3259b3a4368e5103fc7063908d6a183810a89682aa8419fe68fa893e1b0840e01d98a1029cb8698b80a61ae9f9503bc05602e805a03e80ee03f861a30ca0e63a98d6a04282aa7e9a10503fc7061838e4235a8d8223b810a10582aa841892a2528d4642a8f1a31c927e3d940ef01580ba01680fa03f81023a9810a0aa870617f9fb21f083a642880ee632895209040ef1c182aa0b78ace39e929e38e8e423898d6a35f9eee7c3a3b203b9889044c7d661741032b3810263290d25cb41032948e7a5c9891e5e140ff3aa983d03ecace443940a03680f61c1860e67c8e420428d6a0aa8fc284193ce24aa4e9016c7669a3805903dd42a39c9425016c05a03ccaf6880405b01580da0c1876602e8af236ea5d69a686a604282c21c187be0aa8dbe16e85fe006863e29f80f2624805a1a440f339e98565e197261d180ea6bd40db5088e7a50a40c729f8ff502ee2c202e810a45194fe39c94fa39e870667c94f502ec0564dc80ba536a2c2537914653f8e7a53d80c653a870601d40d732f8cb646e40c753f8e1a24f9abe41690be02b94c102ee2c21d994fe39ea68e53d405703180ba387800e538805661d8e8637f9872018982a0b7800e49d8e1e2648e3235a9fea18483ae61a4057031800e53880ba3878ace36c8dfe60a984202fa71261a80d201598667a181d261c894679a9861015c93a0159871034c3566ce905e3c48c5217c40c702e83ce1dba64902ec0c602e8af60349185015d27649e8992015a53635a8fc25c540d3003927649e80cf18489920679b6247b40cb30ba4c9031c19602ec0ba003987202e800e030ce7a61e40bf00382a20aa814102ec3ce8ff40af36987529bf40a78d6a38a34f409b329a28501dc07638e406397f8061025c012831408f0048e39021c01282840830bd831901ee5620a440773ff91cd019cdb67f2405b06983bd015c9920638e322b09b62388819a432a07e820a155014cc3e7c9404f0bb816a819404328ea32100edb6a0c8402b61980ba50440230d68395005c00e0aa94e1004c32a00aa2da0f89f6229e9e668a580160038012019840a020944601e880e0ac80bd004c042005800e00e802a29ea2967d883e2013997609e8016003802a0f88a7a8a5804e6428356010803a65d92f60ca99567d896c200880722c0892a8b69ffe0cc8be62e3a1a60ac97c21c285d20e4a1fa03880f205e97363058011013c042005804e36c80560d48052010804e36c802a29e8b0224a805683f8ee200880160039f620f8832a1be990609e81ae0038a7a0bd97be8678ca2)) (q (ReplayFast.packedGroup 6 0x36e80461d9830602186a69a68d7635f801a023811e0558e0a00b8a7e8c38062048800653c98ba5e098520a98c9e1d19b5d007c03e17f80228b080261c1801e02f810a0238062048800653c97825c8807a60c401f1c1803e17f80222bc80260f182ee3e888e2045801e010807e8ad805d00fc0228b080261c187d21f083a64288e4235f885e2d280221c187d20f1802602f82c21f083a20e78dbe8b083d60e98e42357829e35f8d6a04290a21c28af238e885e2ac8e122ae8e2603c80668fa8c8e95b8a0a22fa67a00f846212280de32580e2018812200180fe53c403b3058509008c04a0f8870600980be0429e9a29d8ae68b0805a008803a36ea1da1268e0a35a8d762f9811e1c287ba04d885e03c810e2f386a20b4809a0208ad202894f6530949e19394e5026d37218893b500ec022012a2c201683e21c1802602f810a29d878604b85fe00e8d6a02694ba4f3908659a409b026813202994f653694c2034949d029cad289480a30aa8111026cad24dc81ce502403b1129f9a38da2168e28126499914648c926e00e91fd020d4ba1889669008c04a8b0805a0f887060098a762b9808236ea1da1268e0a35d811e1c2918200880f28284083012a2c201683e21c1802629d878604b85fe3908d7e0208db603c8e0a04a948257195c2567803a561408311ba0a244c918a464917e00e9175012c0261c1808202f83ee042801e1f1870a04e804a00a94f25e098525a480ea03b40838b0805a1c180262a1806a02380821c180261e187c217f809a02f8029026d8c25a4983262e97220349781023c0da507408395882f67ff849a0498e3901ae2c2018c0ba579404b520939257795da559959e03a8101009c70699080a20f8808e18385fe8b08062029806a02683d6007a0862c1810a0b0808205180260aa804a6bf409b01a80a2023860e8b080b2018406b029870699080a2023860e17fa2c201883e201a83d6007a0862c186ce04282c202082aa2fb9c7101ac0a6028808e18385fe8b080620f8a20e882a226026835601a972d029c0a20f894fa8b0808e18380a20f8a229023c0a2025808e029870602887d20f580b30f8832a041408f02880ca0238e22389a6421c180b1032e64235a80a202987061f0870a1f483d60f8a2c2883a20a88aa22689190863cd810a43c8a6203298ca5e18d963868e528a580e5032c7060f8a22a1f483d6889a20e39b978e0ca8119029c706028a642029808e3898e2202ce3ea40da21d029e2c201840a3028860e04f40a3052814200198be1c1a2c2052814200198c21f483c653c941e1f083a24398dbe04fa4528cea64235a8b86614929602982de05c80ca7fa810a2fda0a23038d3e95d8bd632f80b262680a2621414b578a2c299695e5050c7068b087d20fb87c21e182f604fa40e914a33a99091d626b8d8a29b8e3a2ae8ffe8338126373828a34f413f8b0a211026ce6e5a594f6026972504ed41e031c02a4e440871128b4e7cda2160314073746897201c808504dc41a1a187be019a0a104cd69e53f9086579412f1c1911504ae2163fd41272ac8aaa2f19e79002ce42351800a3c68d4e46e8c3231c88ed048d5e600198c1047c7c20bf85fe00c87be0a0409740d8095046d8ca4709891045cdc211b411303a9f0d040c1aa2548d9e04040234e4956652095de571959e00895cd043cc1696c410753e9426631978a62391c25a64103254a1d503fcad20aa90c67c381da40840d332780d100ec6ba00e40fb172a3e903ccdb629fa5a903be19e022c2da0228f2901ac0ea63386ce01a408b3c08089034c7523de9e39010ca86010844a38097f2844401f00787d1032cb3210ca3e902fcd8239040bb5768e7a57740b71c1a45218aa641026e0f20b69fb9020c99644b407b291891d01ad78e63381aa2979e5d018d5de89595e1016c1d6428404b2fb972a6318bf2623402b0129216012805a1c1802a43597f60d3402b001804a016802a07b80628b08435018ca866838dba0cc82f67f5834600686a27b3802e195405b2bd800600a81ee0fb8822012e2c2012802a0428ace01681121c19f8228e89ce84190222548f61016c04a0d4802a07b810a28e80062b38af60a8805a0448706000836a0188e7a23c978662787da6229e6a0bc895691ea051018d8ca5e3895206a8742174a1f9016c10a0aa8cce39e94f5012e2c2001969639e969d00ac02a012a2c206580f5012c04a00a819644391123dc870608f404b00a80062bd81960fb8821010e5060ad833d00ae2c2044810a00a98ca012805a00a804253d405b00a80065a5402b00a804b73580d900ace7a01280da53f870600a404b39e80065a7402b1828029010c74a386835628e89aa2b38ad60aaa0f20b6806e3c98f2a3c48c0640e8f020dc86e6056831e01a88360618ed27b290c62e087f100adf8218840070018036005c00e610400700180360039275001c016001802a38780428a2a17635e863279d8dc67c9a03626b8af23ff810605d854283388ce0e789d6) (ReplayFast.packedGroup 5 0x5728ace006987639c987a3878a4e0028c9600c88267ad905a2be8e8624a802632e8cc232c986600b90e224b9412618802a0c28726027403300e801a61d8e7261e81aa06d941261986f63a18025006c03a1c1801a61a804a010803261e874a1be95ca2b389e20a890b20e294e20d79829006c04a010803a1c1803261e800a26f8a3a2b28e7a009801a50488f2619895e228a55e15390aa024403300e870601794e2010804a0d6800a01580269c4986a0168aca28e9b221c2800a0b38afa0b8905a60a9eb60cc838e5dc8d7e35d81b600c9865016c70600e893a0169865017c70600e977201282da2948706010803a1d08046009a592619805a01b95c9016c70600e89529369411013c93e24b94120139861012c03e001803a1c195c9010c03a1c1984100ec03a0038e8e5788042011c00a43b40433a095e500fc0125a4800a1c1968a3a48e823a380265a790ee5a6401700595c500ece9200940370258025006c01a033403300688c100bc01a1a6402b18487c9002c0020024027000987200395dd008d59e0039771007d86e00395d9006cffe00691aa00380024c1401b2d48b5a2d78b462ce89768ea400b49d800e460400300081960028002009a3fe0f39cd6007801a00aa19653c969200880260009cd63a9810a18287061888d6a00b402b8b08029002c0028ff83ce007801a5a480220098036975810a1c18002735801a007860a53c82aa0b087c21c286226cc800a62e97825c88d6a03885c6127844a4539a3e718a21600c4037000a3fe0f3801e0069692000860a1c180261f0870a7358022007801a3a9810a53c9b325c886ba60c402f067a132323856500ac706000860a8ff87c20f38785009c01e04f402301a801f9c68001006c0027358af6007802a8b08019007caf601a401b3a9a211002c08a89140030068ffe1e28026375801a339800a3a590f63ee8706007a2c220883c69a594f2183802230c8d3e325a45a3908d82042800235f8d6a1c2a2be2178e122f6803a038812203f8701002c0261c1801a3908d82208801e042860e914a45a0e9800a24a9abe41690be00d802230c8d3e0358dbe9a590e68b0a2be384812257080ae57440230068706390860e03e8b52009801a183870639080fa2cf8d7e217401f00780261c1801a3908d7e208860e914802e00883ed00bc026006860e1c18e4235fa33a2a1a3ca746885d008ca7601c90dd007c026006860e02d8435006c03e17f8026008a6968b08af21c1801e))) (q (q (ReplayFast.packedGroup 3 0x83c940d007ce6e007402b00883e2507402339e801f0018025002c01e5724007000801e025986e008802a07b801a00295ca001968a0fd81aa80d987a01d87821d681e26f2402b007803200d968a00b9f4200a986d00dc01a025801e00c986e002803600e987a0088076619804e1fb403b01180370258032006a0364614033065802f00b8032025941d00cc01e504801a00280f667c80c5008c002008401f007802f387801a38e401f00395e63a095da39f8035006c0120068706007401b1c1803a006803e00ac006572401b00e9772006987639c987a3878382014803a6108742) (ReplayFast.packedGroup 2 0x8b6801e61e968a003a296619921e005402b008802a003801e0ca8a7661894e28a5986602a977100ae6ba008c79e6338e7e61d401f0079455004c01280d401f00886ea0079411008c01e025802639f9411007c0224e4801e509801a3908d6a00a8ea6506937250790c69a590224ed9eb6)) (q (ReplayFast.packedGroup 1 0x2001809600480260058009001c01a80d8002001802621480c2585800e0308016003986d005c02229d800e00a9f62) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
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
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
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
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h16 h26 h64 h78 h86 h87 h90 h92 h93 h102 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u118 := (R u126 (R u102 (R u86 (zu 53 1 [61,37,21] (by decide)) 86) 102) 126)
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
  have good : Claims4 f s27173 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1771,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1771,Z1771⟩,⟨Z2653,(zp false [6,23,39] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z165,(zp true [7,14] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1038,(zp true [11,26,41] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z2025,(zp true [26,59,62] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u64 Z2849 64),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z360,(R (R (zp true [19,25] [32] 0 0 (by decide)) u26 26) u90 90),Z360,Z360⟩,⟨(R u86 Z1239 86),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,55] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [3,9,54] [] 0 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z953,(zp true [7,31,35] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1858,(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1858,Z1858⟩,⟨Z2676,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2676,Z2676⟩⟩,⟨⟨Z191,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),Z191,Z191⟩,⟨(R u86 Z1129 86),(zp true [11,41,47] [] 0 0 (by decide)),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2059,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),Z2059,Z2059⟩,⟨(R Z2889 u118 118),(zp false [18,20,23] [] 0 0 (by decide)),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z386,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z386,Z386⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R Z614 u92 92),(zp true [47,55] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1586,(zp true [19,31,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z990,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z990,Z990⟩,⟨Z1882,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),Z1882,Z1882⟩,⟨(R (R Z2756 u22 22) u62 62),(zp false [9,30,54] [] 0 0 (by decide)),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z258,(R (R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78) u90 90),Z258,Z258⟩,⟨Z1157,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1157,Z1157⟩,⟨(R u102 Z2087 102),(zp true [31,41,55] [] 0 0 (by decide)),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u126 Z2984 126),(zp false [20,23,29] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1397,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z724,(zp true [7,11,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1006,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1006,Z1006⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2821,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨Z323,(zp true [14,26] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1207,(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1207,Z1207⟩,⟨Z2175,(zp true [38,41,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,29,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [26,35] [32] 0 1 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1423,(zp true [14,31,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.2.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z808,(zp true [7,14,55] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1784,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1784,Z1784⟩,⟨Z2662,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩⟩,⟨⟨Z175,(R (R (zp true [7,25] [32] 0 1 (by decide)) u26 26) u90 90),Z175,Z175⟩,⟨Z1056,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1056,Z1056⟩,⟨Z2041,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z2041,Z2041⟩,⟨(R u64 Z2854 64),(zp false [17,20,29] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z369,(zp true [19,31] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u86 Z1243 86),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3105,(zp false [29,33,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z573,(zp true [35,41] [32] 0 1 (by decide)),Z573,Z573⟩,⟨Z1574,(R (R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1574,Z1574⟩,⟨(R Z2486 u128 128),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 44 5 (by decide)),Z35,Z35⟩,⟨Z958,(zp true [7,31,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1866,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1866,Z1866⟩,⟨Z2680,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2680,Z2680⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u86 Z1138 86),(zp true [11,47,55] [] 0 0 (by decide)),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2069,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2069,Z2069⟩,⟨Z2893,(zp false [18,23,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z391,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),Z391,Z391⟩,⟨Z1360,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [55,59] [32] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1590,(zp true [19,47,55] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z994,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1888,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),Z1888,Z1888⟩,⟨(R (R (R Z2760 u22 22) u38 38) u62 62),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R (R Z2760 u22 22) u38 38) u62 62),(R (R (R Z2760 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1161,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R u102 Z2091 102),(zp true [31,47,59] [] 0 0 (by decide)),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2999,(zp false [20,29,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1404,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1404,Z1404⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 Z1629 64),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1016,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1016,Z1016⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R Z2835 u87 87),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z335,(zp true [14,35] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1211,(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1211,Z1211⟩,⟨Z2195,(zp true [38,59,62] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z3047,(zp false [23,29,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z512,(zp true [26,59] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1434 u26 26),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 5 2 (by decide))⟩,⟨⟨Z812,(zp true [7,19,31] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R Z905 u22 22) u26 26),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2667,(zp false [6,29,39] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z181,(zp true [7,55] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R Z1065 u22 22),(zp true [11,31,55] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2047,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z2047,Z2047⟩,⟨(R u64 Z2858 64),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [19,55] [16] 1 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1247,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1247,Z1247⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z972,(zp true [7,38,55] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1873,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),Z1873,Z1873⟩,⟨bk49.2.2.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R u86 Z1146 86) u118 118),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R u86 Z1146 86) u118 118),(R (R u86 Z1146 86) u118 118)⟩,⟨(R u102 Z2079 102),(zp true [31,35,55] [] 0 0 (by decide)),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z395,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z395,Z395⟩,⟨Z1365,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk107.2.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [59,62] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1597,(zp true [19,55,62] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨(R u113 Z2521 113),(zp false [3,33,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 53 5 (by decide)),Z88,Z88⟩,⟨Z998,(zp true [11,14,31] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2797,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1165,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1165,Z1165⟩,⟨Z2095,(zp true [31,59,62] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨bk43.2.2.2.2.2.2,(zp false [20,30,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z459,(R (R (zp true [25,55] [32] 0 0 (by decide)) u26 26) u90 90),Z459,Z459⟩,⟨(R Z1410 u92 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨Z756,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z756,Z756⟩,⟨Z1636,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1636,Z1636⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 1 (by decide)),Z141,Z141⟩,⟨Z1022,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1022,Z1022⟩,⟨Z2008,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z2008,Z2008⟩,⟨(R Z2839 u87 87),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [14,59] [16] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1221,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1221,Z1221⟩,⟨(R Z2204 u110 110),(zp true [41,55,62] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 Z3065 64),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(zp true [14,41,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 7 0 (by decide))⟩,⟨⟨Z822,(zp true [7,19,59] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u86 Z922 86),(zp true [7,26,47] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1837,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z1837,Z1837⟩,⟨Z2672,(zp false [6,30,51] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z187,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z187,Z187⟩,⟨(R u86 Z1123 86),(zp true [11,35,47] [] 0 0 (by decide)),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2055,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z2055,Z2055⟩,⟨Z2876,(zp false [17,29,39] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z382,(R (R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u87 87) u90 90),Z382,Z382⟩,⟨(R Z1275 u26 26),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2241 107),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u126 (R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z602,(zp true [41,55] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1582,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 47 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z985 u87 87),(zp true [7,55,59] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1877,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),Z1877,Z1877⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1152,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2083,(zp true [31,38,55] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [18,29,51] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z402,(R (R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90) u93 93),Z402,Z402⟩,⟨Z1381,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1381,Z1381⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,11,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1617,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1617,Z1617⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 54 5 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1002,(zp true [11,14,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u102 Z1970 102),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2815,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2815,Z2815⟩⟩,⟨⟨Z310,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z310,Z310⟩,⟨Z1172,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1172,Z1172⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [35,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z489,(R (R (zp true [25,62] [16] 0 0 (by decide)) u26 26) u90 90),Z489,Z489⟩,⟨Z1419,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1419,Z1419⟩,⟨bk109.1.2.2.1.1,(zp false [23,29] [46] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z773,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1653,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u87 87) u93 93),Z1653,Z1653⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 62 5 (by decide)),Z160,Z160⟩,⟨Z1031,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1031,Z1031⟩,⟨Z2018,(zp true [26,35,47] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2844,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨Z354,(zp true [14,62] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R Z1225 u22 22),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨bk43.1.2.1.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3080,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1490,(zp true [14,59,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,9,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z826 u78 78),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1754 u38 38),(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,(zp false [6,20,29] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u102 Z1774 102),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2654,(zp false [6,23,54] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z166,(zp true [7,19] [32] 0 1 (by decide)),Z166,Z166⟩,⟨(R Z1039 u92 92),(zp true [11,26,47] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2028,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2028,Z2028⟩,⟨(R u64 Z2851 64),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z363,(R (R (zp true [19,25] [32] 0 1 (by decide)) u26 26) u90 90),Z363,Z363⟩,⟨(R u86 Z1240 86),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3102 u92 92),(zp false [29,30,54] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,55] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R Z2483 u110 110),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z954,(zp true [7,31,38] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1859,(R (R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1859,Z1859⟩,⟨Z2677,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z192,(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),Z192,Z192⟩,⟨(R u86 Z1132 86),(zp true [11,41,55] [] 0 0 (by decide)),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2066,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),Z2066,Z2066⟩,⟨(R (R Z2890 u118 118) u128 128),(zp false [18,20,29] [] 0 0 (by decide)),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z387,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z387,Z387⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [47,59] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1587,(zp true [19,31,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z991,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1884,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1884,Z1884⟩,⟨(R (R Z2757 u22 22) u38 38),(zp false [9,39,51] [] 0 0 (by decide)),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1158,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1158,Z1158⟩,⟨(R u102 Z2088 102),(zp true [31,41,59] [] 0 0 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2986,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1398,(R (R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1398,Z1398⟩,⟨bk107.2.2.1.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 59 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1007,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1007,Z1007⟩,⟨(R (R u102 Z1992 102) u118 118),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90),(R (R u102 Z1992 102) u118 118),(R (R u102 Z1992 102) u118 118)⟩,⟨Z2827,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z326,(zp true [14,26] [32] 0 1 (by decide)),Z326,Z326⟩,⟨Z1208,(R (R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u93 93),Z1208,Z1208⟩,⟨Z2176,(zp true [38,41,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,29,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z509 u90 90),(zp true [26,41] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1430,(zp true [14,31,41] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [29,51] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z809,(zp true [7,14,59] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2663,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z176,(zp true [7,26] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1057,(zp true [11,31,35] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z2043,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z2043,Z2043⟩,⟨(R u64 Z2855 64),(zp false [17,23,29] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z372,(zp true [19,35] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1244,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1244,Z1244⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,51] [40] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z579,(zp true [35,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1575,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1575,Z1575⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z959,(zp true [7,31,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1867,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1867,Z1867⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R u86 Z1143 86) u118 118),(zp true [11,47,62] [] 0 0 (by decide)),(R (R u86 Z1143 86) u118 118),(R (R u86 Z1143 86) u118 118)⟩,⟨(R u102 Z2076 102),(zp true [31,35,38] [] 0 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨bk49.2.2.2.1.1,(zp false [18,23,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z392,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z392,Z392⟩,⟨Z1361,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [55,59] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1591,(zp true [19,47,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z995,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1890,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z1890,Z1890⟩,⟨Z2787,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u86 Z285 86),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1162,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2092,(zp true [31,47,62] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R Z1407 u92 92),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u62 62) 64)⟩,⟨⟨Z750,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z750,Z750⟩,⟨Z1630,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1630,Z1630⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 7 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1018,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1018,Z1018⟩,⟨Z1996,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [14,41] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1218,Z1218⟩,⟨Z2201,(zp true [41,47,59] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3052,(zp false [23,29,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [26,62] [16] 1 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1435 u26 26),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [39,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 5 4 (by decide))⟩,⟨⟨Z813,(zp true [7,19,35] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1678,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1678,Z1678⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z906 u22 22),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90) u93 93),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2669,(zp false [6,29,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z184,(zp true [7,59] [16] 1 0 (by decide)),Z184,Z184⟩,⟨(R Z1067 u22 22),(zp true [11,31,59] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2048,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z2048,Z2048⟩,⟨(R u64 Z2860 64),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [19,55] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1252 u87 87),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [38,47] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1579,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1579,Z1579⟩,⟨bk49.1.1.2.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z982,(zp true [7,38,59] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1874,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),Z1874,Z1874⟩,⟨bk49.2.1.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R u86 Z1147 86) u118 118),(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R (R u86 Z1147 86) u118 118),(R (R u86 Z1147 86) u118 118)⟩,⟨Z2080,(zp true [31,35,59] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2942,(zp false [18,29,30] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z397,(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),Z397,Z397⟩,⟨Z1368,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1368,Z1368⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [59,62] [32] 0 1 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1604,(zp true [19,59,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z999,(zp true [11,14,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2807,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z300,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),Z300,Z300⟩,⟨Z1166,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),Z1166,Z1166⟩,⟨Z2100,(zp true [35,38,41] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z466,(R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90),Z466,Z466⟩,⟨(R Z1411 u92 92),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z758,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u64 Z1638 64),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2575,(zp false [5,29,54] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 62 2 (by decide)),Z146,Z146⟩,⟨Z1025,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1025,Z1025⟩,⟨Z2012,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z2012,Z2012⟩,⟨Z2840,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R Z351 u87 87),(zp true [14,59] [16] 1 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1222 u22 22),(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨bk43.1.2.2.2.1.2,(zp true [41,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3067,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1468,(zp true [14,47,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,6,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 7 1 (by decide))⟩,⟨⟨Z823,(zp true [7,19,62] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(zp false [6,18,29] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z933 u90 90),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1850,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),Z1850,Z1850⟩,⟨Z2673,(zp false [6,30,54] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z188,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z188,Z188⟩,⟨(R u86 Z1124 86),(zp true [11,35,59] [] 0 0 (by decide)),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2056,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z2056,Z2056⟩,⟨Z2885,(zp false [17,29,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z383,(R (R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u87 87) u90 90),Z383,Z383⟩,⟨(R Z1276 u26 26),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2242,(zp false [9,20] [40] 1 0 (by decide)),Z2242,Z2242⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨Z604,(zp true [41,59] [32] 0 1 (by decide)),Z604,Z604⟩,⟨Z1583,(zp true [19,31,38] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z986,(zp true [7,55,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1879,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1153,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z2084,(zp true [31,38,59] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u126 Z2973 126),(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z403,(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),Z403,Z403⟩,⟨Z1382,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1382,Z1382⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R Z694 u16 16),(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk49.1.2.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z113,(m.conC 9 (by decide)),Z113,Z113⟩,⟨Z1003,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z1003,Z1003⟩,⟨(R u102 Z1973 102),(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2816,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨Z320,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨Z1173,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z1173,Z1173⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [35,55,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z500,(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),Z500,Z500⟩,⟨Z1420,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1420,Z1420⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z774,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z774,Z774⟩,⟨Z1654,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z1654,Z1654⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 63 1 (by decide)),Z161,Z161⟩,⟨Z1034,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1034,Z1034⟩,⟨Z2020,(zp true [26,38,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u64 Z2845 64),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z356,(zp true [14,62] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1226,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1226,Z1226⟩,⟨bk43.1.2.1.2.2.1,(zp true [55,59,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3092,(R (R (zp false [27,30,53] [] 0 0 (by decide)) u92 92) u118 118),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,38] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1492,(R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1492,Z1492⟩,⟨Z2435,(zp false [3,9,30] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 9 0 (by decide))⟩,⟨⟨(R Z827 u78 78),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1755,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1755,Z1755⟩,⟨Z2648,(zp false [6,20,54] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 35 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u102 Z1775 102),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2659,(zp false [6,24,29] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z167,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z167,Z167⟩,⟨(R Z1040 u92 92),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2032,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2032,Z2032⟩,⟨Z2852,(zp false [17,18,29] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z365,(zp true [19,26] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u86 Z1241 86),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,39] [40] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [29,33,51] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z559,(zp true [31,59] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1572,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨(R (R Z2484 u110 110) u128 128),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z956,(zp true [7,31,47] [] 0 0 (by decide)),Z956,Z956⟩,⟨Z1862,(R (R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1862,Z1862⟩,⟨Z2678,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩,⟨⟨Z193,(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),Z193,Z193⟩,⟨(R u86 Z1133 86),(zp true [11,41,59] [] 0 0 (by decide)),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2067,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z2067,Z2067⟩,⟨(R Z2891 u128 128),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z388,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z388,Z388⟩,⟨(R (R Z1305 u90 90) u93 93),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩,⟨⟨(R Z616 u92 92),(zp true [47,62] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1588,(zp true [19,35,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z992,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1885,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),Z1885,Z1885⟩,⟨(R (R (R Z2758 u22 22) u38 38) u62 62),(zp false [9,39,54] [] 0 0 (by decide)),(R (R (R Z2758 u22 22) u38 38) u62 62),(R (R (R Z2758 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1159,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u102 Z2089 102),(zp true [31,41,62] [] 0 0 (by decide)),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u126 Z2989 126),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1401,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1401,Z1401⟩,⟨bk45.1.2.2.2.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1625,Z1625⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,23,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 8 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1008,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1008,Z1008⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨Z2830,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨Z328,(zp true [14,31] [16] 1 0 (by decide)),Z328,Z328⟩,⟨Z1209,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1209,Z1209⟩,⟨Z2177,(zp true [38,41,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1432,(zp true [14,31,55] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z810,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z810,Z810⟩,⟨(R Z1675 u128 128),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2665,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2665,Z2665⟩⟩,⟨⟨Z177,(zp true [7,31] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1062,(zp true [11,31,38] [] 0 0 (by decide)),Z1062,Z1062⟩,⟨Z2044,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2044,Z2044⟩,⟨Z2856,(zp false [17,23,39] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R Z375 u16 16),(zp true [19,47] [16] 1 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1245,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1245,Z1245⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z586 u16 16),(zp true [35,55] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1576,Z1576⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z960,(zp true [7,35,55] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1869,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1869,Z1869⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R (R u86 Z1144 86) u118 118),(zp true [11,55,59] [] 0 0 (by decide)),(R (R u86 Z1144 86) u118 118),(R (R u86 Z1144 86) u118 118)⟩,⟨(R u102 Z2077 102),(zp true [31,35,41] [] 0 0 (by decide)),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z393,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z393,Z393⟩,⟨Z1362,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [55,62] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1592,(zp true [19,47,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z996,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2795,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u102 Z286 102),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1163,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2093,(zp true [31,55,59] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [25,55] [16] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1408 u92 92),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z752,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨(R u64 Z1632 64),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1019,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1019,Z1019⟩,⟨Z1999,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z1999,Z1999⟩,⟨(R Z2837 u87 87),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z348,(zp true [14,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1219,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1219,Z1219⟩,⟨(R Z2202 u110 110),(zp true [41,47,62] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3061,(zp false [23,51,54] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1438,(zp true [14,41,55] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [39,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 6 0 (by decide))⟩,⟨⟨Z820,(zp true [7,19,47] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z908 u22 22) u26 26),(R (R (zp true [7,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2670,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),Z2670,Z2670⟩⟩,⟨⟨Z185,(zp true [7,59] [32] 0 1 (by decide)),Z185,Z185⟩,⟨(R (R Z1094 u87 87) u93 93),(zp true [11,31,62] [] 0 0 (by decide)),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2049,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),Z2049,Z2049⟩,⟨Z2872,(zp false [17,29,30] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z380,(zp true [19,59] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1254,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,29] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z591 u16 16),(zp true [38,59] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1580,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1580,Z1580⟩,⟨(R u49 Z2505 49),(zp false [3,23,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 47 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z983 u87 87),(zp true [7,47,55] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1875,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),Z1875,Z1875⟩,⟨bk113.2.2.2.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1149,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2081,(zp true [31,35,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2946,(zp false [18,29,33] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z398,(R (R (zp true [25,26] [32] 0 1 (by decide)) u26 26) u90 90),Z398,Z398⟩,⟨Z1369,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1369,Z1369⟩,⟨bk107.2.1.2.2.1.1,(zp false [18,29] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z688,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1605,(R (R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1605,Z1605⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1000,(zp true [11,14,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2809,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2809,Z2809⟩⟩,⟨⟨Z308,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z308,Z308⟩,⟨Z1167,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1167,Z1167⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [35,41,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z472,(R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90),Z472,Z472⟩,⟨Z1412,(zp true [14,26,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,29] [40] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨Z767,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨(R u64 Z1643 64),(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 27 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 62 3 (by decide)),Z158,Z158⟩,⟨Z1027,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1027,Z1027⟩,⟨Z2015,(zp true [26,31,41] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2841,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z352 u87 87),(zp true [14,59] [32] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1223 u22 22),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨bk43.1.2.2.2.1.1,(zp true [47,55,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3070 64),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1471,(zp true [14,55,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 7 2 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1731,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1731,Z1731⟩,⟨Z2645,(zp false [6,18,30] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z936,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z936,Z936⟩,⟨Z1853,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90),Z1853,Z1853⟩,⟨Z2674,(zp false [6,51,54] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z189,(zp true [11,14] [16] 1 0 (by decide)),Z189,Z189⟩,⟨(R u86 Z1126 86),(zp true [11,38,41] [] 0 0 (by decide)),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2057,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z2057,Z2057⟩,⟨(R (R Z2887 u118 118) u128 128),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z384,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z384,Z384⟩,⟨(R Z1278 u26 26),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,23] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z609,(zp true [41,62] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1584,(zp true [19,31,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 48 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z988 u87 87),(zp true [7,59,62] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),Z1880,Z1880⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z247,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z247,Z247⟩,⟨Z1154,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z2085,(zp true [31,38,62] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u126 Z2978 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z405,(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),Z405,Z405⟩,⟨Z1383,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,29] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩,⟨⟨(R Z695 u16 16),(zp true [7,11,31] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 57 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1004,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1004,Z1004⟩,⟨(R u102 Z1982 102),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2818,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z321,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z321,Z321⟩,⟨Z1201,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [35,55,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1421,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1421,Z1421⟩,⟨bk109.1.2.1.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z775,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z775,Z775⟩,⟨Z1659,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1659,Z1659⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [7,11] [32] 0 1 (by decide)),Z162,Z162⟩,⟨(R Z1036 u92 92),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,(zp true [26,38,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2847,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u118 118),Z2847,Z2847⟩⟩,⟨⟨Z357,(R (R (zp true [19,25] [16] 0 0 (by decide)) u26 26) u90 90),Z357,Z357⟩,⟨(R Z1227 u22 22),(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3099 u128 128),(zp false [29,30,39] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1519,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1519,Z1519⟩,⟨(R Z2457 u16 16),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1756 u38 38),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2650,(zp false [6,23,29] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u26 26) u90 90) u93 93),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1781,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z1781,Z1781⟩,⟨Z2661,(zp false [6,24,54] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z172,(R (R (zp true [7,25] [16] 1 0 (by decide)) u26 26) u90 90),Z172,Z172⟩,⟨(R Z1041 u92 92),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2038,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2038,Z2038⟩,⟨Z2853,(zp false [17,18,39] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z366,(zp true [19,31] [16] 1 0 (by decide)),Z366,Z366⟩,⟨(R u86 Z1242 86),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨bk107.2.1.1.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z565,(zp true [31,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1573,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1573,Z1573⟩,⟨(R (R Z2485 u110 110) u128 128),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(zp true [7,31,55] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1863,(R (R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1863,Z1863⟩,⟨Z2679,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2679,Z2679⟩⟩,⟨⟨Z194,(zp true [11,31] [32] 0 1 (by decide)),Z194,Z194⟩,⟨(R u86 Z1135 86),(zp true [11,41,62] [] 0 0 (by decide)),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2068,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z2068,Z2068⟩,⟨(R (R Z2892 u118 118) u128 128),(zp false [18,23,29] [] 0 0 (by decide)),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z390,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),Z390,Z390⟩,⟨(R Z1306 u93 93),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z617 u92 92),(zp true [55,59] [16] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1589,(zp true [19,35,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 51 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z993,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1887,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90),Z1887,Z1887⟩,⟨(R (R (R Z2759 u22 22) u38 38) u62 62),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R (R (R Z2759 u22 22) u38 38) u62 62),(R (R (R Z2759 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u102 Z277 102),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1160,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R u102 Z2090 102),(zp true [31,47,55] [] 0 0 (by decide)),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2996 u90 90),(zp false [20,29,30] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1403,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1403,Z1403⟩,⟨bk45.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1626,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1626,Z1626⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1009,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨Z2834,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩⟩,⟨⟨Z331,(zp true [14,31] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1210,(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1210,Z1210⟩,⟨Z2178,(zp true [38,55,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [26,59] [16] 1 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1433,(zp true [14,31,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 5 0 (by decide))⟩,⟨⟨Z811,(R (R (zp true [7,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z811,Z811⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z883,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z883,Z883⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2666,(zp false [6,29,30] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z178,(zp true [7,47] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R Z1064 u22 22),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2046,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z2046,Z2046⟩,⟨(R u64 Z2857 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [19,47] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1246,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1246,Z1246⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [29,39,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1577,Z1577⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z971,(zp true [7,35,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1870,(R (R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1870,Z1870⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R u86 Z1145 86) u118 118),(zp true [11,59,62] [] 0 0 (by decide)),(R (R u86 Z1145 86) u118 118),(R (R u86 Z1145 86) u118 118)⟩,⟨(R u102 Z2078 102),(zp true [31,35,47] [] 0 0 (by decide)),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z394,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z394,Z394⟩,⟨Z1364,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1364,Z1364⟩,⟨bk43.2.2.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [55,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1594,(zp true [19,55,59] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk113.1.1.1.1.1,(zp false [3,30,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z997,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z997,Z997⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2796,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2796,Z2796⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1164,(R (R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u26 26) u78 78) u87 87) u90 90),Z1164,Z1164⟩,⟨Z2094,(zp true [31,55,62] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨bk43.2.2.1.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z455,(R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u90 90),Z455,Z455⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.1.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z753,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z753,Z753⟩,⟨(R u64 Z1634 64),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 6 (by decide)),Z139,Z139⟩,⟨Z1021,(R (R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90) u93 93),Z1021,Z1021⟩,⟨Z2006,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z2006,Z2006⟩,⟨(R Z2838 u87 87),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [14,55] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1220,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1220,Z1220⟩,⟨(R Z2203 u110 110),(zp true [41,55,59] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u64 Z3063 64),(R (zp false [24,29,53] [] 0 0 (by decide)) u118 118),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1439 u26 26),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 6 4 (by decide))⟩,⟨⟨Z821,(zp true [7,19,55] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u86 Z921 86),(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1833,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),Z1833,Z1833⟩,⟨Z2671,(zp false [6,29,54] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z186,(zp true [7,62] [32] 0 1 (by decide)),Z186,Z186⟩,⟨(R u86 Z1122 86),(zp true [11,35,41] [] 0 0 (by decide)),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2054,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z2054,Z2054⟩,⟨Z2873,(zp false [17,29,33] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z381,(zp true [19,62] [16] 1 0 (by decide)),Z381,Z381⟩,⟨Z1266,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,39] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [39,51,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z596,(zp true [41,47] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1581,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1581,Z1581⟩,⟨bk113.1.1.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 10 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z984 u87 87),(zp true [7,47,62] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1876,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1151,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z2082,(zp true [31,38,41] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [18,29,39] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z399,(R (R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90) u93 93),Z399,Z399⟩,⟨Z1375,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1375,Z1375⟩,⟨bk107.2.1.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,(R (R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u87 87) u90 90) u93 93),Z1608,Z1608⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1001,(zp true [11,14,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2810,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2810,Z2810⟩⟩,⟨⟨Z309,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z309,Z309⟩,⟨Z1169,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1169,Z1169⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [35,41,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z484 u26 26),(R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1418,(zp true [14,26,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨Z772,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R Z1646 u16 16),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 62 4 (by decide)),Z159,Z159⟩,⟨Z1028,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1028,Z1028⟩,⟨Z2017,(zp true [26,31,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u64 Z2842 64),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z353,(zp true [14,59] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R Z1224 u22 22),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨bk43.1.2.2.1.2.1,(zp true [47,55,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3076,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u118 118),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1489,(zp true [14,55,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1745,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1745,Z1745⟩,⟨Z2646,(zp false [6,18,54] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z941,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z941,Z941⟩,⟨Z1856,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z1856,Z1856⟩,⟨Z2675,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩⟩,⟨⟨Z190,(zp true [11,14] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R u86 Z1127 86),(zp true [11,38,59] [] 0 0 (by decide)),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2058,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),Z2058,Z2058⟩,⟨(R (R Z2888 u118 118) u128 128),(zp false [17,29,54] [] 0 0 (by decide)),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z385,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z385,Z385⟩,⟨(R Z1279 u26 26),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u110 110) u118 118) 126)⟩,⟨⟨(R Z612 u92 92),(zp true [47,55] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,(zp true [19,31,55] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z989,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z989,Z989⟩,⟨Z1881,(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2731 u118 118),(zp false [9,29,54] [] 0 0 (by decide)),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z249,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),Z249,Z249⟩,⟨Z1155,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R u102 Z2086 102),(zp true [31,41,47] [] 0 0 (by decide)),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u126 Z2983 126),(zp false [18,30,54] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z406,(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),Z406,Z406⟩,⟨Z1385,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩,⟨⟨(R Z697 u16 16),(zp true [7,11,55] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1621 u93 93),(R (R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1005,(zp true [11,19,55] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨Z2819,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨Z322,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),Z322,Z322⟩,⟨Z1206,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1206,Z1206⟩,⟨Z2155,(zp true [35,59,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.1.1,(zp false [23,29,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [26,31] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1422,(zp true [14,31,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.1.2.1.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 2 5 (by decide))⟩,⟨⟨Z776,(zp true [7,14,31] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1665,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1665,Z1665⟩,⟨bk49.2.1.1.1.1,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z164,Z164⟩,⟨(R Z1037 u92 92),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2022,(zp true [26,41,62] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u64 Z2848 64),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z359,(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),Z359,Z359⟩,⟨(R u86 Z1238 86),(R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u43 Z2225 43),(zp false [3,23] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [29,30,51] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1522,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1522,Z1522⟩,⟨Z2479,(zp false [3,9,51] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u102 Z1768 102),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2651,(zp false [6,23,30] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 35 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
