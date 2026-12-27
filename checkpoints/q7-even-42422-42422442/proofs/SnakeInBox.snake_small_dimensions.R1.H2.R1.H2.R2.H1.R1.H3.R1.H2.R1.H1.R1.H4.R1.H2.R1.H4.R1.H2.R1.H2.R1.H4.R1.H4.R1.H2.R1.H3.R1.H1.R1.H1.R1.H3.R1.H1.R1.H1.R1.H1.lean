import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 15906201765) (lf 9150539910550412492830) (lf 15906201765) (lf 15906201765)) (node (lf 59928820162573) (lf 107761535320076) (lf 59928820162573) (lf 59928820162573)) (lf 7449960523)) (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 9298059833138968330294) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 11946688562) (lf 1728659) (lf 1728659)) (lf 132507192107241)) (node (node (lf 12282159251) (lf 1835104) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 1071979315988381704) (lf 31339638497305) (lf 31339638497305)) (node (lf 614427) (lf 127554758180906) (lf 614427) (lf 614427)) (lf 17114783975)) (node (node (lf 1315106070263537668) (lf 9371756720948718764056) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 46734143692805) (lf 1071979318270083114) (lf 46734143692805) (lf 46734143692805)) (lf 133056612319460) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877562298508) (lf 116559507521576) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100949364644900102929465414) (lf 114358739402766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13429788191944845590604)) (node (node (lf 43432789794827) (lf 98966650126366) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 113263120072776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931)) (lf 16846332147)) (node (node (lf 119307817394313) (lf 113263388508236) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980123837) (lf 950356287928270862) (lf 16980123837) (lf 16980123837)) (node (lf 2056347) (lf 855787287454646328) (lf 2056347) (lf 2056347)) (lf 1121531563521933528)) (node (node (lf 1035927981128999046) (lf 139648178307096) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302198343) (lf 1728568) (lf 5302198343) (lf 5302198343)) (lf 15906676933) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 7449600043) (lf 7527091336166825705524) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125265038) (lf 801722101290909716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69826572574799)) (node (node (lf 12013723795) (lf 112161460944936) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 11006312484) (lf 1826967) (lf 1826967)) (lf 136905641320661)) (node (node (lf 1279072873453092876) (lf 138554572243056) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 140200686117023) (lf 122606956314666) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 107764756545596) (lf 14832804045) (lf 14832804045)) (lf 68727732084797)) (node (node (lf 57728185999397) (lf 8264898036627138740254) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 1044957722250641476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15503777959) (lf 3227943))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131954281685160) (lf 8265006135112823734324) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573321) (lf 90170691354660) (lf 123709085573321) (lf 123709085573321)) (lf 1080995317913796814)) (node (node (lf 810731505810817156) (lf 139650057355316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161174) (lf 8855446078252865290324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 8707664934791293583398) (lf 15101272277) (lf 15101272277)) (lf 9298276040563618382004)) (node (node (lf 8191210140627843104910) (lf 9371657641756916432920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702576) (lf 14966620196) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1585320401457315920) (lf 14093884496544902529118)) (node (node (lf 128104984289417) (lf 9371765731446508404766) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 6493992579054663139336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136904835899593) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 12685025445) (lf 9371954882630858309662) (lf 12685025445) (lf 12685025445)) (node (lf 114912724082885) (lf 666610813934665742) (lf 114912724082885) (lf 114912724082885)) (lf 15906726059)) (node (node (lf 13624254603) (lf 86871619387416) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 8265096208204882935862) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 129753110380600) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507191877809)) (node (node (lf 6715326495144419672198) (lf 2080894) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023593) (lf 1004396184787566604) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810643) (lf 8707718983484380266544) (lf 1810643) (lf 1810643)) (lf 2039929)) (node (node (lf 12148056197) (lf 8264961083723387158552) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565911115702276) (lf 1004406082808283184) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7047258149) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 3288686607) (lf 138549740404776) (lf 3288686607) (lf 3288686607)) (node (lf 131405666967755) (lf 846764700808478740) (lf 131405666967755) (lf 131405666967755)) (lf 139104396091621)) (node (node (lf 113810124955783) (lf 112160789856286) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702859460787) (lf 138551887888456) (lf 134702859460787) (lf 134702859460787)) (node (lf 974871) (lf 91270471270436) (lf 974871) (lf 974871)) (lf 9224480056519836713138)) (node (node (lf 972861642219094152) (lf 139651667968076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 1004407180038225934) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 1098981670956531768) (lf 6510321741) (lf 6510321741)) (lf 8523849851)) (node (node (lf 31338833174565) (lf 9298077831044803428376) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 12617146428) (lf 15503794375) (lf 15503794375)) (lf 15369543845) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 7449403407) (lf 9371765743541136310324) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412365) (lf 1062930883168108564) (lf 53331750412365) (lf 53331750412365)) (lf 8523735147)) (node (node (lf 5704425491) (lf 136350717116456) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 103365099356196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104933028069)) (node (node (lf 1279072875734794252) (lf 139654889193596) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1144019871287656606) (lf 122609506451536) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 130854501072956) (lf 778319) (lf 778319)) (lf 14020088513050675216444)) (node (node (lf 57727649128457) (lf 7822230222052832739358) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 1071979320820219984) (lf 128107132035271) (lf 128107132035271)) (lf 66528037642313) (lf 3244337))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617462112403) (lf 9298167918430513791028) (lf 100617462112403) (lf 100617462112403)) (node (lf 132506252353741) (lf 11007164452) (lf 132506252353741) (lf 132506252353741)) (lf 1974385)) (node (node (lf 954862087250813060) (lf 113261912113206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772813353) (lf 1004379691844468744) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 8560136018197622521894) (lf 15101272265) (lf 15101272265)) (lf 2023543)) (node (node (lf 123705863954585) (lf 7600815246673852039192) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 1004406082137194534) (lf 106115691421857) (lf 106115691421857)) (lf 1013431976714764448) (lf 115457101795695841518534718)) (node (node (lf 1044928033423917192) (lf 116558836432926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 8560036922513145774088) (lf 13893214411) (lf 13893214411)) (lf 132506789159081) (lf 3408193)))) (node (node (node (node (lf 80273610948740) (lf 3424597) (lf 80273610948740) (lf 80273610948740)) (node (lf 15906349233) (lf 98967321215016) (lf 15906349233) (lf 15906349233)) (node (lf 114912724033677) (lf 91268994875406) (lf 114912724033677) (lf 114912724033677)) (lf 16846250155)) (node (node (lf 11476885643) (lf 1245208) (lf 11476885643) (lf 11476885643)) (node (lf 64325524332597) (lf 9298276005921082507318) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002018649834406084) (lf 1098981673909780540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085498367919587536)) (node (node (lf 10330573028832560988180) (lf 136352327729216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 1004407179904008204) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8781496953679609561138) (lf 1827019) (lf 1827019)) (lf 13872496543863466164280)) (node (node (lf 3691323431) (lf 109961363914776) (lf 3691323431) (lf 3691323431)) (node (lf 125908377247941) (lf 14161412144) (lf 125908377247941) (lf 125908377247941)) (lf 7852564549) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 7449485351) (lf 7822338313941447966760) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967695) (lf 738671706507608084) (lf 131405666967695) (lf 131405666967695)) (lf 16175177933)) (node (node (lf 113260302033034) (lf 136350046027806) (lf 113260302033034) (lf 113260302033034)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777863) (lf 96768029491236) (lf 1777863) (lf 1777863)) (lf 68727597867061)) (node (node (lf 221203) (lf 139651802185806) (lf 221203) (lf 221203)) (node (lf 8523358271) (lf 1071979316391034894) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 15838576696) (lf 8389369941) (lf 8389369941)) (lf 8523833451)) (node (node (lf 26940786663433) (lf 9371954879332323426328) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1004410481794383934) (lf 1646665) (lf 1646665)) (lf 6912794663) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 7583703081) (lf 113261777895476) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 9002857866071852417044) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735787)) (node (node (lf 5704425477) (lf 1474612) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841239) (lf 9371873836529263165504) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 6936741474914936373286) (lf 8120901717) (lf 8120901717)) (lf 136905641205941)) (node (node (lf 10551960982613777399822) (lf 7379409281792660979736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 1826976) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 127556503011396) (lf 1827023) (lf 1827023)) (lf 139104664527069)) (node (node (lf 92919941079177) (lf 9371756724247253647390) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 1071986468652433516) (lf 114912455598217) (lf 114912455598217)) (lf 108807456308923179341512744) (lf 3326259))) (node (node (node (lf 756688309476966532) (lf 3391869) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 133053122248883) (lf 109963377180726) (lf 133053122248883) (lf 133053122248883)) (node (lf 1080978823360118984) (lf 11409817642) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129856716849)) (node (node (lf 2080563219) (lf 136351656640566) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558553) (lf 1004396184519131144) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 127554489745446) (lf 14564270233) (lf 14564270233)) (lf 8523800679)) (node (node (lf 123156108132504) (lf 98966247473176) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115624304816) (lf 14161330214) (lf 106115624304816) (lf 106115624304816)) (lf 876647) (lf 1148555360443678942)) (node (node (lf 163834346430474) (lf 138549069316126) (lf 163834346430474) (lf 163834346430474)) (node (lf 13893197963) (lf 103363220307976) (lf 13893197963) (lf 13893197963)) (lf 8855486620552901755048) (lf 3522881)))) (node (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 846773498378748044) (lf 7822239234749645635624) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707800064226900869260) (lf 855761998687174670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727060930667)) (node (node (lf 1207006482449645572) (lf 136349643374616) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33538661720085) (lf 131954281152576) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 13959954512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1990771)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 122606285078542) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 104465550524466) (lf 2056403) (lf 2056403)) (lf 13872496542763149099064)) (node (node (lf 127005875298439) (lf 123155503644696) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026932878649892996) (lf 122609505796152) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443580645) (lf 3490073))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 4228210727) (lf 8855446054063609479208) (lf 4228210727) (lf 4228210727)) (node (lf 131405532684431) (lf 90169885884436) (lf 131405532684431) (lf 131405532684431)) (lf 16980484301)) (node (node (lf 3422773267) (lf 100066832859176) (lf 3422773267) (lf 3422773267)) (node (lf 1098981675319574692) (lf 131955623329876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023635) (lf 846766893926121508) (lf 2023635) (lf 2023635)) (lf 68727329169461)) (node (node (lf 86871821664394) (lf 136354475212896) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216672799) (lf 1062972117538930708) (lf 69823216672799) (lf 69823216672799)) (node (lf 1024093) (lf 8707718990081450033212) (lf 1024093) (lf 1024093)) (lf 17114816755)) (node (node (lf 31339370061861) (lf 6641584558137745408030) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874249) (lf 1071979319612260414) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831) (lf 3260709))) (node (node (node (lf 22541666164743) (lf 3178869) (lf 22541666164743) (lf 22541666164743)) (node (lf 12953460905) (lf 136351522422836) (lf 12953460905) (lf 12953460905)) (node (lf 62128917192777) (lf 130851816718356) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735759)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 8855446067257749012544) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 96768163708966) (lf 6510288921) (lf 6510288921)) (lf 139104664330421)) (node (node (lf 105014166282391) (lf 8264852997332330070040) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738222010417) (lf 122606552809508) (lf 35738222010417) (lf 35738222010417)) (node (lf 12986944728738600517712) (lf 129756331606096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139548160517701820)) (node (node (lf 128104447402121) (lf 7822239229252087496734) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 16376389748) (lf 128107132035209) (lf 128107132035209)) (lf 132506789404841) (lf 3424567))) (node (node (node (lf 900812294652502148) (lf 3539325) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 11812470832) (lf 696403) (lf 696403)) (lf 13577312605488510992464)) (node (node (lf 10671562903) (lf 1638472) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 1004407179635572744) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 8707664936990316838954) (lf 1007709) (lf 1007709)) (lf 16712130791)) (node (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 106115489988768) (lf 1004407181917274154) (lf 106115489988768) (lf 106115489988768)) (lf 1990885) (lf 9408965512754617893054)) (node (node (lf 12685025451) (lf 8265060166213724373022) (lf 12685025451) (lf 12685025451)) (node (lf 42336231399437) (lf 134149546344456) (lf 42336231399437) (lf 42336231399437)) (lf 1925227) (lf 3342661))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391821) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12684976269) (lf 9298113863140357341214) (lf 12684976269) (lf 12684976269)) (node (lf 59928551661581) (lf 114358605185036) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235)) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 7822338321638029361206) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 103364830920760) (lf 1744981) (lf 1744981)) (lf 132507192107217)) (node (node (lf 10671546503) (lf 1966192) (lf 10671546503) (lf 10671546503)) (node (lf 66524279119913) (lf 14966390792) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007643) (lf 1044931877552980016) (lf 1007643) (lf 1007643)) (lf 17114783927)) (node (node (lf 12148088997) (lf 100065759117336) (lf 12148088997) (lf 12148088997)) (node (lf 55531042086981) (lf 14966669354) (lf 55531042086981) (lf 55531042086981)) (lf 7315726437) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877964951692) (lf 123156577386536) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100948774286038799349235726) (lf 738678309751390228) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091627)) (node (node (lf 2080497671) (lf 100066161770526) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593222676) (lf 116561655005256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778263) (lf 6567788577942053109796) (lf 778263) (lf 778263)) (lf 16443662515)) (node (node (lf 720660063086346376) (lf 123158993305676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091061) (lf 1004399483456716814) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 882808885621522488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905708339416)) (node (node (lf 126456052375686) (lf 8265042148516679974936) (lf 126456052375686) (lf 126456052375686)) (node (lf 6912811079) (lf 1826872) (lf 6912811079) (lf 6912811079)) (lf 15906676901) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 7449436175) (lf 8264961099116549947444) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092016033906830) (lf 8707664924895688933396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523751535)) (node (node (lf 12013756563) (lf 113260972589096) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508531) (lf 136354475212896) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023623) (lf 7010609514903689986084) (lf 2023623) (lf 2023623)) (lf 136905641320629)) (node (node (lf 1279072875734843412) (lf 139654083887216) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 140200551833759) (lf 116010289201200) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 114361826410556) (lf 16980353237) (lf 16980353237)) (lf 68727329366077)) (node (node (lf 57727112224777) (lf 6715425577628246376478) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 1062972120760156228) (lf 114912455614661) (lf 114912455614661)) (lf 9076870068535266164902) (lf 3424553))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 846766900637040676) (lf 132505178595529) (lf 132505178595529)) (lf 1144046262788374734)) (node (node (lf 954846693886673028) (lf 1490998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 9371954912317672259668) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 97867675353126) (lf 14564368585) (lf 14564368585)) (lf 9150688575524852891828)) (node (node (lf 8191210140627843072142) (lf 92369177608216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 1004396186532397094) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 123709622460577) (lf 14093884496544902398014)) (node (node (lf 792726454291169416) (lf 105563719991326) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443753096) (lf 8560027915313891016712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136904835899561) (lf 3326269)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 11879620749) (lf 9298275992726942973982) (lf 11879620749) (lf 11879620749)) (node (lf 130305886871749) (lf 10738581518) (lf 130305886871749) (lf 130305886871749)) (lf 16846282987)) (node (node (lf 10403045515) (lf 92369177608216) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 9150593966940080570422) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 134151156957240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 1004399483322499084) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810635) (lf 1071954575231483954) (lf 1810635) (lf 1810635)) (lf 66528440393785)) (node (node (lf 15369412773) (lf 9297978751853001097240) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 1004407182319927344) (lf 117111747322053) (lf 117111747322053)) (lf 7852630117) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 7449485355) (lf 139649252048936) (lf 7449485355) (lf 7449485355)) (node (lf 114912858300559) (lf 1062937482922655764) (lf 114912858300559) (lf 114912858300559)) (lf 16175177957)) (node (node (lf 86871016292486) (lf 113260301500446) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 116561923440716) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 792723698129174564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2007157)) (node (node (lf 972865490711134344) (lf 131955220676686) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356211743) (lf 1004410478573158414) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 12616958008) (lf 8389402717) (lf 8389402717)) (lf 8389615731)) (node (node (lf 22542605918217) (lf 9298113859841822457880) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 14161510460) (lf 15503843527) (lf 15503843527)) (lf 1892455) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 7449600015) (lf 105565196386356) (lf 7449600015) (lf 7449600015)) (node (lf 62127843434573) (lf 1098959680723943444) (lf 62127843434573) (lf 62127843434573)) (lf 69826438291535)) (node (node (lf 3556974613) (lf 138549740404776) (lf 3556974613) (lf 3556974613)) (node (lf 93696104703966975552176150) (lf 138555109113976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 104464611000356) (lf 1777753) (lf 1777753)) (lf 139104933028053)) (node (node (lf 1302559) (lf 6641539518842936737816) (lf 1302559) (lf 1302559)) (node (lf 139650863194270) (lf 129757338665068) (lf 139650863194270) (lf 139650863194270)) (node (lf 1040479) (lf 134153036005436) (lf 1040479) (lf 1040479)) (lf 14020088513050138345532)) (node (node (lf 57728185999369) (lf 8264952079822667284510) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 1062977070374420584) (lf 114912455614601) (lf 114912455614601)) (lf 66528037642281) (lf 3309873))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 133602945179827) (lf 9371954894725486215220) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353737) (lf 91270202982438) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946281)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 1004380791356112904) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711950553) (lf 103365233573926) (lf 16711950553) (lf 16711950553)) (lf 8523817079)) (node (node (lf 123708011454623) (lf 8264898033328603856920) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1004407181648838694) (lf 106115691323553) (lf 106115691323553)) (lf 1013431976714698912) (lf 140204578889919)) (node (node (lf 1044931881915957384) (lf 123155906297886) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772262603) (lf 8560081958509419560968) (lf 15772262603) (lf 15772262603)) (lf 136904835670185) (lf 3440961)))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 12684927117) (lf 8264952085320225423400) (lf 12684927117) (lf 12684927117)) (node (lf 130306960629901) (lf 6936741461720796839950) (lf 130306960629901) (lf 130306960629901)) (lf 15772246187)) (node (node (lf 13624500363) (lf 109961363914776) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 9372080996614564446262) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 12617777212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1085498367919587504)) (node (node (lf 10330573028832560988168) (lf 112163608428616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 1044957718492545036) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 103366038880306) (lf 2056415) (lf 2056415)) (lf 13872496543863466033208)) (node (node (lf 10847144912192706764806) (lf 112160387203096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747289221) (lf 14966718512) (lf 117111747289221) (lf 117111747289221)) (lf 7852564517) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 4228259855) (lf 9150503887250951602216) (lf 4228259855) (lf 4228259855)) (node (lf 131405532717255) (lf 6936714443421567451156) (lf 131405532717255) (lf 131405532717255)) (lf 139104127590605)) (node (node (lf 113260302033030) (lf 138549069316126) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702859460757) (lf 139651667968076) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023641) (lf 801730897383931940) (lf 2023641) (lf 2023641)) (lf 66528306045013)) (node (node (lf 221195) (lf 136353669906516) (lf 221195) (lf 221195)) (node (lf 69823350956063) (lf 14161133582) (lf 69823350956063) (lf 69823350956063)) (node (lf 761941) (lf 15972810808) (lf 761941) (lf 761941)) (lf 17114833147)) (node (node (lf 57727649128487) (lf 9372026936926361485336) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 1004417078864248894) (lf 57729259986953) (lf 57729259986953)) (lf 16040927463) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 7583834161) (lf 116560312827956) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 103364025614356) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090831)) (node (node (lf 5704687637) (lf 109963242962996) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322675) (lf 8265096213702441074752) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 792724797640802342) (lf 5973385241) (lf 5973385241)) (lf 136905641074869)) (node (node (lf 10551960982613777367054) (lf 7526983234382605828120) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260921) (lf 1004393987374891044) (lf 35738356260921) (lf 35738356260921)) (node (lf 2089183) (lf 129755526299716) (lf 2089183) (lf 2089183)) (lf 1139548161054703836)) (node (node (lf 128104447402149) (lf 100066161770526) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1099008066416705644) (lf 128107668906181) (lf 128107668906181)) (lf 108807751488355205487591464) (lf 3506485))) (node (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089971177462849682) (lf 112162400469046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1080987069898670284) (lf 96767761121328) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129722695761)) (node (node (lf 2080563207) (lf 138550679928886) (lf 2080563207) (lf 2080563207)) (node (lf 66524816023607) (lf 1004399483054063624) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711884953) (lf 129753513033766) (lf 16711884953) (lf 16711884953)) (lf 8523800631)) (node (node (lf 1008911880453079192) (lf 7379508360984463310872) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115624304800) (lf 14966636582) (lf 106115624304800) (lf 106115624304800)) (lf 1594336947366314084) (lf 1148555360443547838)) (node (node (lf 15771984011) (lf 139648580960286) (lf 15771984011) (lf 15771984011)) (node (lf 1053955576194228362) (lf 104462731952136) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9150634525732254580904) (lf 3547567)))) (node (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965000868) (lf 8264961092519480180776) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132620) (lf 9529917454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727060930637)) (node (node (lf 112159649513604) (lf 138548666662936) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325524299813) (lf 136352327729216) (lf 64325524299813) (lf 64325524299813)) (node (lf 729159) (lf 15570567272) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 88520954929289) (lf 136352864600136) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423205656265465908) (lf 1004392886386851854) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1728667) (lf 127555295051826) (lf 1728667) (lf 1728667)) (lf 1121531563521933528)) (node (node (lf 100066833784966) (lf 131951596797976) (lf 100066833784966) (lf 100066833784966)) (node (lf 1026937276696404100) (lf 127558314950712) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638241477) (lf 3522841))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 2886000655) (lf 9150593959243499175976) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297862) (lf 747678905762365460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 1376296) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 136353669906516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728663) (lf 1044925280483213348) (lf 1728663) (lf 1728663)) (lf 112434676557187077582389300)) (node (node (lf 4093861909) (lf 138553498501216) (lf 4093861909) (lf 4093861909)) (node (lf 8523341855) (lf 14161182740) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 8781505966376422457404) (lf 15101305045) (lf 15101305045)) (lf 17114816747)) (node (node (lf 26940786647049) (lf 6715371534432717832222) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 14161526846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911047) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 138550545711156) (lf 16174686377) (lf 16174686377)) (node (lf 114912858317001) (lf 134150351650836) (lf 114912858317001) (lf 114912858317001)) (lf 140203773485263)) (node (node (lf 117108257235077) (lf 131953475846196) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 9150593972437638709312) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 801731996895559718) (lf 8120901705) (lf 8120901705)) (lf 134705544077493)) (node (node (lf 105014166282383) (lf 8855148807692109463576) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806208975238779568176) (lf 1004407181514620964) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 134155988795496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9335178535360133824700)) (node (node (lf 97318121808009) (lf 8264961087021922041886) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 1062937482117349384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835915977) (lf 3506487))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 33538930286643) (lf 136351656640566) (lf 33538930286643) (lf 33538930286643)) (node (lf 942163) (lf 97867272749106) (lf 942163) (lf 942163)) (lf 13577312605488510992432)) (node (node (lf 10268893319) (lf 1671244) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542185) (lf 1004417075240370184) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 97867943788586) (lf 761883) (lf 761883)) (lf 16712130743)) (node (node (lf 1315079681179164676) (lf 8855247886883911794712) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1613893) (lf 1004417077522071594) (lf 1613893) (lf 1613893)) (lf 1925351) (lf 3227907)) (node (node (lf 11879669901) (lf 9150503881753393463326) (lf 11879669901) (lf 11879669901)) (node (lf 59928551710733) (lf 7674593209172499939340) (lf 59928551710733) (lf 59928551710733)) (lf 7449976939) (lf 3342663))))) (node (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 15906349227) (lf 8855446048566051340318) (lf 15906349227) (lf 15906349227)) (node (lf 100344827939109294114947140) (lf 127552744914956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846266603)) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 9371864823832450269238) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 104464342564920) (lf 64327135043605) (lf 64327135043605)) (lf 132507192074449)) (node (node (lf 12282224791) (lf 2031736) (lf 12282224791) (lf 12282224791)) (node (lf 66524279119897) (lf 1004380791624548364) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608356753915930) (lf 11811618864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577781943)) (node (node (lf 11342749829) (lf 7379517368183718068248) (lf 11342749829) (lf 11342749829)) (node (lf 46734412128261) (lf 122607358115888) (lf 46734412128261) (lf 46734412128261)) (lf 7852597349) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 3288686631) (lf 131952670539816) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 801728704534691860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484331)) (node (node (lf 5301854223) (lf 1294366) (lf 5301854223) (lf 5301854223)) (node (lf 103915996995749) (lf 123158724870216) (lf 103915996995749) (lf 103915996995749)) (node (lf 974919) (lf 747687701855387684) (lf 974919) (lf 974919)) (lf 16577880243)) (node (node (lf 7969714099905612644488) (lf 131955086458956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551351550132) (lf 122605076414478) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810525) (lf 1044938474622779448) (lf 1810525) (lf 1810525)) (lf 136905574121688)) (node (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 12027736546106405347334) (lf 1062972120223285308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16443547845) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 4228177935) (lf 9150404814656219037748) (lf 4228177935) (lf 4228177935)) (node (lf 1712209) (lf 97866467393556) (lf 1712209) (lf 1712209)) (lf 7584211023)) (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 138553498501216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1630359) (lf 8781496945983028166692) (lf 1630359) (lf 1630359)) (lf 139104664576213)) (node (node (lf 1279072875734843404) (lf 138555109113976) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 105565935550622) (lf 122607358967856) (lf 105565935550622) (lf 105565935550622)) (node (lf 16980353229) (lf 127555966140476) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675347548)) (node (node (lf 31339370061833) (lf 98966650126366) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147973) (lf 1071979320014913604) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 3162411))) (node (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1378131176279400466) (lf 9298023803242437673012) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 132506252353743) (lf 1044925284241702948) (lf 132506252353743) (lf 132506252353743)) (lf 1144046262788341966)) (node (node (lf 954862087250813074) (lf 109963377180726) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220062870) (lf 9372026976508780085344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 1044926379994841126) (lf 16711885013) (lf 16711885013)) (lf 9298262528114529304756)) (node (node (lf 8191210140077751713934) (lf 7379454317788934766616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187618913452080) (lf 1004399485067329574) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1013431976714764496) (lf 14093884496544365527102)) (node (node (lf 1044931881915957412) (lf 109961766567966) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302231115) (lf 90169080578056) (lf 5302231115) (lf 5302231115)) (lf 136905372803273) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 15906250917) (lf 9372080983420424912926) (lf 15906250917) (lf 15906250917)) (node (lf 130305886871693) (lf 90169483231246) (lf 130305886871693) (lf 130305886871693)) (lf 16040943819)) (node (node (lf 11476787339) (lf 98966247473176) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 9298167919530025418806) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 1310776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 132507057856689)) (node (node (lf 31337759285257) (lf 123158187999296) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 122604942196748) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056413) (lf 11945836594) (lf 2056413) (lf 2056413)) (lf 66528306077753)) (node (node (lf 1026919682362613892) (lf 9371765728147973521432) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 1044957720908464176) (lf 125908377215173) (lf 125908377215173)) (lf 7315693637) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 4228259879) (lf 8265006128515753967656) (lf 4228259879) (lf 4228259879)) (node (lf 131405666967751) (lf 1098966279941685268) (lf 131405666967751) (lf 131405666967751)) (lf 139104396091597)) (node (node (lf 927828394254614662) (lf 123155906297886) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 123158993305676) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 7010555471708161441828) (lf 1777875) (lf 1777875)) (lf 68727329415253)) (node (node (lf 972865490711117960) (lf 136353267253326) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956087) (lf 1004417075643023374) (lf 69823350956087) (lf 69823350956087)) (node (lf 794717) (lf 12751192120) (lf 794717) (lf 794717)) (lf 8389615723)) (node (node (lf 57727112241189) (lf 8855446045267516456984) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 12617244732) (lf 13893165191) (lf 13893165191)) (lf 7449944167) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 9932570644) (lf 53331750412361) (lf 53331750412361)) (lf 8523735143)) (node (node (lf 5704458261) (lf 139649252048936) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407757334) (lf 139654620758136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 127554355527716) (lf 6510288981) (lf 6510288981)) (lf 139104933028021)) (node (node (lf 10551960965571011592206) (lf 6715326495137909162008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287656606) (lf 130856850292846) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 114361960628286) (lf 778271) (lf 778271)) (lf 114852565098911132447113276)) (node (node (lf 89464347826477860678582308) (lf 9150395795362336374814) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147913) (lf 1071984269629177960) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121) (lf 3326257))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 133602945163411) (lf 9372026952319524274228) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855446076609906966728) (lf 1044926383753330726) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856946225)) (node (node (lf 2080579607) (lf 123157516910646) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136309) (lf 122606285029384) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272217) (lf 104464745218086) (lf 15101272217) (lf 15101272217)) (lf 8121147447)) (node (node (lf 123708011454617) (lf 8855193843688383250456) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 1062972118746890278) (lf 106115557105825) (lf 106115557105825)) (lf 1013431976446263456) (lf 140204578824383)) (node (node (lf 1044931881915941000) (lf 131951999451166) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758980235) (lf 96766150443016) (lf 13758980235) (lf 13758980235)) (lf 9150666052579048063176) (lf 3473729)))) (node (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 15906349221) (lf 100066832859176) (lf 15906349221) (lf 15906349221)) (node (lf 8707854109071898132676) (lf 6936768483318561112078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224444023324234301610)) (node (node (lf 7453250302387237781643) (lf 123155503644696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 116561118134336) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 12751994942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1085498367919390896)) (node (node (lf 10330573028832560971784) (lf 113263120072776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723839311925) (lf 1071979316256817164) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826971) (lf 7674701316454277955634) (lf 1826971) (lf 1826971)) (lf 113643491687329514818043960)) (node (node (lf 100616656707719) (lf 113259898847256) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276964864197) (lf 122608297689144) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 6778560549) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 7449600049) (lf 8265096200508301541416) (lf 7449600049) (lf 7449600049)) (node (lf 113813078204559) (lf 8707601874500905631764) (lf 113813078204559) (lf 113813078204559)) (lf 16980484325)) (node (node (lf 927828394254614662) (lf 139648580960286) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322458773) (lf 131955220676686) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 8781451909986754379812) (lf 1777815) (lf 1777815)) (lf 66528305913909)) (node (node (lf 10671579283) (lf 138552693194836) (lf 10671579283) (lf 10671579283)) (node (lf 4228309023) (lf 14966439950) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 16375513144) (lf 8389369933) (lf 8389369933)) (lf 16980599027)) (node (node (lf 57728185999399) (lf 9298275989428408090648) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 1044957721847988286) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 104463537258516) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 112162266251316) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 9150539929242110165056) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 6936768496512700645414) (lf 6510288969) (lf 6510288969)) (lf 139104664461525)) (node (node (lf 88521357615247) (lf 7600770210677578252312) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356260913) (lf 1004396186398179364) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826975) (lf 134153572876356) (lf 1826975) (lf 1826975)) (lf 1139548161054703804)) (node (node (lf 97318121824393) (lf 7379517371482252951582) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 15839518828) (lf 128106595131529) (lf 128106595131529)) (lf 108807751488355205353373736) (lf 3522869))) (node (node (node (lf 900812293645844612) (lf 3441021) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133052988022930) (lf 113261912113206) (lf 133052988022930) (lf 133052988022930)) (node (lf 1080987069898670280) (lf 846773497706807344) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 62129722695729)) (node (node (lf 3691241495) (lf 139650191573046) (lf 3691241495) (lf 3691241495)) (node (lf 31339772715033) (lf 122604673761288) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 6936768498711723900970) (lf 761939) (lf 761939)) (lf 16712130803)) (node (node (lf 123158188531870) (lf 7527082313574408159256) (lf 123158188531870) (lf 123158188531870)) (node (lf 869299194305052832) (lf 1004399485335765034) (lf 869299194305052832) (lf 869299194305052832)) (lf 1892581) (lf 1148555359906676926)) (node (node (lf 15704875146) (lf 9371810767442782191646) (lf 15704875146) (lf 15704875146)) (node (lf 1679437) (lf 107761266884616) (lf 1679437) (lf 1679437)) (lf 9150666052579047833768) (lf 3227973)))) (node (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280492531852) (lf 9297978760649094119464) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854107422429315212) (lf 103363622961166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13429788193594314408036)) (node (node (lf 1171471) (lf 139648178307096) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 138551351017536) (lf 64325524299797) (lf 64325524299797)) (node (lf 974937) (lf 15973220462) (lf 974937) (lf 974937)) (lf 111830139851395719213236274)) (node (node (lf 88520954912905) (lf 138551887888456) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559221) (lf 1004393985898496014) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 129754318340146) (lf 2056395) (lf 2056395)) (lf 136905708437736)) (node (node (lf 126456052383911) (lf 136349643374616) (lf 126456052383911) (lf 126456052383911)) (node (lf 1026937276964839556) (lf 129757338239032) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638241445) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 7449436199) (lf 9298167911833444024360) (lf 7449436199) (lf 7449436199)) (node (lf 8191291231262545068174) (lf 8560036929110215540756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1957999)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319459988) (lf 138552693194836) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827015) (lf 1071946878650089508) (lf 1827015) (lf 1827015)) (lf 112434528969722038816768052)) (node (node (lf 4093812749) (lf 139653010145376) (lf 4093812749) (lf 4093812749)) (node (lf 106115691372703) (lf 122606553661476) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 9002866895261339729980) (lf 15101305037) (lf 15101305037)) (lf 1144052860663513322)) (node (node (lf 57727649128485) (lf 92369580261406) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 14966833214) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040911015) (lf 3326245))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817457) (lf 139650057355316) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573325) (lf 747687708834709540) (lf 123709085573325) (lf 123709085573325)) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 136351522422836) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 9298167925027583557696) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 7674647266661679644710) (lf 5973286937) (lf 5973286937)) (lf 9298276040563618513108)) (node (node (lf 8191075032088930599054) (lf 9150296712871999160344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806208975238779568176) (lf 1044957720103157796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1585320401457348696) (lf 1139544861982818492)) (node (node (lf 128104984289445) (lf 9150404802561591132190) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 10738532360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835915945) (lf 3522871))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 138550679928886) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745107) (lf 846774597218435122) (lf 1745107) (lf 1745107)) (lf 13577312605488510795824)) (node (node (lf 12282175639) (lf 1687630) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542169) (lf 1044957718224109576) (lf 35737953542169) (lf 35737953542169)) (node (lf 679963) (lf 103365502009386) (lf 679963) (lf 679963)) (lf 17114783987)) (node (node (lf 1315106070263562277) (lf 9150395792063801491480) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 46734412161093) (lf 1044957720505810986) (lf 46734412161093) (lf 46734412161093)) (lf 1990887) (lf 3252619)) (node (node (lf 15906250923) (lf 9298077834343338311710) (lf 15906250923) (lf 15906250923)) (node (lf 59928820162629) (lf 8560036924712169029644) (lf 59928820162629) (lf 59928820162629)) (lf 7315742795) (lf 3408201))))) (node (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 15906201741) (lf 9298167906335885885470) (lf 15906201741) (lf 15906201741)) (node (lf 100344237589254090412032012) (lf 129751768203276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726091)) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 8265069186607118663734) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 127554087092280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192074417)) (node (node (lf 12282159239) (lf 2064508) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 1004393985764278284) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 103365904662576) (lf 1827037) (lf 1827037)) (lf 9372063017957968363702)) (node (node (lf 15369314469) (lf 7527091320773662916632) (lf 15369314469) (lf 15369314469)) (node (lf 11953940561512800755716) (lf 950362887279837232) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7047258181) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 4228259883) (lf 136350717116456) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929432590) (lf 87970862792724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15906726093)) (node (node (lf 113810124955787) (lf 109961766567966) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996995733) (lf 131954818023496) (lf 103915996995733) (lf 103915996995733)) (node (lf 581655) (lf 8560036937906308562980) (lf 581655) (lf 581655)) (lf 16846315699)) (node (node (lf 972865490711134356) (lf 138552156323916) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 1004406080526581774) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1071960072789655608) (lf 6510321749) (lf 6510321749)) (lf 2056315)) (node (node (lf 26940786663461) (lf 9371846792941266337816) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 1071979319478042684) (lf 13893181639) (lf 13893181639)) (lf 16443547813) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 7449600039) (lf 9297978767246163886132) (lf 7449600039) (lf 7449600039)) (node (lf 44535523156041) (lf 846758097833099284) (lf 44535523156041) (lf 44535523156041)) (lf 69826438324303)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 139653010145376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023575) (lf 9002857874867945439268) (lf 2023575) (lf 2023575)) (lf 139104664576181)) (node (node (lf 10478164998019837231116) (lf 139654620758136) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 139650863194294) (lf 14966587448) (lf 139650863194294) (lf 139650863194294)) (node (lf 794719) (lf 129754989428796) (lf 794719) (lf 794719)) (lf 14020088513050675347516)) (node (node (lf 57728186064937) (lf 7527082316872943042590) (lf 57728186064937) (lf 57728186064937)) (node (lf 110514274869385) (lf 1044957723055947856) (lf 110514274869385) (lf 110514274869385)) (lf 66527500755017) (lf 3211569))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 1378164161628233746) (lf 8265042163909842763828) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 123709085556937) (lf 1098968479770247204) (lf 123709085556937) (lf 123709085556937)) (lf 1144045712696983758)) (node (node (lf 954862087049461892) (lf 112162400469046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 9372081019704308629600) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 11140530214) (lf 14564368537) (lf 14564368537)) (lf 9298276040562678857908)) (node (node (lf 106113677910169) (lf 7527028270378879615000) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 122606687027238) (lf 106115691421873) (lf 106115691421873)) (lf 8302034753247350751392) (lf 14093884494345342271550)) (node (node (lf 8560081976655523119240) (lf 112160789856286) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328513094859710474) (lf 6494001586253917896712) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 136905372803241) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 12685025421) (lf 6715425583125804515368) (lf 12685025421) (lf 12685025421)) (node (lf 130306155323589) (lf 6936723447322287325198) (lf 130306155323589) (lf 130306155323589)) (lf 16040943787)) (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 9371954895824997842998) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 855787294031331388) (lf 134704470204565) (lf 134704470204565)) (lf 132506789224625)) (node (node (lf 10330428896601853558792) (lf 131954281152576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94300641405253634983526424) (lf 950363984375562252) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810587) (lf 7010609522600271380530) (lf 1810587) (lf 1810587)) (lf 13872496543863466164312)) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1071979318672736304) (lf 117111478853765) (lf 117111478853765)) (lf 7315693605) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 3288653839) (lf 8855301938875533361192) (lf 3288653839) (lf 3288653839)) (node (lf 114912858267791) (lf 10738630676) (lf 114912858267791) (lf 114912858267791)) (lf 16980517101)) (node (node (lf 113259295359110) (lf 131951999451166) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702322573461) (lf 136353133035596) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827033) (lf 8560081973902582349860) (lf 1827033) (lf 1827033)) (lf 68727597867093)) (node (node (lf 253979) (lf 138552290541646) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 1044957718626762766) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 15570108472) (lf 6241820749) (lf 6241820749)) (lf 8523833459)) (node (node (lf 31339370061863) (lf 9298167903037351002136) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035941177416278150) (lf 14966816828) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7047274535) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 4362477609) (lf 112162266251316) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 7010609506107596963860) (lf 62127843434569) (lf 62127843434569)) (lf 8523735119)) (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 139654889193596) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 134151425392676) (lf 5973385289) (lf 5973385289)) (lf 136905641205973)) (node (node (lf 10551960982613777399830) (lf 86871619387416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650796011678) (lf 1728672) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843423) (lf 114362363281476) (lf 1843423) (lf 1843423)) (lf 14020088509751603462204)) (node (node (lf 97318121824421) (lf 9297969747952281223198) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 15571083368) (lf 128107132035269) (lf 128107132035269)) (lf 108807751488355205487820840) (lf 3162419))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 100067639189650) (lf 9372080995515052818484) (lf 100067639189650) (lf 100067639189650)) (node (lf 1008921229322191048) (lf 11141382182) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 62129856913457)) (node (node (lf 3691192343) (lf 131953610063926) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 1004392885984198664) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885001) (lf 114360350015526) (lf 16711885001) (lf 16711885001)) (lf 8523800691)) (node (node (lf 105563922088088) (lf 6715425574329711493144) (lf 105563922088088) (lf 105563922088088)) (node (lf 869299194305052832) (lf 1071979318001647654) (lf 869299194305052832) (lf 869299194305052832)) (lf 843877) (lf 140204310388927)) (node (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 9127264264) (lf 15772278987) (lf 15772278987)) (lf 9150666052579048063144) (lf 3506497)))) (node (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 15906152589) (lf 7527091329569755938856) (lf 15906152589) (lf 15906152589)) (node (lf 8117504253868195217548) (lf 97866064740366) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613)) (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 13154648132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085497268139327664)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (node (lf 8389140541) (lf 14966423564) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 8707718984583891894322) (lf 1728715) (lf 1728715)) (lf 13872496543862660726840)) (node (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284611965060) (lf 116011630624824) (lf 954875284611965060) (lf 954875284611965060)) (lf 15906709733) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 7449485327) (lf 9150539916047970631720) (lf 7449485327) (lf 7449485327)) (node (lf 131405532717199) (lf 9002749779680795328532) (lf 131405532717199) (lf 131405532717199)) (lf 15906676941)) (node (node (lf 3422740499) (lf 98967321215016) (lf 3422740499) (lf 3422740499)) (node (lf 846776247694688404) (lf 123159530176596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728711) (lf 97867541135396) (lf 1728711) (lf 1728711)) (lf 68727329300565)) (node (node (lf 10671579275) (lf 131956428636256) (lf 10671579275) (lf 10671579275)) (node (lf 8523341879) (lf 1004399483859370004) (lf 8523341879) (lf 8523341879)) (node (lf 761933) (lf 8560145037491505184828) (lf 761933) (lf 761933)) (lf 16980599019)) (node (node (lf 57727112241161) (lf 9372080980121890029592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1062972120357503038) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863) (lf 3227941))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154984) (lf 131953475846196) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192781) (lf 129752305074196) (lf 62128917192781) (lf 62128917192781)) (lf 132507192058063)) (node (node (lf 117108257235091) (lf 113261777895476) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 9298113881832055013440) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 8560081975002093977638) (lf 8120967257) (lf 8120967257)) (lf 139104664461493)) (node (node (lf 105014166282395) (lf 7822131139562495524888) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356228145) (lf 1004399484933111844) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 127557308317776) (lf 1843297) (lf 1843297)) (lf 1139548161054572732)) (node (node (lf 128104984289447) (lf 7527091324072197799966) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668971721) (lf 15973736558) (lf 128107668971721) (lf 128107668971721)) (lf 136905372803303) (lf 3359031))) (node (node (node (lf 900812294652502150) (lf 3506557) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133053122240658) (lf 123157516910646) (lf 133053122240658) (lf 133053122240658)) (node (lf 1080987069898653896) (lf 855780696961564720) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129722499121)) (node (node (lf 10268893331) (lf 1572928) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 1004406080123928584) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 7674647268860702900266) (lf 761931) (lf 761931)) (lf 17114800375)) (node (node (lf 123158188531864) (lf 7600869289869380583448) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115624206496) (lf 122606955462698) (lf 106115624206496) (lf 106115624206496)) (lf 1925349) (lf 1148553160883421374)) (node (node (lf 11879669925) (lf 8265042151815214858270) (lf 11879669925) (lf 11879669925)) (node (lf 59928551710789) (lf 127552476479496) (lf 59928551710789) (lf 59928551710789)) (lf 9150666052578913616040) (lf 3293509)))) (node (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965000844) (lf 113260972589096) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898083468) (lf 104463134605326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13429734148749317144652)) (node (node (lf 2080497675) (lf 92369580261406) (lf 2080497675) (lf 2080497675)) (node (lf 64324987297813) (lf 139650862661696) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 16375873652) (lf 729111) (lf 729111)) (lf 16577896691)) (node (node (lf 119307280490633) (lf 139651399532616) (lf 119307280490633) (lf 119307280490633)) (node (lf 139101174472885) (lf 1004396184921784334) (lf 139101174472885) (lf 139101174472885)) (node (lf 1663131) (lf 134152364916786) (lf 1663131) (lf 1663131)) (lf 136905708437720)) (node (node (lf 126455112851590) (lf 138548666662936) (lf 126455112851590) (lf 126455112851590)) (node (lf 1630279) (lf 130856849883192) (lf 1630279) (lf 1630279)) (lf 16443613413) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3228009) (lf 2617368583) (lf 2617368583)) (node (lf 4228210703) (lf 100067638165556) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125297806) (lf 792714902036152340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826572574823)) (node (node (lf 12013707411) (lf 109962437656616) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1098968476816965668) (lf 2023647) (lf 2023647)) (lf 139104933028083)) (node (node (lf 1279055281267048460) (lf 136355548954736) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 140200686117047) (lf 122606687879206) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980386013) (lf 104466221613116) (lf 16980386013) (lf 16980386013)) (lf 2072701)) (node (node (lf 31338833158153) (lf 7379454321087469649950) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 1004417079266902084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577781927) (lf 3162407))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 7822284277342989189172) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595533) (lf 801730904363253796) (lf 132505178595533) (lf 132505178595533)) (lf 1144046262788374758)) (node (node (lf 117110136283269) (lf 138550545711156) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 9298276011418640646208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 8560090982201348735014) (lf 8120901657) (lf 8120901657)) (lf 9298276040563618513076)) (node (node (lf 8191210140627843104918) (lf 9297870665461944008728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702584) (lf 1071979317867429924) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1585320401457348688) (lf 2089087)) (node (node (lf 128104447385737) (lf 9297978755151535980574) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 6125057697579801018376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803301) (lf 3277113))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 139650191573046) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 1098976176351641650) (lf 1990867) (lf 1990867)) (lf 13577312605488242360368)) (node (node (lf 10671546515) (lf 1736788) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023605) (lf 1062972116733624328) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007691) (lf 114360618450986) (lf 1007691) (lf 1007691)) (lf 16577880247)) (node (node (lf 1315106069458231300) (lf 9297969744653746339864) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 55531042054213) (lf 1062972119015325738) (lf 55531042054213) (lf 55531042054213)) (lf 1990891) (lf 3293443)) (node (node (lf 11476967565) (lf 8265096195010743402526) (lf 11476967565) (lf 11476967565)) (node (lf 44535388872717) (lf 103363488743436) (lf 44535388872717) (lf 44535388872717)) (lf 7315742763) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p25419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53a763c3330a96190c12983610fce21f43d3887b029e12a43b34de188fa3782762ce6101da20cc0a787b18fe61ec2761cc8319220a546314ec18a421d5a75fc8650fb13af629684d91cc2044475dc82b1d7321943cb4eb78df21bd42c04eb59ada398a70cce19029d3ace3f387ef10fa20c43d3882f029e13ec2ae4e5b865a396c7334e159c2a21ea74cc54b0a5a3a62758c5530682057c29087729d073a0c3d34eaf8e761ce42c04ead88fe1ce43544eab8f5e39cc1b04ea988fa150424a4ea788fa1252752c38b09213a8e1938e5298ef32141ac8c769d43094c1b24e9f88fa124274ec831105d3a6e05f826e9d33136473b855c9d2f050c705c79f0f2935d609780ed1c16053a03ccd75022101de03b800500f13a5629f87569c5f177c7174d938b66165c6c94e93893e1572748cd13199209f46954e8f8d861b442c04e8d84a60d8a744c6f70aa61afc36487331d113a2e0668e3788f238da744c7711d0f194432a85809d0b13cc0934e7d8a9639f2741c87d104d38f62a58e3c9d03155419e8e7f820a057a73ec55d104e21f471ec7a710f638f273dc4f31c59395e2a58e569c7f14e471f4e5f8a9e397a721c4d308f2390a3eec7f30fb939e66b08e7786be39d64178e7390621fba738c3151c1d391627785e50e45203e722880e9cdf209c736c87d10f539ae2a2862d0eb139a618b8e0e9ccf152c379832d0ec539964138d609cc7152c37983390ec538fe1998e3e9cc313642ae4e5f89ca14ec2b44e5d8ec6396e43d887d0fce0d7a72cc6430ec9395e2958e0f1c8e21c424e88731052157272ac6f3065a391a71cc54f1c71394e12983609ca30e9c1f04d839b061d22727c87310e1393643a88110915392e40a883110ee1d223fec80f10e61ff271ac4f31c69204643288109c9314cc23c84cd091636246b04e478a961ca4707876310e23916439887e9c87122c0888e41901e21cc3ca4e3f8a961ca4707887110e61ea443f8e3d829e12a43b14e3b901e21cc3d44e3989d6388a71bc48b102221943d081429c6b059c07c81269c6716cc3b84e318e9215746c1cd8310e138be37b85530bae160439d86510ee138b607e81269c5711f43678d910b0138a635f86c90b01389e41887ae9c4b1bec38f479f90e61e7a711c53f0ad13886263871e9c3f1c4c70ec82f1062219a70dc32b1ac638661af8e178f4e385643e87e69c2703f438182e09c23154c37b87729c1f1ca43a44e0d825e358c705c1431c131e9c703c87d0f3936ce2a78db29c0b1bdc701c6d31c03139438f4dff826e057a6fec02302fd37ee2a0838b092537e62e085bf099137de38187729beb15fc06182749be715ec6f8c047033d1e6641887989b9337243da440d881a08626f7c5bd0cbd37b604885229bd713bc2644de98b4a1b7a6f3c5b903ae372a2fbc4b1096617da6f2c5b30cbd378e05f82af1b69378629d84949bbf1bec3fbc4ef0bd61c82209c8250fed103620684130a4537762bd857f0346003413b4ddb8016003c0d1857d04ed164e2c9829b02f9376627184c89baf16642f84dd5806a123c0734d938d0217c2392c0351b251c7638e84b30e4920fe42e883e9ba701340d1478d90da1e326e8c33f0cbd1f3e2bf865e8f371844291478590d61f3a3aec7850f351d563aa850d0eb9373e02984c89b9b16cc2f8485b909e216a6e5c04d033d372643687c6909b066c0ce800b0af607d23c1c78310991efe43587be9b8f00dc2d4818c8f83211430f477d8efa1f026e2c5730f0620f26e1c04f087216ec1d74dc18c7636fe30286070a4506662c080110332160400887051b7b041c1724dbb806e16a41cc47c5806e16a41cd441f90d61f1220cc41f0a1610626dcc84b0f2320943c847f590ba1fd26dbc8490f6f21743db4db58d4609d241bc77d106e15ca6d9c53b09c2159a6d8c87d0f4d36be2cd85ec903716843a940b389561eac432881a816302c400580b29b5b1a8c15686e2925736bc6d68455088e24aa6d7cdad1232112c48a4da791ba24ce49986b9128935566d383b71aa936b64908925089e244a6d5c1eb03c616742f64da98d46166436e4da797de1c345fc4da5811a368e30481f49b4316f430186669b3f1bac38b83631b3b218c43287ea8bef153c2b187710a3a10ea2fac5f70aea17d26cdc54f08fa13842644be38366069c5f14d998a9e13ac2b444418aa211021e9c3d3078a13226cbc60f0cc12c3e5878b11099135ae6b581651b2b04dc00843e38b5e064a1eec3e309620f726c9c48f0b4a0e726c8c60d0c16148a6c7c3ef0a46182c2214d8d89e204a26c5c4f10255362641485d590e6203a2e9c5d50ade174a6c3c81110ca1e826c2c79f1b0721cc4144d7f8df21bd439b85808ed7154c264876b0a4535f62748461074e35f46bf83e107de16cc2f4865e9b03037409444a38952128c3b1445b8aa20e9c1f4845b087935fe2a7846108830e9c2204d7d874e153c230843c9af7153c233853d0ac935e61f484149aef1a9c13a46658c1e07d2331c6650af6198a6bac7a710fa1e4a6b9c703069535c6279812a9adf1d8c6b6c7af10622212096c7050b01048e09684b5024535ae07f813502c935a62cc85ec9ac715340978d629acf189431a85809acb137c17c87129ac70cac6af4d618a8e1334293855c9abf03d40a74089810a02242914273817e09ca6aec02d0135) (q (ReplayFast.packedGroup 6 0x139c6c041518a9a05422b0c5470ac1108e2a48422891711e4245448788f2121a246c4790919157e2a3855e8ec7152c3b1414d8a9a05320a9c54d02a51d962a587648ec3152c3b047698a961da2213c549084d10862a48420884b152421247d58fe61f523d1c8310f451dee42e877a8f0f21743c347b590da1ed2410c86d108d1f0e43287c290072194431469d90e61a723c0c8730f011fee43988028fcb21f43fd43a58fca0e9240fc7e510851fe63f287f88f1320943c447df909e1f7a40ec86b10391a7642b869c8ae720e42b9481d906a15ca400c83b0ae5141641185048ff7207c282478190421412255c81d09550f9e40083e6874b1fec1d240038f02000a3bdc77b000515662a385589f4b03d40a7c54d029d156e2a3855a9d4b138c2a08ea49f4703e40af47678a961d9a6b2c6ed1ac90e362a1838c9c67154c7194f5b89e63d6a6ffc5551bfd388e2a98e229b5b169c6d646a988fe1aa2062c481018915ae2a7856a8ad3153c2b445678a9e159a2b2c54f0ac9126623e8498892711f4249449788fa125a21ec551087915b62a7856c887f154421f443b8aa210ea221c55108851de62a987788ee3154c3b847758aa61dd26b8c0fd1ae1058e2aa816282bb15540ae415f8aaa057a0b0c55502c11dce2a987728eef154c3bb4f8989d23e22708c7331c213e8619f8f029d5b1bf47564d7b89d235ea7cfc71f0e3a3c9437a8ecc9f3b1cec39c86551c5e3a3c38e41658aaa05921d4c3a909913e6e1f4841a9f3313bc7cbc5e50e353e561a185069f2715f42f7438d88fa1b541c64e338e0238ca7c8c7331bed188e3118ee89f1f15441d384c89f1b0cdc737429f852e0a7c65c4f8b820a0b82726c6b91c993e262a7853d08ce159a7c3c54f09de11ac2b64f778d723dda7c2c12f1d69393623c8539063239327c1c81510ed3e06355871c9d9f153c7674f7f8b3a17c27bec0fd025139363a480d31c993dee37b871f0e461b0c7174e618a8e39827bccef30e291e9e43e87a71db53dde29c83191e8915762a3855c9eeb04bc76d4f7385ee1bb43894f7182d2049a16fc6eb0e5214e418c86b105be1d22780c0dd1e0136762a680ed029d0d766ce835c9edf031c7534f6d818e049a7b5c7370e6a160279ec7eb0fff21943ff4ebb9e7a1c72739cebb021d1e5e3cb88650fd60d7a3d7c7af1ce60d6a3d2c7f30f493da629f8ee490f721f42a5887b0ec53d9e2a78e229ceb0bbc73a4f659c3a1c5a7b1c6fb1ec31b3438f4f5f89e61c7a73ece7d093e3d7624e8d6e9eb71bec3914f598d9a1c727abc2f71eab1bb438b449589ce12526fbc555068637da244c47909113d4e18980cb1e620d927a8c0cb0a661ad47214f4f8a9e05bc2b44f4d819a390a70bc54d1c2d1f663d588650fb23c9a7a5c6031dd10efe1d083be9d2713947494e378a6638da7a4c2ef04aa0d8a7a3c7230b6e13227a2c0d31c6d3d0e37b871e9e83034c0a1477f800620943bf4f3f8a5a04bc762c54d1d89125636c84949e7b1a043aa4f3b818e050a6afc54d0672357a76dc54d1db52056418881490a3013c057480590fa201208ac54b0dd62142087c115093e043a79cc3371e4d3cde29f8ef58a9e05a477a48518c8619fc3b38e6d10a13cd638d8ead1c5d3cce28184f902853cc60888f2f9d721faa749c47d1d253cb624f849d05993cae23c84d101a61ad4299848a9d4b11f47524dfb88fa37ea73ac24f06520d6a42ac5471dae39d4786485390aa214a710c4b51c413ca62a2862d0ea53c9637c85d70e353b9e2a287528923151c773438d871a124241ec6cd0eaa20f438f4e938d963a4a76ec4d31db9125623e8543092920f631486231d6d1f461848f24816f15cc05b883d0fca1f42793c1910599110623184409dcf3b9c76b4f25849e0d8a791c0cd02853c86076832f1c33153470c4f1f88fa1252438c6eb0e520cc472e42df8e260b7c4384f1d9c9e1fa2705c53901963b2c70581109adf152c6b74f1b9de61c4a72ec54b1cb93c663948e3186321ac47184f17898a130c1704f158a861d6a789c3e90a453c4636285809c3f135c6b086b51c3d3c3e06c80109e1b0bfc785c31306bd39be2a3852b0e5239ba784c0d30a661ad471b42df90e6218216ec2dd098e0b7a783c7a3106221da782c533019a03b47214d6f9ade053a781c7031dc13c0607e8eff89ce049a770c5531dc13bf623c86af09153bee29c84df0d5e3a2a70bc14f1c2e0d8a77cc54f1de93bde21880b09deb13b42b44e7f9c2a0d82283c50f0a0e39fa779c5d510c13bc63758e469c63151c26b852b1c613bbe23c837d090d1f5e43e87d69ddb21843894eeb9cda217a40cc87d103212aa774c6fd0e021602773ce7506c5398e2818e629dcb153c23584e90ac93b8e1418c608fe31fcc3f8480990aa2022770c7330ee53b7e194835e9dbb03340884eb58a9a0ce475a4edb866a357a76cc31f06f13b5e26b852d0ab939be3b18e6f0ab902de16382cd016e099a24ac0dd09293b5626d85c90e2d39662a5833b1cb1156626a84590ab13b4e2dc85f0969b198c5a64ed18e52398a767c53d08d21592766c5df1c7a1602765c0cb0632050a71ec6230e6e1d4a703c1431c0e38f2764c555067a3b2402181629d93155419e8e811bfe04d40084eb58e523ad46af4e938a861252730c52d1cc120be3f387ef10fa20c43d3882f1d26) (ReplayFast.packedGroup 6 0x438604381f49fcf13447f350758c5e1d62548cee10e661bf43ab90750eb1291654886b9148901e606684d3025e01e2802d0050ad212cc25a8eb0a00b143c2868341200a0d043b950df819630ba858c53d21613de62688f79091543760668c2e9e9b14cc0778f4ca1b704bc6ce40b3874202ca848c0cf2121392e1f9852280f303d403c8fa48fa7392c24542a189161f4c150478f8f6e1e3a86cc62f0445042605d8108a1af0cec4e950d58b920452869c335066e27ca868c62f0435433e07680791b39433627c855c87af0f5c1e484c88b6f16dc2da84c8a197149c24549a3899a134c26789a2a12f166484b4d899b12156a864c5550aa60d3a863c6eb0dda23d2862c0ef02212f665ea874317b1430e1be84889f073e0c70750c18d6a237a85fc713217b38742ad50bb8dd61bb454750b989be200c75c871709520442848c531212142de232856aa16b13ec27c8d6ea167096411147dd8fba221a3e9c8150fa542c6234856aa15f13a42b449ab8d6a1ac44d5485d865603d442e835ea15b14b44118d85207d42ae03780fd1b1542a606588628c471dcc3ba86fd0c463a1c36b8754a11b032c8464d798c5a35e2853ceb91db9362643d882681d3362479540e581d2002407250a5819a218a848c0ef0d7242427cec6f70ee63e743bb50a38b72068a7d7c33b1f5d42860038072a13f13ac712509d9abe389c44283390de63eb284dc0d30d6a0bb478d50738a7e41ca84cc14f1c76122a839c4eb20e520de06582eb10c50f9e41b83e6a12f165c3aa50958e523932849c7a7104d42461758e429c3f0c1470f508f863e1b341b8868d8d1a1d52846c2eb0221422e73188268d1b1a3438e508980560e72843c25f06e14216052814ca107149c2ad50819d06358283fcd6d0ecd41ce39986f71c221dc41b48f430e461d6436486bf0b6641ca7c6c6f31f1941f637d8f43067e1c8c3b987770da241ee2d98eaea0f31dcc3bb8f430e461cec39c87db8b6616642c046538fb63afc71388810ca541de3758712a0eb167c37150738c061602838c30d0b961c62837c5eb0e450b2e0a58170822720ac75c88270fae03bc0888113018e015c15d81eb04c6063c165506d867e3abc3b9506b83763412834c7f90f79419e32e865b0b0141967538e9f0ea6036c831c5a10731202e3b887730c7a0c9c4058426814f04dc053815c9abf04bc6af5061825e053a82fc3af0991417618c905b81a6314a779cef30e1d202e40587b102a1416637086b901a60c6462850578b3235a482ac57d0dbd414e2d28394a0a31ec4434504fa07e36142ae504d9d3a1572825c6a10dbd41261768712a08f03f40955045874e10ea821cf6b0ea541064148fbd8f3e393c7de4f3990061ffc79c503f825e050a81ec6590ee1188e3148622a07713cc8199039898e049a81bc5e71eb140d62d2839a9d9b0e84766503389e640c62f387229f87149c266845306fa3f0a7e3cfc7091535e622f8d788f8320743e0502f8dee1c8a816ce830ab540ae39990298dee1dc2813c4b1098a04a2812c6f31f7d408e2f18580a04313cc09445a98b520e726d4c2b71b520af280fc4c702554076404882ca03703e40955019874e11ca80bc3270c7a1de271fc4e11c7d405602381e4a02713a4235856ca0230dec3558e9ea01f14f46cc500d8686057a78dcf1b0915402e0188398a0133e0c3a250079c5607b2802c4c702bd400e2f3871ca00314c406786b90915170e0cb87050b853ffe38183430ef11d8639486eb0ec13ff60398ffb801a03827fcc6ab0e3d3fde3b98771064e18f40a984251feb20243d64ff3860a04447f8c4a90e251d8632087609fdf1054018839a9fdb14fc2b24feb9c82043a7f4c3eb0b013f9e79586b51e353f9637f826b0d513f8e27f87609fc3140c3b14e639b6239b4329ce631abd0fbe2c083ef0ca610ea7efc7291fbb1bac3b04fdb804e01ca7ecc00f01c13f5e2be86dc87830f043fec7fd090d031608080c49fab1bac3b14f6f8d563dba7aac2f91ea93f4e3758e6e88470e842114fd180560e5a6b5c1071ad53f3e27585649f9b03b4097814c9f97149c3578d611b12121a7e4c52d0aba04bc4138db102993f1e2ea88290ab93f1629386b51f653f0e24485d51052156a7e0c6eb1f7f1ca43b14fbd9e661d227ddc8750e91031613480c49f7316941cc46e78a7e15aa370c6e70af21b82776c4d30d5e14c42458e430baa12a47764fb789d615b26e4c17f1b92095a7dac3e508453ece2ad8d8909153ec607f80c49cd316f40d148018a6e033476e837d1cd11dfe3bf88009f5f367471388851f5b190c3b34fab8e061dca7d4c59b073136f60ca8dbc9e733ce43874fa78a7613842b24f538c3619e27a2c5c907813ce625283ba9daf1ccc3b84ecd87ca1082765c2ab03a60b8a764c79f10713af626187229d6700d41cc477b8ef60262745c643066e1d9a734ce4109111dee3bd878e9c7f14ec2b44e2b804e00ac2494dfd820e363e02484c89b030e4474f4d75818e125a6b5c10100212f8e2eb8ecc90fb1b04715487385fa3d4a436c4f31ef521ae2998f4490cb041476448638a8e3af242ec5471d65215e2a68d74909f14cc745482f8a8e20ba423c5551ad5210e3798f3890770c5c71f48398a723b2a41ac5511b1d0a7e14e829e906316546fe48258a7239a2411c5471dad06c60d88be28fe7))) (q (q (ReplayFast.packedGroup 6 0x92c5914b39937a0ccc5154a3195fe2ce45e98bc3091e28c268bcb83047e34562a8855519ff02c459a4cfb8aa2154c340866299f3337c5b046278c4e1602056c083015932ce2a88553196533de5a9822f16ad32ce3078cb299d315442a9860f0b66199a671c33914293386097852d0281337e0c188ba99bb153c511481b8da6206a66dc4cd2105331e2aa89bc996716f43334ca3845e2d8a620c043015923062a8854f118a230c22488c0987b16f46e54bd5803a05ea5cdc66d17aa08141158b82816b15442aa808d009a02d2163c2c717362e140de8b58982f172c12882f71a053016279872296bb0a3c1498cc6858f0b1c5c681c116ad0b1e0dc81c716b90b1616384a905892ff608c810897cf005c0bf4be18b1e1fe45efcdb70c3d2a2e2d6858921fa1fe600e817e8ae336ec1cc802b03d915be2b785710c3d1e2e3fc878a950713b40b68126898f131c3b887730b7a0b640d14a41804a446a51bc5990b66183c6b486c10b0128d6301863a946713942a186cb1d3d195e32b83ab087528c61ea859b00560e6a40dc4f301ba3aa440d84969433165c2cf871a811702f40458010942f136c2e48f3891df220c44288091d3a108424d855a8bc7178c390481b8df603f43f0c72102521d46015859b07aa0e6238ac2eb151518ce429882c8637444c41643038b4216943aa41b7836e06f40d981c917bd06de0db81c3035a2f9a0dbc1b717c109ce19083710fc21d441908ee10e021bf437484b30e6638447d0831b212e1b5460b825d0c66359c12c87590eaa149429f86ab0dae169c1108c4104e60c0c45b88c71432034c38a8a33142e0bb47bc4715918a232440d88b884e7337c6748bfd04e604f461e43038a7e1494181819111dd0c0e181819111e10c0e0c883030e2a30146a28ccd14822a0c146813d1ef10c0e5218a8906063c2238ac4570e2a06a46664a19946e28c450c8a3510370bb440d4c4186421ccc3a887751f42441c3328007001e039c6208a11196e311414c8d129883310465181c119b531060d681b5196518ce2a286330eb1305e12e87331dc20c6c19085770fc21c043ba86350eaa1b5c2d381fb0cc231042188fa1220e1d4467d8fa1220e1d44671823b182d310619087511f421ccc3ac91071a2615142858ee1098610f404190bd005a32dc4688299051a31023f1c2bd017e09da18dc7e10ea20c8477087010dfa130c25987330eea38447d0873f1dd2419c74385f90c06183c3ac87550a8614fc2a286e304b217bc67b831b04ee003c00490bc8637344c371835108e6337468d827906361f8c3c18cff1a2e338411c8cf899ff160c339861c99ef36b42398189073a0f6c4958cdd9a2a337411c8cf68fc30c847708fa11a4a1f82610c007001e038a5fdc005001a038a40dc4d708ae42fa3f0c701033905560aa808b01551d461908ee10dfa1c043999109103609e41908ee10e021bf426184b30e661dd47088fa10e7e0d442a1853f0a8a1d440c1818903160e747438ee920ce2a442fc860f033a0dc4105847307b624ac6a68d4306361f8420f8cff03e201fc11c8bfa8ea3206c131832118421d4415c4c218642098c40d8ee10e661dd43aa86d718423ba43078221005a0ada610c3210e661dd4610821b04463ece30790e09843206c19087550dae1ccc3ba8ee104b2097461082210c1e3ba2610cfa11dc21c040ce8e1106422a4440d87550dae15142a1839d0a7e1bf426184b30e661dd40fd809b0106419c23983db184133be2668fb2984324ac2398cff19de08ec61050bd8136088240dc81b1e97097489b481b8642206c692c25906e1206e40d853f0a86149477086e91f4244ac6928f4b120534967088ee10e020c8440d853f0a86149437e86e91f4244ec69282ed06062852692ca91217a349289ec16702bd42f685e913d1ef20a1489d513d8d56359c3aa50bd956e2ae47b28a208e2b135c85e8714a27728fc52c8a571422295489cc2f71ec944de1908370a26b11742b2509b82da3d9a7a5cf4b0b9628427a5c5cb1446285451084d721352a4684b85ee90370c8477084b30e661dd47088a910eb23d2c36ac5430daa206c74f513389a221aa898c19119cd44be0338010836f06dc6504f6589ae172c7b2855ca25b0644635512b9c222412894c12f207e1e9c3ce5127801e039a784c0d31ef1374e2688f08829316f46e9413f827e13ec0a451258b6a1c1a891c4d70ab918a62a186290daa1d4a27bc42509ee156a890c5290ab5447e29484570ab54476018911b8106026a88cc0870135445e0198037092542d607a86ed09ae0ce485a908ba116157288ac3271e7d44364018eb92219444e429867ca0a341446b2511189be0442886c4df221a3592887c4ff084144367b78110a217138429d907f9d3e41fc75351099ace1d62883c2710d4e1a943b951059d4e3a7c05f907f806a03826afc33920fe357a881cdf9034537ee2718dfa82c300b40188492820703fc0b1816102063652880cee90eed43fe04180aea1fb174440f87bca1f704bc8498d60a1f3023433250f7896a13141ef5081a1023e9209acd651c3a398207fc13501fe057a87ac6b91c913f1e2938fc6a1e741a41c34fb1826a3ec2878c5450c721d62420c5d100be1e2442050ef81de42a286fd0df132d43b62188472a1d703bc43150e9804a026a873c3e50849439610d90e38446) (ReplayFast.packedGroup 6 0x107e59f8227833a066c2dc804715f90846023819a83df00840f7820d041f06945c98ba3038a071c0d78b03179e02d45b941ef804212fc260802b055a43241718ba303de2e4c1b58b5083df06940e281c71606011c0cf85b9179d02d602380ad8b72067a015cbd9175d00860158021044e0c9c056402b816a07bc12e85510aa6198c2aa80b1119a227c46188c70c86029459840218056008404b821903de0d4413c85510aa634541078bd70cc632cc3348cf717aa1ed43e382571725083e68a8237172502d60f7802b0042025c13c81832166096410c8211016a2cd4107823717ad083e5b08bd50f761e2400e854f0aaa2e241078af30076017408581711689083e09e8b45166e0474107422783de00ac0108097044e060c85982590432084403d80b5811a02d2113c41f0aaa2f4c594889f014a089a20fc553198e0cec515422d848208fc5984199897e1304170826904d60662113c551143d02d62a88555016a31040f1420f8a9e15540b8407b80f6083a108ccfb1966079203dc07b046a2f0a03dc07b1715083e5988bb904662e3a0fcc8ef0ec907be0f78b5083e30ccc19689d282f71ca473e40ad8306154c5158551143e15544de854f144614b479f812f1cfa258c3948a29092a28846b088271b6202940a8402b97a600ac18e817b163602b40fc8b550aa615541a5823f16b502b6056817b8646060c152817b19b9079e1a582e082f715544de84c1097e05ec19382e119c505ee097852d02f639f43948a2882f7154c46640ad80560c7458d8b570aa61554119834b16b500ae18e8021012e09e40bc801d17aa1eec3c4802b02f62f4c0f3821d0c2e02b40f88b2283cf2f4c0bd802b04f200845ea87bb0f121e4400e831d0aa2154c2a785550422079c03f8175163200ec121805f01320ec41fa846f041e096c331892b1791083e4608b4883cf15442a78b7f163e01f401d809900be0fd420083b108de2dea0bdc02b04f200845ea87b30f7e0c740fc817b03cd07c62a785550076017408581731689079e2a885530aaa0d2c5c590d317862e3c3078667196616ac5b48b6482f709e40108bd50f6a1f1c18e85510aa615541a58b0f04ae2bdc03d8bb90cca32cc0468b6b045e2ca203dc23704622ca405a8b6a805709e40108179063a025c0bd861703e2083c0f3821d044e00ac03d807d0aa615541a58b270cca2ca411a8b30844f089c68b8af9046a199458042278aa615540468aeb069608cc57c402b8042025c0bc817b0c2e0c7400e827917aa1eec3c881f1041e08740f385530aaa00ac1a5809907ea1004201822d04662ecc5d883d10aaa154c18e834b0aa2153c236823317621d44113422d811a15442a78b2d16561d441e8822708d900ae13c8bd50f761e4400e809907ea1004201822d177e1d440158bc70cea107c1d883990aee07d220fca8b0cca2f22116c40307ea08b41d883d907a22f0433a8a8b0cca2f12116c5510a9e11ba0f3c021063a09e40bd81f1041e079a113c5510aa6001c0f983990aea199c349420f83f207bc5a041f197aa1ecc20f85ff00fe07c2102c1d5008e080e2de819e82f70c740bd8b4b03df153c2aa817482f702b418e854f0aaa08440bd41e78a9e15540bdc175168902b60108179063a025c126817b03ce08740568bd10aa615541a58cb3176e08b45b640ad8aa6155411a80ac83cf154c2aa820503ce2e0411a834b16f1079e2a885530aaa0d2c6d08b79045a2d8a0bdc02102f6089c04b8179049a07bc10e822b0aa2154c5dc82251b422daa0bdc31d1a2d02b61a58bb68043008418e84bd097e154c2608555095e02b40f380ad004205ec58581f9161208fc5e98b04815b05ec010831d0aa21554107820316ea345c5c5823f04722c8c0568b6482f7008418e817b1462164a587c66917362c1e3318bd6946315442a98555069628c41138233045a2e0a57bc5530aaa0cc419789f2946315442aa8b790452089459480ad16d5164e25e84bf0aa613042aa84af1612089c0f3c34b161d05ee101817b169a2c520bdc5530aaa32cc1a58b07045a2c42010cb170b26008413c8cf9002e05ec3d987bf0f6a1f1c66f8a3100ae09342a885530aaa2bdc3078cb30cc6199c67486690b56079c12b835116722ef41a682bf16e62da601e81929673154c2aa8b3895ef164c5eb4a31849a28c2010c593162e093466f80211463086c5e985510aa628c46d08af7163e089458e4af78452328a518cb8104522cc2010c593162e00841038b1515d215442a985551b422c1c1178b05011a3102010c593162e093467c8cdf04f215442a78223010e00843da87c715ee3ecc5808bd116d2095c33486750cee2f345188bc896d30d645cf4b278aa215546204af78aa215545d38af719662da41178c41164d00860be80210b1e2e92518c3d908e9164e67f8b16804320c40bd817d0b2600842c4858f146133fe2a88555046e33fa5e9c5510aaa02c22e8c5ad0ba12e0e5b18b1f015b01340564a3194622f2a5a6c231046e2c1c05a8b04962f2e4c5a681fb162d2d365c98bd3177a15442a985551a2e09741b580b1169a2e0c1218b349a2f154c2aa834a97a7337c68b8bd303fa07ec2a98d4d1b5a28ac19790b3153d36b619d8d4d8aa615544f989bd066242cc4f14bd39a2e2f4c5854ce38aa615544de8ce314552f4e0438665171e2f0e1238b65016a)) (q (ReplayFast.packedGroup 6 0x1abc24383f70ff92d962d386de87ef0fdc3a24b63808e068a5b0c45312312d7e715812496bb17242e588be96b70cac53f41f183e227ca5acc31506be38643f485031c9e2d5e18a86b10e9107be12986eb0c860cc40f74b558c8a439a5a9cf1d06c12d46002800701552d3627484611ca12d2e1998b4b093e367a532c0ed0dd60ccc5a68db11cda29925a6c30b0fce0d7c18584df10be1e4c389829d0c1d2d2e375833306c6385c3f3850310f52b5e30d824894cb0ccc7ea85031b39297e53286b10d5e297a532ca650d6a2b5a5a4c18303c52d1e259903880ab03ec02a4b458086009403a47fd88f214bc3c040658ffa0eea031c06300020192388c711093a1c625a0c2bd056e1a8c13b4b3f8656238a59ec52f21852ce6296908a966f1bb489c4b3581de4232598c4df20e12cbe26b8fc4965b0c746924b2b8de63a2a594c52719dd2c9e14b8b5c964b435c3af90d2964713347e54b1f89be3d5234ec52d207d11ee23d869c907704bc41d4b1d863e2bc258dc7291ccd2c6629e9134962f03e489e44c780a2131a022c04517f92c562758f42962704148064b1189a64002288c4e10a212c3e276909a961b05ac8024b0b8a7e3f3a1c6c4e307192c266cd8fa7085e370c2dd846b0cc12c1e07e8a82960b0bcc70d4b03a0e638e2579c0d315e52c0639483331cf92bfe755815095fb05b471f4afb8e021bf47578e870ee92be623e8dd8884311341d084208867366c2dd84330cc11fce07e806f0fe52bde15e82b70d461b7257acf770a063932579c527099a413a1aacc7706a60d546394af18d9a1d523e9c6b90fa52bbe43f8e4f0e892bb643f8aeb9c9e383a574c4e10a763a7a568c31d06f128d637b8c049257046426441b78a421d620d8c1b7125606c465381bb17d128c6254814e918314cc46048c38e06230a4fac62f06461d52495c1b717d632bc0d58cd691df139424948c381fa1322460c0d3025e42623a7c3130e9d213e08282e48f6b060c12c81ec8e9f034c2998e0c8e8f1b34310c4f31e85187630e8621197a0a0c693462184fa09ec662461d996a342c1468d108c2b09640c6460f86164442302c183057116ae3758e1e8b2728d431d86050ee1145629890090915144629d84928983042405d800501c112be2ee902288e7134c427446d8b66182c2c042a589d61bdc83c42498e8e13e43a7417b825e05ea116d0d314fd089e1b5834a841f011c03841ef86c638543b341a18b720672015c1d90055066602f87890f7506062de81a080f70f6403a407985ea01e2015c5b9008e0682010c021034a12fc2a984c10aaa00ac18e834b00f62e540c0820903322d6c11382e4830312fc26081ef08da0a94170402b804200ac126820e805700ac68b8180844f07040df8bb5016a2be20ccc1a5172a2d6c0d481c1037e089a0c0c02b00f62ef2062c7bd0f06187204ac5bd033900ae5c9824917a600ac01081a504f2154428a85110aa60974331818108e608b45cf8b5f0312082c0cc8095179a072c5808047033601c400880d50189066601081a50b72067c0058005033a15442a986630a2614440c5820d0bde18547478581095e0662116cbd3049209e4010802b030215442a9825d0cc6164c58f822d0b55164e13c8021005609240c0824b04862de41b58b4088e709e4010802b030215442a9825d0cc605e42c984730c1e18840e0824316f9183e01085510aa609743318473034a16e40cf80470c1e06fc310c24316ed183e1218af088e706942398b9e830315442a9825d0cc606940fb81fd03f606045cf8b5f08e707040df8bcd016a2c020c0cb610aa2153c3078b9d161a17ec2c7801d03021ef43c1862107ea10042398b988c1f06942a8854f038206fc3078047033e16e45898bcb003a17ec2c781810f7a1e0c31083f5080211cc5e3460f8aa2153c5748aff003a17ec2c781810f7a1e0c31083f5080211cc57d4593834a2c9458d81c1037e2cbc05a8aea84932f4c01085510aa6164c12e8663049116ae58c836b165109262d5824916622dbc11d8b808493183c124823d163d183e58e824316c516ae0fb85ab16e6092459281a9163516ae5b78b9f03522d7a2c9cbd300422c8c5c28b65036a2e34124823b171e33a45ba44bd809a066a257c5130aa615547f2834e80f72bdc2a9855513c60cec54f402b9a2a00ac03d8bbc88df17ec30f407b80f615442a9824b08de0974583446f8aaa11bc198833b13c511be2a9855508de2bdc4fa446f8aa2154c19780a515a101ee015807b08de08cc1148b7888df2e2c11f8b7480f700ac04e807b196611bc5b5823316c911be122822f171511b60d28b8b172a06bc0e281c7044f089c5b5402b8056345a20fc02700e90b1e2dc858083df0b1c0f7841f170a06a40df846e83df0b1c0d2846d16ad00ae01081a503de00ac12682c7083e11b65ac81af038a2d4c05a8aee883f06940d381b903762d9c05a8af4805707bc39f8021083e00ac257846d16ae0dac59e44af970a0dac5a3446d804206940d481bf08de0dac59f84bf059e0adc15c859f15da011c013819f08da01c2237c1a5058e2d9405a8af2805700845d18b6100561cfc0d284bf035206fc5b982cf056e2c0c0238027033e01c42ba846d8afa16e460280dd0db9107e236836b168e2cf40d281c1035206fc20f446d834a0b1c5ab8b850b8a06a40df822716c9) (ReplayFast.packedGroup 6 0x54427d85010ab6407421250fd8e060cfc3bb44f78f5a36c4404882709ed424e849855a9de73bcc24550e784a20452074c0e91ac13ab67568e86a03f12cc80f4f578b963d5a793c6ed05ee3c9a871c29702854386066848aa19b025c09f4f5181da0c147a84bcb86462f2a861c6ab20ed1266753849909c636ea57dcafb0ee5405e3749016a17f397485ed07306bd42de1978eaaa12f425c64640c5818a05f26b4ce3319be35a43a950b390a63222856d0b90fd5426e2228db2a13320bc1b0456188b2158284bcc7906b2324a765c1eb1d96078a7dcc4931f723a9a693c4531a4d413682687ee97b72f6c4c9508d84aa33fa841c0a515fd3c0626b87e70fde39b474e8f00a0e71fa43cf8f3296b70ccc5ad4b4b84aa172c5a550718db233ea82ac6ab19f531d609780cb219d0346068877e86af0d4c1ab8c74a09f172c12a867e991f0d54647504ba0ce1de278ac6d91e2941261978e8ca07f1ccc79450398a1a1dca811c4d721263de280cc33b02a13c9e07a83351e4d16862d0859f1d3d405635887fc8fb303d419a87d91db5400601680e295432a8422c844d15692a865508451154d219e8008866901f200c387463b9f82203c31d50019d3a3f2a7b6c5310fa5338e2988ce29d8b14ac7624c85869a32127aac0ed01ea262a49ac935123a0df44934f01a19a3f5270fc253128136e603580d9024533fe19580f51c2d32ce40e885891d70d2c64a472d8702122200dc01b120d1cae67f835e8b8f2f0c0c88c6e8037006c80089008037387c2e3872b09ae3de441987f11052393c3cf88271b6214ac0978317215a051400d8cb311d61abc591874904921cb42c68403065e05441b0807d04a602646dc861e9967139c1978f6c8e57135c7bc88330fe2209c3eb8db11965171e70f8f55062e42b40638e2d09e214ac09784d71ef220a43cf814500363c0441588031c9e209c6d888ff0d5e0324591874904921cb4395858d065e053c0a888f9095203cc04f870f0b8e1dfa70fce1f11210e4636d83910931403622b8992a0030c5c097900109da3d5480684d10d5e38dc0638e2d202140368069011862e2c14471500d9e0223fa804c04d0155204e1be88131d9905860b0809a9d573aac0a7500599ee1964232850b0a1a10ec2618770a003323418588909d9b111c7664ff1865e02941298afe9fc3094c44b4fcb89ae3de231dc5310c753f164178e529eab3d544684f6d825e0c5c0a7814301d63db27d9c25311b53eae22e85669f530e445744f798a5615727aacf21120d3ce619782531c2d3c861978b59862a1ac417f835f0fd6200c78e8b5909f6386278ec49f1fe133fe67f8e189e370d44784c325192537a62498de91d4d32ce37682f319653bf61978150880b14d43a584ff080933fe3f5849f19fd1c662e484db10061c642528ed49dc30c946484e8b84aa0d92726c0eb029d376626886b51bb1387e097831706163c826f0c3171609376609780d3062638da6dbc2f305fe0c2c4b74da186123d92659c32b01ea32ca409c8131b4136b61be8da189a214bc2434d8d8e0a0ea257cc55301fa1c0c57c83c71b19367e3998d9d868a1dca6b2c0fd1a9b01bc6c64d298dae1b1c2c04d2789b614bc1be84870e1a0eea692c4651f4d345e35587109a2b13a423085649a23172c3884d0b8c260fca67fc8031fe133ee2708de08e33200c3ff871920220eea67cc7eb06c52f3618584df0dd60ccc5e64cf78cb2119485b85f70ac933be743877099d31c0c3b84ce3819e1f4a389c6ed05e61c4a66fc5970bd93376199832b151d331e1278253147133160c190d8997f0af42cf8af6997b1abc3a44cb586763f02659c153059a08bc1b14ca386661ca43b188851c4e436a644c5c908aa19fa5aac73320e9112e22580a516a9204e404881298ef2a5c1998ac698e715dc315821d83ea0872017c02f16fd31262ba9054988734a414c8cbe988316dc2f64c359be204aa615c4d11e352ff60418bf7808602aa5fac2e505ba1bfc13a4beb84b20de22d4ce6d0ecd00de01b85a897d31a0c3b84bdb86fa265a5ecc37d00b62fd25ebc05b17ed2f56181839497a70c1417c8a46952338cc5484bd1806606325e7c65306720b225e6c71310be36c47368fe11b392f2e0c182bc8fc71f8c15c4bc9810602aa5e3c0bf04e92f166dd8ae89787066c0ce80511bf12f062708de11f7214425dfc3d11c560e625dcc85f1cda2caa5dbc09303e92ed61428d0c976307b40f185b91ad12e9e7758ed4974b060c8594ba3879e3ea231dc4d11df9181e2d086070c75168e2d1818c973f182431d4b9d84ba0de25cdc5770afe1b7a5ccc6a10e7a15dc8254aef8e522bba5cac33f1f552e4e5c98c888dbb15dc2bf86dc972730ac0868bda82030b74172810104e92e3e0f28b6303d9110e5c28442971b312461a827d18852e2e381877695df2bbc7e04b898d462d925c2c5790afe18ea5c1c6b116cd2e06224912096ff169c0c64b7d86762b1a221c59f0db90aee17c86ed10063afc6b282c90d56098c15d43ad875a110a5bdc7330eb12de610d873721c50e9e2a883a715f12db65b681ec96ef26ac4bf4a538d5e1ac45294b7584ba0dc25b9c33f06e12dbe3da818316db40540394b6b867e0dca5b3c4d70aba20ac4018eb91fe50f761ef901907b905360a6809d08851ff6376904887ef393c2ea853509a2)))) (q (q (ReplayFast.packedGroup 6 0x3a127f5c307019a016c7f54e739ce6157273bce771cc143060638cfa99ff04bc67f4d8f85e6396a042c085013527266c789c8a09711fc13a4da79b1e27324e4c9c9139d023e04780ae9b1f363c50586b91401363e35886b514052b7e197832913a52b56757904a93931abc4e448c38aa6230a2e6c5cd123503ee07d8d8e94c7369c86088fe94bf297c56f8ad50d72298a024c3cb00920eba8e5c6af0d6227228e4c0fd01f20d12860c6af218113f6199812f0e520c5c72e84a91c3113d60778b3501960c4c3c9879510321e7c27e84f50285444e3d284aa9f0f35c407e8e85004e1bec276854f1b3240cc7c3850922253c0678083609bd717c42f786fb1bd5471e26980ed025e034c8ac90cf052223022dac4e50a8616d28e2cd2b199206a46754c43826e0572618cd4b0e1a3512548c73315210a7e618829f1885470e19f87031c2635dc3b943c186fa0f028e0cc050b3218828dfc313237b0b9c70d4f418a663d0277cc4f30dee03e42aa81691df21424286850f099240a46e1815ca31b05a48c651bb862614b470651b982b602c23fcc58f0ff146de37d82e0a36b03f417051b385ee1f627d5c53d1f5546c673d8d71004e039a8d7c5750b721b9439051ad81ca314a8d5c4eb0a7e0c7c58e86cd0b2e16d28b7d16f02c546a627980fd0df6153c84f816d160e45fc8c68c051ae2378c28483d70b3216dc17181d90be1469e073812897772eec5e18cec9fa734b41b38d0483f3193c1f281f89e170b9c7854cb38c5e2bc235ec4d71fa5192682683608a571ca429584d9232615747378827105220cc37886ef1cda393c3f887650e961d241af86490b160bf465986bca34b0cbc8d1c12f062e3aaa5a5c30916952d561918b549dbf0bcc76f5153862e1ca48ca50d585e61de27cac45d087d214612990d482bf05a4276815f22a5159e0b484ed020a153c381834316263e548a98dff0a36159c264842f10a1468618581eea33f1bcc19690bea33b014c0cf519b9c5e1ce4814415f8116057a8ccc3251a5537ce6b88e7b01fa13cc37b87331e8640a47ad86bf0d92378c2d9858105c607646f94425884a209a8cbc643228d16d63ab871d0e3e16d47b5411181de0be4088519585e2396a8c9c6eb061639723d7c2e70f5e3e927dcce2b1f71323e29d8e2b1781165e36883578b2e1c721aacc8f06aa0d5c64151918dee1dda616cc2d1852324414b8c82985b4644613829118594646147829d19150e6e2cd839aa31f0ff41da8386a31b13b42b64d8d81fa13c46c6518b8016001c03a40718016001c03851898cda11ba8c3c105084e14840b250c585e243128c2c34104e5460e02190fea30315f413a517f82da3be27f5cfeb16792f3e3798bce851345fc14982891a1945fe626827d18890a0e8bf828318720a1465b428385320a0c622517f9992314c1448d12a2fb13bc2758476a2f7003400780ae9b47368c1115179817a04e28bbc12f210145d609786ed0fb145ce10d875b0e6e07d27e4c4d71f91387626b85c90ab23874387517182ce03e437b8eb0a2df13cc045c12b024e010c013808aa2db00a48b5c59d031945a6240847d01cd2d7e27380db16bd459e35182709e23150c3148f110ea52f4615a8bd0a2cb00ec8b1c01300bd458604681f4a2bf001c0574f1f89ce3c7a43dc729066604bc18b8eab06c212a443d4425900a39b42125055818e41528aec33d06e541e619f870309ca41e2895c6f90dea1604714912a91df1b9447786de997701f404c4cab995632ec0d98ca4a2b737e482f4e958e663a52166c6f305994566065885695e30c8c57851578a861ccc3a95155817a03827f1c47d08fe1b92746c3311f592d360378b4c8ef30ca474644278e061de2212c427084a12947f1515381f205a40b15151876e0e1a618cc4718960a6c61850cb89e603f46b88e7b0df63d6c7128de303c202d41714ddd865603d40978eaa9b131bdc8194d81893a391a577c0cd219d203e296855c8bc314ac26b86eb1f82362457788810ce6203a2edc10705c11316066885682a70ccc0a9414d81d613140a644f78bc2176c75741539cda36c40a9449b8f5a13dc404849b084d2ede295855e96b71b3c2728d8083e32d6c0f84607899a432a243c4cd090d102e2058606967b133c59e46138c262eda6edc2cf1bb637740fa510d85f244327f9c4df1fe541962a19064960314ac58043c1899e0f02400c4d3100141b6381906ca29b13948a6514f8d461b928a6c6cb1c493af62588ebca2930cec3219148a26b03d489a5009811a4022251c1d704c1054e0a881530a06128a8a5c0cf165121ee43d87e6a293209c8a3cdb11cda1d943b3850314614516394831505ce396a2d1c21f0b4608628a1c6f90e451f4e29584cd0fa54506394874aa27f179c0f6513d99661aea42ec4d905e2217289dc2f510850eb61f483aca2731144052864509ee054a89bc4ef0e4144d63798d6e9d53139475445e39d1e178a895c5df0e3943de03790f68c970bfc185898081430284325877e9e8b0df47a250f789e243dc0945121865e1f4288dc0ed1e7134461848d108b5316a44134d5b81fa079a6aacd551ab5444e6fe8074887f0fa421f45278c721d6a243c527090d3c4e2a88f1287270e4c2495111814a307a884c0a5125d1d0e6a187431ab1441e1868f64a03b1abc38744fb8ee21dcc31e832709ee) (q (ReplayFast.packedGroup 6 0x3f1a088c4df022114be29c926680cb14bc0324cdb81fa336a83ac4d323ed323e2708c8ea0cb16348c745958dee47021c4c5950711342e26990e08127024c6854b5b8a822d6a050c64701410aee07782ba96df09645b74f4589a23d12779c4d11de5340e2739064979f03d45e74af981ba2be22b0c4d50ac1335e29f90748713008c1c44cafa192068c0288dce99571be42dc8c04994f15d42be86f90bba466c3724c6d8a5a31b2652c59521e620c23c7c58f02fd007600e878f0ff1007600e84010131030e15480c31b6932866fa8d90872715041c941bd837a340c65581af036a32ba0decca1037a06e40e08cd69943329465081c7194d340e0d381ad1a052f9e2c78be697eb04145fa527b830617c27c9c5791f2549e6279816720353bf60528efca4ef14b48205275830636a2939c0ed1cb136b626884790a920e846d64fed8a7a148a403c53f0ad63fb4276816e8c9f49b46b6864e889f201c440844ea4e31bb40778818a14f3a7c15a84929f8f03347e3464f8c9e0cc43b34531866214c272ac3171ca9054609781509d9b429c3f54b8189aa3b344028b809d073a0c5db4f818bce3e023a0c7411e6549be1939060a4db029480c435390521e7c85283531e4549ae17890a4a4d303348625267862e4502932ce6d16353b267648828a10b03b409790849cef0bc41948e769e4714b47914863861a218a0a0c0970281498e1a08b16a30f0d0c8c3506f89de41ba816c63916392e064138b8098db40b48304c3589e61bec73d8c3518da3892930c6f71b393d3e2758f4ea4bf13ac767525d8d562c52745c3071d15125e3698496a3e7135c8f94ba5863a2e9224bc4e7092d496e299833b238d45b60ef916ca4b3031c73d417b867605ea8b5c5190a2613220dbc50f036d382e26f83051c153d9688b916a90c714b47b284a910c5410618c8e6101964102096c6a322ce04b4080525786e20de40ad8bf687cf19dc12b43a387420e8c1f3501d899e172480e52559aba08628afc0e7000a457a929c043231602ba77fc0dd1dfd49467bc849d1f7d493e68982c11a5533660dc8cd8a49b346c69782c119e12ee65dc8f56a147078c85181ec906f068c6d5464181de20da212c4510c82109273fc2531cfd492e3f58778a49335a469752479daa217c7368e8c9ad31ccc6b4511b825e446a887c4eb1ec5113e1d0844f0c82443c7ee4d038352340a8fcc6c723f148f637582ff247949161898ec6a48743848fb913d8b2244f2920c4eb20631bec818523f885a198a428c33110a148f618990bea47705ac71f5201879a1c826c2cd85027d125e06e84969ccb48047324cff85e633fa8f5c0dd23d548e62759030a46f0d440b74e19825e0c4c70c51a3865603d48d14e7f9cfe1d92776c30b1dd911ae232856c87b713ac772846b0bca391429d871d09860f6a5c5c343171536b640c880d1b5948d629e917ea46745540039178a1130c2c57743e18a663c8a1edc3db07c2169484443ef89861bd41f7515b9b9e456a032c4cf06fa111c1d08064a4630bc47a6522f825e11ca916cfa719f62ba42cd803517460f3c23485f09c1304bc34e8e09029d48ae37d84c8a453076405a4d798a8a35e2636c0fd1bc60b8a62ecc6d0382317261ac0fd1869482e37c85d70e4544ee077913a897f150c23e8a330d963a4c38e8e010b3600d425f86f90dea45542c08f6b2415488e36692229dc731ec7718c82a44f15f4382827505c13ff60138ffca44b150c27286cb1f3d488e3468378a12714b40979092a2a300648a8506d867e2e2c32a906ca4430cfc172519b89ca1c8a672c6f709de13dc39141bd99ca06f4669507b8dee464483d877299eb1bdc8cd8c0499ab0cd48ac4c1599aa305411d8cf4a43f21f438d521d8aa602545e1851920512bbe09784d315dd456629c831922b1486e0ce80950b7e1dda0cdc19d012a1c0476b4103897a066c0028102a43304bc7bb44c58a661312705c12f01da382a90bc12f219d48560b78e3ea42711ac7d352118d9e483e3608e8699ef33dc32c920d8a1a40a227ac3a109e9482e6df8752a41310445d1470d8ce61c341dc81cb0ba53b4e0eb8ed2a40f004c1ff91509ddb033477650a985fa42a284cc12f062e14b484c52058f220262901c1691c7d4436077910ca4030ccc8a351ff89de1bec8375069a0d220c28fec04d015d47c68f88b3ca3f70c8483a4dd78df613cc7ad8dd70e3d336e38182e4884b109466d4f358dee3cd28fcc7351fc947de0668488a3eb0ccc79f45a98b5239828f9c6af1f8d47c640688051d992e0e29c80cb170547be06391eaa1c314cc8704fbb9022140c7dd51ed862e0d928f5c6d31d5147a6012807323cf002c04d41418a6603340a047f78dee1fda7b3c16b1ecd2c060978b00a08713b429f85650d9628cc74980db1ebe1c7437c8ba30b36103c82151e59b6241828f1cd6715e147860978333062e05143ce8db11cda41842548fbea3bf048c5a383d91809477637c86f51acd476e0358128a3b31b4c78f51d78c1a0fca67cceb919f114a62cd871a83f314a422481f8a3ab0c4c57943e189de0f820afc0f902bd2f462d38bd0879b13241e6812aa0731bdc81c8d98a2a3161c8a851d38dd61d9a8e8cd4919fa08f467545318a621abc778514f8df613cc7ad871f0b32453a72cc33b1cb235b483051cf80de362a8e6c0f701aa) (ReplayFast.packedGroup 6 0x4bc69c898e9a433b6c51f4d0f91a2300429c87390e661484393850d0632343c690926322fe2b0c4f586b1025e1d2443b87a3102a3cac55b8d399e7633d2690cd0f063214e439389050d621d2443b88750f461e6440a88031e56348469b80cb1fe534de4cc8b0d129d348648283190a721ce4399850d1c1604bc4cc89971e7635ca687c90519bf1c9c71848679c5e28d23fec4d70d62219c3fe4cc38e720cfc07e8e13178e049a627cf652389300e37b87390e66154c138914f062a2d325b8c33f05492d4e37b8e0096a343f432c833f0e0614840828f8b02ca45ec6bb40cf860a033c35a8c4a8b4f169c712446d8e72464451a859508d913062cd85991d3d0c56290850d09ca380439185b310f90a5e35a8aca822f2d4c3a540c19b6e34aa041c8d10e660d441928c0101062d446a781170dee1ce439d85190aa60a5c1388d7701820c541a181731806130427585b70b010c5618a8d3e852f1ccc1a883251802020c5a88d4f022e1bdc5b8829709820d0c7c5429796e21ccc1a883251802020c5a88d4f022e1bdc39c873b0a32154c14b80e509ca160439185b7020a05ba14bc315052d2dc63998351064a30040418b511a9e045c18a88ef825a0a5a3b6c6f709d62c542d3c5990e45130637b81731806166458a42979a2634ac141c27f18a504b637b87390e7614642a980e509ca380436785810e4616dc83d81590981045e37b83150a32154c279812d0506045c7af8c050b6e166475742838e721db45a682710dee1cec399850d0c4230142cc88ef19be0a0a096cb71189e04b469e82971a4104b639c873b0a32154c2798d21052609fc6618d0f0b4e09c409680fd1bf216025b8c4f30dee1ce439d87330a32154c5e3811d022e35446878d2122d60b9c140827d1a7a330c5e885a7095e362437285811a6e29e45b88df91a7607ac335820d1a71353e60083150e660d441928d4f09061ae46eb4d4f98020c543998351064a34ac6ab8d4f05fa26726abcd4f18020c543998351064a34ac1738d2b0e661c9c29c8d570e9221dc3d18d591baf1b846a54d598a721ce439985190a1a139c67a80c7178e050c0978a7b13de230c1a18f169aaf1ce4399850d05022aec67a8bc71a25353e60083150e660d4419282ff1a5530de3588b5710ee21d43cc88031fe5020e1a8808318020c543998f088107020c1938351186e0a940bb4c37864e30dc3818d59020a1ce46a7808306a21ce4399850d1aae37a427081769aaf300418a873306a20c946ab4d7389c237a26acc351010605ba6abc6e11a961ac44994d5585fa311a6a9c32518a5020e61b8703064e30043998351064a1ce42868d511aa6020c67a86e1062a352a041c739064e30dc3818d5101fa1ccc1a883250e7614642a984f30202384c0948df90b02020c367914e8107020c3904d538e720c9c3818d5101fa1aac6a984f30e4204a4041d16d0105354e3588739064e1c0c6a887330a1a33d44994d5181fa353e5e382e099eb139c6f44cdf895e371a61bc32911c530ce0a48cea980f14e4393850d0f3e393c0a18f6f0e91300e3918c0509d605ca600c733120d2dc627286f70a4214342a985bb243d2d4639983131e352d3639c873b0a32154c07e84f31eb6339467a84af0b6e375a593c4812095297e22e83e91fde3e6a518d15b05c928061998a311f7d27ee336852e9223039482d44bb82b605d225cc4b909760b82485c3d11fa11f6e33685fb0806187a3b7c5bd033e1dae00586648bef08bc5b8455188fe1f6a28fc1d11be1145e3348260886f075405a442f88fa1204800442b9b762f4474f4397862e391a14fc5750aee197a025c15b06d635cc0ad836b068a056c1b5816f2372012c0ba84ed085e3bdc07e916b053d089e2678eee80970dac0ad816f044e10ac025815b16a246e42a8836b02ea201c66f90051f4e13b41308b190aca10d428b83970a16143421b87710872230c2648149023607a40c18a5f0dc2242c6aa89108a2f13c40378e508877244c22b8916886f130c3b7843a886b463c391442b844e012c0ad8b5106d646e41268327013a05bc0ba8807200a3e9c276826116322d341cb842b231e3012215c435086e145c215851f08aa22a228fcd4f1aae17244fd837d1401145e4a285c9126a354221bc8a70856247221ac941115e10ae18b812f15fd0fc61f88c011a9e10046a943ff8aa212dc21a852287e30fc46ac83ff180d0fc61fe84031805089e0ad8226853f0d14674834a81070a7c3b58b2718660a54628404b82b646e41b5804b02ea40141a5404b86d6056c1a2834b02ea012c2568f8e8097056c8dc836b16a2379c13081e10106012c0ba8d73068a15440b791c909da0b8c2648f7d017e013c1538d7702aa039c29d85228097056c1b5834b2372142c28b851f07e210dc05581750096013c2fb842a8ed70a7c593828d052230da215c76b0856159266fc519097214241b5815b02de05d42768cdf0ee1020e1b5815b02de05d4276826103ba07846f391b9068a0d2c8e48f7d0e060b8c6f18b1501063e3e284851919d2337e77b856481071c0c2a888c31f1e16dc0278cdf0156020c04682209ae735cc1a2518f8df61bdc1a640e3817e038a294c253126d0e561ca90530a5143ce833902aa1db020c21891fca1c31a2487650c98a66471a2f0c7290bc13d1622a8f44994b008c6524fc7899a))) (q (q (ReplayFast.packedGroup 6 0x9b637f801104da1aa262fc4f3241638a48958f5e9257047c8b4892a96fb2df44f540918122057262ec0e521b9105e37d8e2105c90fb605790ff07da105a61cc6030d023792616c337147d13de066897085130a2427b8c38984b2c3c4484c239cc2448c4ce4b178d5638922f7c007224d038608e802701c1030e59380c28b3313cc71240c38186148a1cdc031073516362ba8fd688cf3e9c29d84e108fa153c715807308ce34541e88511058e455472542dd8b3a17ba14dc7c105270c741b94291867e336a146c28d18ba31aa146c28d190e06a4632428d835a06d46304287824e03dc5a0428585ba16f42cc4071808602c40578137162e01c213fc259117509f613e827f0536378c149427f8b1a09f6142827d18fa308c146829118be2f4463f427d84fa0a0413d827f1922318c5e88c28850b320c63d8ee3050a0a1c6138bd11915308e63d8c7d051e30923e7cbd122da1c722edc57d0f9d0a6635887290c863f7429c8aec85270a646418c63052630a214cc5db18c20a6461345db851a0a3c611429b9d86176c14d829118c1176e645828d18cd149e2a285268b3306740cf87030bb50f7e2cc83de8b1b33546168db50012163266ac033178e15e40c64ccf8b2a28a2665c0ff020a058c5fa92271b9528ae0418b9494032c5c2878ef48f831bdc04187728b17020c71944a186663efc37786f109421ca42a58539025e20ec50091e10f52393c3c0852f0bfa162c1fd87c0940304bc5004a2782ce03e48b78fa294430bb416f4a1f866e1af22cac9bd0b2a28545118a27025e408a2caca15025e288c75a8a2b0b2a381487d8a208b2b04bc75a8a2b0dee2844041846d20521dcc510863d064e3e948ac89630c4216543608e8720ce289450f849b88a2029424d4cc381064982627c27122ce1a947af42b1a2f6457a073c0331c7e039c158837884ab208c41688530a5a0c2412a8da1209e405c2484c0388ae3d4a600ce8916a12f16810812301f205d23bdc4eb1631183e29c860f062e3a5a02cc13f0286043c0098133026201643bd4b7186c21f9c3f78e6d1d3a494215dceb90576031c0884b5384fa0a0466740e381ca038c15c4b5189de1bdc7cb4b3d8a723ef2594cae91d6633ea588c16901f23a1255dc2f1218a3ae49254aaf8626034c7a08d8716792a8e2798f609543010c2188aa08b1b0ab45bf446f8cd611ba1c3c58d003e0e1a550c08d015d05fe2c481c302fd105e2a28416952b1d642a2809a91df16f404a819f00a637aa433c6db1d4d1f4e7e98ccb04fa346239cc7390e763a1c88047a78f3a127c8f247999a0e30741178cea8e9b00147fd44f7998209fc65b446d899a3dda175c19705c90b1e0038fd8829b2d945e24083952a020c481850d029a45fc44882eb029a2c344688c01114a0b1c8ac414d85d61bdc0a688d118021ce42868e2f180a26642368a7719aa27ac1a091911d0e424455b84af89ca1f4a236c6f70e7238bc6028999063241e45a88ab713d61ae491742eb829a300446882eb120a382c4808315961a2292175c2eb11221ac418c85390a421434931917f13d604bc18a9133156d0c5629092630a1a45fc4f587390e6633d406380d7238644a453b42eb8a1a26748bf8ac2829b3004468831905d605342368cdf0e721ccc2868315133a04bc67a80c701ae1a748e1879d0f4e29ea236c14d11a230045c18904829b053417543158a42267493189ee85d7234460082eb11fe032c18c85390a3a1c9c28686b9162242448a5922f102e204422287a510ea04fc3a680970c2e100420d89e716a229ca175c7271c620c6429c851d0a1a0bac35c80d3099a122c5948f77102e2044222812f0f4a21d409f874d012e185c200841b13ce2abc8b8899285d71ce455d8867132d053637b87391c5e466a041c08311a104b60b88c2e8107020c47b812d025e300418c87990a1a05348bf84eb16e20bac8ac89831f4a1ea43cf8f41180e265a175c799029a0b1e19382a4829b1e640968c0106321bdc33487390e7614642a98901058e053451a84f30b2a11b460184f7095e17c4646832719023d1c13f80eb1c110536163812d18020c645798799025e1bdc33485390e721cec28e85190a1a154c17584e50fa6301c2c087a91052339418a8f47029a2a842af42eb81ca437a163c12d18020c645798799025e0b1c17591910dee14e42a98ce5062a2a8c4cb8ec90ab10bae60083190e720cfc1b4827111dd0b1e39c873b0e6614343108a3509e616542368c030dca12bc7b283691d2104b654a82c7025a27ac3cc917113320d048c88c0106321bdc393855319ca0c545528ab709ba338a096ca95058e300418c87990a1a2c348bf8d9916e234dc4e980cb05d604b41b482a4825b1e640968c46952b020c47b47d389821b3c38d42c7810623dc1638c010f3245c43e986b90d562d4c47f47d38a72410444842c78f32300418c87390e761ccc28687d30c4228d4279859508da2a5437284af058e0da462789bc8fa7300418c87990a721c9c4a780cb20821f4c3558b5313d12a5639c873b146a13cc66184af191a274c17489bc8f33300429c80830e721ccc393850d1a1e2a6c52586b106321d2443b88750f461e6440a88031e562a5469c89e31a7638c454b4d3b94962a6c39c87330a1a13846b980c71a7605a47f9898e9a7714342b44d3994960c6454d85391c16) (ReplayFast.packedGroup 6 0x1c9c39d85b30aca1d24330886f085a36c4726916a9a1f13cc37b855301f23be48c68ef50a1213241eb8ebc85530aa44814b879d5e40a2154c90106a60aa4687835102ea1334299855d10661fc44138db1170e38441938f0b1be6233c8ea88a29e17358c78588a09a1f1334299855d10661fc4414879f104e36c43a383510cfa3cec68788a49e773cec4518c8311e53cee6b18f3b11650aa648082a9099a14cc2ae88330fe22e1c708832704a60d847c5c31311a12e1e4688395120d0aa61a98901099a14cc2ae88330fe20aa228dc0f90aa6146a154c74701f213cc37b855306a219f45c3825306c20c9c47182a90a37146c1724b878cfa3c4a2f1c2ef05ce284a28dc51b1ffe461c28c8df91b95146e1a180f90b7a30f40cf816500a6146c46142a98dee03e41a182e509e6065c1548fff0e76178c75742a989e6338c1a18e1304d61bdc07c82e50aa63e2c36882a91bc6419c8108d6522b607545c34f8b8dee0b9470984f30e422c4c6ef84a3054e370c5c388c29eef0c5c5624f6f8626295a512c24f14493d9635585989e2f0d441928c9317cb0d441898be49d57358c7398f12985f146c0ae4af18a1e057255dc1911e59291e19580f51d5516562ca8a3c912b2a345798a46872b034c87a4353872a0d4a39bc31312e10e5644883510906033439b816f112a366429e84eb1c460d44617839501ca47fc7b28261212d225678b90388e6f225439b8902912b0d0c1524737912a3844193873706220c4c74a86ab0d9a48c451f4895819a134c44a8317157629f244ac2a5064e1cde26980cd0f2e238a33ec317120d0d4e1a98737112e3f842998895099a1574419882d0fe2214c578873f1c220c9c33e836095e32224641889a8e6f0d4c1a881770e6e2bc44cc43539ede24041a988a4992b05dc1a28adf19293dbe1a881770e6e03342698f6f14ee0bc46464f6f9cc220ac75c90c511c53a4622888fc926b2b147488a7c872b1bdc2758395185e325c0728f6519260c5c49a4f6585662c527a9c57f0cc13b9e31c8ee695e3266c26685330aba20b442988330fe23d4c33e8f13130519f6189899f12e240ac57882530c7a185c31c900d0cf93d4e4c18f3b862e3c4a08bc329062e3c4c83981169e37134c0668aba9e2f0d441a24f1384a60ca41b04f09931246fc4bc4eef86564202771c25323453b0e18b899e9d2303bc9354e7386260c5c4e74e5386260c5c534435381da04bc79f83531cc1202e1f280a51016129c7fb4e4781a625c26f2c25308ae19fa3cbc2f10f2e431208bc2530c36045a5a9c31316a502a605380a9002127a619789e89baf0cc43948317232533161918cc4986f14e40658c369b8b06447968f569b6f0c5c55e4da182de42ba6c7c2ff03dd361e2e48d2e9aef094c6684d5981da355e12991a48897112c7fa90849aa305b41b9483d89e620f26a7c6ff05c134f62e590e69a77179c0c18b8e98fb060c5d29119043531961908b9c8ccf00148f3456d88c215b232bc25d14560c745b945938dee28642c9424b88ae186c125450b867a31f222fc50b0a3a1d5a125c233049619f2181c45f1af20c0c32b439b98ca1a541cd83e90ccd34e60978fae95f70cf41b7441b867a0dc21cdc697082a0e6c20d47398e722bea69bc2e324523d6a648cd0706d634fa14ec0fd05392c4e2798721025248a4172473799222c4a14ecd370a8a13cc37d8c5f241640cc7af873707d639ac06182e3053a00340cf4bc580de2f12333c3eb0ccd30d67ad85e709e6482c61a46198c32371269bc54523f21b345f14d358a8a0c8431c8b7a9a3f1f5c79642af855e1c82687c55702961a74686c17524b13396041902899c70d0c3818dbd01f20594423851b00d6036481388c299bf2f441464cdb867e13cc83e87c099b31ca46c74cd580d6078a668c31305fe0d9214ec4f3241640cc14e4cc186622dc265bc24f16e121961978864853b067c6f88005234d0a3e147829d20ed32c60c882f719cd32a603b8bee97c72f8c38e4c918a4237da645c31d16e9321e414880e98fb0c7c3668e2118f9320e1978253213105ee296817a98ff104411145a9865a16a2622c32d09b20d7c622919498fb1bec7b1908f0d9a2c7438e837105ca13bc2cb8ed298f70cec8cb4c4589f24132604cf9d0f812e7e12991ec90cb20bc1898e52893305a4276904710ca009c58343ff89320ffa25bc223043216845cf42db863a439216cc2d905b6456a24ccdbb214d10ae88b900687ff445c2158b7f09310496276816901f20492047c53d1e25013e02784b70a460ffc0474389a0d20e225f2cbe514952fb6317897e8b53398441987f1104e1f5c17880ef0de60b341b182310b512f9618b8a5a970308bc6044b53862e25fa0e1cbf11992070c6a249979c523e7a4b7c1b9037925a6177830712dd0a5626c8e7285170a2c6868cb7052a347a141c96904f60a0a4b4cd13051e3112145cb5319820a2c69a4841807a16bc42041b992d206e401589971a0a069c6734997835233624b4ccc1196207140d78be5005632a20dcc96917de06e45f64969837e41aa4b3c993132e089c4c8496592ca25a45c0896698d703b4685880d06e236c4937497d92fa17944b94c67964a08b25edcbdb1321319634a85b30d2d318e2a187350d8a1d5a630ca4f14a20194526445388a631b232bc51d0cae3daa354c22f19a1)) (q (ReplayFast.packedGroup 6 0x1bec4cc8d61104e20a4419882d1cda1fec3f888530662094c3218e8d06c21d9437886ef062213fc39387310a4e2a544c9813d08ae379420385c5226e2f6a31fc279005e18fc78d89a08c7f259429988190c7e266257fcb2b1c2a3c4a40cc25315fd02e63c987951d7213ec3eb8e6d103217542c882c9059a16c405c41e784c6079a5c3cc2703e20d843f38db1170d309e1898a5c98132a8c37c86f523c53016468890912ee238a5f6c31314a92e1e4f98d6314fd253619688e28ecf1cfc017890911a2253488788e28c7f358441987f1104e39b44b886cd0e7e1bcc1968e671e921d9c398872f12c618fc5e580c71529181619186048f2f03bc1788797214a0cb45634b8185e231124b2c90312ca241a27bc0d309ed25964b28a5e96a730bc07d48798e521e743d28878969b310c0084b219122454c4714a5f805e242242cc53d14bd11ce06984728a0b13246fc919c88e70c4c4be42678a6611ca05cc69b09a6152c299847924861aec39888590ed21e143008267017214124a6c54b08f203bc26986f312d21e4c40c832d05e21f5c16685b124620b2434d87950baa39b42998977129a399a57fc32d12d20bc467c447388e63eec6854a959ac220a42ea84cd1c9244f42444a75948e3584580882724ca228a523c8ed1f0a22b250cc2ef1cb527ee355859914ed24d649a899e90f339b443c89fb0ec9283e18b85330d72360484a49a38666127c24e814f1ada3a324bec25306622014839836092f33e0c245497781a62256189889492d3134c934480181de0bc440049658e520c5c40249558662190c7d6876512a31bc4377894d8e62490a44ac2e7233d21b6097886d066625345218b01112925368408eb514d121b65358eef14912036266880c909f190c19887291cfd203612983310c911e5e06684d30f2d201632183311cfd1d1e1d08447100a3ed2368cdb11df91b2619190f08c6f04bc1298a468c4f0bbc70d460d8c6e189a002c62f0646060c12d90d121b243940438a950af600140d18cd48b8703648ed4551810637da017c02f12091406194879689f714cc76e8e4120e9128e3818343109d0aa676b86251dd1030e012918b0135019617d82e7137500be061802f00c9024633290f9012100be43686f706a2020c81486550ca219643e08d890aa6472460286870d0239147af84f318be154419284c9005e1dac1d74173801a03dc82f402f843600bc10f4065818605cc15484a30a02170c3e0832724be33dc2758b15205e1aac2e287a712fa25dc032897485530d442518501010640a432a86510c7a1f0492f8cf709d61bdc2a983db24722c543b6902f09f61a1c3428b0b1f6e3f8c1548159064a13241d78005031a4392154c94b12a2255415489528a03128c24180e5019a0d44041902924be33dc27583db162a40bc35585c50d0a2c2c2808c61064a355227dc68b0d0248347e744a389d63dea1a9c177191905ce06184a306a6120c07287c1064e0d440a5817321ba170c04190290cb218f437b8e45134613ec06987a7184e30a435582fb064a400c81f896512d513ee4bc897712e6029422684fa8b870c44189831716a62fb4744875486a7128c3e083530686170a2ebc3131389170e1a88173129e120c62e435389460d4c061442181ca354a1a9c5c30a0210841a985010f820c9c7448351064a175c3068971072a0b9c4c5460d92f20b9c4c445d78906039462380d31cf225e21a9c3530a03020c814831117ca3a2475d4421819a1bdc72289a3010640a432c863d0a66175c355848b1c6e203440b8501100a1d748628a7514ee108453845d7810640a43e0871d20061a1c0d085d705fa25a41788a0e8baf033424180e5184e30fc61d815b1701170e24180e506a205cc2e1894d1296034c1738c268b87033461382fd05e2270a251c0c3094618342eb86ab0d9a1b4436185c30d920c5c7618a29060e3c12364c60d0bae1aac91788908b871bdc2f3872309623a1c2e18b868c1b0d440a58c948b17162c4c444a38186183436485d70d561b3425145d78e3a175c2ef8e2f1d5e3f92251c4a3129e342c2ea89eb13e220a47bc46c986a20d147ce460d8186196c30683110cfa40ac3668eba8cb70d0c604460d8186183465980c28c1b0d4c35586d10d863a1c48390290e4e1bdc72289a30a6618344cc8d831ef118360668d0b102e17543ae8829218a3de453b43538dee391438e90030bbe268c83d832706a639e43068983060e2852306c2f105de258a1a9c35314ed162e177896a86a7266406683531445128e26684d312b10d4e8628f2f1ce9030e06189028553034c8f840c386a60aa43a387c1064e1bdc1a880830ee2343c27985531432196c585853f0d920d148e48ef71eb616642c586ab0d7e38a487986030c1a2dec18880c305c6128c3d38fb311ae029459088ef87ae456a3d3c12f0f4d21ae7f888d68cb70d4c15486f706a21d1c04187710f82120c68784f30aa60c941a291c91eb616648a7876d10d61b947f182e31632196c5c284a311de074c8724a199a1e2292364ca190d9121ae37b8b150e461b942c58f528f4f3d043d3886a8e93237c3a788f28d9314fc36487528e8f14cc6878747120e1d1c3b68b150d561bdc2798723114a04bc33e874920f60c9c57f8b4d20512bfe09786c320ce094c57f8777814a23f23a4c351068a2b7c3b987770a1a) (ReplayFast.packedGroup 6 0x21ec27e86ab038a06bc38e8bf3005633b2157c02f027a01640018a5f038e0b240dd82af14520b2492f83db20061aac2998a7d15522ac46b18e3b044d0abe52f802f027a016400181c7059206ec1998533055e3e1450a42c989e6482c36682c88377497c1ed81bb0b321aac4598533104a21dc40a89e5044e279a0ddc351069207c40dd8d2d05de274a0ddc533037627c2157d23920061ba435583968377274c0dd89bc838f000c52f8059027a00bc1a8835b0df60abc5518355070a241c334883b10f613f435581c7038a3e6441d8b01062e0ccc0978533154a1284267887f110222143cf87ff1c4e050c8308485094e0ef21c2ca2914be2c04511435580b2297c1ca8384854f0b841538354872b27c41988317196e27aa1c2c13d00b2000c1ad8351005e0abc4de435b80b204f4017835b070a32cc0f88a7d025e4204562438594be2c047c28a7686b7016401781f106a20d2409e835b13e2274c81b89bd05de34b21adc05914ea297a196c6ab06620e5a166c1751cf50b2629f8e3d132d0abe07e86fb09e6179c6ad82af02ea3a12151c17506a90a76503915313b506ee7c08e5482632c048fa898a81730cb419989da80b300bc09e800301720162092c5e314360bec52140b999663cdc07c84f30aaa14cc2418c05053a1bec2cc8e4520661aac82980b91ac2392441480d30baa235411388d2817314cc46c8bed1246245c46280d3099e0df417d82a1172e098c1b24059800604f424180b900b203e40b48ef50a1e05748c6846520260ac4092903b24a5016607c81691dea143c0ae8f87202613cc588920b2036010c02c841e8173000c09e8a5f1202241c6b088291c9e13cc18b88250d5604c437d87210bce02e209fc3fb074607141de40b9817222ea099c0f90aaa029c0548b53002104c66b088271cda2c6c471410f917202e61278cc080b3096c69d401f865223d2001c891027a007c0018f6924be016492088fb11f23fac45d4059827a3da402c88e3100223e202cd25f11f5000e09e801f24be00bc00189a107b6016492f84eb0df61c7c355889b0a66120c4128877102a259a02cd25f07b6043c761899f0e5204c2001c13d24be13ac0178003248201641ed86fb1ff2342c4088875104a2ac45548feb14510166920925f008202e45594003827a0104017813d00b204cc35580cd24be120c1a8800317ca1082099d2311a16204443a882514f9016692f804100b22aca098c88f1432222a087d25f0a66400c355810f113614cc72a8825130a21dc40a8226821f26a472a89868173247c7f588cc800704f413c900300060c5c05c88e715023fac50e40b98a96134c23c923101de25a417886f3065a02e2001c00311ce23947f588b88007454c001892680b323d4400891e8083497c1ed401f827a00bc00f804100b2043c0dd813f0df6358441485d51f3204cc266853309062f6c24480d3026106ee35586cd1c8e392209fc98312ee04c66598970821f01044cc4059934201062998483019a01644848e491ac21aac414879f0baa41d41bd80410c5e32cc3aa80e50622315c09f840306621bbc52740418a8a18b479487550a3a0c440204059819a2b1c6598bed00b204c43558d0b102e1fc43ea875d14aa0cc417e82a3021e0d6c0bc805703760b22098c1310df63e648018aad154a3fac511405999662fb4066853307ea04cc3558d0b102e1fc43ea875d0f4a295419882fd0546043c1ad805902f2015c164c24d227e288a099cf290e6a15145f1413199662fb4099862d026104ce5f68a7700062ab2098ca770a8a033491880ef12d20bc435584fb0f2a3ca41bd879f0a3a0106866841c8007134c066854b0a6611e491880ef12d20bc4379832d100213ec3c987950eba12ac2c883850fae39b43cf82c9059a050c799869b008216c409981310ed2000c3bf86470749007e00f84f7133e26641ca897089ef120c0728351064a2f94187c0cd18a5007e01789091202007c01784f71d86267c6b088291c9e14cc70786b70d5a14bc39488271cda133413c83311cde39e432487650de217ec2b987df049e0c3a00fc02f121224044838fc70a66358441485d520ea16443cf80cd1c9e209c73684cd062e1ca42978f23027e100c099801f066219243b287db240a212a27bc2bf09ee24d48a98b1b110a3a746b0899889ef2b3c4d083170f2d11ce17e90ee827b240c4b2813d005e13dc406876708e623423b3c767101a094c275854f06a20d2c5c386fb01fa16647ad82e105ca1afc5938bc70a0a0764094480d98121d9e91b8e3889ef259409e8e39161613ac2a7802f09060d4479b876701ca2424198864309ee2cec62a8c59068e056491f922a8ecf04f44b28f3704f21d9c448413d827a240a377c2fd0626033485f835f09523b3231fc0d31eca392209ec13d005e14cc1298909066218fc2668f8b0c9118fe5f6897d01a6295209ec9011ac2209c736813d12ca297c74686e9154513fe37d91b4880f1bcc6af43658a0a0b8a09ec13d005e14cc1b284070e6e20344cc4407805e04f41b289650e7e14cc06684d3080e358441388291cda1754198864312fa3a343b2831312a1101e0668bed12f90d9661389a1158e358441982530fe20d9417e8a5c827b09e44b2873f005e14cc484813d09a624046b08827105239b42ea8954827b18fc4b286cd04f21cfc29984831306))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c1bf42ef93be2e044af42c5858a1ba470141438286162a162c31b025e0b141778a8f19462622177c2f11d6a26c2162c4fd1c362a3a14ec959053a2822113c12f1c360d7c54386d10fcd0196113806506be1f9c3f787d71d3a157426a82c516a21b043678580858b275455d89be844f270c4dc82ef044d098e27289db1382049473a81910fce1f5c162826324223cd2210ceaf1b39101634e879f1052203c1fdc32f093e38221f7c0f509aa116463643db86a2330a1ddc0db07250eae5218f8514d50e9e53491bf15190e961978fc4822f272c4ac80cb140e045c35581330f521fa475541179396256406580ef0a720e9408b89f8874b25644e58ea513ee13741298872872f47d479f832b152506ee05c8b0113422c0418b852d09ca398442e882903761e7c54291ef0d390dfe4af89df0b5228321a4c6d3062e0d246418a791ac6386c6d882ef104e25b440787f709aa26921a4c31710ba03b46ab8a78863726bc0878a8c860f0bc479c41f983f226b40878a7883f30c5c6ac86371311054e710815282b3013c4f5413d8d3a38243cf849f190d04ce18b8b3c821f0bc470d404f8006013c08788ff1e6e12fc29f8b0b1d2628cc01a86cb02662e8c38e413394661b2c5ad840f0ea635fc701410f809e000c09e81691cbe0562024c16901f214ec5af8db3021e11f427585550df639ec6b88d9b01ae04cc1e5915b00924604171415986a207e40ac8abc83f3343c0b48f8703570d1c0af41599b6e0dfc6878abe827b241c0278381062e14ec23e84eb0aaa0d440ac925f1f9e3b9423281f9027a1bec08292410172456c1ff8077064a33ac6648bf1035622ea0fcc53b09d61bdc70284af01063d0c3608cee82b30c5c0ac89090e52201448141598a7611f42aa86f71b32381404187c10ee2055c0ac8d910866148a09ecb211211043e06e8b10809f000c09e810f009e23fc74980c7092a2344189922512fa240a027c9010aaa0d440bb88ff08fa13942a186cb1d2628cc01a81f920fe0b1c8aa800d017605740278e93018e0c6c51f898306260c1a18dc895027e25c20fcce93018e0d24471813f112102be74980c712fa4894560404f815e1bec26483ab009e12bc7b5410f827a000c480810f17ca23fc1dd890703f2238a087c8ff09ca19f41cb831b103647ac08788f286371b4c18d83a6872f23fc1cb83a48777241c8a288d0874f19f41d288f3111e253429543a58cfa2e04448435585fa032c16441f986aa0c6a087c729021e0cc447388051cae2dc40fc8a790d56093447485e70e421ba437c8e6f171e13540c388e508c60fba1cbc0f902a504f6001813d11fe03cc484438581e62b1a0a9c6d301ba125c8f590210ea21c7209ec3811212240409e81530cb6238a0a9c3a50dee03e41c280830a5a1bdc272890311c6241c1a18e13084e094c31e84a30a3606541cb88fb0c36115c0a9413d8dee0e9407c838509ca0afc1d38d89243a0afc5f28351064a33ac09e82e71a550e9e1c28be50a5a240c12983291e2619243f784d51d3a23e42af83a71d210e961a881771c0a3c5a1d1c67d1cee22421cbc4e508fa155407c84c90b760e145ad8541194219842c084390d82211c06d8b12870b139436980dd070a125a1cac7510e410e168f587e08703000c47f437f909e2ae21adcee71a050d5635583311cad0c1e73088290f3e3a4c0638f3314660dec27286cb0a860cc45c08e6110561ffc4138e6d09b214b474c86490eca1d8c18386e9094a3e7c3908a1514f217142f58671077629c21a4c4e51ec50c6e37d8e0085f71bec272847d1bbe28c2166c4e508fa1bec26491ff1e8e0eba164d0bd1cba0d7c254849d1e610abe0658894854311f42d08dc0849f0c9c170422786be064412787e71a3e19220ddc98d152629e4730831708ae20a43cf87fb1c9e06ea0f3c23b19f9071e11d8cea83772b5c355861b0e961014799837b1ae9054e18d855e82870bc41838a1a827f0bc4875413d947e064450840f389ca1b2c7a140b98df6380a050c62f19ae096c5bc408184c62f3a02cc97d14f100be355802b8a1e3b02001c905027a01640018a5f005600bc92f88a5025e0ccc46883130e9e1e9c50786ab0b321d247b48a73155e2392017c02b14be000c02c813d005e14cc05c812f0666020409f8e651ac239f4840882710521cbc6d881530baa418407980f123aa28fc37d85991c8a1aac5268487044e0e041bd837f149e02846bc8a50827f02e41998bed14aa1d3c4fd87a681032f940408b0115e6296a040c333025e13cc72981bb0df602043d38f41141e1aac3cf87210fd2179c1af82fb14790206729812f0a9619a4299847914d220ec43d872909fa478425086ab0d5a1adc43f88811f321c843cf8e4f0f021ffc53385c50bce050c8a085fd0102133c5098485027d06ee19981bb0e9e283c54641bb9ca621b205cc3510172166435581bb1a1a39220ddc0b90b321aac37d8e4506a2071c4de80fd03ce06ea0e3c6fb09e6179c6ad87210d462f1c16640b98bae07c405c89eb1cf20bec17789c2837714cc4e589f701a60c4c17d84cf054102e605c89bb12ee26e205cc3512066400c3558175168e031c72489cb0172276c1738c848057297c0018059027a00bc0e382c9037600ac2cc86ab1076241a015c02f027a01640018a5f038e0d4416481bb06920abc48383331076) (q (ReplayFast.packedGroup 6 0x370c671405980062412027c3231ace3c5200fc6f708461b4c36080f28007000c02780590a9e13ac032808111fe11f429d8fa702a63b9423280af003e1bec07e8f5b11de0b8c90581731b69007e05786cb0d56054c00f80db025e0ccc41d8131022e237c46586f305ce1f62098c0af0d963e9c23284eb06a2179c21a80b12212307a06dc0af0d9e1b0436581530261007e05786cb01b63e9c232815309d602c41a8813f069a007c47a88e112620b9c0528c18815f400c05740db82a6036c05786c10d9e04c209fc08320521a148174131826203ce37b808319dd036e6c488b4815f13ac792922d0e39023e7b58cd681030d4490a88fe80cb01640278381015e0204032808f01b61b2c355883b12821b2c40d813e81b703cc484408f815e1bec1c0805900ca03f46cd881b0a7611f4275854f009e0d4467d8ae9162a1c8406d80d709820f142db83990be2356c13a86a70696176c6de82fb1f2a3eac0aa808e827f04bc5f28ec6827b48cc43e4125820e065417140f38d9e1b0409e408193da020409280f30b3104f637d80fd1b36153c40d853b08fa13ac04187711f4e3d6c7a390670cc20f248ad8ca105c5049637d808101fa366c2a7853b08fa13ac09286ab027a031c28881291c5637f41e38c8f00ea13ac2a78b19059904f618b81330fd225f440d831713e63a8c3e04125862e33ec58a80c7024903ce36589f0815f01641c0804f00ca04fc05780f320862b22079c0af14f2358c3d888870a76476458d813d237e29b2057c0f3015e045e82188f2815f03cc08b853b23b223d44678539062e04bc41d84fd015e438a08bc317025e14ec8ec86f70f82020c58a8771095e0c9c360906704a6420c47440f39dc603cc821853b23b2045a079cee3025e14ec8ec80f31c3e050c18988de82870cac3d788de827f22bc09f81432086277a0a1c53b23b2270c189813d109e278209fc13d027e410c29d91d9141a39cc57f413f827a14ec8ec873f026104f629d91d907b5045e6b187b1110e46fc5958a6e815f0ccc43c887a81030d4490a4065809e01641c083510a763d3a02cc06500b248941c0405980ca013c001808100b223fc74980c701e602bc08b813f027a295c1898404827b04bc29688651d26031c365812f09ca1bec39080fd0a5a28cc01a854308fa0d4452e83331cfa1c9c09e83110eb6149c52790631746115c1e9834b176504fe4f68e9301e6031c4e28313024b25f44f94117822e3a4c29680c7024a0c4c34e879f10520fec2ae41258df63a4c365854309ca44145198035058e35ac4b8824f1e7d045e7498a33006a0b1c6b586cb0a86139488280f3018e1bec4e2831313e6253c17e824f059102be47f808114aa0c4c057838480b3013c0328003010223fc02c80f31d26031c08b81f1027e049451f413f81e63a4c063813f025e46ec59c89a314ad04fe52e91bf14fd0496189813c822f03cc74980c713e6271444a89d280b303cc74980c7022e109c5f68059237e295208bc9db139622545044081824a020408b88ff092a04fc1978f3f1342266c79f8495213a260a09fc9d31d26031c24a813f129d045e37b8e0311fd020608b8159037627ac66e812f092a02040a181f9028626244d6908d12d507e609780ed198e385a040c1f913d612544cc86cd11da0bc4040860483f327ac097849515ca2a3c4d880f5060d06ee0ac8ae113fe2a2484e8ae282b3381455b4065809e000c032812506a205d478b4125817223fa08bc0b9156d0196027800302b206ec5f28064821f1bdc672811716a101960928065021e0d440ba81f9044e46fc14e422791c22c0446f41f98a5a04bc6c48ce50f82025432c80b1064e31bc4178c0b045e0d82092c065021e394c1d38125148e10ca092cd8919ca1f040928659064e089a032c10f1ce607e447f852d1ce604c46c48ce50f82194432a832700c907e64ff83ab1b1233943e0832704c506ee001804f02b2043c45281f903750a7647a8b0111e507e65f2852d025e0b1429683511ac646fc3138e0d1b62236c45b80c7104e2f142b088d28377056402788a511da394c2948ddc8263228c45a88b3228a2282087c10f11fe06ec09884e503f106ee47f810f0376139414e81f98dee33947a181178846483a087c8ff17ca045c097810f0a5a07e4162c3a514f107e619591bf1e7e2232087c117021e07e4546410f821e3c2208bc1170377222445184731141045e502811713b50566027835102ea000c0ac81bb058a0c5c177875f06360e547bb431b86360a72177c2c5062e0bbc47f8e05136e0e5c57342ef941a381450142c586920bbc47f82c516020e568fa889a858b1d7c16242ef86921d7c14e82ef0ebe0a7444481f10a550d261a488ff072a227408788f4872b1b4c272835107290d261a48e0511690e5637b84231e4a10821a4c95713b239dc4ff4159809e0d440ba800302b206ee47f84f30da603748f5849702462d1c1ca4159800605640dd831712760cbc79f889a837706ec0978f551c3e42da0ddc8ff074606ec47f8349074707e449d415982b20e8c4714433951e46f45354427951e46fc535442389ca1b3c2ef871a8757272c4ed8a07228a28221bfc447084504c61bf83ab160247d409891bf12fd0eae2138397062e0eaa213c981237e26321d5c0ed10ba42a4524437f99ba0e9c78491590755054e36981528637) (ReplayFast.packedGroup 6 0x304484873300b202bc08b812f05fe0c4c094872b0d560d6a094c3271e062cfa079cefd014a03cc3d64117914a480c057c05911220e2c8d080c1015e06ec48440af91a202bc29d83511b4201641c5889123422244065805909be0c4c06089091f22140447140af91a2016408b830b071602bc0f78128815f0e2c05780c10a76000c6b4838911f104a602c830b04ea247a08bc129015e0304270805902ae04c44bd897512e611541278351022d04c60ab81310ebe0e1c6c78058826302bc060853b000604c41578d6913220e2602c82ff1b0d0abe02c813102ae0bfc09484e10a76258455989a708aa1c643f5904882af055c446424f90a226020abc129015e0304270853b08fa093c3998e230aca1b542388b290d8a419c3b8877509863ba40ab815b1069093e09880591b1e2272098c0af112d04a66bd80af0182138402c8351055e045c09882ff061604a4325897b025e1cdc763413186a2138406082af022e02bc1c4824f072a04c44e2439593a2446c53642758b9209d43f58d76849f0e241a884e101820abc08b80af0a7601640b78db31f5611141ca839714ca229c12788aa872f0abc1a884e10182045c4844395915e04cc4a1438986a2138406082af022e02bc02c838912f607bc4c0438986a213840608117070e01640f7835109c2030408b89a0870f02bc4ad813313650abe02c82af015e030429d805900060e546b4838711b6361c4694387800603041ca8f910e660e14057853b1ad201641c484df01960e1c69785c90a0223921c3c4e101822c647c880af070e29e21cac8d10006016429d80c1015e0e241c583952342247a1cac3130006016429d80c1015e0e241c580cb0b9242e43f58ea0871702bc4814389912e224c2e48389249222721c4c6eb248d0e1e02c86ed09be2ad41c38aa6870b0c4487842af86160bfc44640af86a2030490a82af1f220e14448890911a20cc405742af89c214ec0608d251d9e3b9415787330c522ca436286d919de1ba4448805909be23f447188f911a20e1e2a484f4855f030415783858db227d2157c90911c6224415788d087033ff4647437f853a369a1aac58308dd0d3637d85a6803b01f400e434b8e0648821a4cb0500b10d0e248805882ff005c0bf432d88060e1a195c2ad17110c6e77680588033006483243079bc2016217ecdd900b10bee42a805885e3139c1dd42ef80624822173c82300b1000e384800285bf13c41e642cd8afa46ba164cbbd17750b1636585b4856b1ccc311408d811a495a159c4df24e10a7638489c88183030471f42278a9e3e247d5915a828714ec27082230436021c0b0412985fe0c2c4a540c1920e0304113812900b21bac29c853b065a3c7a094c0c100b2050c18b822702d204a445040c181822422044c08902c1089e48380c1112224246eb805883e3445c10c413180b2137c0978bcd06661aac86090ce82530bfc43840f3901203ca060c9070252030409881690a761384767921301ba3ee47be81f882630d4490a813100b20c5c29d84e111c60bcc194835f0fd6443444840c180b20c5c0948fa72426138423e80c102d2089c0f880591bc2233c56f8b5883e3020c802854f06a207c2113c12924263e9c02c8317018205a41a8847d09c2089c02c88a31142229c35884db0e26217c4348db10fe22b7c7854227810640142a781f18e0603f4674832522b602c434487988183020c1a892151bee0c9406041338666016417f923d1e1a386406387eb093e33ec40190c28253240c09981690a7607c4094829d00b2252445988f3044e398c1798cff080e3c7c42f866f1a2d0a7609481f1026605a407e8fa7088a016429d84e1129222cc5a588cb053a3c7c06e87f30b861aac36d8511123a0e641bd8a171632113c497429d916604bc92288de825307c4099816902520c5c02c829d1bc2050c47a429d916a3364451426385e60bfc4e1412983e23e9c222813302d214ec27080fd04c63c7c06e86ab0a2204a41bd83d1191e2c6418b8059053a04bc0a18ff112610a7645a88a71156285c227426383e204cc0b480590a76098c0a18f2111c1098e29c8059114222d417f86b105be39c426d886f114e39b468a87611155089e45988df237e23ca0f8c907026605a40f881f980b2404445241f1826607c406e851106f60c5c02c816909c211f44618af9073e409c02b88a511f2172426d8253065e0ef479e836083e304cc0b48059114a3c8446841339206224448381330cfa016418588fb03e21fa45cf41f18c3614e4113413392062244483813303e207e447c413382662342124cadf06bd07c602c830b062e0fd42418dfb07163a9406382b5056607c46918389197107e602c830b062e14e42e4826304ea1fac3d0887523da19dc3a581f9049109d640190b920aa1c42131c0590a76138418587190fd62e7a127c719089d089e3cf8e4f15ae1d2c0fcc6ab21821d020f8c30b0b9642b4745413380b20c2c3588c370196140c099860f10c23c720ddc6d902e70c8c74a41598db63ea20aac4c10bd9054e06f839282870c5c29c812f066620ec39486ab19f6031c703413f818e41c2098c1050e060d0c6fb8b8b0a421cec5848164822f05bc71140f387ca0dfa06dc22919f902be189835481031c0c76b86550ca21ccc3178f1080cb2e2c2a8870301fa0d0c23e84e711860374094851b00de))) (q (q (ReplayFast.packedGroup 6 0x3060018a98816f000c4c740b3922223fa057c5391de102061768fe680df05ac64940598e0a0baa002cd4918663072001c00306a20014085805906160d4a00dc6ab0d5e3c7c47f400580b2000c4488005015e14b417388271052175441587ff10661fc404080b31b6204bc197814f094e030405b80c50036125447f84a906460cbc1a88175215601bc399890311f2412470e8d270d56149c47d40c5818202bc17388330fe2055c02c40c1816602dc00d80af025e0b9c4138db1065e053c25480c0803702cc02c800500060d440ba801a8183020405782e71056200c414879f00b2135c002800306a2060c12d8cc50646434404b8ce1018e2f2c15b86ab0e1e17140f28ddb054502de05980af05ce20cc3f88059224222ea059c0051149020646880af05f60cbc02c80af05ce20cc3f88cd1000a07bc05980af05ce20a42ea80591e560bec05b800513d2020406040b380b20bfc18980b2818302bc17d8005066227ca05bc0af05ce209c6d880b71ac628fc057800515be0bea05bc0af05ce20cc3f88059000a098c2eb824880df0d4447540658dd63eb47758f56800b224400280af00b2031405b82f306621af417388271cda1bac74683091176241c3af8351064603041ac80eb00de019448140c1818a016429682e7104e39b43758e8d016e0c2419888bb03061af47ea89070646140c414879f1e020514126809721b2240a032c18304f2019406040eb84f20d1c50a8a790306030205bc33100b20b9c415880309ae41dc35586eb0e2e16142e280c510661fc44138e6d0fae474c2d680591faa1cbc39891d306c609341af82790dd603e43e882310cfa02dc45d8183179618140f681e505ae047416782a6816f02dc47140c591a20cc417d40c18e7e19a4317825b1a1232b4872858f0bf20312032c183064618bc12d822321a2021c032406f81aa09a47d84065830601bc16781951e1e0ada002c0af121222440028f9105ce20a472780590a5a19f44838065018223fa002c2e710661fc402c80eb026605440ab87330009054609980eb0e660b9c415880300b2135c191815102de285453c8d1104aa1aac22b852714e505be17388330fe201641798779065228941a1415791c64354481415193ea1aac38988e2826703ac17388330fe220ac401805909ae04cc0a882f31dbe1de47b7415180b228fc6bb8a788267016447187131dbe1aac188862f0ea903ae17388330fe20164471867d1dbd030665e87271bed01be0c1806f169102ce1a89198815f000c480406f99aa44ba001c00300b204cc0598b4b0cd20ccc05788ff01d61bac3af812f1d1a094c321864f112222ec441888511fa214c7138151013a01bc47c85c910a2322433d844511f6185c0ab843e8167016400186eb026604bc0a580c106a2193c48180b311f901be0378d7c825314cc29b8aaa816711944034003826604bc0a580c10a7e0d444848733100e111400183111f160e1474a875911f61b5c36386251ace0aa4774865d101623f2001c133029603041a88909100e04a43998059016619a4097853f000607e4674863d049e09d41918c9317561d640b78563118618942dd842d0cc109d63348fb311aa21ac1b08d150fda42cc469424f88ba1b2443541f982660d244714157853e2162059c0c112121ccc059870319d2240c31e8133029603041a888070e6602bc47f853f000601647b4900508d22fa432a86510ea61aac69488d311ae204c46a40b3920604cc0a580c106a214fc7b490051b3e1ba45aa8059015e23fc26884790266153400188cf11a6235c6b180f5016504ce0ab88a501823cdc09941bb949a473c508413380b204cc8d088908267240c0dd80c1015e23fc44881330d5627d20ddc00311a1055e060890902ae05ce79b88a482af02bc47f80c10e66000c02c8891114a23441858df711c63d343558172826714cc099805881e7134435789788183241c0608317015e016429888fe81d7422402c40c1920e03040ab81bb01e603ac02c812f0d5e0c5c197872b0612134471b80c7120622ec6ab82531aca12a41b088f90fd6200c80e40f380b2055c0dd84ed0182242418b84d1025e1abc71b80c7200a3b3c02c8351060e04bc18b832f0e560c240fc88fb11fa22ec0798d6511f107e60a580b1068a444447440eb80b204bc3578317065e1cac18484d11c6e031c1838a791172094c6ab836101d612a43f58d4d100640744724157818224240ab81bb0ace22920ddc1bb018107be12989ec82af06ec0fc831700b207bc47186af09a20ca40ab8253120507be0b480f900b240148588ef52026143c0ae809d11c61abc268871310be23ec47e874711f106ee18d889082af0bcc1ae8712826703341858e43095230aa060c0af11fd000e057800305fa23fa001c00300b20bfc05786eb1fce23fa001c8a500063cdc060413195e23bd2001c003015e030409982790dc20c4c1a8813102d23b82099c27914c504c618980af00b223fc2998f2b1ba62044281887516ae22ca060c0c100b202bc47f8f2b102e1d7426888a512123e444488117966a238a060c059015e000c47f80d30d6a0c4c13c80e506a21b841928c50815f0304057849511a204c409981168263016417f8313018202bc24a84e10a7611f408b812f1212159409881290e561aac74f8ea71d2a455c1e180d7042a230c137828a8263) (ReplayFast.packedGroup 6 0x33240fd8cfd049a155c5f88031002e350c17f8be70f761e2401c8c1d007608fc1218d490d1211dc1d880610216324c64881768073082c6648be70f7a207c2c781fb19fa44748708d411a9200e411e847719d60ec46f383011a890c2e1138c3d028f051c68342af844a33aa0e3c30b1a8a0704695402583f633f42c7830b1a8a00941d883d11a820abc4188d490f7a207c1804025804a07ec67e847704b62d1403a8c1d008e071a185c68f07b211da183cd0703fe33f4183822680f7009403d430987fa3292183cd0703fe33f41128ceb21da051a17fccc905fe2fc2180c66b0ba100e6334868f0d1235146a483b70ba100c66648bf10602350417f844517e2005c5f387bb0f7a1e2440f80310b3616946a28d4b0e1a34aa018c03117e2402c1ce83b109c6017c01c803b007a30746758de71ca243fa180ccc917e20ed41fe82ff19490abe8708205055d0bfe0df8d2a85fb16cc0ef8f7e85e70bcc22b8b6085f7155c23b8d4308020bce492845912250bae11b8d4885cf090c6a442e1828e33f2158c2351a7d025e04b8d470446100c15842d799fa076c0ea822119d62904166c23b18390ac66dd8d40855f071c60e42a78862365a151c76b1cd10a66274856c826303e40984275845633f2131c37d114d09560258c1c84a7090c60e4005844a08a41158004849f182430982499bda07d2104cdf50a4507e629a914083e3184c3cd41959a5633248e281bf040a2fc20a3c22b1a910516308873c826713b407c8f70815f324464940ab85da34aa052c0d318b61ae44d589b4811705ac444406f8116058a024c8d10156012403781451212029408580af032a2b12057c04900de051448480a50196052c5be81f9060a2b0a055c04900de051c48440a5819602bc0858147014a23fc9178f510d5602ac0ca909f14f902ae099832112650296052810b032a241a052c2490196042c0a58c53058e1d340558c1d041207c4052893f1a4a24b2124c321159608260658248832b0c841044145809201bc0018145032a29841278ad318ee4322127c04900de05140ca800314c2051c56e824f0196000c0f8922515b1093e065800315b60926182833b03f303b40978857242e13e47ae41f181da0cec72c84f910ad06560018a4b032a496c47f41958216052c90a414786764562079c1b9199d01be0378900815f04bc0578e630f3a3cca037c06f184a03aa059c1f10b4502be19c9134811311f4044406f809203ac484889100de05b472f84ed0166241c0b68e5f11fe3664292900f11a21ca423c812f0a9a034c35c80af10de21dc73687e50f4620547688147091a0fe4539406f80922bf447f806f160e031c483853301e62412037c16d0dc223fc0378c9f14b604bc6e98f41148a398c3ce406f825e01bc7c28a3e816703f437d9047229e34da037c6b91e823c1c0574049809201bc075819514aa012403780eb032a27ac024806f01d606540858321016607e48a6833d064234ac1b88301060a096451d41f98642042c0fc8209897e02ca0fcc1f90411089e1148c1c84130c8469541f9860a1c520cac321032a04cc2708f67138904ce085813283df0be44e141958642042c065819502160c8405984e11ece27bc1828d2a83573ea47f44195897e46b2037c04901d601bc480417591023afc4214173a1f235220b7c541220904ce47f80e5061d01be03788a5021605ac72f813280df05bc450816f116605bc03788b082df05ac085923b0267317447f40eb800623da062c4d315e901be35880cb167a21843ca8ff28093012403781331332031419089eb175e2eac27981671c6a03ac93c837904b209fc5e187cf238904ce024806f026603144f5816702de0cf4190836f04b2332a0b7cac314aa42ec0ab8ac702de059c07c8a7715822a9419b82ed165622044018ebf1b8a473c511416f94ee2b041768ba71655055e190815182ce2e72062c04900de0312099c049133201be0b9806e816f05ac1ba406f929e02dc190806e823b139c07e8cf51d4e1bfc35182e0815f14e47074049815e01244cc80c513d6059c19e8ccb04b20dda075c33d144d02fe273808a8093047402480bf0932271205fc00314950126024849913e627c404d89ef0a722c1c06380f30265026e0b68c352351012600189e300062a74024814501d60542024c169064a03f4276854f0df601246b88e7b2362009c2f78481017e0b8c1b282cd044e075428f809b1b4608620a8c003153503ae0b480eb064e141c77a414580062a7a08ec971016e253c0b58e810a1e26844cf816b1b32267429c816b0d62383c43b88151e5638fc47f40af815e2402062c003152d02be062889102da04741a789f3164a02bc0a289dd1386313c1bb8373049a08243e94145823a27cc0578b25138a05b40a889f0815f2c940578145139d02be0578afd2395051607589f0823b0474484814502ae29e453e8a3f02da14e43948a7b1c6a397c0638a0111fe3db419386b9093a2bb47d64157828a242408e815714b630b40b685390e52409443f8e4f0e96295c52c861b201e293a0abc16d066e241c0a8c53902a2409447f887f0d722baa0a8ce5f12090516484811d028a28fc53c829914f905160a28c2d14b602bc3578132828b1bac040813395fa23fa08ec0f909da05b48bf846b15fa143c0ae82b1150503ae35880ae818b000c05b81ab13c5)) (q (ReplayFast.packedGroup 6 0x86a01fc03f19fa00041858d06807f0144011800104ba231c5d78bab1a56025c6a281cb17e2084401f8df0812f167402581a080a3086c0118cc9000209fc012cd2b037e0704012402399fa000c000802300a2073c0e98039043e30740a390ed0d2e243a028c0231a8e33f42ff800300023324110821b03ae075412d8d4517e22b641878030804733f400080231a0e014461e822680a3008c1708d06804b351405a8bf08047009400080970b7a08140cf819d00a601446958bf100062ebc5d580c3145e008c05740c397e2000c3438d45039622f204bc09719f902be0e58d44812f352464982410486095469f40259a8e33f42ff800300023324110821b004a16f4102819f17e202bc0e186871531009667e8d471992086c110858f0bfe000404b861f07ea34ac0128260815f05f41fa8666804b000c6a380010cce02b46a28691038200940188a2c812f352442487b7048630746f382611a8a1a44192817f17e1023634f8b6480fb1dbc87e884c809b01340ad8bc880bb056c804404b8b7202b40298342807f00a4023820f1b1a01d2011c59d1bd500667ad8cab0345000667580011a0e006400082af1a0d0056675824d047202ba000c00104b20052000cceb0002341c0118019043d008e0008ceb06b2008c00081e5002900066a380231a8a160c67585af002a06940008bff0096076c6648d2b0ff21ecc3dc87bd04b608843df885b018219ac3398d491a862a8460e803f03260afc1608d130cca003c137827704f21a643518d4b1862186435d404b99d62fc4025805d03ee33f202ec23b183a08e403e404b80022ffc0118d451a8e00540d28cc904b6088400e8c1d21f2352433580c08003008c6a28d47002a012c0fd82d700024742025c20b03d100f61fa80968073036c6834023800633ac6a38015034a008c6838039043e08c46a485b3007a1f241f382571a8619a4159403d804633ac01c8bff002a069411181df17e2004c01e878700ba042c0bb8c928073008c675835919d6341c1178c1d043643e40ec402399d6000c6a38015034a07740f08cc917e200f40258bff0ff21eec12d82210f12030400e8c1d0072350c0118d49048e01f669f84bb192500e68b18459121900763fc87bb0f121e4400b801d0072350a025c04b19d501ee16088ce80c31354229403980fa459404c83b107ea11da011c5b3054d005611e8ceb034e00546a28d070366351c33a88c6803308bc11881731839005611e8ceb034e341c6a38003035e00545f88019004628bc01c821f011a018201cc003145e0dc41bc81ff00f60c5a011c6770cda350c01c8d48803300545f88d471a0e06bc66482230032350c1ec82ef018635041fa802280330c1c1d883d50612350200ac1a71a0e06bc6a38019002a350c1188d49065e0ec41e78d4105fe2ffc1a2878b0659005601e81af000619dc51c823104ae35243e4832f0f0e0b341d8805f00c600546c28e608033351c68381af1992086c0cc8be707621eec20982311a9216cc6e6859b1a8200646a182b3854e01820ecc2311a91066601e8d471992005c0cc8be6834f341c6a3866903b21c240d38d450b5e160c0d985cf103e1f3468381b30006095a0d3cd071a8e000c2f282b317e2069c1898301043d0c4e6838307968a0182159c5e5035e19a41188d490d0a350c12b87c90f8e1edc3be87f510422f9c00c8cc91a8236ec3e28dc707ea1b4c754856f0556493c5b441d99a0e0c4c34b869305660d4c18381d9043d0d4e68381d904350ace33483131a8a1a5c68381b306a62fc401e84451a8e160c5d48bad00060d645ff80131192231442082570a5a135c1d987c90ab61df43c3882707c60acc02e435985fe341a1a9cbf11a8e160c683800319920d4600b8dc88627341c6a3800306a20c4c5f8822f183a0d1c1bc8371011a01ec10f41a79a0e1a541ec822f183a069c5a2802904450c4e334803d0462352412b87c90f6e2f9c6648313059a0bfc5ff43519a0e06be0d78d2a862f0c5c60a434980522dfa1a2c03d22c508f611e834504fe09821a2c23d06890d1e00188bc868b000c12e88bc847b33ac11e91c5049a07dc67e8c9304c208e4648423da38a33ac1a2823d1a890d1634381f723a10d0e0288dea866711d41d6847686631c8c2778076865f16746e64329876a10ea192cb4508c6460a090c4e107fd046e090811b099109263608e008127024c12443238aa6078c85184c71b9d0c6e653871c862f0c5c6098225181d0c5e11486a8862716cc2ce85f2841f00a410742e39ad60b8a098c169026106b603a807709e603ea0bec58f17be2f9a055ccfd047e34fa000c00104163322000c1fb19fa17fc1fa830f17e2081467581ad040a33ac2d781fb19fa17fc2c1823b183a010c87f84311a8619cc30f884510921efc3db883f0f1e05f42e7800101560f8a187c58307ea05fc3dd87bd08261e0c8a8861f1a8219cc2088d42859b0ec43c39162809707ec67e82cd03f633f4649804b047234fa129cde704a50bfe11281ff19f9069e021807480730f6401c407b82b62ff2011ccc90046351c683858f00f633ac0d3878f0f7a1e0c8c48d4905fe0766550806080f7011c0ec807a860308bc87c8c1c85ff089467e42af855e33f20e2c1c51a550bf63928c52847b06d469541c7839634aa030c22f183900e634282fc804b071c01240318416) (ReplayFast.packedGroup 6 0x4640738322807b017c27580eb00ba01343e083690dee3edc0419029002e1c8c7198e3f162a1db4372857f0cc2118447f8367172a00142c98b0d062203940438097120e01fc457803d1111025e00591e922da0872043c087012d01fe03f8890810f01fc4c940818dda020202fc0eb064203ac02f8afd009a1b840b68a63193d017e02e80eb161a005c002854f00be11f47d38e3f09c214ec1b4804d01061dcc3ba84c30dfa35cc1638087085245e42914087858e11f423891d70a4602f483f80e11baa0f7c36f405f80ba03ac586831111fe013404186e101ca2e54043805f014a223202fc05f0155021e07286e106fe222404c8a0b139a42444ee407fa4ba48ba00bc07f120a005c075816d20262bf447f805d009a020c5ca8321200a001418880ad025e02bc6e988ff11be1abc46b88cf010e234a057c12f1ba62352056c0eb062a017200bc07f00ba013404180eb064200142a780ad009a03ac47f801700fe01740418b9506422c3418888b10156226203fc0eb009a017427586f70f8201fc6724097938e254c04b89fc802f0174026808301d60c84002854f06221c240568083172a2c3447f84d10e120394057805f002e4864446405f9ea2017a057c7090dc2039414e888901331c24066809903de312a056ce3f09c214ec909808906da0da439c85791ae605341638c72815748bc26283351489017e0978efb00bd026608584830dc203940674097a122275a043c6ed01ea36b203fc3691f6e1a143914063850a43f2028c049009b0c7407540478e3a1c7c1ec901e80732ec401c4005800a48d407540058a7a0014275856901d60da415280508067389405c86ab245e23fa002c53d0aae03ac002845d163215ac259804d06d21dcc18e8082800b001444840178dc225fc5bb804701a6312a002c90501d60174586853d1af6153c002847d1f4e38fc270846906da0c841b48017063a020c3b98775172a1c0437e81551ae61d347fe8063006602348aa81ab0a45018e0f681810362227c70588b6802f0c84483400581d60174586831111fe00141398327098a2292002c0eb00ba23fc5868d7b0622001423c84df125e24744598549074204bc917801701da0f84385911280bf273c5e9801680bb03ac028c557009b0c4418e8048808f2f4c4bf82ed131500f630d8b928077078c0cb815480732ba4012c1ed03c60f3c2dc8dae802f03b40978533019a3a5c76e40158c3607e2009c16909da406a002c6af04cd0006002825d000a005400080131bce08340e1827e8027000400281fd19fa30741738013002a0004301876f007a02aa009c259000b2fc468381c5002600540028c1d06f230f46a48d07002e0174158401784ea341a002c0051a0e2fc4175803b0cd2000c00086830d02350c6a283b9008e005a009c0131a92021c0124013804a069400286691a0e00545f8800300021a0c3408d431a8a421c1dc8d2b03da0de4100804d19fa2ffc009807f04ae1f243e3883f0fea1e1c3c685d3240e018c04c8c311a8204341fa82fc804b00146838bf1183a0bac60e8d07004a35140d28669000600043418d43077200e467e820717fe4594023c7890f96095a01ccc1d0452341a012c0010d02017a002c015004a2fc40028d451a0e00040238d490cde0724001822b19fa080401c8cc8808f011c1b840259a0e30741758d07183a005400086030b7a08cc114865f00a234fa002c015000a352401280879a0e00046d28274804b35240128c1c80bf00946a440059a0e00041b88c39067e0a8c0028cfc80a333f419f82a2802f00048b1805f17fe005c10b8cc8802b014400081fd002a33f2028c05119d6341c00082251b4a33f2028cceb0f32307400081fd03cd011e30185bd0cbe0cfc0a4403f8c0637ba00ccdf10b7e011c0568019066100f62de8dd1012900e62c483508017002c8504031a0de01ca011c59f06ad007631a82a8800300046a38003004600740fb8d07006206940e981d11a8a2fc433a803903fe2ffc12b87c90f8e1e1c3c690f9183a004c8b28cbb076200f201cc01d0002008c0fb8d071a9200e41bc8371046e017460e4039803a000401881d31a8a351c01181f70d26341c33a80c080630004011876f000200740118d49006230746e5857b22c100c60fb8025846e341a00ec01d0046088c0438665003a341c11180011a9208d411b8d3f183a0134649401d999200946a38023006207ec5ff800103aa2fc40d2825b21f2007460e403184b200040eb8d451a8e352433585fb034a008c001825b15b207ec5ff8be115160fd41d882fa804b0004011876f1992351c6a48031004a00e46a2866b04ba231a01cc0010046351c6f38437183a2fc412e81fb003a2ffa018c025068d008e6a38baf175600040118669006200e468386751a8a074c04b40398062008c3348d47175e2eac00081cf007235241028bf1012e351401f81c704fd00fe0e782608073073c3348baf175619ac04b8d448063086c01c82591992000401c81d517e233f46a381d71a8a17fc0018221061e00c44864039807e00e413f402599920094000403f8a2e008a01cc039032a352201cccfd1a8e008c000866b04a63512011ccfd0006351c0008023007e069402881cf03a2341c5f8837906e200e460e815b009a2ffc03f80130456095c6a487c70f1a02642008ef71a85014601f802304b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c07d806701f2059c8e780e10046036c0ad802722d2155408f8e9b04b20ddc1939103022e077c0b28907120a242448186b10bc1059646788db11ba234c2e4924c822f079482b828b11a103ee027800f01f2059c01180db01c2056c013811f022e22ec07d837901d647140fb8615053e474207dc0f90aaa059c0ad811f02ca009c8b4811f042a084c6e3818d0aea15e4383816901f6107c1e583f1083223ea0b2c0f902ce03ac4b7836700dd056e09384e711fe298c3708c5b01a62342027c0db01c2013a08bc8d10632241a082cc2d11c103ae2aa84bd185e2f0a027c023001e059c07c852d0256362c09184cb09ce031c47f8a630dc22fe424585d5105224142ad8907218e3bcc1dc804f11a501560ae80551b29039e2be858d0365036e011800f1c6a059c279927901ce036c74d80f90aaa2d3c646815b19022d8c63782c111c5039e0078e3501c2008c74d88d1120e38d406384f302ce01bc1938319191a32041408b3d11c6242443f82c31f7d0386007802302ce03e477f88ff1ac2209c73684cd01c2238c7c6890881c3039c4a040a588fe1bd405281ac809f133402740db9db23d8458e86cd0dea08340d940cb8df20ea2062c9091206109447e40a589e61b0c37a920080b3034c14b8e48809f42544844023801e03e40b3833d02c603fc06d8377244e2fd412c8dca801f03ac027800f06821f048c28083112202945ca80e0802b12cc37e8de8801f003c44884d91cc220ac75c81170149003e00a800f014a2244065852d00460c8431787550d562d9c482400f912202940658015009e14b4730802310560c8475c8803020a0cf42ab89051212240c2d583050dd63fcc85c910711fe3b5414a86ab0b8a22ec2a188f900ae016475284e3071a0f747b5907f071e1d6c006800f04da359a052c04f11a1008e082833d0df6453417288ff06423f1c20d86ab0d1a1d5438e8e25004613bc7694015920e013c00a89090e5223447188904802b005402788d1112239844158eb909b22cd406288e3014a23fa00ac8911cc220ac75c88291c9e136402788d1166a240c484890711c63c6418c9277018a005419e8105120a1aac47f88fb236e13940b7413586f6285a052c105067a155427286fb20620294172411389ae2882070ce6110563ae426c8b3514f62e0c53e40879cc220a43cf88391591013e00188f7009e04d412f808701c2224412f903711c6044c482413b84d6353a061c04d0aee062c060c62b21c9021e043890681570bd453d40979f9620ac40188291c9e135c29685470d5e47cc3a2870f02760fdc1aa4087809e013409a80870682421a043c0ab09b2013c09a825f010e025c060811311c5025e04b90028183030c56640ab809e04d404389a113061bcc19b8fbf110a3a7406090030da602aa09ac04f026a0d0464541359122398441387d7010e22ec484913b11c5021e027833d1915013e481804f010e0d045964087809e2244296808702f2043448240879cc220b44298341009a1bdc8c880970e3e1dcc1b8863d0c161c7471084ef0a1a1474290824d0b8a364c2d98dcd02ca19fc330859b0862021a089ce6109b21bb409a86ab0225043608688e282f3128c0c788bb120a398441587c31006218c2e5830d1662031c355819702f209440e641139056200c17c8b1f0b8a044a027c557009d070e2ee831a83830c0c73541bf809a0ad20d9c04d0fc506c60268b40835f2efc48541218a7604820d5c0051aa1069e0268afa834300145ce419d8dea09220ccc00519ad065e02682bc832b013415c4193809a0ada0c0c0051d29044e026811282ff096c0f5417d809a31f20bbc04d057505ce71682868143013493a408f800a023a00bc017014105a6013892a82b71be47a34155809a32fa0a6c04d1b5105260268af6828f0c7c41e4141863e488a094c27904f9046629d8d72821b2cdc45d404f809e240a085c04d0c722de4364404f8216224408689091cc2209c736804f1656238a086c10d159a013458e8023205a189449482c51d6e23fc7b080cd09de3f0c48f410d9cc220b442988271cda0134482864316561b347ac850b163a117c2e28c390c2e19e4222845108b223a482288e4809f39844138e6d0dd63eb419386431fba20a43cf91f9020a043402c87270a06013c6b388ff02822e92086c52d0dd6441c45d410b9206241c448810b1cc2209c73689090c863f7c482410b8216025c38e8555009a0cf420d80b91c4a105c47f84ad09de16e46f381d700963f1c07b819f053e165c19987428217242426c8f8d11c503de22c88f881cf23cc595894881c3013420d40db809a4572067c4491015025e35586d3012d01be07c806f1f45030e7c68a7a8183267450f8982816b06744b740afa292208a056d1491ac102ae6b088fe814b11f4272850481330bd489840979f8e23fa043c41505e5017606e805c80e30d04931816701f2058c75883770a42407c12f87750cb201c203fce1d11f1017e41188271b623dd4471401b80361abc2a088fe80bb15041c8403d9a1623fa002c0eb064203ac02e805f0dee13ac00b80050a9e164c02680830f822e54814836906ce38fc6cc8fb7162a1c8c3b6812911fe142422286ab22ce171471986e50afe1984230842d1b9a132401e807f0246015c8b680870782247448c861b11a6034c5c640878512235203fc0f7172a) (ReplayFast.packedGroup 6 0x224402a8b83014e01945c1806e814f025c01180551046209c7368557009a05c45b580a3996a242204fc06f14b9025e0118557001e020404b89051c0a020c6728b95013e0bc43108a351b122dfc34380f2813f2d6c2a08ce509ca007c8828eac812f0204482800f00462d6c702808320522e5431e819d114a04bc48188e320ce3b6c24d88fc8123008c4a789c50c82274a043c99b010e295a038cec91cc101be0bd8a5a80d7069417b81910336339a034cf5f23ba1d52032ca2b14b9006600c836b2195006607e86fb09fe0b9400c8de30b31006607e80192041016619f829a805f29e48458942801f23fc2668055001e01940418b95005e0164139890511a2238c193806e80cf36c4690402f805e003c0328083172a23fc02a812f099a1bdc81e88d111c623f42369093089a241c60088f880cb019400788ff005e015409784cd1ac2209c4158db1100624140338907037e3e840354067809a04bc357806711c63e947b98327210e22ea033c25d16e50196017800f11fe01540978f9d064e0cfc034400f91fe003c032890501d22342032c00f11fe015401185571212234403280d301ca04b2007c02f11fe01c4026827900aa04bc266852d1ac2209c414882b1b6217544018905121242d40488907067649b480c809f029e39f48a388fd013a028c07887310e5e18f432681c1088223ec47c8067001d02463758e4f1cda133423c852d0a8e1abc8f98fdf16461ca4707870f019216b42c387e5012e18044228785103a099423d40718aae008c017807101030154484817b120d01c60a3807080ff0c9c79f89a102f6267a03ecbd10692048a038c171028101be07a86b5118100fe22b9092805f00bc47f803f00de0154097807100fa09cc1939081147e03a453d407d80e223fc01f806f00aa01666b088271b6204bc02c846d1a4101c647f806f007e00bc02a812f1f42016423688d080b3016452d406f805e00fc04188ff00461f045ca8327114a45dc471403f805e23fc02a812f007e3e84139806b864e01a684088e2807f23fc017806b00aa04bc6b088271b6201bc4158803099a14b44828903120e1abc8f98b23018e0dec034810d11c61bb401f870f0b8a43da034c02f067e2cb4017806b11fe01540978d61104e36c403789071056241448191f3018e0a443578803099a22ec2e5870f09523f2483090fd00fa16f411f80691a0101be66d806d9db6238a035c055009a008c2ab8171112244541b9406985ba0532007c77f001e1cb2033c3830d66121a032c8ff099a2ce4468863f11c5015601188a4805f23fc01188a5121202b448140238006000447b400f81920342000c001004601c400740238002008c007802f00aa019447f816701f2498c1a080bf02c5019604088e280ab00bc007816701f200041a0816324c64614011852d00aa28fc52d8a571f961bb459b882b100602fc0dd901d11fd0156007816700020d04149403f80fe240a017c00f000245c448240018002003c0ab800f0046000401f802f02ce03e4279927924162d8c637825d18f208c41128c9d012231c201fc00f007e0002027c2f7191900fe0268150805f238c48388d1120a044c484402b920a242431d8906805329ec53e863b14fd00466468c81058231ba000c023001e059c07c80db009e00bc4818001239e00a4468803f00ce01ac02a8127018e3a6c01588ff01ae004409b80a702ba198c08b806506ce076c30e4065801e059c190837880ab139c47f80d3005500fe007816701f204ac09184e7018e23fc015c0f7165e2412014c00f0002096401f40018002003c011802f01b622ec481804f02ce03e42aa805500d20d9c108802900da13c4093916900ca00ac1a4820d0ea900ae0078167051900a62fa8057005234bc678815d035200ac1a48ccc80d30004007816701f203fc0b18dff008601a4036801080d30004007816701f2058c01180db1176040c014c0430bea01d4014828c80cb3e4c89282de807f059c1bb4001801e008c01780db0aae22ec481804f02ce03e40958d8b0246132c2fa80571d3622ec4818321000234bc68d827b007e233a02bcb5d0b99015600788bb1206059c1288c78807f0414470806511b900be06d852d001e008c027816701f23bfc47f803f1206015c266816701f23bfc026802f239e36e412c818306de0c9c02a8827105639b43ff890501b2431c48f84590b923d1470e83bf12521aac49885450c72029c8b940558ab61564222845105e624542a28639014e0fa40709172805f0844062827f005e23d46588946805f1334026816701f201bc19380d910fe220444285d510063a742ac80fb00d201b402a80c701aa02a4303802f02b903ee4728f57123501be07c81630086015408f806e818b0844026816706de0c9c06288cd11ea251c128819105ee334a062c4cd01f20314034806d00aa031c06a80d901522d3206cc905218e3eb2054c09d084a133443f88850baa3a74244855b223e0dec22280a907da2482062c5f501f6116447288bf00ca246a02ac12709e201d40048029036100fe481800f01f2059c02689090246035406c812b0962013c32180c502ba01540db803f1939045e3218645015224c202ac0f900a9031600780d901aa059c07c8eff11fe027405480c481f7156c4138e6d120a431c4818fad119a305c69e88f481c340d420a404f809e)) (q (ReplayFast.packedGroup 6 0xa94448830d120900de6968ce7048a306a015c729005500a63698e030e3a1be491640218022035c0b5816d0a9e00dc12e8041004213ac0144021808205ac0b68020808300dc1b5921b054a238c0b6816b006e0dac04c8051130500de0b5816d008213ac01b921d11220264471404182d601041a78370808305ac0b68891009e34141288903200a02c460d88e3032208dc67380951a6500a6021802905ea2e845e19130806f13ac1b883270086011c92f8041241601dc05a8121006e23fc02688e717b22392026c0ef05ea01e427d82631151011e021802900fe0bd41288d0480430084023804c80a344c417b805512b9013e18680aa809b25144a484df012d011e014808700de0bd48ba40439112227402f889a80430084447401b80022402009cb950e76147428c90fd0e06154c1a58c3d040616f428280530cc2158c21e40118022035c002915d120e004c00d80d7034200444848891114a1ca40158e5f201e427c47f86ab09a6033428a89030c3623ea015c0ed025e0cec9398d6f0dd624fa00dc011067e035c00283728023006c00280d311c6004400d80130056019c483402b8a9e366427580d8805323cc47a872914f249cc451402180da0bdc44c40118036004c008801911c500464c180050252323417b8971133a13ac58a921d00220ab4064401b8176008400d8a768043006c0098c8d05ea266200cc2f51919004e009827f01aa02ec009c0290032026c00c800500520dcc7db8d990a12153c2798bc300420d3c09980130262009c021807500560f6466f402b89e6011a010cd990a12153c2798bc31f6e14340d0876d161a3d0c51a90291c6617c477b829923be2f44452877701950066014802b00b20064188804e803300a40158059173a006c0518071004200645a18e7b1ae2009c37d80fd09e614141b281ad05be0aac0de402b818a00ac00d831100a200ac026802909e63d0c14d8a3500fa0d9c0dc402b803629dc014801b0056027c8e6802109e6031c4f580f91c6a49e40758027014a09dc00840c7825e3ad449e409fa39a13cc7a1921d0d8609dc0088a768057028c2798f43243a027c03e91c4805300a406b80d111fe06ac19f8327160e031c01540d19c7e035a027c01b00a100a606b800501a6241406b84ed0342013c09980f9161a031c0af832701d6034453c85cb04a229fc01480da81a30bdc896404f81a2013c4e940db91fe426c08a40d780362402068c14b01a209fc06a801b0b29034606880d714f613b42a7917f01b314242e340d7809e238a06ac00506f10346068801b1271034600d8a77025e0342069c27f06f1034637691b2819f0ce486b40cb983630440d48c0c819331bc63481a9191901be0378946818315dc0c380c0818b006c56240bb8036288a01ac47d09ca150c3658a331d26318c3ab875520fe00d46b385130c72418c05d80ca817f3da431784e11d9e04840a140b39a6a1ccc2a9832108fa150c273808916f6093c05940b78312001c00284e10a76054c03240a7800a029a033c89111c624240338904815b3c9c4ce40a98d16050a053c33d016d028e024809f958a0c6452a409780fe2ee4479409191fe039482c4087916a228c4598067116102166bd84690c6214f41cd4081881e31fa036c89d113601b4447407f94f2225c4a0806f128501c6128893680db01b4444406fa2760cdc3ee902480db03d40ba8ed080cf44ec19b8ebf11023f02032c161096d018604282a080ab064419a8cec803f180c10f401b920e015400d812f003e01844828fcb104e019c3fe88e280c3006c00f8a2b00c2019478c890880cb006c515809e80c328ac032401b8036007c097890500da3f2a00dc00f0036025c06e84e71efa03f423e85530e060cfc1488dfd027637e40cf851f0fe6065c36d806e80370184097801f00fe006c038899d2046260a038cf3f064e09740618738803701fc00f8071104e36c400d8f751305006e00f8071003601fc040882d10a6209c6d88f3f1f9a092c7ba8a78810301c44138db11eea29ca03fc061009a008c2ab817116d501c62968c2280c301fc02680230aae05c41b9401f8046007c4f8812f003e003c0408e050f820c9c0418b950dee006c5588a5b14fa03d47d280610f562aa475f810f20de2b24514845705d206447969092803f02040078e0501062e5437b87c109ca006c23e802300e2279c4e98091146a313c00f8e330b2627b4657861b1a6234741608cf280e3003c0408e050f820c9c04186f7003604bc7628071207a007c4c980cf132901c600780811c0a020c814863d0f820c9c5ca801b00e228d42e288fb1206115c6018633176d01c60978ec5010e260c03884571d063e9204bc17b121101c652780711325024600784e5004627144a78091162e49da02ec0b900b901be2a9833f0e06230c1488f7d1bfa170456a83ae80cb05ec566405f9f0a260a00fc01f0c410176010847d09ca2d6c3698ea50e3a067471085b724f606ca00dc907012e135c02a880f1052209c7368db1025e003c02f84e700363b6c471805d11a20c6478c8c07172a242202ec05d20da028a00dc09709ae0154407882b100620a43cf805f0e12003c2a089030036234418c90151e321a744718909018e0cfc08e401b89ce150400d80dd1bf6124c47c80f70269017e483809700ca017c02a406d904e36c40364065812e) (ReplayFast.packedGroup 6 0x1419080690d96003a003c01f0026001c0028c65064200540158b0f0a7e42bc069837317d617d4448833d0032013c53c80571a5d00ae00f8900802b00146328321116222b44578015064e0dca00fc00700022292009c01f000e001463283211286004c49e8b0f0a7e42bc44e80d317d6247c03b85f500ae2f5a00fc007000a0c848c28fa11162034c03588a28027000445a4007800a004c71c8901000e0014009814b06420dcc00f800e804f003c49e401fa29a0d3a009c905000a319448180050026001c484833b1202005619086e7088a34f40694013800a001c6328909015e240a008c4d7005d002600880090026005485a84d7007e24a2009c013002b427449e401381ea42d426b8fc9006644e404e845b126100464a3909d11e1002647680af11e9001e00283211f420de406982590336001c29f8008800f0014190837904b2034c69a8c65000d00265bd820d0191001e7d08009002213bc27980131232225c0038a788027139427784f322fa2f5403b8c99192e0ca45ee40119e861b2c005c00f120100260cd8a91193632340da8c6e800f069417a805b19510016483801104b2035c00280090016138429d801303062bf47d380071d9e00c40a1868b0855001e7d380b90306138423e854f016e001c6bd815916da00e400a8c41020e3f6a00ac47d032e37ec5d88b6d00e6041c62040138022096406b8009014e002c29d84e108fa00142a7837115fa004c84f92410386067437d91ff069a1c8c00a82c71bc6123c2c091791b7e007c003818503a60b8a00fc6fb0a9e1dec1f582d9083a00b417140158026035c00584e100121bec391834d002247fc0ce81c324823e9c12c800506e21444177858100a6001428886fb0a76138423e854f0ef60e4c306840905b2087c0f9861104120b8a009c0d700163e9c57e801104b200141b880091456029c29d84e108fa153c0098ecf1dca0304232804116520b1c5cd8b9922f2392a009c4e10a763e9c23e80050a9e004c0c38185003e0b1c8aa8d6b004e153c6bd8b190029007e0c28fa709c211f408c8cfb0afa15fc37f86a106560494233801f0a9e35ec58c82d91b55004e00280070026020428840279aba0a8410f81f103e900567fe8c410029007e02684611781005616c81ea802714ec270800700923ff401d81ec8017002406b80050022096402881830016068432b8b75248205b400686dd018602140a48c2103ea4952005c01104b2035c0048051002a060c0028ad106e205b419f800d002613ac0238e8f0d86002c0c98c2122f2007c304860d24a9007e0b68011030600142a78259174a086c2178d5d028a184c7f6400b8022096406b8005001201440c18ad102da0dc400680130d86005419f84eb008e3a3c8ff854f059e09a45a4800b02722fdc00f8ba5043643a40a286130a7a148c59985f71721007e304802a8027004412c8ad102da060c36e82db02aa110c5fd8d7b002500560b581a680273f6c5d8400d832e065407182d305a20b3c0138eca8013035c0088259002a060c00680131f4e002406f8031000e017400f40319f4e14ec2708183000a09647678ee502861a2c5b7401f81be004412c8ad102d63e9c270847d030600142a780071af60564040801f15d1002629d84e10306001412c81b10a22219c0048081174606bc3da401f830609645b78c41008a2ec2009c4e1000a05b4009400d802200540c180d7000a0964568837102da05ac00f800d17f60d3c12c86f7214641bc7ed400d84b22b440b5816d000a0dc40c181b1069e002400682590dee00c4851401f81ae0054008818301ce0964568816d171e02845fd90a31fb6009c2f48d7b0022060c12c817d170a110c0d9401581ae0014008825906f20dc40b5801500a20d3c0088259000a0de40b6853b038613ac0b5854f01061bdc58a9029247241bc3918a37003e04f4288401f9f4e0014177801f00a9016613891670d4a1c7a028c8ff0022035c12c800506f205b446880e520b9010600281190a2215e46dd80a90ae1005606b801104b200141bc816b06e20d3c06b801104b2020c02884e10a763e9c0208015023214443b885790afa15fc02a92131d9e1a142b840559f4e13843308b1908c2014e6dd8006808314ec270847d01060014008825906f205ac0b6854f058e1d3408491790a460104060900524263b3c5948b9b07e501067d3847d0a9e01046248b9b0346119c0f1883703d602341eb40418a76138423e80050a9e33ec574910b017a148c309840b08120102028c0d7000a004412c837902da23fc0b5809112e2271452c8a5318d5013629d84e108fa00142a7811919f615fc3508b8501260106044821e800f14ec27080050082001c032404988fa00142a78dfb1d4a0b1c5cd8b9922f207d420690e4808f17748a14043850634ac5da8c4c808314ec002854f0286018425b4033804623d44a188b507de247a015c2190c1a43a2010c5bd0b76046c0f5401381ba05ca008c8bb0022001406b40118022035c0b588a50022035c2ab816d00262244010802b09d6427c3558033120e00440b6889106322424468872924e600a448188ff006f0974635403380660122015c90702da224401b825d0056242201bc371064e436c3d8888712123f0448240138042004406b816b02da195c19f8b9521fa004c031850d096a0b542b28ef7006e))) (q (q (ReplayFast.packedGroup 4 0x6e0028c25000100560028321000e0004587816b112222ec1868d05002a18bc7b480bf0eaa01dc47f86ab17de31ac02d88a6802b09444814001920200044828901001200147d0800f1046150c4138e6d002a3d2c8fd83270e4e3f544844015800a3e844848823104e229463d890280130054004801b000e05ac4e940198d561b6401e4009803a00540048007003605ac4588005000e05ac00c832100420be469588b5115e0cdc59588811006007a010c08b000d007e26f8eb902ee044414788a08037001c004801b02e1007600a8005230a229200ac01502960024002801d069e3d2c53c888f003e23c200ec0150012001c002832104e61ccc1b582cb0a7e06040cc8b7b0d5629e444780050c6a34d419088e718d6007422588ff11d2318c833401f91ea431c69c4015920a052c0048005064200541a7837104b2007c17c90d31a59007e4d08653015a258a00ac009000e00141398327029605c40c086ab01ea2244828906080230014139836b0e66154c1908010801300140048b0f120100260038167114a001c0b38005161e00540048019869e3d2a00ac007000a0c842a982730e660dac007801188fa150c24a84e718c61b543ac80b30c4a3ba42c0801d1c660082004c52d002a0024008893e802b033c1164007800a001c71c802a8027) (ReplayFast.packedGroup 3 0x1ec68c4009800a0004004914d00150026004802312010026000800702e2002400988ac8013001c0b8800500020c84006834f1e9600243658068801b001c008800a8013009c00788ed213a24da000c905000a0024000800702d63e84006825906d62c3c45d8891061a34b4452833b121100360028321001200045878371002a00342a7862f03323da400b80c10eaa146439a81830dc613846928ecf05b2023c1c085d902fd0036003800102d6229400d84df000200145878009002a0c841b8832721b61ea42ea801d060a23440c18019021600340cb81431f4e2ba431a8eb307a2009200ecaef18ea485c47f813f11a1)) (q (ReplayFast.packedGroup 2 0x2c8a6909f11fe1aac44888a5006e001c004816b000a0004005910f229a23fc84f86ab161e224445286bf09d61bec391834d0a9e0c84006836b18d500361b8810104b2012c59384b88017001c004816b000a2c3c000832116060d3c1b8825918ce002c0148034801713ac58791ab059234b402c80e50086) (ReplayFast.packedGroup 0 0x623dc0028001000e0c840048b0f02d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25419 : (runProg 6 (evenMask 217) (s25419,get4 s25419 0) p25419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h29 h64 h72 h78 h87 h92 h93 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4005 u8 8) u29 29) u72 72) u93 93)
  have u81 := (R (R (R (R Z4006 u8 8) u29 29) u72 72) u93 93)
  have u33 := (R (R (R (R Z4007 u8 8) u29 29) u72 72) u93 93)
  have u97 := (R (R (R (R Z4008 u8 8) u29 29) u72 72) u93 93)
  have u14 := (R (R (R (R (R Z4757 u8 8) u29 29) u72 72) u78 78) u93 93)
  have u86 := (R (R (R (R (R Z4802 u8 8) u22 22) u29 29) u72 72) u93 93)
  have good : Claims4 f s25419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1128 86),Z5300,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1959,(R (R Z7021 u64 64) u128 128),Z1959,Z1959⟩,(R u49 Z2693 49)⟩,⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1311,Z5678,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2867⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z4854 u8 8) u29 29) u72 72) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1427,Z6020,Z1427,Z1427⟩,⟨(R u45 Z2310 45),(R (R Z7626 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z908 u17 17) u22 22),Z4990,(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨Z1746,Z6440,Z1746,Z1746⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1146 86),(R (R Z5367 u29 29) u93 93),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2017,(R (R Z7162 u64 64) u128 128),Z2017,Z2017⟩,(R Z2759 u22 22)⟩,⟨⟨Z315,(R (R Z4771 u8 8) u72 72),Z315,Z315⟩,⟨Z1330,(R (R Z5718 u29 29) u93 93),Z1330,Z1330⟩,⟨(R u43 Z2217 43),Z7399,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z609,(R (R Z4876 u8 8) u72 72),Z609,Z609⟩,⟨(R u86 Z1560 86),Z6122,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 Z2327 109),(R Z7733 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z986 u81 81),(R (R Z5011 u29 29) u93 93),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u43 Z1789 43),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2554 113),Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1163 23),Z5590,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2047,(R Z7238 u92 92),Z2047,Z2047⟩,Z2795⟩,⟨⟨(R u65 Z446 65),(R (R Z4791 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5743 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u107 Z2237 107),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2975⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4899 u8 8) u72 72),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1608,(R Z6244 u16 16),Z1608,Z1608⟩,⟨(R u109 Z2360 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3165⟩,⟨⟨Z1004,Z5203,Z1004,Z1004⟩,⟨Z1863,Z6636,Z1863,Z1863⟩,(R u113 Z2617 113),Z3501⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨(R (R Z1252 u72 72) u87 87),Z5612,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2080,(R (R Z7297 u16 16) u92 92),Z2080,Z2080⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z506 u78 78),(R (R Z4837 u8 8) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1409 u92 92),Z5853,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),Z7518,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2995⟩,⟨⟨Z774,Z4936,Z774,Z774⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R (R Z2460 u16 16) u64 64),(R Z3232 u64 64)⟩,⟨⟨Z1034,Z5257,Z1034,Z1034⟩,⟨Z1888,Z6781,Z1888,Z1888⟩,Z2668,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1132 86),Z5306,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1970,(R Z7043 u92 92),Z1970,Z1970⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4734 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z5693,Z1315,Z1315⟩,⟨Z2177,(R (R Z7358 u16 16) u92 92),Z2177,Z2177⟩,Z2876⟩,⟨⟨Z559,(R (R (R (R Z4858 u8 8) u29 29) u72 72) u93 93),Z559,Z559⟩,⟨Z1431,Z6052,Z1431,Z1431⟩,⟨(R u109 Z2314 109),Z7663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩,⟨⟨(R u86 Z926 86),Z4997,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1756 u33 33),Z6460,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2526 49),Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1151 23),(R (R Z5371 u29 29) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2025,(R Z7179 u16 16),Z2025,Z2025⟩,Z2771⟩,⟨⟨Z344,(R (R Z4776 u8 8) u72 72),Z344,Z344⟩,⟨Z1340,(R (R Z5723 u29 29) u93 93),Z1340,Z1340⟩,⟨(R u43 Z2224 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2942⟩,⟨⟨(R Z615 u92 92),(R (R Z4882 u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u23 Z1577 23),Z6140,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2331 45),(R Z7739 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z991,Z5034,Z991,Z991⟩,⟨(R u107 Z1818 107),(R (R Z6597 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2558 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1167 23),Z5597,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2051,(R Z7253 u92 92),Z2051,Z2051⟩,(R u23 Z2802 23)⟩,⟨⟨(R u14 Z466 14),(R (R Z4796 u8 8) u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1383,(R (R Z5748 u29 29) u93 93),Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R (R Z7460 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2983⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R (R Z4903 u8 8) u72 72),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R Z1621 u93 93),(R Z6272 u16 16),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7795 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1008,Z5241,Z1008,Z1008⟩,⟨Z1869,Z6664,Z1869,Z1869⟩,Z2645,Z3547⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,⟨Z1283,Z5645,Z1283,Z1283⟩,⟨Z2089,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2089,Z2089⟩,Z2840⟩,⟨⟨(R Z511 u78 78),(R (R Z4842 u8 8) u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1415,Z5956,Z1415,Z1415⟩,⟨(R u107 Z2273 107),Z7534,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2999⟩,⟨⟨Z810,Z4945,Z810,Z810⟩,⟨Z1654,Z6368,Z1654,Z1654⟩,(R Z2484 u128 128),Z3237⟩,⟨⟨(R Z1039 u92 92),(R (R Z5262 u29 29) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1918 109),Z6801,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2673,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3710,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u86 Z1136 86),(R (R Z5341 u29 29) u93 93),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1982,(R (R Z7094 u64 64) u128 128),Z1982,Z1982⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z4740 u8 8) u29 29) u72 72) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1320,Z5705,Z1320,Z1320⟩,⟨Z2202,(R Z7368 u16 16),Z2202,Z2202⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4865 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1519,Z6072,Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z7702,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u23 Z941 23),(R (R Z5003 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1774,(R (R Z6490 u64 64) u128 128),Z1774,Z1774⟩,(R u49 Z2530 49),Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1155 23),Z5391,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2032,(R Z7192 u92 92),Z2032,Z2032⟩,(R u86 Z2776 86)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4781 u8 8) u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1350,(R (R Z5730 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2228 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2959⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4888 u8 8) u72 72),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u23 Z1581 23),Z6160,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2335 45),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z995,Z5050,Z995,Z995⟩,⟨Z1837,Z6604,Z1837,Z1837⟩,(R u49 Z2591 49),Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1208 23),(R (R Z5601 u29 29) u93 93),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2057,Z7263,Z2057,Z2057⟩,Z2815⟩,⟨⟨(R u14 Z477 14),(R (R (R (R Z4827 u8 8) u29 29) u72 72) u93 93),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1398,Z5773,Z1398,Z1398⟩,⟨(R u43 Z2245 43),Z7492,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2987⟩,⟨⟨(R Z748 u16 16),Z4928,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7826 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3201⟩,⟨⟨Z1018,Z5246,Z1018,Z1018⟩,⟨Z1876,Z6692,Z1876,Z1876⟩,Z2651,Z3561⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3874,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5654 u29 29) u93 93),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R Z2098 u72 72),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2850⟩,⟨⟨(R u43 Z525 43),(R (R Z4846 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1419,Z5980,Z1419,Z1419⟩,⟨(R u107 Z2277 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4980 u29 29) u93 93),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u49 Z2495 49),(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R Z5266 u29 29) u93 93),(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R (R Z1067 u17 17) u22 22) u29 29)⟩,⟨(R u109 Z1931 109),(R (R Z6855 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2677,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1142 86),Z5357,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1992,(R Z7129 u92 92),Z1992,Z1992⟩,Z2736⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4748 u8 8) u72 72),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1324,(R (R Z5713 u29 29) u93 93),Z1324,Z1324⟩,⟨Z2206,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2893⟩,⟨⟨Z593,(R (R Z4872 u8 8) u72 72),Z593,Z593⟩,⟨(R u14 Z1538 14),(R Z6108 u16 16),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u109 Z2323 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z982,(R (R Z5007 u29 29) u93 93),Z982,Z982⟩,⟨(R Z1780 u97 97),(R Z6548 u92 92),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2550 113),Z3437⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨(R u23 Z1159 23),Z5408,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2041,(R (R Z7201 u64 64) u128 128),Z2041,Z2041⟩,(R u86 Z2780 86)⟩,⟨⟨(R u1 Z423 1),(R (R Z4787 u8 8) u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1355 u92 92),(R (R Z5739 u29 29) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2233 107),(R Z7444 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2965⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4895 u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1591,Z6220,Z1591,Z1591⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7772,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1000,Z5195,Z1000,Z1000⟩,⟨Z1856,Z6620,Z1856,Z1856⟩,(R u113 Z2605 113),Z3493⟩⟩,⟨⟨⟨Z149,Z3842,Z149,Z149⟩,⟨(R u86 Z1238 86),(R (R Z5605 u29 29) u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2066,(R (R Z7291 u64 64) u128 128),Z2066,Z2066⟩,Z2821⟩,⟨⟨Z499,(R (R Z4833 u8 8) u72 72),Z499,Z499⟩,⟨Z1403,Z5779,Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R (R Z7511 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2991⟩,⟨⟨Z756,Z4932,Z756,Z756⟩,⟨Z1636,(R Z6312 u92 92),Z1636,Z1636⟩,⟨(R Z2456 u64 64),(R (R Z7839 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1025,Z5252,Z1025,Z1025⟩,⟨Z1882,(R (R Z6712 u64 64) u128 128),Z1882,Z1882⟩,Z2661,Z3575⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3879,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1307,(R (R Z5659 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z4850 u8 8) u29 29) u72 72) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,Z6000,Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z7584,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z883,Z4986,Z883,Z883⟩,⟨(R (R Z1677 u92 92) u128 128),Z6420,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2508 113),Z3263⟩,⟨⟨(R u86 Z1123 86),Z5287,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1950,(R (R Z6883 u64 64) u128 128),Z1950,Z1950⟩,Z2681,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3672,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u86 Z1129 86),Z5301,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1962,(R (R Z7026 u64 64) u128 128),Z1962,Z1962⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1312,Z5681,Z1312,Z1312⟩,⟨Z2155,(R (R Z7353 u16 16) u92 92),Z2155,Z2155⟩,Z2869⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z4855 u8 8) u29 29) u72 72) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1428,(R (R Z6028 u64 64) u128 128),Z1428,Z1428⟩,⟨(R u45 Z2311 45),(R Z7647 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u86 Z920 86),(R (R Z4991 u29 29) u93 93),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1748,(R (R Z6448 u64 64) u128 128),Z1748,Z1748⟩,(R u49 Z2523 49),Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1147 86),(R (R Z5368 u29 29) u93 93),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2018,(R Z7173 u16 16),Z2018,Z2018⟩,Z2762⟩,⟨⟨(R u23 Z317 23),(R (R Z4772 u8 8) u72 72),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1333,(R (R Z5719 u29 29) u93 93),Z1333,Z1333⟩,⟨(R u43 Z2221 43),Z7400,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z612 u92 92),(R (R Z4878 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u86 Z1563 86),Z6124,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 Z2328 109),(R Z7734 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5024,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u43 Z1792 43),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2555 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1164 23),Z5593,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2048,Z7244,Z2048,Z2048⟩,(R u23 Z2796 23)⟩,⟨⟨(R u65 Z449 65),(R (R Z4792 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5744 u29 29) u93 93),Z1364,Z1364⟩,⟨(R u107 Z2238 107),Z7453,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2976⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z4900 u8 8) u72 72),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨Z1617,(R Z6246 u16 16),Z1617,Z1617⟩,⟨(R u109 Z2361 109),(R (R Z7786 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3176⟩,⟨⟨Z1005,Z5235,Z1005,Z1005⟩,⟨Z1864,Z6640,Z1864,Z1864⟩,Z2626,Z3510⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1254,Z5614,Z1254,Z1254⟩,⟨Z2081,(R Z7298 u16 16),Z2081,Z2081⟩,(R Z2837 u87 87)⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z4838 u8 8) u29 29) u72 72) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),Z5856,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z7521 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2996⟩,⟨⟨Z775,(R (R Z4941 u29 29) u93 93),Z775,Z775⟩,⟨(R (R Z1650 u16 16) u64 64),Z6352,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2479,(R Z3234 u64 64)⟩,⟨⟨(R Z1036 u92 92),(R (R Z5258 u29 29) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1889,Z6788,Z1889,Z1889⟩,Z2669,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1133 86),Z5310,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1975,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1975,Z1975⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4735 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,Z5699,Z1316,Z1316⟩,⟨Z2178,(R (R Z7360 u16 16) u92 92),Z2178,Z2178⟩,Z2878⟩,⟨⟨Z565,(R (R Z4859 u8 8) u72 72),Z565,Z565⟩,⟨Z1432,Z6056,Z1432,Z1432⟩,⟨(R u109 Z2315 109),(R Z7694 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3056⟩,⟨⟨(R u86 Z927 86),Z5000,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1768,Z6464,Z1768,Z1768⟩,(R u49 Z2527 49),Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1152 23),(R (R Z5372 u29 29) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2026,(R Z7184 u16 16),Z2026,Z2026⟩,(R u86 Z2773 86)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4777 u8 8) u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1341,(R (R Z5726 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u43 Z2225 43),(R Z7424 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2946⟩,⟨⟨(R Z616 u92 92),(R (R Z4885 u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1578,Z6144,Z1578,Z1578⟩,⟨(R u45 Z2332 45),(R (R (R Z7740 u64 64) u92 92) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z992,Z5045,Z992,Z992⟩,⟨(R u107 Z1827 107),(R (R Z6598 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2575,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1168 23),(R (R Z5598 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2052,(R Z7255 u92 92),Z2052,Z2052⟩,Z2804⟩,⟨⟨(R u14 Z471 14),(R (R Z4797 u8 8) u72 72),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1384,(R (R Z5750 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2242,(R (R Z7467 u64 64) u128 128),Z2242,Z2242⟩,Z2984⟩,⟨⟨Z724,Z4924,Z724,Z724⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6280 u16 16),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7796 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1009,Z5242,Z1009,Z1009⟩,⟨Z1870,Z6676,Z1870,Z1870⟩,Z2646,Z3550⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,⟨Z1284,Z5646,Z1284,Z1284⟩,⟨Z2092,(R (R Z7310 u16 16) u92 92),Z2092,Z2092⟩,Z2841⟩,⟨⟨Z512,(R (R Z4843 u8 8) u72 72),Z512,Z512⟩,⟨Z1416,Z5960,Z1416,Z1416⟩,⟨(R u107 Z2274 107),(R (R Z7538 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z813,Z4947,Z813,Z813⟩,⟨Z1659,Z6372,Z1659,Z1659⟩,(R Z2485 u128 128),Z3250⟩,⟨⟨(R Z1040 u92 92),(R (R Z5263 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1924 109),Z6824,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2674,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1138 86),Z5347,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1989,Z7098,Z1989,Z1989⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4742 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5707,Z1321,Z1321⟩,⟨Z2203,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2203,Z2203⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z4868 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u14 Z1531 14),Z6084,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2320 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z960 u17 17),(R (R Z5004 u29 29) u93 93),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1775,(R (R Z6492 u64 64) u128 128),Z1775,Z1775⟩,(R u49 Z2531 49),Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1156 23),Z5394,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2034,Z7193,Z2034,Z2034⟩,Z2777⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4782 u8 8) u72 72),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1352,(R (R Z5731 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u107 Z2229 107),(R Z7434 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2960⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4891 u8 8) u72 72),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1582,(R (R Z6166 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z996,Z5053,Z996,Z996⟩,⟨Z1847,Z6608,Z1847,Z1847⟩,(R u113 Z2602 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1210 23),(R (R Z5602 u29 29) u93 93),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2060,(R (R Z7264 u64 64) u128 128),Z2060,Z2060⟩,Z2816⟩,⟨⟨(R u14 Z478 14),(R (R Z4829 u8 8) u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1399,Z5774,Z1399,Z1399⟩,⟨(R u43 Z2246 43),(R Z7502 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2988⟩,⟨⟨(R Z749 u16 16),Z4929,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1626,Z6296,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7829 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1019,(R (R Z5247 u29 29) u93 93),Z1019,Z1019⟩,⟨Z1877,Z6696,Z1877,Z1877⟩,Z2653,Z3569⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3875,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1304 u81 81),(R (R Z5655 u29 29) u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2099 u72 72),(R (R Z7333 u16 16) u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2852⟩,⟨⟨(R u43 Z530 43),(R (R Z4847 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1420,Z5984,Z1420,Z1420⟩,⟨(R u107 Z2278 107),(R (R Z7563 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z826 u78 78),Z4982,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z6400 u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z3260 u128 128)⟩,⟨⟨(R u86 Z1078 86),(R (R Z5267 u29 29) u93 93),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R Z1939 u97 97),(R (R Z6862 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2678,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1143 86),Z5358,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1993,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1993,Z1993⟩,Z2748⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4749 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1325,(R (R Z5714 u29 29) u93 93),Z1325,Z1325⟩,⟨(R u43 Z2212 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z596,(R (R Z4873 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1541 u22 22) u29 29),Z6112,(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,⟨(R u109 Z2324 109),(R (R Z7726 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5008 u29 29) u93 93),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1781 u97 97),(R Z6552 u92 92),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2551 113),Z3439⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1160 23),Z5409,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2043,(R Z7205 u92 92),Z2043,Z2043⟩,Z2781⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4788 u8 8) u29 29) u72 72) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),(R (R Z5740 u29 29) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2234 107),(R Z7448 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2968⟩,⟨⟨(R u14 Z677 14),(R (R Z4896 u8 8) u72 72),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u23 Z1592 23),(R (R Z6230 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2356 109),Z7773,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1001,Z5196,Z1001,Z1001⟩,⟨Z1858,(R (R Z6626 u64 64) u128 128),Z1858,Z1858⟩,(R u113 Z2613 113),Z3495⟩⟩,⟨⟨⟨Z161,Z3847,Z161,Z161⟩,⟨(R u86 Z1240 86),(R (R Z5606 u29 29) u93 93),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2076,(R (R Z7292 u64 64) u128 128),Z2076,Z2076⟩,Z2827⟩,⟨⟨Z500,(R (R Z4834 u8 8) u72 72),Z500,Z500⟩,⟨Z1404,Z5780,Z1404,Z1404⟩,⟨(R u43 Z2250 43),(R Z7512 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2992⟩,⟨⟨Z758,Z4933,Z758,Z758⟩,⟨(R Z1646 u16 16),Z6320,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2457 u16 16),(R (R Z7848 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3209⟩,⟨⟨Z1027,Z5253,Z1027,Z1027⟩,⟨Z1884,(R Z6775 u16 16),Z1884,Z1884⟩,Z2662,Z3578⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1308,(R (R Z5660 u29 29) u93 93),Z1308,Z1308⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7343 u16 16) u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z4851 u8 8) u29 29) u72 72) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1424,Z6008,Z1424,Z1424⟩,⟨(R u45 Z2301 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z904 u17 17) u22 22),Z4987,(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,⟨Z1731,Z6428,Z1731,Z1731⟩,(R u113 Z2511 113),Z3321⟩,⟨⟨(R u86 Z1124 86),Z5289,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1953,Z6953,Z1953,Z1953⟩,(R u49 Z2682 49),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1130 86),Z5303,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1964,(R (R Z7030 u64 64) u128 128),Z1964,Z1964⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1313,Z5686,Z1313,Z1313⟩,⟨Z2175,(R (R Z7354 u16 16) u92 92),Z2175,Z2175⟩,Z2872⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z4856 u8 8) u29 29) u72 72) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1429,Z6032,Z1429,Z1429⟩,⟨(R u45 Z2312 45),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u86 Z921 86),Z4993,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1749,(R Z6456 u92 92),Z1749,Z1749⟩,(R u49 Z2524 49),Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1149 23),(R (R Z5369 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2020,(R Z7177 u16 16),Z2020,Z2020⟩,(R u86 Z2769 86)⟩,⟨⟨(R u23 Z320 23),(R (R (R (R Z4773 u8 8) u29 29) u72 72) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1338,(R (R Z5720 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u43 Z2222 43),(R Z7401 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z613,(R (R Z4879 u8 8) u72 72),Z613,Z613⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z6132 u92 92),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2329,(R Z7736 u92 92),Z2329,Z2329⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z989,Z5025,Z989,Z989⟩,⟨(R Z1807 u33 33),Z6588,(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u113 Z2556 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1165 23),Z5595,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2049,(R (R Z7247 u64 64) u128 128),Z2049,Z2049⟩,(R u23 Z2797 23)⟩,⟨⟨Z455,(R (R Z4794 u8 8) u72 72),Z455,Z455⟩,⟨Z1381,(R (R Z5745 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u107 Z2239 107),Z7458,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2978⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R Z4901 u8 8) u72 72),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6248 u16 16),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2363 109),(R (R Z7790 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1006,(R (R Z5236 u29 29) u93 93),Z1006,Z1006⟩,⟨Z1866,Z6644,Z1866,Z1866⟩,Z2628,Z3517⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1275 u17 17) u29 29),Z5615,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨Z2083,(R Z7302 u16 16),Z2083,Z2083⟩,(R Z2838 u87 87)⟩,⟨⟨(R Z508 u78 78),(R (R Z4840 u8 8) u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1411 u92 92),Z5865,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),(R Z7526 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2997⟩,⟨⟨Z776,Z4943,Z776,Z776⟩,⟨(R (R Z1651 u16 16) u64 64),Z6356,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R Z2482 u128 128),(R Z3235 u64 64)⟩,⟨⟨(R Z1037 u92 92),(R (R Z5259 u29 29) u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 Z1892 45),(R (R Z6792 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2671,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1134 86),Z5312,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1979,(R (R Z7081 u64 64) u128 128),Z1979,Z1979⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4738 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1318,Z5700,Z1318,Z1318⟩,⟨Z2180,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2180,Z2180⟩,Z2879⟩,⟨⟨Z579,(R (R Z4863 u8 8) u72 72),Z579,Z579⟩,⟨Z1433,(R Z6064 u92 92),Z1433,Z1433⟩,⟨(R u109 Z2316 109),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3067⟩,⟨⟨(R Z933 u81 81),Z5001,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1771,Z6476,Z1771,Z1771⟩,(R u49 Z2528 49),Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1153 23),Z5377,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2028,(R Z7186 u16 16),Z2028,Z2028⟩,Z2774⟩,⟨⟨(R Z348 u72 72),(R (R Z4779 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1342,(R (R Z5727 u29 29) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2226 107),Z7426,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2952⟩,⟨⟨(R Z617 u92 92),(R (R Z4886 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1579,Z6148,Z1579,Z1579⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z993,Z5047,Z993,Z993⟩,⟨(R u107 Z1828 107),(R (R Z6599 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2576 49),Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R (R Z5599 u29 29) u93 93),Z1201,Z1201⟩,⟨Z2054,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2054,Z2054⟩,(R u23 Z2805 23)⟩,⟨⟨(R u14 Z472 14),(R (R Z4798 u8 8) u72 72),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1385,(R (R Z5751 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u43 Z2243 43),(R (R Z7482 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2985⟩,⟨⟨(R Z746 u16 16),Z4925,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1623 u87 87),(R Z6284 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7807 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3183⟩,⟨⟨Z1011,Z5244,Z1011,Z1011⟩,⟨Z1873,Z6680,Z1873,Z1873⟩,Z2647,Z3551⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨Z1296,Z5649,Z1296,Z1296⟩,⟨Z2096,(R Z7315 u16 16),Z2096,Z2096⟩,Z2844⟩,⟨⟨(R u43 Z519 43),(R (R Z4844 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1417,(R Z5968 u16 16),Z1417,Z1417⟩,⟨(R u107 Z2275 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z822,Z4948,Z822,Z822⟩,⟨Z1665,Z6388,Z1665,Z1665⟩,(R Z2486 u128 128),Z3252⟩,⟨⟨(R Z1041 u92 92),(R (R Z5264 u29 29) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1925 109),(R (R Z6828 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2675,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1139 86),(R (R Z5352 u29 29) u93 93),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1990,Z7109,Z1990,Z1990⟩,Z2731⟩,⟨⟨Z244,(R (R Z4746 u8 8) u72 72),Z244,Z244⟩,⟨Z1322,(R (R Z5711 u29 29) u93 93),Z1322,Z1322⟩,⟨Z2204,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2204,Z2204⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z4869 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1532,Z6092,Z1532,Z1532⟩,⟨(R u109 Z2321 109),Z7706,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3076⟩,⟨⟨Z970,(R (R Z5005 u29 29) u93 93),Z970,Z970⟩,⟨(R Z1778 u97 97),(R Z6540 u92 92),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u49 Z2532 49),Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1157 23),Z5403,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2035,Z7198,Z2035,Z2035⟩,(R u86 Z2778 86)⟩,⟨⟨(R Z352 u87 87),(R (R Z4783 u8 8) u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1353,(R (R Z5734 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z7441,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2962⟩,⟨⟨(R u109 Z657 109),(R (R Z4892 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1589 23),(R (R Z6168 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2337 45),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z998,Z5054,Z998,Z998⟩,⟨Z1850,Z6612,Z1850,Z1850⟩,(R u113 Z2603 113),Z3489⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1219,(R (R Z5603 u29 29) u93 93),Z1219,Z1219⟩,⟨Z2061,(R (R Z7271 u64 64) u128 128),Z2061,Z2061⟩,Z2818⟩,⟨⟨Z488,(R (R Z4830 u8 8) u72 72),Z488,Z488⟩,⟨Z1400,Z5776,Z1400,Z1400⟩,⟨(R u43 Z2247 43),Z7503,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2989⟩,⟨⟨Z752,Z4930,Z752,Z752⟩,⟨Z1627,Z6300,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7832 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1021,Z5249,Z1021,Z1021⟩,⟨Z1879,(R (R Z6700 u64 64) u128 128),Z1879,Z1879⟩,Z2654,Z3570⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3876,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5656 u29 29) u93 93),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z2100 u72 72),(R Z7334 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2853⟩,⟨⟨(R u43 Z531 43),(R (R Z4848 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1421,(R Z5992 u92 92),Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z7569,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4983,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1675 u128 128),Z6404,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2506 113),(R Z3261 u128 128)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z5276,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z1943,(R (R Z6868 u64 64) u128 128),Z1943,Z1943⟩,Z2679,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1144 86),Z5361,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1994,(R (R Z7144 u64 64) u128 128),Z1994,Z1994⟩,(R Z2756 u22 22)⟩,⟨⟨Z300,(R (R Z4750 u8 8) u72 72),Z300,Z300⟩,⟨Z1326,(R (R Z5715 u29 29) u93 93),Z1326,Z1326⟩,⟨(R u43 Z2213 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2916⟩,⟨⟨Z602,(R (R Z4874 u8 8) u72 72),Z602,Z602⟩,⟨(R u86 Z1556 86),Z6116,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u109 Z2325 109),(R (R Z7729 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5009 u29 29) u93 93),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1782 u97 97),(R Z6556 u92 92),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2552 113),Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1161 23),Z5410,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2044,Z7210,Z2044,Z2044⟩,Z2787⟩,⟨⟨(R u65 Z437 65),(R (R Z4789 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u92 92),(R (R Z5741 u29 29) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2235 107),(R Z7450 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2970⟩,⟨⟨(R u14 Z688 14),(R (R Z4897 u8 8) u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1604,(R Z6236 u16 16),Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z7774,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3153 u93 93)⟩,⟨⟨Z1002,(R (R Z5197 u29 29) u93 93),Z1002,Z1002⟩,⟨Z1861,(R (R Z6628 u64 64) u128 128),Z1861,Z1861⟩,(R u113 Z2614 113),Z3496⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3854,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z1242 86),(R (R Z5607 u29 29) u93 93),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2077,(R Z7293 u16 16),Z2077,Z2077⟩,Z2830⟩,⟨⟨Z501,(R (R Z4835 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1407 u92 92),Z5781,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2251 43),Z7516,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2993⟩,⟨⟨Z772,Z4934,Z772,Z772⟩,⟨(R Z1647 u64 64),Z6332,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R (R Z2458 u16 16) u64 64),(R Z3210 u128 128)⟩,⟨⟨Z1028,Z5255,Z1028,Z1028⟩,⟨Z1886,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1886,Z1886⟩,Z2663,Z3579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z5661 u29 29) u93 93),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7344 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z4852 u8 8) u29 29) u72 72) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1425,Z6012,Z1425,Z1425⟩,⟨(R u45 Z2308 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z905 u17 17) u22 22),Z4988,(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,⟨Z1742,Z6432,Z1742,Z1742⟩,(R u113 Z2512 113),Z3322⟩,⟨⟨(R u86 Z1125 86),Z5290,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1955,Z6954,Z1955,Z1955⟩,(R u49 Z2687 49),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1131 86),Z5305,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1965,(R (R Z7033 u64 64) u128 128),Z1965,Z1965⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1314,Z5688,Z1314,Z1314⟩,⟨Z2176,(R (R Z7357 u16 16) u92 92),Z2176,Z2176⟩,Z2873⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z4857 u8 8) u29 29) u72 72) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1430,Z6048,Z1430,Z1430⟩,⟨(R u109 Z2313 109),(R (R Z7659 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3047⟩,⟨⟨(R u86 Z922 86),Z4994,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1754 u33 33),Z6458,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2525 49),Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1150 23),(R (R Z5370 u29 29) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2021,(R (R Z7178 u16 16) u92 92),Z2021,Z2021⟩,(R u86 Z2770 86)⟩,⟨⟨Z341,(R (R Z4775 u8 8) u72 72),Z341,Z341⟩,⟨Z1339,(R (R Z5721 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u43 Z2223 43),Z7406,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z614 u92 92),(R (R Z4881 u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1572,Z6136,Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R Z7738 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3105⟩,⟨⟨Z990,Z5028,Z990,Z990⟩,⟨(R u107 Z1815 107),Z6592,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2557 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1166 23),Z5596,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2050,(R Z7248 u92 92),Z2050,Z2050⟩,Z2801⟩,⟨⟨Z459,(R (R Z4795 u8 8) u72 72),Z459,Z459⟩,⟨Z1382,(R (R Z5746 u29 29) u93 93),Z1382,Z1382⟩,⟨(R u107 Z2240 107),Z7459,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2979⟩,⟨⟨(R u14 Z696 14),(R (R Z4902 u8 8) u72 72),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z6256 u16 16) u92 92),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7793 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1007,Z5239,Z1007,Z1007⟩,⟨Z1867,Z6656,Z1867,Z1867⟩,Z2636,Z3546⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨(R (R Z1279 u17 17) u29 29),Z5620,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2086,(R Z7305 u16 16),Z2086,Z2086⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z510 u78 78),(R (R Z4841 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,Z5868,Z1414,Z1414⟩,⟨(R u107 Z2272 107),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2998⟩,⟨⟨Z809,Z4944,Z809,Z809⟩,⟨Z1653,(R Z6364 u92 92),Z1653,Z1653⟩,Z2483,(R Z3236 u64 64)⟩,⟨⟨Z1038,(R (R Z5260 u29 29) u93 93),Z1038,Z1038⟩,⟨(R Z1913 u33 33),Z6794,(R Z1913 u33 33),(R Z1913 u33 33)⟩,Z2672,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1135 86),Z5340,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1981,Z7086,Z1981,Z1981⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4739 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1319,Z5701,Z1319,Z1319⟩,⟨Z2201,(R Z7362 u16 16),Z2201,Z2201⟩,Z2885⟩,⟨⟨(R Z586 u16 16),(R (R Z4864 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1437,Z6070,Z1437,Z1437⟩,⟨(R u109 Z2317 109),Z7697,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z936,(R (R Z5002 u29 29) u93 93),Z936,Z936⟩,⟨Z1772,Z6484,Z1772,Z1772⟩,(R u49 Z2529 49),Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1154 23),Z5378,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2029,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2029,Z2029⟩,(R u86 Z2775 86)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4780 u8 8) u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1343,(R (R Z5729 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2227 107),Z7429,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2958⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4887 u8 8) u72 72),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u23 Z1580 23),Z6152,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2334 45),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z994,Z5049,Z994,Z994⟩,⟨(R Z1833 u97 97),(R (R Z6600 u64 64) u128 128),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2579 49),Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1206 23),(R (R Z5600 u29 29) u93 93),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2055,Z7257,Z2055,Z2055⟩,(R u23 Z2807 23)⟩,⟨⟨Z475,(R (R Z4826 u8 8) u72 72),Z475,Z475⟩,⟨Z1397,(R (R Z5752 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u43 Z2244 43),(R (R Z7488 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2986⟩,⟨⟨(R Z747 u16 16),(R (R Z4926 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7822 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1016,Z5245,Z1016,Z1016⟩,⟨Z1875,(R (R Z6688 u64 64) u128 128),Z1875,Z1875⟩,Z2650,Z3553⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,⟨(R (R Z1301 u81 81) u93 93),Z5652,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R Z2097 u72 72),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2847⟩,⟨⟨(R u43 Z522 43),(R (R Z4845 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,Z5972,Z1418,Z1418⟩,⟨(R u107 Z2276 107),(R (R Z7556 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4979,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1672 u92 92),Z6392,(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R u49 Z2490 49),Z3255⟩,⟨⟨Z1042,(R (R Z5265 u29 29) u93 93),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2676,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1140 86),Z5355,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1991,(R (R Z7127 u64 64) u128 128),Z1991,Z1991⟩,Z2734⟩,⟨⟨Z247,(R (R Z4747 u8 8) u72 72),Z247,Z247⟩,⟨Z1323,(R (R Z5712 u29 29) u93 93),Z1323,Z1323⟩,⟨Z2205,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2205,Z2205⟩,(R Z2892 u128 128)⟩,⟨⟨Z592,(R (R Z4871 u8 8) u72 72),Z592,Z592⟩,⟨(R u14 Z1535 14),(R (R Z6100 u64 64) u128 128),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2322 109),Z7708,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z971,(R (R Z5006 u29 29) u93 93),Z971,Z971⟩,⟨(R Z1779 u97 97),(R Z6542 u92 92),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2549 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1158 23),Z5405,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2038,Z7200,Z2038,Z2038⟩,(R u86 Z2779 86)⟩,⟨⟨(R u1 Z420 1),(R (R Z4786 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1354 u92 92),(R (R Z5738 u29 29) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2963⟩,⟨⟨(R u109 Z659 109),(R (R Z4894 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1590 23),Z6188,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7771,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z999,Z5056,Z999,Z999⟩,⟨Z1853,Z6616,Z1853,Z1853⟩,(R u113 Z2604 113),Z3491⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5604 u29 29) u93 93),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2063,(R (R Z7289 u64 64) u128 128),Z2063,Z2063⟩,Z2819⟩,⟨⟨Z489,(R (R Z4831 u8 8) u72 72),Z489,Z489⟩,⟨Z1401,Z5777,Z1401,Z1401⟩,⟨(R u43 Z2248 43),Z7507,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2990⟩,⟨⟨Z753,Z4931,Z753,Z753⟩,⟨Z1630,Z6304,Z1630,Z1630⟩,⟨Z2435,(R (R Z7836 u64 64) u128 128),Z2435,Z2435⟩,(R Z3207 u128 128)⟩,⟨⟨Z1022,Z5250,Z1022,Z1022⟩,⟨Z1880,(R (R Z6708 u64 64) u128 128),Z1880,Z1880⟩,Z2659,Z3572⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3878,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5658 u29 29) u93 93),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2101 u72 72),(R Z7335 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2856⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z4849 u8 8) u29 29) u72 72) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1422,Z5996,Z1422,Z1422⟩,⟨(R u45 Z2299 45),Z7582,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4984,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6412 u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2507 113),(R Z3262 u128 128)⟩,⟨⟨(R u86 Z1122 86),Z5280,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1949,(R (R Z6877 u64 64) u128 128),Z1949,Z1949⟩,Z2680,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1145 86),(R (R Z5366 u29 29) u93 93),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1995,(R (R Z7151 u64 64) u128 128),Z1995,Z1995⟩,(R Z2757 u22 22)⟩,⟨⟨(R u23 Z314 23),(R (R Z4768 u8 8) u72 72),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1327,(R (R Z5716 u29 29) u93 93),Z1327,Z1327⟩,⟨(R u43 Z2214 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z606,(R (R Z4875 u8 8) u72 72),Z606,Z606⟩,⟨Z1558,Z6120,Z1558,Z1558⟩,⟨(R u109 Z2326 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5010 u29 29) u93 93),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1784,(R Z6560 u92 92),Z1784,Z1784⟩,(R u113 Z2553 113),Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1162 23),(R (R Z5587 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2046,(R Z7228 u92 92),Z2046,Z2046⟩,Z2792⟩,⟨⟨(R u65 Z440 65),(R (R Z4790 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5742 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z7451 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2973⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R Z4898 u8 8) u72 72),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1605,(R Z6240 u16 16),Z1605,Z1605⟩,⟨(R u109 Z2358 109),(R (R Z7775 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3158⟩,⟨⟨Z1003,Z5199,Z1003,Z1003⟩,⟨Z1862,Z6632,Z1862,Z1862⟩,(R u113 Z2616 113),Z3498⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3858,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1245,Z5611,Z1245,Z1245⟩,⟨Z2078,(R Z7296 u16 16),Z2078,Z2078⟩,(R Z2835 u87 87)⟩,⟨⟨Z505,(R (R Z4836 u8 8) u72 72),Z505,Z505⟩,⟨(R Z1408 u92 92),Z5786,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),Z7517,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2994⟩,⟨⟨Z773,Z4935,Z773,Z773⟩,⟨(R (R Z1648 u16 16) u64 64),Z6340,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R (R Z2459 u16 16) u64 64),Z3211⟩,⟨⟨Z1031,Z5256,Z1031,Z1031⟩,⟨Z1887,Z6779,Z1887,Z1887⟩,Z2665,Z3585⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,(R (R Z5662 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z4853 u8 8) u29 29) u72 72) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1426,Z6016,Z1426,Z1426⟩,⟨(R u45 Z2309 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z906 u17 17) u22 22),Z4989,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨Z1745,Z6436,Z1745,Z1745⟩,(R u113 Z2515 113),Z3325⟩,⟨⟨(R u86 Z1127 86),Z5298,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1956,(R (R Z7008 u64 64) u128 128),Z1956,Z1956⟩,(R u49 Z2688 49),Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25419 ok25419)
