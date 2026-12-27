import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577847487) (lf 8560136023695180660784) (lf 57349)) (node (lf 88255274414891845003001860) (lf 927825092565123096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12416630936) (lf 116009885581324) (lf 12416630936) (lf 12416630936)) (node (lf 1728663) (lf 8560117990604973473806) (lf 1728663) (lf 1728663))) (node (node (lf 684626317392527492) (lf 3309863) (lf 9003056046445689634876) (lf 684626317392527492)) (node (lf 24741897609229) (lf 8321925160) (lf 24741897609229) (lf 24741897609229)) (node (lf 12819325087) (lf 7674485120582419595272) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 1044925284241702948) (lf 1990891) (lf 1990891))) (node (node (lf 97317584773257) (lf 3178857) (lf 97317584773257) (lf 97317584773257)) (node (lf 96218744414351) (lf 927837188803641390) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 8707800026287440527368) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715631349897) (lf 7527046280379342618640) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 109959216431168) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 828759092217905164) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 7674692302657953431590) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1597579) (lf 3162371) (lf 6936804531906789441586) (lf 1597579)) (node (lf 819750800901554310) (lf 819741997895434270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 138001394393267) (lf 950357388916310052) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564270233) (lf 855771900063236116) (lf 14564270233) (lf 14564270233))) (node (node (lf 42334217707533) (lf 3506487) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511147) (lf 109959216431144) (lf 103915728511147) (lf 103915728511147)) (node (lf 11806208975238779568176) (lf 1044923083607834632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1044928582776586282) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3228021) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365777) (lf 116553870213172) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772278987) (lf 828743699054886924) (lf 15772278987) (lf 15772278987)) (node (lf 132507057823949) (lf 6936804524210208047140) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930791) (lf 8322285632) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901350691461164236816) (lf 1062950674377408524) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852679219) (lf 6789194546121779052586) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 7674692312553558081592) (lf 11074183301)) (node (lf 26940786647049) (lf 900806795214782494) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738222026797) (lf 1062965521945559082) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 8707628896098669903892) (lf 1663131) (lf 1663131))) (node (node (lf 96216999387275) (lf 3227973) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349415) (lf 783720901484331052) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111747289221) (lf 8560036922513145774088) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1062947379332612146) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295408773) (lf 102265521143866) (lf 14295408773) (lf 14295408773)) (node (lf 132503030849681) (lf 8322482228) (lf 132503030849681) (lf 132503030849681)) (node (lf 130305886871749) (lf 130852622024716) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503516619794991923246) (lf 9002947946860493013028) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10551960965571011592206) (lf 1080943082923098128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015642742935) (lf 927853681478058060) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 6124985643284297842702) (lf 696403) (lf 696403)) (node (lf 16443654356) (lf 7010609518202224869418) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 8781713129760258621496) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 94561490010152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356244535) (lf 87970057125896) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 9002839851673342902292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770711055) (lf 918829986595897390) (lf 34637770711055) (lf 34637770711055)) (node (lf 1646665) (lf 6936804508817045258248) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 936856485370658884) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 6715326495144419672198) (lf 684626314640162832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816619585683) (lf 100063880609846) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465358) (lf 828753594659684364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946225) (lf 7674638259462424887334) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805829777) (lf 900803493190074392) (lf 10805829777) (lf 10805829777)) (node (lf 66524279136297) (lf 116556286394452) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470204565) (lf 6936723447322287325198) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 6789203556619568693296) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16510730430) (lf 8707718983484380266544) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 83571205996568) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531963) (lf 134154579509260) (lf 1531963) (lf 1531963)) (node (lf 1108004269683425430) (lf 8560136005003482988558) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 900803498022609030) (lf 3244331) (lf 9003074065242245660740) (lf 900803498022609030)) (node (lf 59926403964941) (lf 100063880069160) (lf 59926403964941) (lf 59926403964941)) (node (lf 12819226783) (lf 6567707497755597504520) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 765703206855852070) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 792721505079378056) (lf 3342697) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131403384971407) (lf 95665565466670) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 9003056017858387312648) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 6789194542823244169252) (lf 16846250155) (lf 16846250155))) (node (node (lf 6789122479188201341064) (lf 918813493921480720) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286613) (lf 112156629106752) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192783) (lf 1044931877552914444) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 9002857875967457067046) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 872488965) (lf 3293443) (lf 9002839868166017318962) (lf 872488965)) (node (lf 8486322024707295297670) (lf 837756400431480862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911211163) (lf 1071972720797663268) (lf 105015911211163) (lf 105015911211163)) (node (lf 778267) (lf 6567779561946705330196) (lf 778267) (lf 778267))) (node (node (lf 9887797121270329483274) (lf 3506491) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130304812884139) (lf 112158508154920) (lf 130304812884139) (lf 130304812884139)) (node (lf 1630403) (lf 6493992579054663139336) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 801737501433020464) (lf 16443613413) (lf 16443613413))) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605737) (lf 918844280247222324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679437) (lf 90170691190796) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 8707691955289546227748) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12684894363) (lf 8855337954478412857360) (lf 12684894363) (lf 12684894363)) (node (lf 105015777091763) (lf 7600977402648716738632) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595529) (lf 882808885621522444) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880243) (lf 8560081977201117233194) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3440913) (lf 9002857885863061717048) (lf 1105927)) (node (lf 57727112224777) (lf 918821193724297246) (lf 57727112224777) (lf 57727112224777)) (node (lf 68723570860077) (lf 1098994319367241776) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321749) (lf 9002803822876323872788) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938927759) (lf 3408201) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994343) (lf 94566053478444) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412634141899923931268) (lf 6936741458422261956616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 882806692772347960) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677910023) (lf 10939727936) (lf 1677910023) (lf 1677910023)) (node (lf 1080961229026328720) (lf 100063611715638) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8707854109071898132676) (lf 792723697592205324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058063) (lf 6494019617145101828134) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86441664369572064459407374) (lf 1080943083728535568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076626847213796245654) (lf 1080976068271931468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 792721504877281294) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 8707709972986590625834) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 8560145037491505184828) (lf 40134926016521)) (node (lf 102816082649227) (lf 95661001654312) (lf 102816082649227) (lf 102816082649227)) (node (lf 35738356211743) (lf 828737101985054728) (lf 35738356211743) (lf 35738356211743)) (node (lf 827427) (lf 9002893894868871446548) (lf 827427) (lf 827427))) (node (node (lf 26939175837705) (lf 3490139) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 819750798014988334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 9002839845076273135624) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 1098992669026058320) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10330573028832560988168) (lf 7379409277394614468624) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 837769598262853778) (lf 102262634971194) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858267791) (lf 1098969576328445964) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211025) (lf 6789203551122010554406) (lf 7584211025) (lf 7584211025))) (node (node (lf 319523) (lf 819738703118647320) (lf 319523) (lf 319523)) (node (lf 66524816023605) (lf 131949717749856) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002017000365523092) (lf 8560054940210190172174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 8781451916583824146480) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 8389599297) (lf 9002893910262034235440) (lf 1335429)) (node (lf 1368103) (lf 6862972508620426952734) (lf 1368103) (lf 1368103)) (node (lf 34638576115755) (lf 950352989795991572) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 9002866869972572291086) (lf 5973385241) (lf 5973385241))) (node (node (lf 2885787659) (lf 3178801) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350157) (lf 6442975272) (lf 33538393350157) (lf 33538393350157)) (node (lf 4362592317) (lf 9002677715489687502856) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 882796797167697958) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845490254913672) (lf 3342701) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 131404458745999) (lf 95665834098734) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262138234951729288) (lf 828740400519954444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 8707655926492527198244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7969822190145161576584) (lf 900799095143661584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 64325255864341) (lf 1080977167783411776) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 1044932977064558604) (lf 44535388905489) (lf 44535388905489)) (node (lf 1085498367919587536) (lf 9002893904764476096550) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7674728338052042227762) (lf 2483134469)) (node (lf 57727112241189) (lf 954849988058808350) (lf 57727112241189) (lf 57727112241189)) (node (lf 7010609527555859234970) (lf 950356289807319082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 7231862348601457147924) (lf 1810643) (lf 1810643))) (node (node (lf 25839664226315) (lf 3162431) (lf 25839664226315) (lf 25839664226315)) (node (lf 130304812884133) (lf 8053850152) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681079912863791333380) (lf 7674584199774221926408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 882802294725836848) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416572945) (lf 112158239719476) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928820162629) (lf 97867272699916) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 7231970443788607258660) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14832607393) (lf 918813495263854608) (lf 14832607393) (lf 14832607393)) (node (lf 105015777091751) (lf 918844283468480584) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 1071960072789655564) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867093) (lf 8560090984400371990570) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 9597689991) (lf 3358995) (lf 8707746009480191049784) (lf 9597689991)) (node (lf 57728185999369) (lf 954849988864278558) (lf 57728185999369) (lf 57728185999369)) (node (lf 68723570810925) (lf 1062965522482430002) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369941) (lf 7674647256766074994708) (lf 8389369941) (lf 8389369941))) (node (node (lf 6420178585566483398790) (lf 3440975) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123601455) (lf 94566053576748) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302198343) (lf 6936768480020026228744) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1098979474886524984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671562903) (lf 10939727968) (lf 10671562903) (lf 10671562903)) (node (lf 32439284441139) (lf 918834387595395126) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062970472097464516) (lf 882795691481792524) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 7674611237864660615206) (lf 16040943791) (lf 16040943791))) (node (node (lf 105014032031887) (lf 83566373699608) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953558581) (lf 112158508515404) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 936836692953399310) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 8560172049193664806954) (lf 2023667) (lf 2023667)))) (node (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 8560172059089269456956) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 95665565057064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 34638576082975) (lf 1062924286097981448) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 765702107344224292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403519221931) (lf 927837185984954414) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614661) (lf 8560136001704948105224) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033566408) (lf 6936723459416915230756) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 101715631349911) (lf 711647914015047696) (lf 101715631349911) (lf 101715631349911)) (node (lf 8929061901273685835922) (lf 954865383637680186) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656582) (lf 846770192460890124) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722695761) (lf 6936804525309719674918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368227) (lf 918817891968090136) (lf 1368227) (lf 1368227)) (node (lf 35737953443865) (lf 950349690455752712) (lf 35737953443865) (lf 35737953443865)) (node (lf 581655) (lf 7674638246268285353998) (lf 581655) (lf 581655)) (node (lf 16846250171) (lf 7231952435987167510576) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335431) (lf 8121098337) (lf 8781695110963702595632) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 954849988058710046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105016045559979) (lf 116010826072120) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 792721505279934484) (lf 5973286937) (lf 5973286937))) (node (node (lf 13624270987) (lf 3227955) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723173) (lf 918844280247222312) (lf 59927477723173) (lf 59927477723173)) (node (lf 35738222010417) (lf 801728703729385480) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 801734202898137130) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 100063611633716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 738671705165299724) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 7010564478907416199204) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269907) (lf 79171280175120) (lf 1269907) (lf 1269907)) (node (lf 64324987297813) (lf 116556286296128) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 846777889042399244) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 8781695105466144456742) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 8781695112063214223410) (lf 4630814725)) (node (lf 31338833174537) (lf 86869740617758) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224218816401005428890) (lf 950363986388828202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 6936723450620822208532) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 3506497) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062952877965025450) (lf 8322482216) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 125907840344261) (lf 6567788562548890320904) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 828760198708920370) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295408787) (lf 918828892922937388) (lf 14295408787) (lf 14295408787)) (node (lf 91882494649641645491191824) (lf 116556554731572) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 59928551661581) (lf 107762877497356) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666995246) (lf 8781496945983028166692) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 120958896832666) (lf 927820696397660176) (lf 120958896832666) (lf 120958896832666)) (node (lf 135802102669479) (lf 109959485063240) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080978823360118928) (lf 1062977062656868364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 112434676543674628493180980) (lf 7231952432688632627242) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 10134610055) (lf 3293461) (lf 9002947957855609290808) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 86869472444446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11658900736126696718380) (lf 1098994320709419076) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810637) (lf 7010591491709087449108) (lf 1810637) (lf 1810637))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049810471) (lf 8855355984270085161004) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512007) (lf 6936777487219280986120) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 1062952876890751036) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12282159251) (lf 10939760760) (lf 12282159251) (lf 12282159251)) (node (lf 92484965266054652776169490) (lf 954863184614424630) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028331806791) (lf 1098968476816801804) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 6567833615037838524454) (lf 1974385) (lf 1974385))) (node (node (lf 855771900802187406) (lf 83570937102360) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35737953558569) (lf 113258019946574) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771141) (lf 6936714440123032567822) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 8781695107665167712298) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110510650499207) (lf 3326245) (lf 8781587031169715273788) (lf 110510650499207)) (node (lf 33538393350187) (lf 112155286732840) (lf 33538393350187) (lf 33538393350187)) (node (lf 11732412989545260630046) (lf 6124958618387998687240) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1925351) (lf 846766900637040676) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015240155279) (lf 95665833639982) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147913) (lf 7674701293364533772296) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 6494019616045590200356) (lf 7449960491) (lf 7449960491))) (node (node (lf 119307817394325) (lf 927820693310341136) (lf 119307817394325) (lf 119307817394325)) (node (lf 64325255864371) (lf 918844280247222336) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071970524325265550) (lf 1044928579017981964) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584161841) (lf 8707691956389057855526) (lf 7584161841) (lf 7584161841))) (node (node (lf 29140078370853) (lf 83571205734424) (lf 29140078370853) (lf 29140078370853)) (node (lf 94298575369917379513745432) (lf 936823495659749384) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023641) (lf 8781451897892126474254) (lf 2023641) (lf 2023641)) (node (lf 68727329366077) (lf 8781478938181588418608) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 90117) (lf 16779231470) (lf 8707709976285125509168) (lf 90117)) (node (lf 88255274414894044026257412) (lf 954846690329395224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12416630936) (lf 116010288283660) (lf 12416630936) (lf 12416630936)) (node (lf 2023623) (lf 8707691943194918322190) (lf 2023623) (lf 2023623))) (node (node (lf 7379382255801213173892) (lf 3326247) (lf 8781713131959281877052) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 100059853537320) (lf 59926403964965) (lf 59926403964965)) (node (lf 105015642808479) (lf 8559928836122088685576) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925315) (lf 1062939682751217700) (lf 1925315) (lf 1925315))) (node (node (lf 114909770817673) (lf 3211625) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403384971431) (lf 927837189072076846) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502109321) (lf 8781587002582412951560) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 8707628904894762926116) (lf 16846282987) (lf 16846282987))) (node (node (lf 119307817394313) (lf 783705504295010320) (lf 119307817394313) (lf 119307817394313)) (node (lf 64324987412517) (lf 109959484866624) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 846773490995822604) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 8560136018197622521894) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597587) (lf 3187075) (lf 7010591508201761865778) (lf 1597587)) (node (lf 1035927981531652258) (lf 819742000042917918) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103916399583387) (lf 950360687451242532) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311240331416) (lf 1098966279941685268) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 9887652990688889487364) (lf 3211577) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 565315) (lf 1098966279136378888) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1062942981286101034) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013756563) (lf 3277173) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 6442975284) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893197963) (lf 882786895388639244) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823917) (lf 7010591500505180471332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12550660251) (lf 7600959357463881646096) (lf 12550660251) (lf 12550660251)) (node (lf 34638307680295) (lf 131949449314368) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 1071957873766367244) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 6936768498711723900970) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 8560136028093227171896) (lf 13221666949)) (node (lf 57727649128485) (lf 918821191845249054) (lf 57727649128485) (lf 57727649128485)) (node (lf 68723839311931) (lf 1071972721200316458) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 6567833605142233874452) (lf 2056347) (lf 2056347))) (node (node (lf 87420906365063) (lf 3293509) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637904994347) (lf 819749693805723692) (lf 34637904994347) (lf 34637904994347)) (node (lf 125907840311429) (lf 9002758780282980319240) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1098976176351641650) (lf 16040927463) (lf 16040927463))) (node (node (lf 954846693886673028) (lf 113254932676643) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030833297) (lf 837769590544482358) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510062301381) (lf 134151156957196) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194347) (lf 8707908128071660404772) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960982613777399830) (lf 79172891050000) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7010591510958326464662) (lf 954875277631717452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942163) (lf 6789068429939049660430) (lf 942163) (lf 942163)) (node (lf 134706416615636) (lf 7231970447087142141994) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1122313) (lf 3359007) (lf 9003074058645175894072) (lf 1122313)) (node (lf 102816082665643) (lf 94562295316520) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356244527) (lf 747672307484426248) (lf 35738356244527) (lf 35738356244527)) (node (lf 843877) (lf 8560136008302017871892) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3473751) (lf 26939175854089) (lf 26939175854089)) (node (lf 61027123585063) (lf 95665833541678) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120453641) (lf 7674674271766769500168) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 1062957274937262148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1253401) (lf 8855121781696298680336) (lf 1253401) (lf 1253401)) (node (lf 133603213631667) (lf 918836583665762362) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 846767993437601804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211049) (lf 8560081975002093977638) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805780625) (lf 83570937200664) (lf 10805780625) (lf 10805780625)) (node (lf 66524279136281) (lf 116556554829908) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406084) (lf 9002758783581515202574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121032761) (lf 6936777509209513541680) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1106053) (lf 137455464202430) (lf 9002866888664269963312) (lf 1106053)) (node (lf 1026915284114751620) (lf 83571206193176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638710399027) (lf 950352989393338382) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 8707709957593427836942) (lf 6510288981) (lf 6510288981))) (node (node (lf 900803498022609028) (lf 3309867) (lf 9003056057440805912656) (lf 900803498022609028)) (node (lf 33538393350181) (lf 109955995140136) (lf 33538393350181) (lf 33538393350181)) (node (lf 860289795624386718) (lf 6789068426640514777096) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 828753601639153702) (lf 1876069) (lf 1876069))) (node (node (lf 936836693155233928) (lf 3178861) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015105872015) (lf 95665833902126) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769540) (lf 87970459795468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 6936768495413189017636) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969714099905612644488) (lf 1080943082922737680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 64325524332597) (lf 112158239719488) (lf 64325524332597) (lf 64325524332597)) (node (lf 53331750412305) (lf 1062946276330831884) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856689) (lf 8707718977986822127654) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 8560136024794692288562) (lf 2483101701)) (node (lf 26940786663461) (lf 900806791725056030) (lf 26940786663461) (lf 26940786663461)) (node (lf 138001528610987) (lf 1098994318561935396) (lf 138001528610987) (lf 138001528610987)) (node (lf 679963) (lf 6789140490831622602772) (lf 679963) (lf 679963))) (node (node (lf 9887797121270128132100) (lf 3522875) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915728511141) (lf 113256140750888) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663171) (lf 6567779555349635563528) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 828759099197292592) (lf 15906676933) (lf 15906676933))) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941055115281) (lf 954873077803057204) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928551710789) (lf 91270202834956) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152620) (lf 8781478931584518651940) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12684845205) (lf 900799098364952592) (lf 12684845205) (lf 12684845205)) (node (lf 101717107957927) (lf 7822338331533634011208) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858284177) (lf 936852081955274764) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 8707655929791062081578) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 7674701319752812838968) (lf 1006706695)) (node (lf 31339370061833) (lf 927828391100006430) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738221977645) (lf 950360688390766642) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321741) (lf 6789203541226405904404) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124972175) (lf 3424585) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189316623) (lf 94566321913900) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670170696942895236) (lf 7674611221371986198536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 936849888300892216) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691192343) (lf 13087211584) (lf 3691192343) (lf 3691192343)) (node (lf 131953275027600) (lf 100063880151094) (lf 131953275027600) (lf 131953275027600)) (node (lf 990906280989769924) (lf 801730896981164044) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175194319) (lf 6567806593440074252326) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521357615247) (lf 79173159682064) (lf 88521357615247) (lf 88521357615247)) (node (lf 9076653869361651826838) (lf 112158239883340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 801728704132038670) (lf 1990867) (lf 1990867)) (node (lf 8121147507) (lf 8781496949281563050026) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 8707718990081450033212) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 95661806960680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356146207) (lf 846751500762972168) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 9002947938064399990804) (lf 876647) (lf 876647))) (node (node (lf 44531361882121) (lf 3539291) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510375) (lf 837765192497971246) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 7010609499510527197192) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 1099008062188847212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 88520954929301) (lf 7526983229984559317008) (lf 88520954929301) (lf 88520954929301)) (node (lf 1089973376620322978) (lf 102262903406650) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967695) (lf 792726996127137804) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210993) (lf 6936777503711955402790) (lf 7584210993) (lf 7584210993))) (node (node (lf 352291) (lf 819738703387082776) (lf 352291) (lf 352291)) (node (lf 31339638497305) (lf 8322482272) (lf 31339638497305) (lf 31339638497305)) (node (lf 729159) (lf 6567833601843698991118) (lf 729159) (lf 729159)) (node (lf 2056427) (lf 9002812845468741419056) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 8389533793) (lf 8560226095687728234544) (lf 1597573)) (node (lf 30239724216359) (lf 783713200876404766) (lf 30239724216359) (lf 30239724216359)) (node (lf 94905178124558541550665754) (lf 950367283447365652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 9003083042754686468110) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885804043) (lf 3211569) (lf 2885804043) (lf 2885804043)) (node (lf 59927477755949) (lf 131948912050216) (lf 59927477755949) (lf 59927477755949)) (node (lf 35738356228145) (lf 738678308946083848) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 1044926383753330726) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 100059853537332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 846754799297871884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824881924623630630956) (lf 9002803831672416895012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7969822190145161560200) (lf 918813493921579024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 113257751363648) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192781) (lf 1062947375842476044) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 8560226090190170095654) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8560172053591711318066) (lf 4630618117)) (node (lf 31339370061863) (lf 86867861569566) (lf 31339370061863) (lf 31339370061863)) (node (lf 9224227824150620029098) (lf 950357389318963242) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 7674584206371291693076) (lf 1810635) (lf 1810635))) (node (node (lf 25839664226311) (lf 3350935) (lf 25839664226311) (lf 25839664226311)) (node (lf 846773498580123812) (lf 8322285608) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 97926681115941660810297348) (lf 8560027915313891016712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1044931881311469616) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 91880723694654925561987088) (lf 112158508154932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535388872717) (lf 101165807632396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 7674692301558441803812) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14832607381) (lf 8855355968876922372112) (lf 14832607381) (lf 14832607381)) (node (lf 105015777091735) (lf 927851480844189768) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579089) (lf 1062953972912341004) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727597867061) (lf 8707664936990316838954) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 9002893914660080746552) (lf 10134560903)) (node (lf 1400875) (lf 954849990474891294) (lf 1400875) (lf 1400875)) (node (lf 11658630518499585720364) (lf 1098994319501459506) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389369933) (lf 8707664924895688933396) (lf 8389369933) (lf 8389369933))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026184060943) (lf 94566322012204) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217785703672605851654) (lf 7674638242969750470664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 855787294031331388) (lf 1908841) (lf 1908841))) (node (node (lf 10268893319) (lf 13087211616) (lf 10268893319) (lf 10268893319)) (node (lf 30240126951443) (lf 918834387863830582) (lf 30240126951443) (lf 30240126951443)) (node (lf 1062970472298815684) (lf 936838887815544844) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040911023) (lf 8560054953404329705510) (lf 16040911023) (lf 16040911023))) (node (node (lf 105014031999119) (lf 819738698689347608) (lf 105014031999119) (lf 105014031999119)) (node (lf 31339772813353) (lf 954876377143345230) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 1044923084010487822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 8707746001783609655338) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79791760605869320014209030) (lf 3227941) (lf 8707746011679214305340) (lf 79791760605869320014209030)) (node (lf 8633913991695749628042) (lf 95665833492520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 34638307647519) (lf 5460875831733246869512) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892581) (lf 792723705108496420) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015240155303) (lf 95663954591790) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 8707709954294892953608) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 7674593222366639472676) (lf 1925227) (lf 1925227))) (node (node (lf 101715094462601) (lf 711647914283483152) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286643) (lf 102262635233338) (lf 33538930286643) (lf 33538930286643)) (node (lf 936862535504150670) (lf 855777391849848844) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722695729) (lf 7010591501604692099110) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 927825091357048856) (lf 1400995) (lf 1400995)) (node (lf 66524816023593) (lf 950352988990685192) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038938879508502) (lf 9002803819577788989454) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566573) (lf 7674674293757002055728) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597575) (lf 8121098305) (lf 9003056039848619868208) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 86869472083998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001528627387) (lf 950350791846445092) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120901657) (lf 801728704534691860) (lf 8120901657) (lf 8120901657))) (node (node (lf 11476885643) (lf 3522869) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 927851479636181032) (lf 59926403915789) (lf 59926403915789)) (node (lf 4362575929) (lf 828750301493657608) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 828755800662409258) (lf 7852564549) (lf 7852564549))) (node (node (lf 82814444134824463330082835) (lf 3309935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 100063880069172) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 765693303332175884) (lf 13893214411) (lf 13893214411)) (node (lf 110016824881924623227781164) (lf 7674647265562168016932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269899) (lf 1080943082922835984) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593222676) (lf 116556554731584) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750363153) (lf 855785088431357964) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085497268139327664) (lf 9003056034351061729318) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 9003056040948131495986) (lf 10000343173)) (node (lf 57728185999399) (lf 900806793335734302) (lf 57728185999399) (lf 57728185999399)) (node (lf 9224227823600260169882) (lf 950367284923760682) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 8560036929110215540756) (lf 2056403) (lf 2056403))) (node (node (lf 43433863667727) (lf 3547567) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062952877763674276) (lf 783720896652492844) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 125908377215173) (lf 6789149491433807593480) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 846774597218435122) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268876933) (lf 918841538044854318) (lf 10268876933) (lf 10268876933)) (node (lf 91882494649641645356941328) (lf 8053850164) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100344827939109294114947140) (lf 114359947362316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110620845065368920025317422) (lf 9002857874867945439268) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120958896783508) (lf 954842292282884112) (lf 120958896783508) (lf 120958896783508)) (node (lf 105015642841255) (lf 109959485259848) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823360086160) (lf 1099005860212703244) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 112434676557187076642734132) (lf 8560118005998136262698) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8707908139066776682552) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 86869740879902) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12685107373) (lf 1099005866588143720) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 7231952420594004721684) (lf 794719) (lf 794719))) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 34637770743823) (lf 94566053838892) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503843527) (lf 7674647250169005228040) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 1071960076145508412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671546503) (lf 13087244408) (lf 10671546503) (lf 10671546503)) (node (lf 92487031319406406334308386) (lf 954863184882860086) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 765703198936973324) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 6789194543922755797030) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 855771900802154638) (lf 783709904489005080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35737953558553) (lf 1080977168320561230) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307415701) (lf 8560027918612425900046) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147509) (lf 9003056036550084984874) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 110511187370119) (lf 3162407) (lf 9002947960054632546364) (lf 110511187370119)) (node (lf 26941055131661) (lf 116553870114856) (lf 26941055131661) (lf 26941055131661)) (node (lf 105015911309471) (lf 6493893499862860808200) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 855774099891798052) (lf 1990887) (lf 1990887))) (node (node (lf 97317584773263) (lf 3539297) (lf 97317584773263) (lf 97317584773263)) (node (lf 131404458762415) (lf 900815591039369262) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013061) (lf 7674728314962298044424) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 6567806592340562624548) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 954842291477217296) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834789) (lf 927851479636181056) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 1062942977795899404) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 9002839861568947552294) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88253503491431971867082756) (lf 7822320290746845429784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94300641436780481642561560) (lf 1044951121154342920) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1777815) (lf 6936804512115580141582) (lf 1777815) (lf 1777815)) (node (lf 114852565098911132447113276) (lf 9002839867066505691184) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90119) (lf 16779231422) (lf 8781496952580097933360) (lf 90119)) (node (lf 125905692565637) (lf 954846691940007960) (lf 125905692565637) (lf 125905692565637)) (node (lf 12416630936) (lf 116010422517772) (lf 12416630936) (lf 12416630936)) (node (lf 1630359) (lf 9002839848374808018958) (lf 1630359) (lf 1630359))) (node (node (lf 900799099506311300) (lf 3162411) (lf 9002947964452679057476) (lf 900799099506311300)) (node (lf 33538124898317) (lf 100062001020968) (lf 33538124898317) (lf 33538124898317)) (node (lf 12819292335) (lf 6051198663690790535176) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1071946882005975076) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559497) (lf 3228009) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015105904783) (lf 954858786567913518) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595131529) (lf 9002947931467330224136) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 9002776810074652622884) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428072601) (lf 783705508321542160) (lf 119309428072601) (lf 119309428072601)) (node (lf 64324987412501) (lf 927853678659469376) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 882802288551657484) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074417) (lf 8707709970787567370278) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8560118010396182773810) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 819742001921966110) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138001394393259) (lf 950362886474530852) (lf 138001394393259) (lf 138001394393259)) (node (lf 761931) (lf 6272631656766815633428) (lf 761931) (lf 761931))) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059301) (lf 112156629106728) (lf 103915460059301) (lf 103915460059301)) (node (lf 581699) (lf 6125057697579801018376) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1071950180540858410) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189333009) (lf 8053588020) (lf 26941189333009) (lf 26941189333009)) (node (lf 15772246155) (lf 1062930883167813644) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 7674674287159932289060) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550627475) (lf 7822320286348798918672) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 131949717749824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 1098979471933243404) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846332147) (lf 7231916403891613597738) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221798021) (lf 3326223) (lf 8707709980683172020280) (lf 13221798021)) (node (lf 31338833158153) (lf 8855355976573503766558) (lf 31338833158153) (lf 31338833158153)) (node (lf 33539064504365) (lf 1098994318964588586) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020867216195738) (lf 6789194534027151147028) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 96216999387271) (lf 3342661) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349391) (lf 94562295382060) (lf 26941189349391) (lf 26941189349391)) (node (lf 8412670172896167502018) (lf 6494019600652427411464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 846777895753318456) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 10939531328) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 918834384642506806) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323589) (lf 747687700647411724) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 9003056033251550101540) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960982613777399822) (lf 79173159485456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653869361651925158) (lf 954875279242330188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679955) (lf 9002677718788222386190) (lf 679955) (lf 679955)) (node (lf 134706416615636) (lf 7674692304856976687146) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 9003083065844430651448) (lf 22541666230281)) (node (lf 102815948431499) (lf 94564442800168) (lf 102815948431499) (lf 102815948431499)) (node (lf 35738356244511) (lf 765686706262343688) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 9002857866071852417044) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049777679) (lf 6863008546213539004462) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 8560117987306438590472) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 1098986071956291652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 31337759285257) (lf 684626316519211024) (lf 31337759285257) (lf 31337759285257)) (node (lf 133602945163411) (lf 927843783054721082) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644899552838074382) (lf 1044926379994693644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913489) (lf 8707655927592038826022) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521290481808) (lf 819738699360550936) (lf 88521290481808) (lf 88521290481808)) (node (lf 35737953542185) (lf 116556555026516) (lf 35737953542185) (lf 35737953542185)) (node (lf 8117540287063797563540) (lf 6789167509130851991566) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 8560090987698906873904) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 8389599345) (lf 8560172052492199690288) (lf 1138821)) (node (lf 125355399856260) (lf 783713199668396062) (lf 125355399856260) (lf 125355399856260)) (node (lf 34638710399019) (lf 950362884998135822) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 8781496933888400261134) (lf 5973385289) (lf 5973385289))) (node (node (lf 1138699) (lf 3326251) (lf 9003083079038570184784) (lf 1138699)) (node (lf 26941055082509) (lf 112155286831144) (lf 26941055082509) (lf 26941055082509)) (node (lf 35738356260921) (lf 6936642379230459625480) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 846768000148668454) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256136) (lf 3244397) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458746023) (lf 1080959576134516782) (lf 131404458746023) (lf 131404458746023)) (node (lf 7969930299079227113608) (lf 792711602964119564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 7674638258362913259556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7969822190145161576596) (lf 79172890689552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 112158508154944) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 1098975073886666764) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 9002866883166711824422) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 9002857882564526833714) (lf 4630585349)) (node (lf 31338833174565) (lf 918821190502973470) (lf 31338833174565) (lf 31338833174565)) (node (lf 102816351084699) (lf 950352991003951142) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 6936714443421567451156) (lf 614427) (lf 614427))) (node (node (lf 9887797121270329483268) (lf 3178813) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304007577765) (lf 116556286296104) (lf 130304007577765) (lf 130304007577765)) (node (lf 1613893) (lf 6789140484234552836104) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 846773497706807344) (lf 15906676901) (lf 15906676901))) (node (node (lf 29138736029701) (lf 3219847) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416605713) (lf 109959484866612) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 93469226123276) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 9002839860469435924516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12684894357) (lf 900799098633388048) (lf 12684894357) (lf 12684894357)) (node (lf 101717107957911) (lf 918844281589432392) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595473) (lf 1044938474622779404) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056519836713138) (lf 9002803834970951778346) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 3490065) (lf 9002866893062316474424) (lf 2617319431)) (node (lf 57728186064937) (lf 8855364983772758523934) (lf 57728186064937) (lf 57728186064937)) (node (lf 68723839311925) (lf 950367285460631602) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 6936777493816350752788) (lf 8389402717) (lf 8389402717))) (node (node (lf 113811198713999) (lf 3375437) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060967) (lf 918828887084367916) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670172895966150788) (lf 8707628889501600137224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1044936279357980728) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691241495) (lf 10939760704) (lf 3691241495) (lf 3691241495)) (node (lf 131953275011216) (lf 900819987475267638) (lf 131953275011216) (lf 131953275011216)) (node (lf 1062963875027697860) (lf 828752495148040204) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194287) (lf 6789167522324991524902) (lf 16175194287) (lf 16175194287))) (node (node (lf 105014166282391) (lf 711652310450946072) (lf 105014166282391) (lf 105014166282391)) (node (lf 9076653868811560468630) (lf 112158508318796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 828750301896310798) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 8560145027595900534826) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 8781505966376422457404) (lf 79790579942186610048679940)) (node (lf 8633913991695816810658) (lf 918829986595848232) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 34638576148527) (lf 936823494652559368) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 9003074038853966594068) (lf 942183) (lf 942183))) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015240155307) (lf 900815587818078254) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877828) (lf 7231970428395444469768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 6494001601647080685604) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 101715094462613) (lf 711647912404434960) (lf 101715094462613) (lf 101715094462613)) (node (lf 1089971177395601554) (lf 918836586618650682) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 801734195516096524) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 8560090982201348735014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 417827) (lf 837753100017549336) (lf 417827) (lf 417827)) (node (lf 66524279119913) (lf 131949717815408) (lf 66524279119913) (lf 66524279119913)) (node (lf 974937) (lf 6789194530728616263694) (lf 974937) (lf 974937)) (node (lf 2056379) (lf 6936804530807277813808) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138823) (lf 8389533761) (lf 8781587024572645507120) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 783713203023888414) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 94905178124558541550600218) (lf 1062965520469164052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967257) (lf 738678309751390228) (lf 8120967257) (lf 8120967257))) (node (node (lf 10403045515) (lf 3244337) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416781) (lf 8053588008) (lf 59926672416781) (lf 59926672416781)) (node (lf 4362592313) (lf 765699906710355976) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 1071947981517602854) (lf 7852630117) (lf 7852630117))) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 954863182198259764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 936826793187459084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 6789203550022498926628) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3959676955) (lf 927820693310537744) (lf 3959676955) (lf 3959676955)) (node (lf 64325524299813) (lf 113258019799104) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395921) (lf 1071954575231434764) (lf 53331750395921) (lf 53331750395921)) (node (lf 8892402629997261095088) (lf 8781587019075087368230) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 8560226096787239862322) (lf 2483200005)) (node (lf 26940786663433) (lf 1080950779504230430) (lf 26940786663433) (lf 26940786663433)) (node (lf 9224227824150620029082) (lf 950360687853895722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 9002749779680795328532) (lf 2056413) (lf 2056413))) (node (node (lf 25840603766799) (lf 3375425) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 131949449314344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 97926681115943859833552900) (lf 9002749773083725561864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 1062946279820984368) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10182981059645284720644) (lf 3383707) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 91882494649641645491191848) (lf 116554675683380) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 59928820162573) (lf 103364830920716) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8560136017098110894116) (lf 1957999) (lf 1957999))) (node (node (lf 103364831690900) (lf 927820694518611984) (lf 103364831690900) (lf 103364831690900)) (node (lf 135802505339063) (lf 954873080219074632) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178546321) (lf 1062957271447273484) (lf 132505178546321) (lf 132505178546321)) (node (lf 66528305913909) (lf 9002812842170206535722) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 8560226100085774745656) (lf 11208302727)) (node (lf 32438747504683) (lf 954849990743326750) (lf 32438747504683) (lf 32438747504683)) (node (lf 95509714830349899919687724) (lf 1098994319904112696) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14832804045) (lf 9002812830075578630164) (lf 14832804045) (lf 14832804045))) (node (node (lf 7600842271574581174410) (lf 3539279) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34637770743847) (lf 7527172396562072010796) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893181639) (lf 8560081958509419560968) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 936852087324147772) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282175639) (lf 10939760736) (lf 12282175639) (lf 12282175639)) (node (lf 63225610018867) (lf 927841585239539766) (lf 63225610018867) (lf 63225610018867)) (node (lf 1695823) (lf 1044925280483049484) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 8707628905994274553894) (lf 16040714415) (lf 16040714415))) (node (node (lf 720663361889681550) (lf 83567179005976) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 31339772813337) (lf 1080977167783559246) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 1098966279539032078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023655) (lf 8560226092389193351210) (lf 2023655) (lf 2023655)))) (node (node (node (lf 79791760605869320014209028) (lf 3260709) (lf 8560226102284798001212) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 102258474123304) (lf 1417261) (lf 1417261)) (node (lf 11732417495893935570990) (lf 720654014831771656) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1925349) (lf 801730904363253796) (lf 1925349) (lf 1925349))) (node (node (lf 88520417992841) (lf 3473761) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524477583) (lf 1080959575597252654) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 8781496930589865377800) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 8560036937906308562980) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520954912905) (lf 783705503087001616) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638579237) (lf 102262903668794) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416656526) (lf 882798990016725004) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584194609) (lf 7674674288259443916838) (lf 7584194609) (lf 7584194609))) (node (node (lf 1466531) (lf 83569326686232) (lf 1466531) (lf 1466531)) (node (lf 66524816023577) (lf 936823494854443016) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777875) (lf 6789203537927871021070) (lf 1777875) (lf 1777875)) (node (lf 8389566525) (lf 8560118009296671146032) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1204363) (lf 8120967233) (lf 9003074054247129382960) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 86869740519454) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103916399648939) (lf 950352990869733412) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 828750302298963988) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624500363) (lf 3359031) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723149) (lf 954873077803057192) (lf 59927477723149) (lf 59927477723149)) (node (lf 4362575921) (lf 846764700003172360) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 846770199171924010) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 918836583665713204) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772262603) (lf 792714901499052044) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 8781451909986754379812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1532059) (lf 79172890787856) (lf 1532059) (lf 1532059)) (node (lf 1499191) (lf 131948912312384) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 882806686598234124) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 9003083055948826001446) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 9003074055346641010738) (lf 11074084997)) (node (lf 57727112241161) (lf 8855337962174994251806) (lf 57727112241161) (lf 57727112241161)) (node (lf 1548349) (lf 950373881993625642) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 6494019607249497178132) (lf 1728667) (lf 1728667))) (node (node (lf 81605370723237347941498886) (lf 3178821) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1062952877965025444) (lf 783720897457799212) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 117111478853765) (lf 6936723444023752441864) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 855781796473192498) (lf 7047274567) (lf 7047274567))) (node (node (lf 14295441557) (lf 112163272884276) (lf 14295441557) (lf 14295441557)) (node (lf 97318524526737) (lf 8322285620) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 127554087092236) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666798638) (lf 9002866882067200196644) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120958896832660) (lf 954842293893496848) (lf 120958896832660) (lf 120958896832660)) (node (lf 105015642841239) (lf 927853679867445324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080978823225868432) (lf 1099008059235991564) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 134706416615636) (lf 8707691958588081111082) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 8781695115361749106744) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1080950780309930014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12685099180) (lf 1099008065611399276) (lf 12685099180) (lf 12685099180)) (node (lf 778319) (lf 7674674278363839266836) (lf 778319) (lf 778319))) (node (node (lf 9346855575561) (lf 3539285) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585067) (lf 94566322274348) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165191) (lf 8560090965708674318344) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 1098981673909780540) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282224791) (lf 684626312492679184) (lf 12282224791) (lf 12282224791)) (node (lf 92487031301390908245950482) (lf 100063611977782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 792724797103849484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211053) (lf 6936768496512700645414) (lf 7584211053) (lf 7584211053))) (node (node (lf 855771350710796430) (lf 819738698689445912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 66524816023607) (lf 1080977168588996686) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 9002749776382260445198) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131113) (lf 9003074050948594499626) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 84122371432581) (lf 3211559) (lf 8707908141265799938108) (lf 84122371432581)) (node (lf 59926672416811) (lf 131948911951912) (lf 59926672416811) (lf 59926672416811)) (node (lf 12819325111) (lf 6567680476157833232392) (lf 12819325111) (lf 12819325111)) (node (lf 1892547) (lf 882795697656070180) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817679) (lf 3162467) (lf 114909770817679) (lf 114909770817679)) (node (lf 131403519221903) (lf 918829989817319470) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 8560172030501967134728) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 6789167521225479897124) (lf 16846266603) (lf 16846266603))) (node (node (lf 119307280490633) (lf 79171279978512) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834773) (lf 109957605818432) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 1098971775351734284) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 7010609516003201613862) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414894044227608610) (lf 918817893310365720) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12416630936) (lf 116008409006092) (lf 12416630936) (lf 12416630936)) (node (lf 1728711) (lf 7231952417295469838350) (lf 1728711) (lf 1728711)) (node (lf 16846348479) (lf 7231970450385677025328) (lf 16846348479) (lf 16846348479)))))) (node (node (node (node (node (lf 155659) (lf 16779165886) (lf 9002857881465015205936) (lf 155659)) (node (lf 94569074278532) (lf 83570937561112) (lf 94569074278532) (lf 94569074278532)) (node (lf 1515672) (lf 116011093688332) (lf 1515672) (lf 1515672)) (node (lf 2023575) (lf 7674692289463813898254) (lf 2023575) (lf 2023575))) (node (node (lf 900803497552822404) (lf 3195179) (lf 9003056050843736145988) (lf 900803497552822404)) (node (lf 59927477723179) (lf 100063611633704) (lf 59927477723179) (lf 59927477723179)) (node (lf 12819292319) (lf 6124985639985762959368) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1098968479770247204) (lf 1990819) (lf 1990819))) (node (node (lf 114910844690577) (lf 3309929) (lf 114910844690577) (lf 114910844690577)) (node (lf 131404458746027) (lf 1080959575597514798) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035209) (lf 8707908112678497615880) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 6567833613938326896676) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007049) (lf 900799095143563280) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538930286629) (lf 954875276826345536) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523123217) (lf 936845484885409804) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191877809) (lf 8781496947082539794470) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8707691962986127622194) (lf 1089541)) (node (lf 1035927981061849222) (lf 837756396404949022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015911276715) (lf 1044951123033391140) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 6493992585651732906004) (lf 761883) (lf 761883))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 112158239719464) (lf 130303739125925) (lf 130303739125925)) (node (lf 1614019) (lf 6272631650169745866760) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1098971778305130538) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 35737416622097) (lf 8322023476) (lf 35737416622097) (lf 35737416622097)) (node (lf 8634004080183119200394) (lf 1098959680723648524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307497500845) (lf 8560118002699601379364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12550627467) (lf 900799096754339856) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407757334) (lf 8322482240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858316945) (lf 855787287454646284) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 7674638261661448142890) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 882795696851320965) (lf 3375377) (lf 8781496956978144444472) (lf 882795696851320965)) (node (lf 57728185999397) (lf 918821193455861790) (lf 57728185999397) (lf 57728185999397)) (node (lf 68723570860085) (lf 950362887279837232) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 8707655917696434176020) (lf 1810525) (lf 1810525))) (node (node (lf 113809185431687) (lf 3293511) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060971) (lf 918828887084269612) (lf 61026184060971) (lf 61026184060971)) (node (lf 7822338331541218279556) (lf 6789167505832317108232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 855785095008075832) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080579607) (lf 13087014976) (lf 2080579607) (lf 2080579607)) (node (lf 131953275027628) (lf 100062001102902) (lf 131953275027628) (lf 131953275027628)) (node (lf 130306960629957) (lf 765702099425329164) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 9003083054849314373668) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613777367054) (lf 1080943083460100112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9076653869361651925142) (lf 954875279510765644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745107) (lf 738678309348737038) (lf 1745107) (lf 1745107)) (node (lf 16443539668) (lf 8560136020396645777450) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 7674701321951836094524) (lf 40133852274697)) (node (lf 129205167038635) (lf 94566321848360) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356211759) (lf 792708304429219848) (lf 35738356211759) (lf 35738356211759)) (node (lf 942181) (lf 9002866873271107174420) (lf 942181) (lf 942181))) (node (node (lf 44533509398543) (lf 3391835) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123585039) (lf 819750793988456494) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535120437257) (lf 8707691939896383438856) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 1062963872007028816) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10330573028832560988180) (lf 711647910256951312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 133603213598867) (lf 102261024358458) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858300559) (lf 1062940778772611084) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 9002803832771928522790) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 303139) (lf 819738701508034584) (lf 303139) (lf 303139)) (node (lf 35737953542169) (lf 131949449314400) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834406036) (lf 6936741461720796839950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389615675) (lf 8707664940288851722288) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204357) (lf 8389599329) (lf 8707746005082144538672) (lf 1204357)) (node (lf 1026915284114751620) (lf 6715398556030482104350) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 33539064487979) (lf 1098994317085540366) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 8560145012202737745934) (lf 8120901717) (lf 8120901717))) (node (node (lf 1006739467) (lf 3457327) (lf 9003083092232709718120) (lf 1006739467)) (node (lf 59926672416805) (lf 113254932676648) (lf 59926672416805) (lf 59926672416805)) (node (lf 35738356260913) (lf 7674512142180183867400) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852597349) (lf 855775199403425830) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845490254913678) (lf 3309933) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 131403384938639) (lf 1080959576402952238) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 801718802353078284) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8560081973902582349860) (lf 1941613) (lf 1941613))) (node (node (lf 7969822186296669536392) (lf 79173159125008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 64325255864357) (lf 113256140750912) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 828760191729549324) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 8560172046994641551398) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 9002866889763781591090) (lf 1409392645)) (node (lf 22542605918217) (lf 927828389891932190) (lf 22542605918217) (lf 22542605918217)) (node (lf 138001260109995) (lf 1098994318696153126) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 7010501419716539875348) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1171471) (lf 3244349) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 131948912312360) (lf 130304812916909) (lf 130304812916909)) (node (lf 46734412161093) (lf 6936714436824497684488) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 855780696961564720) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 954875276826345524) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928551710733) (lf 96767761055756) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218401956012) (lf 7010609514903689986084) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14832378005) (lf 7600977371862391160848) (lf 14832378005) (lf 14832378005)) (node (lf 135802102669491) (lf 918844283200045128) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 1062952873400696844) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 6789203553321033809962) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 8560172056890246201400) (lf 2617368583)) (node (lf 57727649128457) (lf 927828392979054622) (lf 57727649128457) (lf 57727649128457)) (node (lf 68723839311917) (lf 1044951123972915250) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 7010564470111323176980) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198828687) (lf 3359055) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 94564442964012) (lf 34637904994319) (lf 34637904994319)) (node (lf 1630279) (lf 6789194527430081380360) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1062950677867495480) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893331) (lf 13087244352) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 7600977392753112088630) (lf 1466419) (lf 1466419)) (node (lf 1062970472298815690) (lf 846766893925957644) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507191861423) (lf 6936741474914936373286) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 105014166282383) (lf 711652312329994264) (lf 105014166282383) (lf 105014166282383)) (node (lf 1515577) (lf 1080976069077368908) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 882793497424855054) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 8707718980185845383210) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 7674728343549600366652) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 95663954444328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 34638576148511) (lf 1044909887320064008) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 747687708834709540) (lf 942187) (lf 942187))) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524510351) (lf 918829986595995694) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485861384) (lf 7674692286165279014920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957033582792) (lf 6789149506826970382372) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 88520954929289) (lf 8855148803294062952464) (lf 88520954929289) (lf 88520954929289)) (node (lf 1089973376418857106) (lf 918836586887086138) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532717199) (lf 828755793682972684) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194665) (lf 8781451911086266007590) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351843) (lf 900803493190172696) (lf 1351843) (lf 1351843)) (node (lf 66524279119897) (lf 116009886015530) (lf 66524279119897) (lf 66524279119897)) (node (lf 729111) (lf 6936768483318561112078) (lf 729111) (lf 729111)) (node (lf 16846315707) (lf 7010591507102250238000) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1204359) (lf 8389402689) (lf 8707908134668730171440) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 783713204902936606) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105016045559987) (lf 116009886548010) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 765699907515662356) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476787339) (lf 3162419) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 8322023464) (lf 33538124849165) (lf 33538124849165)) (node (lf 4362592305) (lf 792721504474628104) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 792727003643379754) (lf 7315693637) (lf 7315693637))) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651726) (lf 100062001020980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 87970862497804) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630434348) (lf 6936777502612443775012) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1302683) (lf 954842291477413904) (lf 1302683) (lf 1302683)) (node (lf 64325524299797) (lf 116554675683392) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843418129) (lf 1098976173398310924) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 9002947947960004640806) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 9002947954557074407474) (lf 4630683653)) (node (lf 57727649128487) (lf 86869472182302) (lf 57727649128487) (lf 57727649128487)) (node (lf 9224227824150619963546) (lf 950362886877184042) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 6789149498030877360148) (lf 1810587) (lf 1810587))) (node (node (lf 43432789811215) (lf 3408193) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907620) (lf 131949717749800) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117111747322053) (lf 6494001586253917896712) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1098975076840013872) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 918828887084204067) (lf 10268876947) (lf 10268876947)) (node (lf 91882494582086001678942224) (lf 116556286296116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132458639373) (lf 104464342564876) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503521126143666995278) (lf 8707709969688055742500) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 120957017735316) (lf 8855364976076177129488) (lf 120957017735316) (lf 120957017735316)) (node (lf 101717107859607) (lf 109959216627784) (lf 101717107859607) (lf 101717107859607)) (node (lf 941365585509941392) (lf 1098986069003108364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329169461) (lf 6936804527508742930474) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 8707800052675719594040) (lf 13355786375)) (node (lf 25841543503883) (lf 1080950779504492574) (lf 25841543503883) (lf 25841543503883)) (node (lf 11658900734477227950124) (lf 950373883201585212) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1810645) (lf 6936804515414115024916) (lf 1810645) (lf 1810645))) (node (node (lf 7600842271574581174406) (lf 3293521) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 25841409253391) (lf 7822320301741961707564) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503794375) (lf 8707655911099364409352) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 1044938478381236284) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10671546515) (lf 13087244384) (lf 10671546515) (lf 10671546515)) (node (lf 63225610002451) (lf 954863183003811894) (lf 63225610002451) (lf 63225610002451)) (node (lf 44535523139655) (lf 1062939679260966924) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 9002776811174164250662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 855771900802187414) (lf 954846689523728408) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 66524279136309) (lf 113257751511118) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974726248130400632852) (lf 6789140487533087719438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023607) (lf 8707908131370195288106) (lf 2023607) (lf 2023607)))) (node (node (node (lf 84122371432583) (lf 3309861) (lf 8707800054874742849596) (lf 84122371432583)) (node (lf 26941055131685) (lf 4295393320) (lf 26941055131685) (lf 26941055131685)) (node (lf 11732417495893667069982) (lf 6051171642093026263048) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1990885) (lf 828752502127525924) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015049) (lf 3490145) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221927) (lf 95665565204526) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 9002857859474782650376) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 9002758795676143108132) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715631349909) (lf 79169132494864) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579221) (lf 102262903865402) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071971074416623758) (lf 936842186350477324) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584161873) (lf 8560118003799113007142) (lf 7584161873) (lf 7584161873))) (node (node (lf 1351717) (lf 83570937298968) (lf 1351717) (lf 1351717)) (node (lf 66524279021593) (lf 950373879711924232) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 8560090969007209201678) (lf 1777863) (lf 1777863)) (node (lf 8389500989) (lf 8707691961886615994416) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1335435) (lf 7584096321) (lf 9003083061446384140336) (lf 1335435)) (node (lf 127005875298439) (lf 6863008537417445982238) (lf 127005875298439) (lf 127005875298439)) (node (lf 103916399648923) (lf 950356289404665892) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 846764700808478740) (lf 14564368537) (lf 14564368537))) (node (node (lf 909820593553129611) (lf 3424567) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 97318390292645) (lf 109957605818408) (lf 97318390292645) (lf 97318390292645)) (node (lf 4362543153) (lf 936836692550746120) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 882798996190953514) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 112155286831156) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 801722100888010764) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 9002812838871671652388) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671579283) (lf 79173159223312) (lf 10671579283) (lf 10671579283)) (node (lf 31339772796967) (lf 8053850176) (lf 31339772796967) (lf 31339772796967)) (node (lf 101553901350691461298454544) (lf 1044936275599491084) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8255348851) (lf 6567833617236861780010) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 7231970454783723536440) (lf 13221568645)) (node (lf 31339370061861) (lf 900806794946347038) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738222026805) (lf 1044951123436044330) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056395) (lf 6789167512429386874900) (lf 2056395) (lf 2056395))) (node (node (lf 87420906365067) (lf 3195205) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 125908377247941) (lf 7674593206973476683784) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 936846589766008882) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235077) (lf 102265520652346) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 131949717749812) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323595) (lf 129753110380556) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143398363182) (lf 8560226089090658467876) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302559) (lf 954842294161932304) (lf 1302559) (lf 1302559)) (node (lf 135801968418983) (lf 8855365009061525962828) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728595) (lf 6051198666989325418510) (lf 1728595) (lf 1728595)) (node (lf 16443654372) (lf 9002839863767970807850) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 9003056044246666379320) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 86869741076510) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1564735) (lf 639585914816921608) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 8707691946493453205524) (lf 778271) (lf 778271))) (node (node (lf 26939175854093) (lf 3359063) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049810447) (lf 94566322470956) (lf 61026049810447) (lf 61026049810447)) (node (lf 8486430125394151096454) (lf 9002812823478508863496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 1098982773421408318) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12282159239) (lf 7822104113566684741648) (lf 12282159239) (lf 12282159239)) (node (lf 92487031319405306755432466) (lf 100063880413238) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 801731996492808204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946257) (lf 7231916401692590342182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805829785) (lf 83567179104280) (lf 10805829785) (lf 10805829785)) (node (lf 31339772715033) (lf 113258020143182) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206597) (lf 6789149494732342476814) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131065) (lf 9003083058147849257002) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 110511187435657) (lf 3227943) (lf 8781695117560772362300) (lf 110511187435657)) (node (lf 33538124898341) (lf 8053489704) (lf 33538124898341) (lf 33538124898341)) (node (lf 12819325103) (lf 6936615357632695353352) (lf 12819325103) (lf 12819325103)) (node (lf 1892515) (lf 936838893184614436) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559503) (lf 3309923) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015105904807) (lf 927837187193028654) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455598217) (lf 8560226073697495678984) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 6936741473815424745508) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007061) (lf 79173159026704) (lf 119309428007061) (lf 119309428007061)) (node (lf 64325524299827) (lf 1080973869248479296) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412365) (lf 801737494051029004) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107217) (lf 7231970444888118886438) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274378863047984037892) (lf 918817895189413912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1515702) (lf 116009482878988) (lf 1515702) (lf 1515702)) (node (lf 2023635) (lf 7674674275065304383502) (lf 2023635) (lf 2023635)) (node (lf 16846282943) (lf 7674692308155511570480) (lf 16846282943) (lf 16846282943)))))))
set_option maxRecDepth 524288 in
private def p27953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e0f78207220210243998275105608340078a6d1a0a004c87c82a70562336c665840f19dd29b60f7882b041a01046478c6d004e003c3998275126e33ec1039101081224e41c2839719b633bc1b482a5056244ac6658d0114da024429c90ef04b920ae636873304ea1ab44158ccb1272334c3538cff1a021dcc536868b126e33ec01980910a72442438a47339272334c0f782090d5a340489a8732930307bc4c05139823e43e2417c82f1221444e495887a840f07ac66581ef040e20ac35682a70411081e0f68cdb03d6332c0f782752226081a415c0130e6620ac68251019272334c0f7910104ea082489bc6ad1a0244d614a8c6ca20307bc88086ad04120834158804119de323c1cb837d1a0a44468918cdaa20324dc67d81ef1a02004c6828a6d0e6620ac6659111041a009c63680910a724402888c0131a0a1ccc4158ccb14da340434a893719f624e466986a719fe1dcc6368ad9812214e4873825e926f07bc02291108f2b1a5425180330a7212d43db87188e67004c6828d011272334c0f7820b0412081c67d86730d4e002c0208cff18da153464787730a722b643998385072224dc3ca8cdb19c60eac8534a6d80263414680893919a607bc37986f50dee340c665882b0416081c67d800d04de31b42a683090a721cca415cd011272334c0f782a519de31b41c5837f072e338c66d8c8f0082047c10686770d4e1acc849836f19fe33ec2a683ab0752098c29c8cbf14da33e2009cd011272334c0f786b1041208340078013004e01140208c6d19f61534647853921be20ac37986f50dee340c66582a519de0e241be8ce319b61e9c87c836d0d12109c13183ab0d8633e465f8cff14db08dc1648a6ca1bf44d4680482b9a021a5c29c84a30d621c54486890f104e20ac460883d096a173c055809119960a94677837d21be336a89ac77519a544ce10c804f190144c629480aaa25f209c43f50eba1d6332a896c6f704b544ae6658cd321960b0c1dd8cf8a25306cc322512790f624ac448493b98da34042538cfb0a9a14e449d5125803a09941b7511398da003449c8cd303de0a4414a8cef1a02107488951238f4e1efa890cc6d012209ec12c511f925a221a88ec2eb04d90d6608c8358a1d30b5466582bf05c60b84874511b81220a14229825921ea22b2107c1ef041d44660f78208a1cb07bc8725117894e011435984c8a22b129c02286b30995444e380827090b320ac42c50fb83de1a9c10450f59256221249cc93921e9154e00a826e8a9b154c319854c927307bc15682ab053e34046778c6d199643ec49c8cfb22231acc106510f8a3e153a886c01709b2050c3108512a21742fc0dd51098156243c883c8ed1079441630e91038cae179a880c25f21df43bc44250ff907643f649388c0927331b401982ad1a0214e434b84a3055633bc14f8ccb21f6024437b81eb04ea07bc10686770d6234143fc8719121624344118827110a230412f84b50812103c2e88cdb1272323a877c82321dd43ee04886f703d609d40f7800f004e01140208cfb191e128c34b8539015620e441d8823104e2214460825f096a102420785d119b6341487cc7a706dd43d60f7820b19f643cc1048041191e31b4013800f001a128c0f786750cee1a2c35386ad0d6233fc6808d050a72174425a88bd1182208c413887b11fa20ec87a8ccb21ef024414480aaa1eb09bc15f82f105de0bac6818c81197e1bd435c804f03d219c410e87a1073a0db466d50f383de081a105c1ef008a1acc10550f1924e21ca876c05b044943ae20e8cee9273047c1b74937a1d632fc369831b046e2b1c35f82bf126e24e4007802718da1ccc8788ccb061243b2878c09121de208c43d8885042e09641ce835108120da466d50ef907202aa876cd030ece1e6456c50eb997e24e418d8abf21960b2c16690e99902340c04b870704dd439e38a88851256242a872c41713030da41b5800f0cee083a399cc6d0636320408680df13011cbe39786750e65438e0f5804f05ae0862870c0b71725035e49a886281ab035400a80d6a1bf1e9c3e150dd996233bc1c98c8e87bb0fcc1ee83f513a5436e1f083f713c9341e677849b19c526f60fa8199033a0dba4c6c98d137a1edc4e54cfd99fa341c29c8c6ea1b3013435f8218a1af066c86ac09d0c89434e3f187dd19d1434604c8644a19f025c3808272a19b0d0c08750cb997e334c1608cca8de3030c86446ef8de219cc3774c91846e08ac6594c85990a32441c08cb4990b0e141c18c84a193065c0ea50c78a0213cc30450c58fe21fbc34450c38342009228ac6bf0435143e28a85f70a1d430625385e10d5e1332381c7050e06191285fc1990336009285ec621032142ee47886e19266236a36fc6e10cc61b7a85cc4d50aed42de3f68806a16b1fb43d5836ea16732dc667823b19a942c63838272a15f197c30d814707ea071c856c1692157218c49a885a886709ac137819d0e12064e38586448313064c2fd8188886310cc32184308e271bdc38950a98d721be439d419f82ae067c0ee50a7861e08a2852c6a30dcd428e0d181d6a1430f44230909f86a20e9284ec3ff03192c660cb81d687b727a41ed8b4907aa2c924f4c9f713d20f444f143db87ce0f6c58c509b829a070a84ccd031a021d8466950978082083a84ac1eb05ba103412d5093823e0db2848c1e703fd) (q (ReplayFast.packedGroup 6 0x33fc6718cbf0d920eac113835f802e0da21adc86f002632c40188cf903ce2fdc444882711320d7c65f8825040607ec333868b0d321a4c34f822b045a340467f8cfb19a6338c3c582af0dde1ba467784f30a0219ec33f86c5081a182441c8cdb07460d6a41cc3ad02420db2412c889104e22641af8cbf110e209443e890b117a21bc0098cb1006233e45fb88391a021bdc34c9091045a08c46718cff17f234141c183990f2a336c6478cfb22231a941ff8407075a0ebc0bf90a5a18e182436386ec97f332fc0098cb110de00c434c9091046233fc1168ce30d460ffc203815517f2336c1e683810fb21f4c64790a50f86178467d4bf98d46448a41cc0131962079c41c8d050d522fe48488663042e0e8c8884bf98d52004c6588bf7045608b41188cd319c633fc3c582af19de437437486ef06f619ec33f86c70d8a336c84987c3075a2cfe30e86089073004c658869d072a4244677822b055e334a1afc86f04a6004c658803119f220e467f86c906be336c59f90e3226a33ec8528d01226e34141c78bf919c544de3509122a14b128c0098cb10062242c45e86f7105614e43ca87590962341427090a4a26b07c40098cb1226a0adc15d91371a0a2fe4671838d191e047c22d90f8a26f1a9436481f1002632c45fb838f0732338c64783ab0446089c849833f00be1ea486386eaa26b1a9436481f1002632c45fb91351a0a0e3c1ca839919c633bc64783ab055e088c113909300b6017c3d48317218e1df437551358d4a448a871c01319621a2c34e91231a092cfe36481f1002632c40f382030d161a6434e869f1a02341467d87a7094e1a2438f86e886bf20e467f86c903e221bc0098cb10062079c2088b3f0406199c34586990d3a1a7c1ad835f1a02341467d839d0232089c647800b21821c943744b3f907233fc36488bd002632c41c08383191e341435186ed09c22cfc67d90978bc21f1a59fc013196200c4251869f0966173c3e3483983e2242c43788390122004c658803103ce1a4c84882030486091c6698ce3127a0abc68090970eb61d6468186cb05ee0d2c11180db0756029c66d85290a722cfc67d50978dee1c54415852919f62cfc66d8bf987560ffa5fac061044d2cfe0098cb107020e0c6478d0515c7010c860493d83e2004c6588cef21ba0dec1ca8cdb1a0a0eac49cc7a7212524164938904834b069c0d28024924b1de436c492183d621ec442821911d7001412e48ad8ed60cd244bc7f915c52186681831119012156444912f21c520c637c8d0290432084004479f8fea1152334c2d10669151e6368d01094e33ec2a68539127914de15f852d009e33e429b82188a831ab439544579a021fe422b45378d820c1c681452d857e07a41d08217042a1b040278d030612320224cc7090c89103e493890c8817128c34d85d1096908260f79096822f151c2a08644802707bc00982750412004c49c913719a5004e2078cef0816341424c8669001e009c636804519f6010464787f50025045649588968027174434d8ce3002624e466981ef17f22fd408a845908ae123c2048cf9022e1eec08c8cdb07520da208bc1ef0f3a1e8466d83a906d904562e8869b094622bc4138855118224840998135096612d43dc8115022e186429b852d0f3e18bc475816910622182411c63f0a9d1eee3dc813310b22492399c1ef0d5a083234ac7b90a5244d2334c93903de083435386ad19fe1e6c2058d05081e33bc68087f91272334c3b98013167d12662078cef0816341449c8cd3093231b434a87bb0cca19a434d8cfb04160a9c6658733012209744428823115a33bc68280130fea11623ddc40f19de102c68287f50f7544d62e785d1099a33ea87ec05d0c111eee34a86ad03de1eec10650df894e13323ddc93919a6103c6778499081634140098045008233ec64785d108b222bc41389210fbe1eea4c4c0610c111a5649b893919a6103c677849908163414680898918da004c0f78cfb0d2a323c020820c94fb1b0c37446958a7200cc25187f90d2a174422c84b521fa22ba4c4cd01002624e466986a719fe1dcc126879b14f9103e2058d05002624e4669893719f61a6c20786a70d5a33fc680877318da153429c8ac7054a332c399882b8dee07ac04885391055103e2058d05126e33ec34d84a303de082410682a50562009c0208ccb0e6631b46808c8f03d6024437b85390ba2097425a8885125622f2205c1ef0d62103c2058cef054a0822205c40f14da0a9c86f840b226a098c6368d01002624dc67d854d0a722c72205c40f14da31b41538d010d62004c49c8cd303de102489d8937041a33ec2a6800f0a7243e466d840b19f20c14640810d01be262289dd0df081e29b4153913598da3404009893719f6153429c8ae0a23724b444951099a063204880c097216143be1108223002a19e413950df881e29b435882a703de437c10650e78d9233fa86fcc6d1a02004c49c8cd3008a33ec2a6853914f20c8c58f4a6d8d624462207c6b103de0824665840f1a021bdc49c90df0e6607ac49b8c6d19f6024429c86971057439c12e440f99961ac40f782b119de20ac204840f19b643e4007820c8e67332c49c8cd321960b14399805b190120ae63682b119de332c0f586b1002624e466981ef041a002c399849d22351cce665893919a607bc15f90cb058e081e11286cb1a05) (ReplayFast.packedGroup 6 0x21cc41e81ff046233fc3c580a306994546011914fa1d631b2565c7f91595453687a886ea29707d43d5836ca29323b446150eb802632c4140829721d5451e0468091011e332c64082a30e024516177826ea2871ca435487f51a09028e06d80a2a2831a843944831802632c40f382bf05f620c412d493d802632c434981e7127944f60fa867706d924f610181ff127a44ee1188cbea2031aa43df50a5802632c40f3820310de24ac442912d04b6096468086f901260abc6818c8105fa2aea3cfc6f701220d6c87a825c804744ec0fa80131962079c89e839d07520eac67c8cbf0d2a008c67f86930d7e08c40ff886f125621ec10d8217009e0afc16a82e31902332c8808d02804744f41d783ad03ea2fdc0118d050f4e43e4351811f02671f0c20386570c3e42942f240238046004c6588395073233bc64781ad193d008e89e83ab197e0ea467c839d22760c440fa80131962079c011836f21f2341434e81330a2b11d410141338d02004c65881e710de24ac43d813319fe1afc1188515042e013c15f82d51902332c04b8272826721bc49589130cf619dc37481138eb21e143c58d031a021b0437a82e30e71008e89e83ab197e0ea467c83af075a0e7489d8311002632c40f3800f0046044c08f8365191e00d48a08d050f3e1f142e7813310ae246443a90e304051e7e0098cb103ce19d434586a3040633fc43786bf046224ac43d879ea283004c658803503ce1a74101886f10e621d44958927123221ec41d88570266173c2e88cfb227e19d43528cff0d7e08c43cfc79f042e0b54665513f802632c40f38bf7099a132c29490c719fe08c428a8005015631b289ed13b03ea004c65881e706d60da43d38113023e3414647869d006a0e6410188751232215c098816307f944ee13a913708ba33ba89bc01319620a5c636513585de340c64086c1009e0872899c2d5081a096c12c866b000a087284ac76f0e25248e36286888f3f07d40098cb103ce1e7c139801d012e0dc4640839d009e086a3cfc0131962079c15f82ef2265104626c802488070244055435f89461744259431199a6004c6588311045632fc1d581f5048633fc364822700be018400b8bf706da19dc3d4860908061884376431199a607d418883ab06be10242088ccb0f3e089c0098cb10cf61b2c3648d0319fe1a4c89a479f8812016c84a8c810f4e1e7c682441199a60c441af8923057e004c658830305fe10746818cf919de0a2c3b5841092470eac0fa8923212a088289ac1f5002632c40f38277058e1be412d8889124e21cc0ff80352126323a84ac3ab14eb07d400b836c92470eac0fa867b04451e7e0098cb10d3a079c162827701260964444892710e61e7a44cc1f50cf21a041148839802e0dc21afc311075607d444c835f1071226618883ab03ea19ec1b5483986220eac0fa8226891f340c67c86f921291046208848f104b21c488d83348cff07d415f867f0f73005400e82290cf60dc233fc2bf03ea1ee4114801700b60dc46408681058a19fa3dcc2bf0cf21b2c1398d03058e332a188ccd303ea32fc18882bf0596432c16682c91902340c67c80970e0e109c139431199a6004c65881e7062224ac437866721c61e7a3cec11f03ea004c65881e721260dbc1ce8409083a0854665887d223e0962208c0131962079c21e828b082234143ce8d010d321e7e23a81fe8f3b07d43d38839002632c40f38bf70d521a540fd81ff21ba1a7c349909319f633fc1d784a70086178486384ca8d2b004c6588475806231b2208c1e70d3a0e540fe4311997e334c18888b1110a21ec0fa80131962079c1ce84110752085433586c119f200140278d031902199c12e8ccb0e0e0c2404b827308121074677848f08e9199e0098cb1051a31b2188ccbf19a607d40098cb106220da41b687a71a0a199c0098cb10d3a10240f385011996109c20e8cf919de123c1ca81fd10e6249c457879e8a03221443d825b04b219ac00282188623221466981f5002632c40f3801d001e008c08981230242047c6478035062214041b586770d021e743d587a90f4e341434e8399040221cc43a89271232243442b8923104a2264138869519de0aa46808a750fe61ee253ac01319621a745fb85cf0ba233ec26584cd218e14a467f87730e291a560098cb107321a7453a8d010ff21a5438c4a75802632c41cc803517ee04cc2e785d119f6045c2664899802632c40f3888519960974413c09118d920960098cb104ea09dc1388cca8a03004c65885010ccf0a2c13b90ea8a0310240098cb1191e00d40f3825b1996109c20e8cf919de4374247845303f50c460098cb1023e323c01a888510f632fc66981e70cca19ac10b8219000a013c6408311081214046658427083a33e467790dd0516123c100845390e6249c45784528a03079c13b82588623199437980131962047c6478035003a334c0fa81e706d619dc3d38d05073208044388873125a249c449883b0a0234045348a750cce332c37c8d03062233e42308a768a031bcc37b85010cff09cc6654667802632c401a830504e233e413a82a918da33bc24780ab066a14a43ac87288a031bdc37a8ccb0612340a208c0131962079c1ce83ab197e08ac10b435b8122004c658803119f2079c437835b04ba096433286f70812103420890911a0233bc66d82af03ea334c121823f0456))) (q (q (ReplayFast.packedGroup 6 0x9d40fa81e7085a091c67f86c90f2a0c446408cf901260b6c1ad442d8046338c0098cb1070e10340b1827508b221bc438892b125a2214451842d0e320bcc17b848e8e3307d40098cb103ce1c64111801700b619ec36583711902340c20480930df20b7c13045479a063204266c6f905be024c12e448d83ea0da2216c02319c6004c6588387073a0eec1fc848d19f1103613a8113199610b465f840d00b60bd43ce85470226332c41384cc8f3b33bc38cc7190046338c0098cb1070e1164437892b110a07d411282210d960eec247479585ea1b2487647198046338c0fa80131962091c87382248a8f044c665842d197e103417a81f50a8e33e416e8d030d9643b22a3c42d197e103417a805b03ea0eec110440d885a32fc0898ccb1902103416d82df0e3233e2206c1131996024c2168cbf04ea008c67180131962079c2668cef070e151c206845910de24ac442825d0df21c6668186cb062111660098cb103ce1162206c275002632c40f3840c8a8f008c671801319621334677842d197e044c665827503ce091c67f86c90622103667c835b881a0964442892b06b631b2266c42d197e044c66582750046338c0098cb103ce0abc22b8d0118da0bcc1dd86990dee00c412e8889124e21cc10181ff07ca0f4c573442d8226332c13a802319c6004c658822d08ea10b4640809305ae013c0fe838d071e0e1c6478d0519de1e9c3ce41fd809e0b5c0f384cd0432198c33581fd229a0d8a266c1e710f621f4495892d10de221c0fe866506c511d60098cb1045a09d40f38cf905aa0e8422b8cef070e1c64495886f08b31a540fd445784ea004c65881e7055e34043cf8c6c885b327c07d83ad839e07921b1c09305ae09721b0c2d90d822482188c1f505e60eec111411398da0a846778275054634043fb8112826701841124113802632c40f386990062008c6718cef070e080c4398927115e341c22c40a38286012632b81b8808f025c8a2402381460ffc1d58cbf075233e4011836106c60ebc1d6839d062207d4089914f08ea332c00990dd19de102465881e7085a21bc439892b124e21ec45780471a0a01248748abb05e244d2024c2a308ad011e0098cb103ce2fdc0998cff04621afc10b821b21d2012415182650a8e009402386af0f7d10b60098cb1191e00d486e81e717ee10b223ac0131962323c01a90dd19de079c5fb827f0e3224ac437842d840624f434e8cff02663412089c0a319de0ffc1d58cbf075233e41ce8311002632c40f38113085a09d41518ccb18da0b5438c892b06b510b608980a319de008c0098cb117ee11d467d842d199609fc5fb80230146044c23a8cfb085a332c1ff83ab197e0ea467c8cef073a004c65881e70e3224ac4378695099910b6355842d085e1c0408b8730899b028c5fb893d222233fa23ac113014633bc1ff83ab197e0ea467c802306c60e7418880131962079c256869f007211d4665827f099a21bc495871990f6221489944cd99de004c65881e7040624f41ca8cff1a0a1e2c350888a88eb07d41ff83ab197e0ea405180230622453c67c90e919de09a455d8abd089a2b02134c2f1216d044e0518cef07fe0eac65f83a919f2008c1b083af075a0e7418881f5002632c40f38d010d320a6423a886f10e624ac493887b110a243441d913318da332c08990e904d233ec2a68539157e2b3456382f1089a340c37a871884d343a40098cb118da00c46778d0105320e742538043099a225c0a18269012e05dc0858344899b33bc0098cb11a020a642f08d05072a2b2a089c013196207d401183ff075a0ea41b083ab197e028c680847510de24ac43d8c6d0062079c1ce8cef0532221467c9133199621dc47688c30d320ebc5fb8265107a0b8464081130b9e1e5467d84a70086176c87e80248227004c65881e707fe0e740518cef053211d4437892b110a0eac65f83a919f221ec8998ccb0046098c13281f506220d846368873124e20ec4868913022614a429c8cfb094e010c26684c7004a1a948864113802632c401881e7015602b400280db122a086c118834b022633fa48ac01319621a64335871512231d641a5483d802632c40f383ff073a028c6778d01053211d4437892b110a0eac65f83a919f221ec8998ccb0046098c13281f5075a0d84636803110ee23b44618873124e20ec4868699075e24ec41e889719f6153429c8aef15c202ac22680050e3219ac10e4897802632c40f38043004a012489f821d0d4a1afc67f483d802632c40188d010d3233bc2e7879519f617846828395112d11d60098cb108ea20f44938917014633bc0098cb105321a641ff83ab197e0ea467c802306c60c440f38bf7040624f41ca8cff1a0a1a8c888811311171f0c37486ef0bba1b1c286483d814633bc0098cb105321a641ff802306c6079c5fb88c118da00c4101893d072a33fc68286a322221f0c67d85cf0f2b128c29c84b481470ffc1d58cbf075233e401183af075a102418881f521c6107466582d522a2028c680879518d904ce35181328f2b004c65881e719f232fc16a912d111a22cc488888b11da20f4443892d122a222449388c110e6221449586f717ee00c4048835b214a07fc5fc82311a0a33fc1cc87950226323c67d834d094e010c86386a501b6132429480a68147004c65881e7055e31b4018914704b22224445892711da) (ReplayFast.packedGroup 6 0x32fc0118ce30226334c1658c6d093e096a103c1fb062209641df886f125622140fa80131962079c1038cf907760ccc44c845704be09cc6408ccb099a340c36582228667081c67c81fb062209641df886f125622140098cb103ce0bfc186830b0a8e332a103c1fb062209641df8871125a224c437892b110a008c67180131962044c669823f03ea079c2498207073a19fc1998c6d01be320412f830f0602340c66586f90122097212fc05b04410966089866719a5081e0118ce30226334c2498207057e09646658301190231b412dc1fb0622008c67180131962044c669823f04b5096610382bf0046338c0898cd3092607ec1888013196208fc13b83bf10e224b4449833506660964187825e84b3334c3b58d02840f081c0898cd304b2332c161802319c6124c0098cb104ee08fc0fd8311077e21c44968893066621bc49588b108ee06fc1fc805b04bd0fe606d811319a6034412fcc8101be31b2103c11319a6096466582c3002632c413b81fb06220efc437892b110a07d40f38015011a097437c820684b3008c671811319a6124c0fd8311002632c411f825904be3204636825b851a037c1df825b0665097e0fd83110046338c0098cb10226334c11f81f5012e433c13590b104ea426441283be84b7446c438425983f6044c66981f505a20b3c88441fb8046338c0098cb10226334c20481fb19f2124c12c8ccb083a33bc1c3828b08a6097a12cc02319c6044c66981fb19f2124c2048013196208fc0fa81e704ee0b0c12d83f919de097c4378871125624b444288b10a02224c12c8cbf0666023404986cb01b63204187805b214e03441ce81bf08f10fe60fd8cf90226334c1618013196209dc20481e70842107c1fc840d077d0fe60898cd3002632c413b802319c608fc0f3838d071e323c682869507f207fc206c86f1256221489043f9802632c45fb851484b707ec67c811319a60b0c0098cb104ee008c6718493081208fc0f38d030df2096c443892d112622b21dfc02319c6004c658811319a608fc22c425f8046338c0098cb10226334c11f838708b107ee204802319c6004c658811319a608fc0f38427082e332c6778277070e1164437892b110a07ec68182c70df2096a0fdc02319c6004c658811319a608fc6778387199609dc22c886f1256079c0fd82bf061a140465f41fb8046338c0098cb119de0e1c0898cd3199609dc11f845910e224b4481886f1256221412f86650cd61bdc68083bf056607ea1dfc02319c6004c658811319a608fc3ac877d19fe0d263f186d884bf044c66980131962332c13b81f503ce097c12d8093219644ac20641fb8046338c0098cb10226334c11f86f30cca19ac37b8d010e561aa43508d0519fe1f8449241138046338c0098cb1077e044c1c38311082e33ba089c013196231b401883f9077e044c01181e70aa61024213841721d6332c0fd809110de21cc4958927110a20ec457883104be1bcc37b86f91a02340c3c084550a52029c06d834888ab33bc8a18d0708a9154e2a98cef226e0fe40118d070226298a38cc09b0c89154e089845c891f0bb4380826c88af07d43dc43f9877e008c6718013196208b41238cbf08ae33fa1dfc3f9229e044c1df802319c607d40098cb1091e2b1456183d914c10efe67c81130046338c1df849515890efe1fc8cf90226008c671801319620e1c6778421092a298c1168cbf077e201228ac69f0d3233ec6808043022e4302247c38d071e323c49c8d04885b1b2c383855304510fee380911c87f333e41fd802319c6004c658824719fe044c5fb83f91a021e2c350842c88eb07d43d483bf1072089a216c72b0e5e1a0437f86fd0cb226f432243fb87f633e2206c6cb1902016c11443fb8046338c24a831114ed0fe60098cb10d320c44089802319c607d40f3822d197e1b243ca8c8107f20fec66586f701260b6c12e8889124e21cc28a43fb85d609ac00a822487f3004c658829b18d90c460118ce3002610b465841138046338c0098cb103ce09d4206816302260a841578ccb1a0231b434c86f7006202441888cff048e07fc4378871125624b444288a304ba097c20483fb19f211b423183f9085b0e341c78c8f06c234121fdc1130542332c636809104ea004c65881e7055e340437b80310d32008c671831119fe091c0ff886f1256221412f840904ba0afc4398927121a10341fd8cfb212a10b401187f31a0a1e9c35783610f8a17640c743fb802632c4018869903ce008c671824703fe21cc493883b08e90c4624781130542332c6368091002632c401882af1a021bdc34c840d04ea008c67181e717ee0c4420b8457197e08b40ff886f10e624ac49388851076097415f842d07f633ec23ac53901550fee89883fa88af07d41dd86c905e6088a188c1130542332c0118ce303ea33e423a8457197e0b6c188448f82260a84665840d0046338c0fa85f90c0e1ea40c7811f06de424c20b83bf08ea32fa216c151077a122a1fdc6a5094e431c26284c90c3e010c0c7436183ea44e2188c7951901044e188811319950d6e37c8360862309d4677802319c6004c6588387062232fc116845910e224b4451840d02c60d6c16c8d03002632c41c3849b07f61f7c3f18d0519fe1a8c36187850dd10d6e0098cb119c608b413a8cef070e11d40fe8c8105f2341c53543118046338c0098cb119de)) (q (ReplayFast.packedGroup 6 0x154a103c6b9040d20ae144882a91830e5c460488b8b52298232dc65b111507fe34f81fe87f707c41fd48f983e643ba247c1f3091d0d8e0f48362885b07cc21648ed87e6436a474c23519210d6600f912483db07b41ac48e7847a43620e2c65f038922ee0f890a686bb07b41ae421983d2086210ec1e90439085e0f4821684bb07ac12e426183d60982258c4a3096112ce25184b2896b128c25a420383ce080a2afc65d0abd175e2e085d68ba717042e941c98cbe07220e0c65f0381071e32f81c68acb19742b245638cba158a2aec65d0ab9158632e85608403079c10048ab917622aa44dc8bb113518be47c862e909b23e442648bf925a22fa438c92d10e1212e48f884a905b24a4416485192662142463c935118d046e49a811a914b24d445248b391662472472c8b31211231645988c489a723b426948d791da235a421c8ed108520d6476883490af246442b4671925619c2410c92b1041238e49589128ce323f433848e191fe19c2317c8e90c5d231e472862e90a3239c31745f391c617ca416c8e10be5134e46384d28237214408d4009905a002267cc6bf043707a410d4ce3829a070e32f81c299b7185c330c65b0cc1334e00e836e8bc7187432a85e29997065c0ef815103ad0da60fa8368881b171c20644758d9a11d2205c037081513360f584cc808f07cc0234cbf83e243b2658c1f3219d327e0fa90f8990307d485a4c6d83e642c2106c1ef0419131625384c48997129c26547ad8b961eb2092c5cd0249089e0f88226845307c4114426b83e609aa112c1f10449088e0f88222844307c411045e98b8e17a22f2c5c70bc9149e2558526898f129c26344c9894e132226fc4a909bd09ce0f9827284db07cc136427183e609c2137c1f304dd2fe60098cb08047008c66d436f83ea0dba1b8c1f506e10db60fa836c86d707d41b5492583ea424a23dc47b124921863e888608f2b07c43ca4bf7804a14b40a7818a97eb00fc0404aef824e06da570c659036d2b4e0e0862d0abd21fe0a5841f8c2e196c0b4887f083d20960a388248f3f121c3cf4ad182060222567c14b074d11663ea8458957704bc55d4ac5958a2b42566c657028206da565c6c50dd923061c883991e41103e38a840f1181030e05f80c300492b1e0a8889e958b2b4c4078ace9197197c0a381c290d724a4465466790d6199c250493b891224ea561c74b1006201c30187d70916033444b4ac1890e0cca55fc74b0196200c55ec603112d17562e085d495771ed423b4a69919e211a533c867110a0e9a414c00911da20a2532c14702cd298e32f84732135298626a887a909f22ec427493d90be2122467c935119d151e0f985468bc7171c2f143f98b8e0fe249dc74d100d24e67b18251216524c610983a6924f16a485c488f923e223a492c15d078b068c0ee43c38786181c1e24921828e11da48ac6350c6e10d247bc56b01a923ce03f90bc80ef01f403b802491d7171c88248a79266229a46fc5c1095e174a44ec93511391d463a888d291b724d446f85f291a71f443ea86889193171c88148c386f639da458c91f11a522be0338168915b146c2b848a38f9a0f5c84f489f8902428a44cc5cb0c89225e2d685769117184c2cd866091130144042486d917621b2443cec51dba0e3c73c48859252227a43fc8f310bf24a442f487b8e9615c2431c14b08de209234ac65b032a19844778935028e11c434a46f18de2218a412c6170cb6065441281c290e71fac3f4868890c3172c3f487ac90bb0b7c80245e78b8e179a2f1c4b70bc520f632c85a70a36152a41cc14d0a0120ce350872a8f3f05743cf48318b8e178a413c8f911ed0da608f8368904b42ac0b347b9828e14023cfc1e116311e7624487538e9a2022045c4d90c110226044800b01151cbe3a887530d111bce3a187470d111bc649a88ee8d2b218c0e1468582b61bc20d0c1a1017e07522a9c3e70aa511de30885c108ed19fe47b866791f222e22a9c5c10c22051c097816710b6217449a893310c6236c0e186270bad151e380826e866b11f419a4537832a1f9c32f814d06a211bc20988a7126621940e1452d827604dc0124515926624c222bc45714c9140632f8465032a070a249c4ef08f3236c49988c888ef175c0b388db126621720c6c15103191166361880288af298c40b8a6688ab23e4435445390c624d445a441f8c2e19820ffc03903fd103630e86570bc90fe632a84b70bc90efe037887b125620ca1adc6cf0d9a182219ac7ed06671f5c40243118d1e1f7436c425f83e21b3c5fa413383e20ffc1dc86090d9e04ca091c6810d0a048c1b7425b8d0a19e402a822484b31abc84b42158d421ba2103c7630e7107f643f8927122e1ce20fdc6810f7d044e13a845c8047004c65881e70046338c0898cd3047e07ec1888259077e21bc495887b040e32fc12d821519f207f466583050a6e32020fec21519f2096c1038cbf03f60c4412c83bf10de24ac0118ce3002632c40898cd3047e0d6c0fe8860842b096c15f8207197e07ec1888259077e21bc495888510f6008c67180131962044c669823f03ce0e842968217042a332c33588ea84b7008c67180131962044c669823f040e096c86581fb062229a212dc25b1902081c65f81fb062209641df886f1256244c0898cd303ea025c8678273216242643798d03059a1b0439c425b840e) (ReplayFast.packedGroup 6 0x3cea8f7cf2d20be090c7fd51ed882e0eec1b551eb8486092466751e9812e0c0413740a5806612c487f80a4a3cf018402d8572808f1c041518046a3171ae48c551e1812247828c5c69323164792882c6fb0d961dfc2b59104a3cb00c484851e389fe445a8f0c6f9058e0cdc88f825ca24f013c89351df861209ba893c6bf05960cdc89382188cc7198c3358714a3bb231441b51db81220b0412e4e4ba3b6392c1c98f14a3b70df41bd8e2aa3b313442c2855ea3af0e341bb8f06877b04841de836c8e931d2426d8570a3ab195428d85a50e4212fc2a445058a0a1a948e9c03f0995474632c81ba80fb187c03e813f0315473e09e91cd8cae06da8e5cd831e160a6c80151bf857a09b2780c03f0d4a14142644cb7827a1792659ccb71e4e3bd411c8cb2996f32dc1168245198132de672822f1eed32a66548243046e093c6524ca9995209241188cb6995346fc6544cdd8e9616dc3cd4ca199423a4c1178e80997333741248231197133767b6822f19b9354e01d808684ff09fc79982811b5509fe142827f1aa535de7e28d77052e3c027e7d1cb1f9e35c41418d4e9f9f0a247e751cb9b5e3cdc1408fc8a393472414282971e0547266bd827f1aad471e11882371e15072e0e5809501a147160ba8080a387006400d88d2a14b1ab41074d23806a00e40188d228eef1ddc36d48fb8c164292427c84f11f51bc630586f09f9f0a6c77f489b852a3f3a1cdc8dd11360e6a8e0c70704d946fe11e8eeca37b3b1c1ba8e7aa3772cec5b9835116b946e68dc91bb1e3e0e4471451bb871e0e3472a51b9a052392c1cc8f149a9746e46a582771afd46e6140827b1e0d46de6b68f9f051a3bea8dac6ad223122ee36588baa367203c50e51b18ac246be3128660a35b049c0de51ab900e20243ea8872a353241c36d51a7808217a28d2c041008a17928d1c657106146863a585ad0f31467e22f8735216d46763aa90b6a33706740dc51998f4e4402861c36b0f561ea440246ff8f7e1abc2f243f98aee15d4302864103b906f630e83f882b71bfc29341578cae05040de40c382ae030a024d0bf0091030e061815703b607640ad90c2a32f234c40451958182031401251938cae46460cb81b6836b06d431b81bca31f21cc3a8c8050ea2201a20fc59b083d46362d4874b0f31462e36d88e510f146262fd86050a2145ee8c4917b07020df473c51899c363aec1c98e748a6f111c29b50fda1fa12c258cc5b50221055e0ab8b18a30f1b6c0378835120d461628c85609147228c45090a2a2f304bc8bc51838c7e201a499c15b1265460615e8cb1056545fe3a6879291470534451517d8332149c32248a188aa228267dc0bb19f607228bdce1f06f63852451c46f114545e63288476a2ef36341408fac907743c441d51758f661ec459a516fa2de45dc8ba8fa3052e35aa8bbc277051a0a2c6b8517584fe0a046c1516fa2de3c2c6a482851df145be8b78d4705223bfa8b9c277051e0a2c7e4517184fe0a0c801516f84f609e46a7516d84ee0a346be516b8d62083a8b4c00d003a050a490c6491241280e30a8a02a2cf010c86f441f80ce107a501c60f0c36280a8afc64f0bad1b1636386c50c112816502861717c1457635887c2a2b7457c8ad837f22b9457e76e915f1d85263e3da898ea2cb1ea449251638f4e24928b0c00d04dd457e1bd8e86a2bb0e5473a515b9d760e0c73c515984c610da8abc2670d11447e88f8892a2ab342c63a80e91b91454e0ce9108897b12f40a0840ca2a31f5c3a946f18de244aa8a7c57f0a3202ec68051478b66043228ac51510c9020e0068082a28b025c01251438ad616ea89fc707060609ba2a0c7010a8133ee67d8562a2731abc3e151378e9e44d62d28574a26712ac32251318e9a42da896c06901e544ae3248660a24b035c477865aa24311cc05a81c6a23b21cc401511b832a444623881c4a21b1bec34448e191c2452425851098fda10d2882c30f0ead440e87f84b08c5b02dc316856087bf01941ef50fd918a21e287cc6ab099143b640188050e6a117c8768562a1df137c30448c78fce231a876c8d510da0712875c0d7038943a633d87bea1cf1e943df50e38fda202a86ec4d50ae1436e0a9818aa1b316cc2a750cf8bf2181c0c550cb8c82153a863c6af09951576268855ca183132c355854e9177016c45d50b58de21982859c15103421a1429650b18d66437a855c7351011429e303819091eb22c447a50a5a14a175a2eac5d5214b1b844788660a14711bc0ca8ce297ef054c5fb462d8c5a070284fc6030af1075e24381d6892712bc32784930ba9426e30381d6a133194409787b70bad425e0ae87d7090e0f1a84ac63f0aa1424e3eb84871015341e02880829a0b1204681c7ed10093406402880308be1cd40e3856119f722c4434408b80b2022a648c03f0a992b6628e868895a71a2429087450ae113be01d808288f313bc23c85d28e07234c401456f8e0615bc2934ac38a3e152a55fc4d10abd298601f84c6926b035c0e3493382ae0092496c09f00491f1e35784c88f831f1c33b87c0925714642af49298c5a157a48fc6cb0451247641488e08abb14642ae49198086132243fc6a50989142e26a850a87bf0f7c43f4913807600fc2f2415f82be242602b86088cbb197456948ff8d2e2b6247ecabf158510ce0f984328d2b185c34a45538cbe)))) (q (q (ReplayFast.packedGroup 6 0xec4402474f819a1d3c44b52f58e4a0d0c15e52f388fe42da978c05b044d24c60a684731261299e35586a91061298e0a6847314c6084c53352ef900a200c3a6848aa5db07e479652eb8c8206e2974c9370aa14b9e387924f05120a547d052e58b660442860c147029a27aa131c2630565098616f8260960743042a54985960602dc4c252e3864e03ca970c7d7090a2012572c46b15c9436e2d9810e8abb016c06844c18afa15720ccc4b7196d01de8e7861f027a32dc0cd81990982009403b90da882317f43224079896e187420880790a194b7e282854c95d311ac2348ae8a5bb117496dc7250a9d4b0e3a692c2a1d743ac45a52d98b6a1e6a495c57f125545661a591590699183e257860f0c9e174a26cc15309b14b5e32b813d03754b56967917516794b4622d81ba898b1aac26244a78c42078c09e84bd24b632dc25392d0a5a7084c58552d1a17e473a967d1750f6a2f8a966c70b0a4d4b2e8628644a59341bc29c8daaa58f17fc40151318f823b42254c47f226110462548410a58b0fbc1f18b12a5871f5c242880a8ea71f5c2428752a1ab1f5c4014433a1aa10ca373c6a10dcd0efe473804d077d4b0641a806ea57318d495c52bf8c8206ea95ec343057142e644b81bb018e49aa2d5c5ab21714aee63692a103361912943c74b250d4ae632181baa56f11c457952b58e461ac415b50e98ce643a2959d04907263cb2725ce4b1e4240841c08e56a5630d6c11344ab8956148c29652af82aa0f2a58cc05101a1275e03f8b1892bf275c034895ea163011485852ad8efe200a955c93d01e54aa6020820c99630c1465852a780824292952c11f06dd4a8e19a8b7480bf0884111805f06b50cbe388832f0142362a950c09d04e5136626c8b3ea53f1c04138529d83de07cc159529b8d6617a294cc04102854a5e2fc85fb078d07ee33a81faa52b01440405293a0b63ca41248ce6a5231f5c404528f8fd609c2946c7a724ed4a2e33b86810e51231e32f88c681830144060926aa513033485c49358d62083242dc93510b54a1e2d68574a4eb195c4759274a50b035c2e2518d8e964632941c6570c894a063a780cd0ae946a626a8b3e9193195c37fc6ff1191129625291a8a31b222c8c6863f0a421c0e3728702a4ff11c491549878b1e16544c34b158f621ecc58a527d8e3e1a2266eccdd0f2549ee2bf8b90a4f3015404252778d621efa93ad1170bd1488630f922084ab095420a5273827a457c938c913031549be0ce845b0371022e291808b01a149b6005800d01a12aee3278abaa4d704e40a08024a4d33c4486c8faaa2b311fc3f69158964349a43d987b1164149a659387b5173545660ce845b22b1499e0cd81b8a2fb00742e6917ca4cb0bdc179880aa2bf32dc30f87c724412fde2fd8bf6a13b17e430387d721390e6e1cd915e9f4b3e9414a827b1fa53e9680782891f49498e33a86790dd904960a78124a4c318d432181b6a4bf07d40f883c8a4bb17fc2e5889b86de0f222cbc27b11351606289850d0d4a437a03ac5970b2616044da407380e6000403a48c7832a231a03eccb7244201f43e3525b82a601ec0c55221827a23228f8c7d70fa20db28e7c1e3239d449e11b9126a2f31edc8bc50b383c242ca2b7c6330add124e3068492a3d7041491051db84f6476a8e2c03b238945c612391ea91f7192447d5121872247c286cc27722e128165018a048b8b053489044d38cb2436208dc5c50235129625284d2a4831abc9205099807a43ca561c6591585075e0ae81d69197184484c41ff83ce07fa1fdc2a307f5123e151848e885b0c0c21645d7825e185c32485d711b2035c46545d58c1619242ea468583c21a1292cc7d50fa221cc3798806967f171c59f495b8b8e195c322856f813215ba0c6c1df0319253e02b84f509bd252e4a78817101e252a4a7c94f103a256a92bd0451b3214e481f52558cb206e2925c4a7095619642d9854a996f195c65b5189894e12ac2a84ca9a37239841ba8e3491d332a492588e91dea09046604d77a31242f213fc27f1aed494e0fb8fcf05324722214c4290c8946fe8df82b4a4a304bc73046f18fae1bc265bc61f196d493e6c08da104fa35ba926c5b50101492e6548cd51e1e08bc7b152498cae1792378c1550c11070e37881c2a48f05741e552459c360e0c70a5243882e0dba285c5a90a1549062f084caa47f11fc68151df812e1c1c8ef523d8b222df206cc00b001a036257fc0b715fd293e05c8a4ea47707d40f98438a4731eb434452378e1a1a22473c1e911cd48d602a8080a46719e4137410b80aa042a918c0fb05f20352917c3b1245b1b24111522b832a232a914c6a7244f00f4107522590ee20d4036522380de20d443b472d8dd619e439651e184f64782910c78f06992b5629c8ad490571a5c415521f8f4204641ae521d8d92486e02a8226a4331bdc12e52178d96088a90ac05b0441260e57880b71305484e37a8714a153156c854521180aa089288fc05504410ce688f8338a41f1b24112520d81ba012c0364a9b809a2a6a905c6cb04494826026821aa40f014406c52058df20972901c5950b0616445d952018ece1ae436d51ff80b60c2c06c51678bc2459a8fec04f05ca2a6e360821895332a7c54d857f153147ee04b8c6ca257182c89551f98a622a628fbc6db23eb239444151f38d9632fa8f8c389071a) (q (ReplayFast.packedGroup 6 0x12fe3db8b70837b02dc05a8b0083332e640cc8b8082830cd45a5407982d201e40de8817174501e603c81e302d2050432c819d0fda15645ef89cb174e02dc2c58557082223bc8958be5066a171c9108cb7097e2d8432287bf029a145c3e88d008aaf11a42358b6125862c420a0c659033a1fb42ac90b900f2078c0b4864d102e0cd4254899d17262d2457b858b029a11cc494814111de44ac5cc4141833a19642e781990aae05045c0465d97ca06645dd461789a21892208c58b1251095639285af0a9d04e60ce845b23a101e60b48139141601e409c8169037b2e8c40f8bec80f30cd409c841102d206fc25481e500f2216c30b8147174e25645f28b1115d20954097865d17bd01e62088139066a216c0df81e50952185c0a38659033a1fb40b485c700f2191457485170a36185c0a38b1117be02ec0e3886710d2217c458816723b2049c0de4255a49616cc0ce865904a9216e1f383d51695197605d885b02cd06f60de8bba827304e440b865c8273051c19a8139102e10440b48b9907b645e209cc817027219760b489f68283162c05b86130cb613444778625119e197209cc81702d2051c30b914f174601e632c819d0b8e1fb4322851f21720cd42e78169095216cc8d781ad028204e491d802500f246b28d7c7ed2172173c0de91ad8aae2d2457b8b8108e602ec2c284d10c4a071a871c47f21c5467e15c8733056537c614a8d4e92f725ec0338a9c9a2b1a9c104455792922e642ab8b9291eb34540748df0907b17342e5836c882323d40b488171681095641e851b0822095435584d297472e9c4098ba291eb05a4592455f91ea157a8a7c1bf03c944de4e388131395175e2eb912aa26b169c08644118fe21d142084929919e035c05b81c7038a17c449448ad828e071a208c51b0b4a104445649dfa58a277c1eb89e4a2231b948884b4388e22d0a899c7af24422c82888c6e30d1143062d992dca17317248994cdb9322162c5bd4b158aa2153428d85ba9577166c2c28994888b11145b540cd819a169c28d857493d7277422689ea94cb06749684a63962a2d6c3da8b1a8fb71f6c8e849b98a3616942a7489980c6063a43dc51b2269155e2e3851b0b4a1d242ab486b8a3644da428c0bb13711f6e32c86410aa11c9e32c8727057a1d3e3598550874f06541d345a38a36168c86e462d80ce03ca312c86901ae22c447791af0abd09563a482548baf4a144774169903a206440781691749155e8ea92ca84ab1a2486288988387189c330416983860cd40b4881d101e18540df899f03ca252c5a5814d04aa2e3432585950cc223bc06b85570b8a2e5457c874b25e509563f6819d0cb209545ca85598a36104427142558cb20cd45a5814d129a1fb40ce858b016e155c47782550cc22e6c31285c7196e340432284bf0bad155e05b80d7119e071c8cf862c89db21a406b88b111de46c2271c51b0b4a21ea0e1c169103a203c30a81bf133e07945b5819503862e342ca864b0cc223bc06b90a316961d4c57c83a7816a44420e1c195101e207430a81c3169605543a987d715f202d423881c510ce035c43588ef04aa2e6c2e3861f196e04f40de8609095a2e0c267859b09da1b5454b42558c9244ac32d858b17062e5428d888a8387203c40e88a3164d05a640e8819101e078c12a894b13f225345d28b4b21820f8c3ed8b8d0cb216cc0b4819d0fda070c2e386450a2e146c28e8b95074e234c39084bf0a990e9e407881d0fda1854681923f08be2be405d81c71a02219c2c2885f170646b453241c3901e20745cd8b2716421d3a0b4c81d101e2d2c4fc83e3218218545b590a310c6219c093885f02d2070c5cd81bd170601ac54b41c38c2a203c40e89f916960f8c8608b6b2146219c42f816900c61f342378885074e21940ca8819174a16cc4a6894b0cbe06fc2e08649038620b42ab84e3099e23f45c18b950ab24bbc2fc87d10a1a2a5c20284b914c608d43798af906823fe23edc255101e078c860881d169620645d2894d13f2252c294885115761f6c2fc87d1119206b43e886030b8e1fb432b819d0c8a06ec4928439086a1c2c04e88012172149a55dc64b16d6428c06b88ef261a336a428c255103a203c5a581e313f20f8c8608b9b15762c9a3edc7ed100648fc3a58af9229e2e522ebc51d11a509560f1881d1032203c30a930f0fae0cd44fc8ba516d62e343a98af908e248ac432886710d2035c453885f116223bc2eb8255024e29941f78b2684ab2dac2388659032a06f45c187db0fca18fc32184d303761c9421e825515891f6e40188fd0e6a2e5405d85852361175e4078335103a2dac40c8ba50ea62be4238819517362c9c59085d68aaf170437085b30cb225343f2863f0fd61fa442884d30a961c8425686890ba61d243ed8b950aae20b2490d2bf0a951d3e097892089ab13543a7530f8c96078c40e8819101e0cd44fc8ba516d61d4c57c8695261b163c2bf8b83172a23f431f888a99ff33fc79f822f1f254c2e242926507954c2626d8608a60f0cf4562527b8b2649ea982c8610de5429e2fc90a6a4b3496440253038d56437a980c19d24754bfe97f89d507da277a97fc3ef07ee29da920c0432481154e3da855295cb11a457252fd9166220a3e3c5e50f8e179a1fac04121e50fce1f483f307ea274297dc14d08d2071a131c33d04c54be611a8a9aa5ef) (ReplayFast.packedGroup 6 0x34bc69f827d1a5942d68af84c68abb0bd42ae44ef89de06da849c045234d075e0eb864321252d0622c86ec967b065c5704b27964e2c8e59d8b3d10222c8a593d2c5101e2c9c40e8b408c2f460c30b4899879e2262859c3a70b2a42d25fbc29519e51ee625084530f71149e3828526909b213445c419197ee0642253c659032e42cc0db407780ee129c8af533d8cb249ba975c65925d6154299dc6b12551427e348909e800f068c3f68481086d00160038005073e0d74336821aa63f1b0437c82d9263d13e62fb86050bfa1b1427c86eaa6734ce4779823d19fd4ce60fb824919fd4cde0ef90c8a3eb08648fa86d8a66b163c89542e9864a0ba25d2d16f05662b125d1cba3101e20645d244bf897e2dda999c019003e034a50eca1114394cc62e5836e992f065c0eb4b2182a2075250dca11143528765908a1c95cb1f0475b4a1f8132034a508ca1114be1edc5294a118f661ed452a4a0f9a5e037464b446195ca118450f8463141d1186230846714214cbe87f80aaa65b13a40524b218f6228620a9c15312112b962328ae4931f263c7394aeb85123be24c7ce97050234ba4c6c98d131e21b2573cb21174e2e643db8b2489bf13dc02b84de88df2bac509846f15cd4cae0aa81510915263e3d8898e886706742158432a4570cd438491c110053b4e24b8ed2a1b348ac8b990d91f4548ae7858f3704fa3bfa856d0ad24554ace12282391de12c067c0822d1e65230658088c125653c561ca8f14a4630dfc8145021a0420de41c78f16a0433c841c1902088f3164425784788e8b1d1486e4cfb839e48c20b8c18502e218224cbc17b132d26fe0ce8425086526ee1559098932f00ec07b92948267017c1db813291ab134467d486d932e26ec40b89be8393197c46888d5105a21b40e4532980c2089285ec4670942114c98d407b82a601ec85e416782960f8c0b34ce387a2199c67148e18946238291bc7ed08b927ee3b7831090ab21541b149a58b92172c31c863b246d25ee4bd8e1f1dba0e44762497b92f638741c58e2292f70e241cb8ed092bf257c4bd806b00ca26924afc95f13f54c9e35284caa64b14c427384b0a47b1fa41b5502d87020e1474349578c7620124a9c2ab2231252e392854c928f252c4a389571022254a57ccaf9205a2c244088af2a05b205c4078af695f32c44585881d15f13cee91e89989e3f00540068084876b0ed41ff4e559e3e40b4992839506f6395278fd3271e3e3cec1c28f169e3f0df41cb8f1ea64f38a4716837f1c694c968168e4d07063992816c39907260e0481651c9802a00340404fcf9f9e472414e82871a8d3cc67fe8f3104563dfa3afc75f24254c8e0c38509011108063498200a64308b4100531f8432001412e531d8c8607721fcc4890eaa033c1fc531b817644760a681c6915f1d2c469911c8c33186445745818c42160298cce1d06d23ae298bc19703b901f630f84a703c601dc03e53158f161bba989c3a9091904c608c8130a6231a8c3df530f802e00740694ab5956a2a44558881b155d2ad655a8819101e2ada55acab510262ae2986c13d03114b6e49b820d0d4e144291fc09704e5213e42780f09d673acc91f51df8902068c68190b70c0e477c0ee51dd8d2213a403991dd09614b4639982b921e549c604b826a827f187c09f9270a5971e9c1b552c59682205c59252c38cb2146c2d292da80ef078c03b47718d1a1afc27587710db54afe34888e7096222fc43e51cb83020202824d049057a32c4159504980821ccc10682b90cea025c18282729be3472c6f85029a0923c7c81683872051412695f8f3b06ea412295fc37306f63cb2950c3d304260d447b4513f8d960c0c950913e85d3084c17444dd8ae215d426e80d0a54300541125285807a496e353820c9c63090c8f24d51811e029a691c04f05960862017cd23005e346401b8d50805f00bc0198e30a4973c2479382371ddd48fe7398e77049a3a02715ce2b070a3cb20ecc19703b1472e91f91cb05160a346d751cba47e362c14b91caa47f0a6414d828f1b0537c691f8df11a920a748e54df1852637c291fcf111aae0a4479b4eb39d66090c11f8ecc9d673acc1238eaaa1df0d6c87743dd87ba0f6a384c70904d91f162e385cb0f8918b62cd862ca3b3165485a85c4a3ab1f341f08930a3631f5c40551af866a1f5c1398709100546b630281d4a2f31a8437641c98c5607220e0c58b0822070447781c2a29f1fb4401512d8d4643a437650e1801e003420e82a504e21a041b750b9833a028a855c0290d1a14e484fc4e9096139862138c6c9caf0a9c8524b71891a0dac00b867b04512c0672b8e61072a38aa385c70b04dd2bd63c288029253065423281c48cbb2be44098af48bdf1f5c3aa8485101115661e884a08387071c0e285ef0385155e198912c89db005413941c190d213b445885eb0ac506660b481990b1607020ccc169033207065c9881717bd066658081950aae05a405b81c11252071447785592256066440b865c83832c042ab816908ca2e9c32681c12256196c0cc41c188ca11bc5a487d708be02dc47780d7119e07042f890ab0ac52c0603c816916d22ba640b8b76838306540e0850121c115be320856e91ff188492d41578e164a82024c157009111e6306847890b707ac47f4617a13e20222acc6130b3602dc30b455781b6453a28bc51d0e19))) (q (q (ReplayFast.packedGroup 6 0x187c9394f3f8c02497242dc6f710b50fce1f992fe9e1b07840da4df1a50a044215ecdf105793bd671e82811a390af615e85608cd3125c3344ef38cb2195c86f4eed8d3e43f40ff435780aa0d5a187c30f23e535de16280932431333e793823d1ddd33066608ccf1e1a08dc79f4ccf846208ac8094cc19f263d841218ef29273333c6bb8939049a092c6604d77999e32ec7ad824f1eed333e6bb8ccf046a08dc6724ccf9aee333c11e8ff49aef08cc11d823919a929ce5398d77249608cc11d8f0e94e73bb4539823f048e3d8a776ceef1dda093477a4d77845608c46bb4ee78afe26da770d11921e619d400682709d4b3b9c29c8ee09a3f348469383791a3d174e1c085d29d2b0c248fd4e899d4a3a541638e889d4b0b341608ea4a1df0dd47394a5194a2296c3d88a58819f12243aa80cf0c2d071605d846b03893f3e3038d0491b71f340a588da8983184c26088cf1f9d43ae32181b8a1bb18748d1509f8c421bc24a5c5b3129538ae2438ac102ba4c72312c4d10b0a1892654cca923720de41c18e2a9f9f23bc2954f158ac2494c7e748cda052233478a9020919b40a41c59020918f06ac89445d3871a3ae229dc57d0ca61704257860d118e233446c853b0fe6174a849c327094114ae2bf852a8bcb187c2f24ca9a37232a41bb83811e593fce31d8608909f1c048f4473f9a9a35bc1418da08e7b213c330466b8e7a19ac39f4fcda34a496a7bacff50fbe406a3f1cda50fc636ea7b4c7e31ff53ad6391927c9d430bd465f4e9391662232347c68f09d20d7a737c1cf060a2c6270bc6f90e81318606f8c609c1f36046a682771add380639287969bd332bc11a8ef09ba7057c48980809aef08b47fa4d4183c2495269ec7d72616484269cd1bd1d7905460a893369a6f121c9484d2d8fc6374a695cd2b058a0b3c7e64d2b9c1e0b0c6f44d179f763fd416082c51eee22ec7004d0ba34a45aa64ac3d1217926260e780d4887726248774193832610ea595cf7b1dde0e0c7b44adf9dde0e047b44add9d26091c7374adb95b63fcc7ba822b1e492b6e56d8f0d04663bca56dc22d047e3d8220fc147083d230e75c88c31d892b1689283a694f3192c8ec4a69805a427a2b1c7430e1903ce03384d10172161c0798a690ac529ce7bb82431eb529be9598cbc93c311cc98d48e18b62153a46acf5d1bde0b5c7d148a1832a18a2426c3b1242d212601d8142908f2134250483783be4642410c931114217123e7c223242e1b3440447cb82fe05b430446dd8b52437233fc67b0dd919c6034847887bf16541ef44798c9e11e2314d0eb094115862b08ac48be7019c95586188b8706540a388d48ac3170c2b045e3894219fc89545c3902e204456d456195ba207456f452b8c961982259c41706d5074627e86ea812b074404a84dd01a912965398a6b102e29ba1abc2f7241503c607885e305124d4c13a8d29041634e2103c0bd11662112078c5e305124d4c69480f10bc60a240958d3c83d7429c957412b84ea43ea08dc61f106103c69a985e301e20a2469440f181e213a44f085e3051209f469789bb18c103c62f1828904fa34bc2f189e1025603c415f869705121bdc13a934121e626ec6a1804118c2345c1af88bd2226238c4738d2b05ee081c6a040f1851209d407890f3137644640058c610ce60894695810b847a29e2078c4ad0e1e09d4078854d068a16cc1a340f184ae0a2437b827d03d609d41ab8345068e042c69586bf05ae0b6468580f718c200b411e80f082170d5c69b811b1a160b7c6a086cb0f0e042c112411b8da612b490a80f701fe0ec4630850f1a76046c699435785aa0b7416d8d2b1a8247cc685412b8bc60a249a98d28823709448fc40f18d2e128c02686dd1202240c48391130ce2208445f88352412170c992909f096601c4037814b06ae1f3c388852b0c2204ac07888471096233c08d85610c5212942f946dd809a1a5c25186dd0db61dc4388909f11c222f446287cb2226208441b920900e201bc0a5835707c603c41d28885109129e635f84e9005a1a5c95f88e70e2247da4f0c70f1d69178e6bb8e9b21263a7c4f093531ce209d49a08ea70d2e138487991190016003c020803d1a5a19cc33b86a71c2e325429c8ea10ba20d7c45e9113022a2cac75385e3047a3a24113839d0756487c74c45e394f2178c53d4d77a12627849a98e7104ea0f3c9a08ea721e64464020803d0d4e385c64a8d771d420e44128816513a10d7e01b835ea1274d4c7388b2984ea082a4f0d3531ce209d44f090fb1d4127869a98e7104ea0fd49ab8c9526a639c413a820b1d3e13a470b8d2d0a7242ac45e911321e6003c53691191d4e19dc2e889e116522cae1c28e9906da0e741d58e890437013435f823d04352ca65958b290caa424a4f0ce17192a3a6c0c48165072227829abd3531ce24d5613a9098a6a70a0c14d8d2ca6a3014c0b980809d6b3ad469a8d2d050e34fa8fac6bf23e94d3e0bd8406a69b1d6418849bda54a26f40db534b97162f4440b8bcaa69314cc07589a0a68f1ab44a9534584ea46d29a1c6b112a54d06358933f84ea4462962c041234f09d48794eb59d6a3a8c1428ed89d6b0a741448e9c9d2f3a5c69682771a513a5e146827b1ce1108621087ab06dd1eee74b91a68f43174401b81190f420e143dd4e979d6a0a541448e969d6b3a8c13d8eb4a34f) (ReplayFast.packedGroup 6 0x11e6973924f04f63ef21d3d2e71fed072e0e5828d052a09ec78141cb8396355c13b8d7a839709f41478d46835f1aa43e2402f87e229fa00fc1cf01f60be48f98cfb003e23dc2b383a709161fb48a785ff0fa200bc0e580d10c8a025c0d88580805f073c17c83a701f6007c47b848b229e17fc3f681af19f6159c017926d00b601440ce842b0c8a196459c85a90f1a150c23c87dd0e6e183c67e9175156627140348bb888f32be439b860f08f220445af8ab31772211c10986d51f1d11e63d88b9713322a4403486d508f110ae2e39282874f03ec0e782f9003e23dc86a847d039e03ec67d801f05f20d2c0f281550b4a49b42d4915f068a18ec31a81af0ad223dc1d3802f08561bc43f587e902e205e492f8557115e1ef4368855d0776442c1558ca9164605a48d9455783ca05548f98673197e226a1d3c01b004203421d2d14f091506be67d801f0ad2073c07d82f911ee15ec05781af1006453c245863b03ca1bc484f861f116e0e943268b80874b0e9458489c316e62edc1d388691096155c55843a5911623bc06b892915d106be67d801f0ace073c07d82f90af6117c05785f90c0e17fc3e4842b0fae1ff40ce8645036219640d7865703ca178c21c834f116e191c4608b0913862d7497d814d10ce21a4442884b074a226497148c1911623bc06b92fb102e2d82445c81722562f922f1c1cf01f6007c0f28cfb0ace0be418d845f015e1e840c783cf116e178c323cb8b17322bdc4ce8b9f0c8e2d222f1c8b715f2178c40b8bd117ca272c5b086478c1629e22f1c647116e2f845f58b5d1796205497d8be710ca222c37088530bc6183630688de916f28dc400ca59102e297a326cb9f146e2bdc5d3899d16d2193456247b196fa2e040b48a2a803f03ec17c834b05f2073c07d8cfb003e124c29180d1003200bc3d887d10faa251c40048539776205c5db401f839e03ec17c802f0f62251c67d88030c7e1fa42b884dd09b6007c1a588018f223ad41a247b199f60be407d874b069516061b684388adb06c432244938c0620042b841318faa1f4475a408b89ce4d22017c1cf01f60be467d91e90f161e3c3c288c124da079401785230ada2c640458581039e0be48f48785005e18fc88480fb19f61e2c3c788c10c66022c1a28493166204c459187b1024e29923d8c9870baa23ec596881715cd1cde0b4881d0dbb203c51c466f9796183e5e688111711178e528860f0fea178a307cba10f622e7a2f1c4a1116a22dc06b86e125f62d345ae860f16bd00be67d91e90f0a1e3c2b885fd05f203ec04a81cf03ca28fc32284dd012e007c30285f70f16230493686dd216a457c3a481630926251c3ac91f30aaa0c6c22f87c124b60d1478f82bb087a116c0d6848b031e0e744398c81079e2cc4345802f15ce04c42f192d51675178e4c385e282632cd459b8169143100be0178275131a290452381310232214c42b811511c621d41ae82030cde19b439b8f46948f40f42989036948339ac2998d26947f33ec8f487850f1e15c430186351005230628d88a18cb2153a249c1cf01f60be467d91e90f1e1e143c5808b0f820d14936925b11421b4c8f9845f015e230486f8a3f08b6122c86a863f19021b742494a3f839e03ec17c8cfb23d21e3c3c2878b01161f041a2926d24b647cc51f8143057605dc04b88cd09ba109c0ab4a3f9caa19c4518c3a907fd23061a2878b0f1e1b4c22f86770dca1a94249836f08b6109c15d4671918238d48908e2d071e3992249c31b092626343388a31095e28fc5208811145528c65298a55102228c2338c67102d2211c4088a1196fa12bc5cb49ab970612bc5cd4847977212bc5f146719356211c4e58bbb17ca19c455c49ab970226745cc86711529211e18d844d108e263425789ab15420f945db85950bc5263684490850a6a36da423c84710d9124e4c68ae71422291c249844d0f6e211e5568b05176a01a41f28591108e4b8a249cbbb17ca2ae42c884af00d240c41c28492948f05a496a408ba4da171c0f2915f2442188436e91910115228607d82f9039e47a43c2834524da496c45091f308b611f48a787c107fe47c4466c8cd204240a2450c1cf01f60be48f487850f2a47cc18d845f015e122c21590d50c6a190c64081e523ba0f241e78177037610f44508a2d148e20745214b6382aa0f225a2cb53168a20445a848a191422d8c5b6881116dd228645091f797162e244078b8ca3e7005c00e80d0a3d30be459cc0fb0695233691888cc965b2ce42578b2c96632c7c5998811166138d64609121070e0e2c71a510b802a007c010910aa3bb05540f25109a1aa122a215c7d7091510a621584288a87150c32b84c69d2f03ac03749238fa6248a707ce0f1d2e3c2413d8efc9d2f0a341408fa0931f3a5c4c7498583464422428c985016a2142307c7b10c1d11be230846ea3b300b495f51cb805a477287ec65721f93bb601c8eec9cdf00a490641678c36059a3d0c0971cdd1a6e34d87a08ac71fac2b143df8c960f7a8dec7d7245546e634b93249da712747694f3f8202472a718c28d1c61070605b81c09aef173479f485b8512216a426c27d1aed150615385408e8b0c3442644b3875212ca290c5210e890d7e34d835ea3231e8c9884e61860e39822b7c6390add45ae01e8934813b0274966470b813a1c2a894c707257544960f0810ea1fb)) (q (ReplayFast.packedGroup 6 0x1d6c2dd856b188501b661f8bf3005609242f1887911ca1a4c1688c3d029201b462142d180862fcc0758c00829330fc02180db17e600ac12485e310ee20d40088c310c7a18043c381491816012c0388c1702c607940ee82fb069505260088c310f0e30fc02180db17e600ac12480738bc621bc88985810695010e5f9802b0492178c43c88e510ee20d48838693002230c408a8275008630f40398c43029201bc025804d181630b43658ea082931e1c2708c01029214a4053808f181603fc8a1414989c204642de407397e600ac0088c310d2609242f18877106a21e44728043187a1ae403684c518821d6c188406d8d721d8c36d404389d601bc025804d181630b4750830f0d6e310c3b286da80232fcc015811504ea001461a82410bc621bc43c887122262394449806d187a03bc0088c430eda052419b8c2d057e0b4461c922f187e1a4c275920080232fcc0368c3d01de00ac12085e310e2224c43c88e510ee235c41a811504ea2fbc2df8011187e1dec27580730dbe207419d401197e601b461e80ef005609042f18877106a171c361859f008607c40088c2d009a01bc27084e7264e30ea2cfc31b022a07dc15b406d97e600ac12085e310e2224c18d811503ee01b42708669187e167c36187830b42302c0718647185a07c402182b68c8f045413a82cb066e191c61f86c30dcd16865f9831b00da19a461f859f0f0613842b5864d0b75167e5f9831b00da19a461f84e1005609042f1886f2226310c0a4859f185a038c3648c0b0aca16843b08c4080db2fcc01582410bc621dc41a831b022a07dc0368c0b18020adc074806f009a30b4336910518861dac2d0cc3f17e61684621466d9862045413a81f718020adc8828c430ece462a334c11503ee131415b464d81fa305a323c7751881183e1878c428b4300ac12085e310e2224c4379113022a09d40028c35029219a46168c39061648ba2cfc02b0482178c438889310de444c08a8275029230b4364856518821d8419b82bf05a632fc60545658d421e243754149859a4be2039c0ef048200ac349877b09d601b436d86df0b3e01bc03985a10d721af435d861b0a32052441688d10ac913162e384e109d230ec2a284c48623172c2e386db062213a462291391875178e08a82750c8e42422c0c2bf05fa0bd46218a9b1859159e31d85ff045e499461644c78b8e115e2e6835d82f621221a4cf3f182d084607d8c16822b18ec2ff88051006045417d8347000a30d408a82110c7617fc40288030f021e146208c3f0e8a1fcc3ee8ab9046230b2147c4e923b1084662281af1882158414d8c008403172c2e386a30f8507b60c08c16822b30c42b0828d1801010e2e585c90d424432002c005186208fc0218c37051607dc22b4005808630dc24d8005185a0454621835717e61b2c0f885cb0b9217f42fa81ed0df61a2435086a90d5630fc6228c3b0a221f842748b8083db0014616811518860d5c5f982450086310461b87f7152d079e3c086fb0ead04660838c16822b1cd4055c63b258d01b602580e300dd010e0218005185a07c40fb85c90b8e173441e8c11006a01b45f98055022a30c411f8119187e080443b910703ce31143f08b370ba230ec01f8c01004a0a340468ac901560adc294930283cf04540e7cc3103ee06bc620828f035e059615b8560823330c42e3850514f630ec2e88c45035e0adc0e58560822b01b45f9883d182200d40218005185a0f3c1ab8c43022a30fc349824704021ae443c88e5023206bc620875b0691046661f8c450fc229fa08ac63b0c021b2469e921c80db20f46088043079e18042fa8063048a05940c789d080870e1c1c68847186d00161e782110b0200141c383750bc635dc61b8417186500162c0822d0b8e183c43b8835000a1a7c34e86931876311461f850518022fcc018804d0e6e01bc03684e102ca49046084005980208b42c0860f10de444c08a8877008630ec01c84c703ce001421e863d0b8e173431881bb037200ec0ba8142800b30dc60b84a3035a30442b38211079e17fc30083c918660e7c002811903da20a41ae8409009e19b46058217039e0afc24545678b96173492144c78c1e010c61d803910ee20d48838581045a2fcc02687370ace01bc6088c17035a2fcc2738c3d0e6e00e40fb85c7186e0a5c22b8107003e21b460584af1aa1115e1598456808721e44728877106a441c2c0822d03ee171c60080310086193461b82970da22fcc026873700de1384263852901591b462e38505187e1afc4258c3d0da213843bb46d18c72171c31886d09097171c27f84c70a8a0aec2b0464d90ee20d4600804310f2239411685c70c9a212c5f9850509fe298461f90c70a8a1afc62289fb1881212e2c0804d0e6e159c423cc11107b06b460b473781ba1cda021c581045a00fc0218bf3182201340b285671cde1cde0748c0b182e007c618464d980200c41168c3d0c9a00fc0218bf31822013407585668c9b30f4600887911ca21dc41a86390b8e18c43268c3f0d7e1ddc27086d19606131a326c5c70a0a4c9c5f984e1009a3a5a307c60f0c8f1a2c34e87c51889183e99080311801178e1ba883d186516062ff89568ad30c144c44567845e00ac1c68165244a4c822abc6c123fa4bf439d454384f236ba23ec47d0a8635ac1438d828a870a741448fa288fb362c7d582852005) (ReplayFast.packedGroup 6 0x30fc01f824f0562300462080e9014e24dc61d40a78a72472a013c005183a00d45f98011004e30c2036c005183a00d45f98011186201b4013c6a70402496c62290fb126e4aa40138c0104ea0ac461d8c1101d2310429c840b00e7231441f80ac80db001460e803517e600446188c3f049e3004074803f04ea0ac4620868d0ee601b461d84e9215614e48a4890f120e198c36d406d800a307431c85c70b9a18c48589115008a153c0a185af0b6230444b1898b025e21b201fcc3f000a30745f985fd0bea082c61d851109d201b40d792a7188a00fc608406d987630040088c310c7218c46208551052a2b5201fcbf3000a30741058c3b09d20044618824f0b8e174454e403981ea4a5201ac011000a307401a8041233e0fd201ac63d0c6206ea015c005126e3072008c005183a00ac155863d0c76172c2e68011006a0dbc1b683a9086d00d60028c1d00560aac61b8c33006a18ec31e8439055a310460086390c6224dc61d85510a722c7458f86310c7224dc2a88443166500d60028c1d06fa0dfc608933b188900460028c1d00560ab462082ab186e30d401a8c4507161fe45408005183a30d40088bf303de08e41288c2d187e1b2435381190dd100d60028c1d00560aac31e8631267606ea015c005183a29b4622802b000a0fd460e402b800a307431e8631005630fc3538953037500ae6088005183a082c61d85d100222fcc2fe86010bea1b4c27485110056062c60085c715ae18e431880351756152c2a881070f1a0d3201ac0a103c621b2015c5fd0bea0044369851117e630ec27486390b8e18c44af8c17020e300461e854b0a662eaa008c005183a18e42e38631002230d4600802b182200d4913922904161ab43588c3f187615446208c450fc2174429c8bc4806b001460e8039005700ac02880f7238a305a015c005183a42640028c1d006a4cec6228011186a18e42e3863105560ab461b8c4107161fe40158c41180218e43188c3b0aa214e45994035800a307431e8631006a30440088c35000a307401e81ef0c7a18e42e485c70b9a489c914820b0d6230fc61d8c450ba21f84556823b00da30b2008c005183a42640028c1d002200e631e8631006b0aac0dd402ba162445427f854e802300f42e385cd02f6050a002c5c70b9a001461a801100560d74608402b982e00fc6058035007230fc3498011000a30d40c0802b020202242708073185a08c435f804f0bc621bc43c911311ca086436d82bf122101ce0088101000a30d40c081150c7a1804039833f223e07941d881dc80e718ec2ff9265069500ae01581cf1889010e35f8d22807f00ac622811503ee00fc60b8043000a30d4008818103ee04540398051007230fc13a85f5239202242708c01014e0bf417a8c43185a08c43b1918a814f034c285834a807f001461a80110056311402880350b8e00fc86384e1069200e461f86931862090c2f18879014e239461692010c1d01ce07b8043835e0ada015c011008600ac07a8c168057010c08a8275006a00e461f86930732080c43b9149002200ac0398c3b06be139461e8103182d01ce008863d0c7217242e6803f014e30b40f8806d80aa24b2015c04300560042021c11504ea00d401c8c3f0d260e64101887911ca21bc8898043187601cc0368c2c814f00e461f8011007e21e4472811503ee171c61880a70996138427f80710ef630f2053c6ab056d01b601c8c3f0d7e08c40368c0b009e348c10c8c31057e4d341a5406d802200fc002806d186901ce008803f000a30d402a81ed010101c634982310d7e1b6a021c11504ea00d401c8c3f0d260e641018877229221d442b80110ba201ca01cc011022a09d42e38505187600e434f804300e230441008c450ba20e64101887722922164039c35f09c202240b1813480e300442e3800508ae30d2036c1ed2529010e00885c70a0a30ec60b81f7000a30d408a8011098e304460080db007209d4081810101ea30f415b8c0b0a6606bc0478c45014e43fc205402b8202305a008c6390bfa18c42fa8bf3008601c461e80731816039407f80110d421a9462085491876143429884e7134100460218bf3005608bc61686c903e203fc0088c3100da04663c58785134900ae07f8071187a2fcc0398c0b01ca012c2fe86390ae600ac2f1897912fa21dc2c292c081ff01c461e8bf300e6302c072804b005603fc27081192446178a08cc043022a0044618833d000a30d45f9863b0bfe046207fc115002230c41a180fe823308bc616922f100903fe377804280e70044618821117e6010c0088c310f2a30b4117802b0bc621bc889858110f220bc43b914900e230f408a82750c7618e42e585c90b8e17f41a5878b0f0a310462185710e1a1a648dc875f2666444461d852910fd01c60088c3100862fcc015878f00e203fc3ca8c2d045e01ca038cbf31816012c021801118621e3c015811504ea18e42fe863102320d2c0368c170bc621dc41a8149187601c427085bd0b7615e43618565162901c6015863d0c7217f430080711dda058c29481e50b72077417d857882931e3c31c85fd09fa1a940e885bb0d8615e208cc011023230c2036cbf3002230c42b3834a808700446188bf3005630fc34982490bc621dc43c883511ca010c06d806d09c213ac0338c3d180239bc2628c0b1882052418886b70d7e3a8461641498eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c6fd44b7896e15324ecc46919c5274e27a808493a30de4754498da09a3c8c1c19022931715f455f49878b8e374a0cfd30f033d26161988ab292f30c9c4ed496395fa2d4c1098aa892bf257c40f8817179d257e5e488151799255e2a689538e4a158224bc94723290ca61f28328892b125424b492d853634d2494c5911799244683a8f3304623e021e4c35b0791237e2a6854f09722b621adc60906b64ca23dbc7b717d523763a5892691af205c4e14495893e125475744979d56125c76348d180a2034a1b6c19f06d9230e3eb8487248d230640388b78fd648fa455c81517d5191e323880290bb37bc42e8fa29137120485b48999012201c303931c878b341424086070789189658b88171635076e0ed8e8c856b18947624279856a09e2449c1cb02c9189624f8eac838b02ec31281c486530ca425042af855e1582443c4eb0ec10aa644382a89117146405d90ed0be23402443c81f102e2972154c2a914b521fe1ae8b9690ef08ac79948758b5a4a02205c40b24b12166006827290af03a4755484b890e102c5604849902e2d6a1aec849102e0d72424cbe5103a2e6a41ec83d170d211e7e7889e907b2f0c40b8bc690630c2c65f429990620a6479a829d1aa90a6614c829b1b5920c66dc8f43052e41f2417c231197510ee04e8428876f0ee41db843a905b00f4399473f8e7e00ba414c28919cd0f561ea83e707a2274a1eaca8307aa27523fccadf1c6d1f8672c8f230702408a3d9c7b31bda0b5c7ad47c39c8a3fec1c28fe08f670b041628dde8e7f0fcc1f383e513b1032e3a581e10195178e2f18fbd0e7e0a0479440cb819616b42ba88970c8246b23bdc3f307b500be1f989e3005e2c923bbc63708711dce1cc8fea8cff19dc33f476d9a9646da3b3cdbd070a364a3b1c4e90ec11bae35486ea8ec3013435f918685273f2c1698de684f3158486c87610ec609e41498f028ec73c441438ef88ec343648b9829924d111f623e85608c9f193c3b08d81052636823b0c29d05223fda327cfed1b320a54822460d8c9e18323afc75f046e08d4637475f98c6093c6b2475b98ce357411e8d888a87043474a879688fb11f43ad875f04f6150a3afc75b1f920a446bd475b85260a5413e8d708e6f0b2c7a7472f87223a1a141c0f11d45072e0e582828e1b0a547cf46f386f21b9a375ce411c7a0a5468d46e79f5a35f414a8fdc8da309f46de46a98d5209ec1448e468d53347413e8d248413082433b92a488f31aa4870820e874f11e41d3446f9a1620c2141c46f05060a6c57542839a920a0c6b546bd9ab209ec78246bb8d761af472283811fc11af61c683751c851aee78491d71c4d1ade1bc8c208d5319d433b8cd304e11a668268e5907323c8a1e3c6010bfe0f1a1a4c6990692393a34cc37506ee38ba2eac4af0b1e1752336c31b01de038c47a439f873e3af232ec65d15ba3a2a32ec65d1d9a08b4740465d846208ec73b41db994208c411e8c9283af1f5c0ae83cb03ae0c3c0ed43618cd219741ca83610cc5197632e86698cda1a6475d8669070e0e2c73a933b1d851a661ba837906e60ddc76e8e792676387a336cec51d72230c1be837f1c3a4cec76846699d723aec1c48e1a886310c48a584368cc7198c7628e79071a387a331c6631cee0e4c70e4663870e0e2470a4395910e198c1ca838b1ced198e76883871d0d197632e897b193e003c49a465d80824a9433b820c8c9b19cc33c91968c8f18fc3ff85788c7718ec122824b1e1d18ee7fa82411e4d184645588dc8c1f205c541460b832e2b32237c1cb1e223eac1408d8a88db4c6473b83831da109b6137870b04da069c322446188c211bc305846d08e6289a305cb431441178e39f828905363bf22e4c5c90bc63fac1ba8f128bc70e3c1bc8f068ba335fc1bc8d8c8b933fec78483831fc116fe24089848ad70c24028856b01f2034a2dcc75b242516c634b80330961034e04b80d284bb1be416c825c8b431e0440143bf80520efa2cfc1f31cc248e22b3c52d0369152e2a5856715e516060788d3f1d460a047414567960e205458545659d4a34ea2a5c65d102e207c5874549928e463c3ab42b18d5a0ac41044505940a280c3058611140d13163f487eb0e5e465a22bc671254a2332221ccf70fe633ca189c1f103e60c4a205c7e90fd61bcc8cb435f9d5643bc7544135826a32f2129c25305024c1c5d2435d901e2e621a4c38d1e310cee30a860b17c90c46301880885fb003c04242fb86861582168c0dd197904d609a8f828553205452b42a58c3e1bfa10bc81116b908463d987b716b1080e40b8a228403010492d41ed85ae0b7c7c341d18566073e8b7856082c70ad486c85608293334411e9000826b092477841198b9a4cc208ac30524e100fe166803e81ff0aa42b040a7814e090c1208bfa814f2fc41278c26808708dc021406d854a158201fc6c1042d00d637c80110ece1ae4015c88d11661ce2013c2b10ac100461639204800b001460e8027250a001460e8027007a004461886390b96171c2e68631187e00ac61d8c0122d6311401a84c718221ccc2e88c410aa214e45518b2f046e0e146168c3307560db201ac035000a3074013916b188a30fc61a87e1002230c41268c01005630ec31c86310d5a31042a88539154d00d60028c1d004e00f41064027806a00446188005183a2fcc0368163004e) (q (ReplayFast.packedGroup 6 0x5400680868ef314e46b1449f893e08ac11b8f34893f3bc41218f8280e701cc054849f05791dd619a8e94893f150c24f84fc8d73207c5d145b997462e7c2cfc80d1741150e3538a7c893f1dd43bc907c81e30794078443b87ea06ea1ecc9f113fa205c4ff431d92ca205c4b042b5885244a2119c933219101ce0548073057a11f403f85b30b7101fe0f786590f3615342a786a70c7e190428f81bb04b201fa03bd2df0f3501ce05489470e8e1d0c3a682bd03de1ef457c831d0ac24af4039879b25b2103c1918233007a484408181b526760ad403b8ae71f1208dc84042b5810e005400b90b904e508ce20782330212078c4e5423381fa3a5419a83ff04960ad41ec407f928e1d1c3a188d30b3e102a039c7bd01520af43a68af9063a158495e80db0e8e07bc35386b90876138432b90b10a8601fc908876b1596127c1ec82331ac63e140398f7e8a8702a40f7874b128e1d0c35388d30f061d342a1810d1a0a238606c925a863b0c7c18e83d88f7b02a42dcc74d0b722be23b5c94703de102c21d8657128e10043e083a926091d7600a826e88771d2c4a387470e9a10ea39bcac9158910ee52888730816172c21d91288dd303546828e948d871b0c6f382c11bc11b0e16287368d731b0c35386ec8d3710ac3e0442f885e1eac1b845b98b720c8c56a45b9958a0c941ec41fd807a48d2054c1fd0152400c802875d09fb1a6c11cc6ef17ce205c5f641fd857a1e4c05481fd0d4e4aa44a3823925722d0211cc6a703de1b8c43990d507fd07f67f687930d4e1e5c801894703fa1bb43648f5d250a334411c840f95aa0f665488ad5152e203c54a41fd8d4e07bc37184fd10e6200c86a87d103fa401c99d840d0f7907f63ef87f3174e2ae41ec8b60815b1b040fe40a992be16e420740038152000c056464f832e49522dcc76b1525103e207895f0a521ba43b5869b093e193c8219047208a16e434686f50d72242c48688e3120a1ce419186d90ddf207453646e9857a1a9c207895f0cb21dac3748ad90dde116431f88e092bf103c3c982bd24b624dc02087da8b63196431f92e8881f0af420785b10f261dac4af8a9395261a6c191854b116e0ffa4afc76b0d362b7c24f895f23c6495a2d8c40f15e61e4c23e876b15262b7434d81e3064604242d88ed295e7103c3c9876b15b12b7654989cb880e092a4c2c02900dd22de24292908b630c142a54569a5524ae2207c2bd250a103c15e86a70dd2116410092b8881f1e5c20785b5057a1a9c37692a925721162207c76b15b20af4353847d0ed607bc3cb88b70b6e138427e840f0ad22b1446b8985103a272a2b4c56901c5103e6358cf319ea2b7467685b10dea14e434b840e8ad3251c0748d350ad2102a565cd99208a01cc81f48b78d4e07bc2d486ed159619f4363840b1006191c8a78305116d2bae6358cf30a7233b2071c0e318d6037c63f447d857211f256fc69b093e257c6cc90450a6a410256ecbf718d5038e07180e91a252b6655a89c706621a6e5d18b9c849f093c11a8f828887110c67b8c8d0d3633624e3c9c91382203c4e34ad78fa2200a56acabf1562205c55c4ad3a1ea4c7a566d0e710052b2646b89cb103a271246bc81111ad2b164cf899d101e2662126c7f30d35092e1268cf10496410a126c24f049a338255fc811103a2aca149c293058e0b147064ab79bd209041158cbc955f14b404040f5a0d603d476c4a93956e2abc40b8a92910f22cc335476b8eea1dac84140bd81d6221a025c04b01ca02f2201c40310764792201c0310805240633291da90e3037c893408580a202122a4c17b1aa50c361868548843343d4008407189fa445a000c24305821a4c35f80711202240c88988710432000484845bd8f1e141c2de49b39dce26ca556c6ad055a489a019c03301da14cc88180ac896300cc99784b080e700cc14a853900e616c2042c0f901092aa60448a13830205ec0da4a1189ca28422dec1050b7928462998691014927be3468539265927565088b88913312243a688988d0719d4954456783e648fc34185668c8f1d2c323499584ea0d324c1c95d13de01a44ea496792ce260c05a80bb1329259e4b38a2f0172284a24cc157093103c60788ed8954f0a3473c492d9db224b473c4aa3852a34ca0c4d09921e601040c447a79e7236c41408fca8bcf187c3d385e695170d0c86d406b951625dc03589909517019c0328a8a948f43145234a3f8b5228fc8d44aa19db60b6474e4a9da422043254dc81125452a065f48a7f89522dd2502c3271409296e4088a5a930b26144e24a7b99a203746f741fd83fa0862536c81b10222fa2530c34325c92976203830f0795262e4c58868948f455c21b4a1d817237d250dc64b21651e8650e8a1a8b731a342dc41d7890e075a3b2c765148d1dc611e87708c17078430545b18a7216c207ac0f50f41295e15691b494a71a4c71845218b521482528c7470e861a264a38688937f116c4df48db8c36236a523c2df2151025632080949483018c99c44a783be129a507d155141e038c63047a78f4e0a9251fc6030fa62b4a2abc55b05ca155a4c5c8b1131507260e4898a94471f449774a1989121312502c0b50c51280e2d9910e838b184c0e247d98fb24c224fdc81717a104c63a585ad229e04c43cb498b8a32262a3a8c4890e9a032444c44c5898a1d424f1d0471f6e) (ReplayFast.packedGroup 6 0x24d483d43638d7e1bdc34687dd0fe61c4c485890d21ea24141b186d71c0e138444442ef85de24dc05e42ef8e960bbc39b40bd8a6202f483942ef8cde162c5c2826f903a2f0205ec53106e101963ac89370a1e01943a580bd20ea004c83b8fc51b5641bc34884e90a62024425840bd89da41c48398da91efe33b43468029017901960328534849b0a64039805f0e9a0934383826f001a43ca126c74d068a036c10585610f0a1e1c126855702020bba2abc7590a1e01943a584ed20ea004c7c08dab0d2200a43b144ed89ce2a62032c50f00ca0ae427384ed20e9139e27284e719e113b6009823d1f010a66039805f01a60bc438382990d96485c112833509d913ee90b8225002a0cd4636429980e6017c20784fb0f0e1e1448880d305e21d2c2ab8343020215848de81b5053203c42b3c17b0809155e39b88d10a86155c0708e09046237622abcd4f046236b227dc78509b704d420744439cf23a341188ed687eb0f6478b83771c590f661ba838d1c9903c607882e285bb0b9c16d8fca848b091479a8caf04a23c82122c2dd048a091c67842f387e61cfc1f589f685bb410c1248ce084bf41fc7e382df1c1103c611d82311e4103466d88d7105be344a04ac223044219cc005820e80bf034404a807300be0bca032c53501e21de47c2405f86860a7c0f7805f0d4e251c8d5806502f248b2032caf907ea07b202fc79101560d0c14f840f15f21cdc22184d705ba05e488f805f04be15ac2db80650c420f6427d84da82f343540bc863521d5136e02f825f0b6e1884202925711da27a216ec4d705ba485400f92670c6a4352221c1ed085f0aec1fac01f09b50bce068807305e602521b8c5331b5d0bce87d83450f22041c177c3f5036903460688094849b41cc6d482891f8503c629a8aeb047a41f429c8dac81a301cc19f80f101a20bcc12640f189520cfc77040d1895222dc039833f0ac20d0420782ef113203c487d9099041643cc65b800f00824ae440187d106e2457406842ef85f2093640383f52571034629a844301a208f483e90811cc6093481540d19f0a3e2471c824d1ed50256039809501a603440ed82ee8783037465743a38746092467a8c7f05ce33aa1d1cf391bb20b9c797435b80a200ec55741db8686076c14d91af21aa05e431a9266853723e4110822304ce453c33991c282f3135c0558d3721aa1f5c1e081e5257205e41ad41db83b60a6a09ac55702690a6e2078af90e6e0a6c6f08d6305c603747468cbd030210148e491ae85370a6c118907f05ca38220edc40f0746007c0da81db0746007c04b8b1900a200ec94a889b0acd0e8e85b88c085df025406885610f220d14083892c843b08841118015246503d685b8709100d03460698759057e0bbc17682eb067e158414c80f50d7e103c1188f371e72376479786f5009e1ce448b912f043a0e741d18f1701a2201c00e842e81eb03d47c2464d916e0bcc32682268aaf155c118823d195d191e4288a168c2f33242668c7e8ad7332467a82df18fd155e79a8cf1045e3e0a29ad07119da08f47bf44db95423a3215dc4db05763e1c16a8fca89b73f0483682d91ef9097e12f82230faa191a26bc0ab252220242fc805e85c73e0c77882471ee10b7690a8d370ab90aee17182dd1e9d081e26b84db0b6d0346254928f100d025604a83430682034c0689083040e382c57c91bd05ca48b47c240d181a602541a1856106821e3c3ac86d501a203d415d8535237a103c57c866f12c6084c4078b5085770d0c103c56101f624b204ac78f0eb2034c0f98095057e0bbc17682eb067e158415d908320ee36bc7058f8501c2023c2ad804f040e19aa15dc94701a2185c8d587370dca15aa04ac09501a50a6e79c82e51bb103d66b1829b1de1034e15d8f1481a33ccc14d8daa812b1e3c04a90771b5e034470580e10e6d03466d7878f20ee420c3ca8f850e6e2be407582e301ea33ca04ac1f30f1e251c36a80d30aae0344005805100ba1ba437286e3235621cc00f8095100606e42fc8ef30a191ba63c78737012e1ba4931856b09ba48fc3198641216e007c0dc4557928e1d6429a8737081e2be42a182130cde162c2cd82b90dca1b8c493887321aa2d3a2a1cd6301c2378229ac5310a6a3c046d88d4f18d6344c6b186f50aad034e3c786d520f23e0457c854305c6419c00f8ed481a307cc4a380d3012e034437486e50dc6148445746e99136498c91f46d5a45a483c00a91ae8a634b2429a85311b51155e117855683db07b47c38f4f05be37820f6c6d503da0b6470646d59f960b946f3456ba4060ae42cd85871779150e83c82e51c0d058e18384c48153023c06e89ee80ff14e4258407380e602a403f816287ef08bc6684163a00613f43b790010a860af2052ca7b1b0501fe054874d00e6400c05482bd02c6036c03f90010f364b642d991171ffa11f4207868d0ad6360c6f78539011e029436a934a80ff11f415e86a7081e1e0c7ff8163200637c46c1807f03c614d43b583d91fda0fc41fb8b8a82c70af40b190010f361d2c39b847d081e2be46c1856b1bde02e406e87bd19a21f748b590068ad70c3c2b58f5d047a33420b1c47d0f063ffc15e86a702c61c1c6c189470e6e1d2c46980e10dd237ba3decbdf1726205c5eb42b9975a2ebc4078bb0830724d442c82b882df060c0b7860882c707bc0f98162810f))) (q (q (ReplayFast.packedGroup 6 0x1e2488880ad0aea0b8a010c05f009e076c38081f3045a025c10a840f004202ac03280730d421e24469810f10061fa443991110d8e05bc043422d8a8e12a494f42158ac2017c0ed840f0e6e019419581730f1237bc0708ffe83b7017c02781ed0d5a076a0f6c9470e0207cc46991ab229e123a0edc2bb03da017c0278701054608541a091bd03b6103a10ac78b106507b602f804f05460d341a281ed081d020e00a808283db013c02f80470d8505ce6c18d630456353a0a4cc25188e0a34603410582923d740a4810482c30bb44e3404f809e0aea082c24f1979013e02f804f0d5a05844a381ef081604140b9804f02f346d402f41738e3e234c401914f20924ae20b0c05f14ae013a09acb7d0afa2e3a082c54f062a2be2078cf351b5a0a047e340cd9e5e3f041408da6815b3ffc43b8f8080cb127c7ae91c72001013e02782b300c901ce1fb8ab71eb901960e7804f809e01cc032842f0a950196207805f0f16013c09a80f1132e110c00f806480e701cc05686ef09fa1ae445540ad80e616e427e4073809e103c02f878b05f204d4078899700cb4ae4403404f83da2be402f804f156a01946f08c0d1bb20a64116823118fe37ec7049315042a142436288b702e61012032c0ad09ce02b419e856100ca013c02f80cd00e6041413f87a70ab61da40b0407380e6205440d881f17d501ce039833d0ac205842ad82f104fd05865ea881717b902b618c80ad00be013c1a6827500ca0c64350825302f213e4154816101c208e43b48db085531a8427c8506847307b407085431b6235c4360855b0df21334749873a82f3117c18d8179079e128445a80d70472205440f9159116e12245ba8b5f21460aa2129c9c7102a207c4e240658632019409a84db015b03c409a84430302079424183fc80cb013c18c805f0d4202b403280731f0e3ce46d884f9045a03840b090471db60604352406580be013c05680db069a1a8418c82530ed2019427c850702c3036c1ad8c5726460ed43048ed500a64d440b983b3039a003c0b0406585a2019411780dd1a9d019602f82d10d82094c13a831903da332403286f9111a22cc1e085310aaa1d02298cb8f016e122451943c19026385c05b84891471094e06d86a10632094c27c83c10a0f16f4283853f0a610f0606d85770b562e441ad8c57016e4c8c1da8a350c12073476a425383da0b4412983c11a9d0b461688d6284a709d4360822f1992019437c802a815b013c056866b1e723f2c1298db08cd7017c02780ad067a03342b085ab04fe47ac17845ab8ed219d2066c6a1019a16ac39640ad93362664409899e809f07b402f878b0f1a0d040278de11bce38346ec8e071c121b0437c8693046202b43ac8739122e2afc48286d8815b2a4436a8976809f0d0402f878d0f161d640f686c30dae1b940568f8720fe3ce40278693157e47d2056c75903da19ac7c08fc5009e02b2335c7590ab619ac555886b124e2a942c88a9e8cd7156c40e859b0cd6245c482912f0dbe47f47c146e592fa205c4bf46d78eb207b454889770daa3e047e2804f20f202b637c80ac8dab16542c58a8d10f62a3a361c05f0f1603c409a83410886060444c81e48d4b141c56846758ab62e42332c7a324ed0a4e149885c8497092c8008fed04a2334221dc303087515e63ba88ba849b15e412640bd848a0ec405e46178ce619d43ae82248b77489c339921081c71c5c332871a814b038c05245b185822be228bc8030a2e234a2cfc74d15f115e62bc8dab01ba381a2bcc0eb01ca344a2abc0531211153e36188d48293052411b823519e10fde55b83f71e1514d602689848a6315e42dd451da23243cc33a916089f718d441144ed8c6a4252178c10705e1139e09a84db8202110a258c637219510ee36584fa80bf017c15d43a3922a466a1adcb0120810bc67468c9d045e39e2176c2ed103220344e242eda26e270a15dc4fd0d720aec4558b9e8577206c2cf41db87fe03c20bcc17914de3dc20bcc179045e4acc7904179995e08b467040739f0e3ce41178cf480bf0aec03981db00be0d6c1d187870b6605e411187d50b62200a175c3b10489076e02f86590576034c03982eb05e2076c175854f0f22055c365833504450aee03982ed05760a7c02f865906b61c2c97442bb85da0d6c039805f0cb226e41d187870b662be40f682bb01aa007c32743a3926e15321adc07300be196419f820b0aa2190421d42ed81a607cc02f8659231201cc17682f1074616bc2a786410a3e1c2c0ab81b903760d0c26d835b02ea0f140f243a380e6017c06982ed05e20e8c0edc7870b66076c1a243a381a619642a786410e1606e40dd834309b605d404442f183e619648c4878f0f0a153c2a6863f0a3a1c0c3528b4085db034c02f807306820bc417683a30f2216bc2078135155203c21d1c6590f1e460c2a743718a36479a171c73705c6166c2c387bd17b220445c742e385de2dec2c58b7c81e30b8c0789043045a3cd21b1c7b105df214c40e881117710a666ec822f1bc109366778c6b01c231fa05ec3a320fe3824173906880cb185c67a405f853201cc02f87850f0e01941ab830f126e02f483a801320ee36ac70380a920dd02f628780bd049a0ae483884eb19d9093628780bd09ce0ae2032c29900e6017c3c287870eb2093413a829f0686019401e82ef20ea41dc7e28f8106c6) (ReplayFast.packedGroup 6 0x7cc8a2446fa36a11f222dc45f06661182229c49d0041110e7838f13070a389a061c1e1018510ce3f6819d22a610e423f84328187182c061443b83be2b1a127c68500910856127821484b7169412d443596ce4adc519443191162e3a181ca4119fe44ec5fc409586060252217ca2d02d22e2a183c3071c39102e1c18e7687ef34bc69a828b1a510f761c68f128417082c23743899ef63fec1158235046e3cb4674928520bd0dce01e893885e3392c178838906e638a21edc0b515fd0f667ba87dd1ed10f0634b807e8237187c49b91a5126a046a1dfc37f1fc10e1e1c391d0876f05a451243878e4a12c21b8d2d516761edc5f0436d893209ca1b3c8cd06d219c20d3c1a7218a0694012843506ce291a1adc5af096d060e0c191be82df13dc0b7435792264a521a6c21308e63dca1a5c5ed14f10cf609e84bd06790d1e1db88e8867b23fc85f43118b2a0c4217fc8d31a05069e0d3801d05fd0cae11182210cf629d2194c3251d6d0c6603c933c853739d41bb8e7685331c944a58299151624dc14d42fd802e0bf2188c59d14890ba639a82e8861b4cd485d860c861725c44078972860f0e3c70a43039576336a180c5f90fa21bfa17fc26508610be640789f885eb2e544078b92852716541494173860e05ca000c27700010a661a1829883cf0f8c0f342f1870e0f62176c8b7235d04c61a1813085d7462446f42e3847a1d820c9c7f103250b76225832885a31d7c3ad42b9847a0efa15bd16d0d7900d61638034856b181c99588048553163c4c8425b8a36096a153c48719950a6e74a82b6850312a414042998b663802149c64b01421cf2140c8fd0c7e21d213fc59b0b2a2de2137c48921361e7212fc78709f5096e3a582530926453a129c74b0622138a10ac401042a178a127c40107ba178a126cc7718e60e0463e401b80361712125c4650f7108763f3821d0ff5091623f919c847311ec1b6422d88b61582041c5190a75006e22985588033065c00c801b09dd00660cb84ef0106002c00c80510465089e4a7816e843b145493f421593be0f6a107d02d1d860e6473a41fd9936215c69941ed95ce44c20f3c7cd159d008e5fc8c8f0702008a0bcc4bb147d053e80885391b19043e0978e688207039c0768c5e81ef03ac68640cd98d220a4663405f88d642ba027cc8318f208c463b402180be008402780cd05ea040c07b83572422447c367834b0f1a34dc17a80d50aba02642b841038042013c06682f50f2a017c081814f0f024854087840e829f040c010804f019a0bd43ca830f242a2ad4087c2eb09ad040e0668a5700bd0336010804f00be040c0a78cbf04b619cc33e882d021e03340e8410f861e1cac08782b2829f0084027830103a2017c41681038042013c187805b0206483c90a84d70762092c20741038042013c18788b70042013c18581f125e219cc33e84c4819b213c3918579042902f63eb92f6814b251c205404f8042017c02780bd014a01540668357155a447c90783450546103c57c810304be135c12383b113c5033605280bd009e0084908911f0d961b3c57c8293015646bc8e4909f1e3d029605e804f00be0294066878d049a053a052c0a5029f013c39b40f18ce6093a066c0cd02c1034640b89ac819b0d2c05240bd804207c405e82f7128e033402a864c819b02f4027805f05761e341268736817b00840f8804f0e6e0afc0528055128e0aec2cf87530156089c33986cd0816200c17f863f0c86074404f81fd007a009493c814f0c424ac2032c9b31381013e010805f00ca0aec02783430f160d042b0817915f2103c05e861703d902f607880d10206079c14082491bce15ac16e911f0762033204ac1351711013e15d80650042017c10782390f3216cc027809503a246f410e40958d5a025439886fd21a9013e10780650042017c0f88947057608e43cc87230e3e234c40186350c8608b40e8829b15f2103c02780bc845b008402f82bb0e4601944a381f10e3e234c2b48802841f0aec4a3802103e2017c3a98245045a102c17f81d1041e002c01e8227228e093e33c8730845b19cc356822703a2005411642458576017c01081f100ca251c391871f0816234c17f88030ad2074211cc6c90f122a72081c1031e71079e12f89e304a2091c2b585bb0f4e040e6ec82df1dfd0196010805f0d9601943c0877f021a4844181882d03a1019601086cb00be019417b81e7044a08e408185a706e108e636582f7044a018490b87d70e8a201431a863f0c8615cc08381b88207017c01082f7068e0ab41ab86fb156a45041224065804210ec02f86fb03a21ab408180650d961d5c9089134820710ec08181d0826b04d42c7857f16f504164078b8080cb1b2c0f887550619008602f802105761e04082877d00ca103a082c105105a017a082c05f00420aec3c0877d020a103a06cc0d90419076e2e587e902e620120b1c94703e6058a0b9c7ff0569040e37d86ad0e5102b6090848c810f1964490404f820606e2010c04f00be00842a0804f00be0084153822d00e7003472b40218576017c02781db0e0207cc01087230e4a08544a3808711a6200c31f87e9250e103c032807302e61e248888f01015a3cc429982b923ee19bc2c2826e842b251c087c70103e6234c8d5914f1961021e02f80210e46013c0ed870103e6251c46988030c7e1fa44a3840f00ca)) (q (ReplayFast.packedGroup 6 0x2f8c2a98a0909564272171c3cd05c60c02267cb0b063e10f4593801b138a11a432f81e3192a13ac4ec8a0917b222d431580d7115a02bc5f586ef11b61d2c2678896831f06b40c7441b8812044a1fdc2fb02210d069308802842b2ca42a841d38226150a0d0c7af24421e820c9c68d0d7e08f436d40dd8cda23d406e8d86819740247b282d51f55030e0c9826c817f1b9c80e82891b1902761e680c3032e473c32b807703c21a1406581b7034217ec0ae81d3017e0274215841b02260f3406181e10cae065c0db81a103a61a148e780bf0b6a0d0204ec5b5079a0b8c04e8525042a044c1a0c2fb1aa60422183d17f15f1085632b822d060e082e1058214817f0f3406181e10cae065c0db81a103a605742fd868505c6473c03b80cb0a0e44941058341017e02742928215060f299c27b40bf8856027c20d854a80ef065c0f08685079a16cc32c8ae100ee0b8c05f851f013e10ac21292dc80ef07842d983fb022201dc0cb81e115c20f3418385b307f6044401d90db019245a44a985150a8e263a1fdc2fb07f61e0444d811287f70bec1a084d30a7e07840cb8ae1258a1602003c54f000d09d613a83fa88f309d423c443384ea10ca078c27501e1060e0c18560841709d4105425584aa15821c3c3870ac115b68c0856085330a642b0418984ea062228ec2750a3915ae54585608ad329842b04131826215822a3c2750a8d157613a8d14841309d4104426d84ea09b208ac27502290d0e1a185608ab709d491b4555a67a15822a7c27523bd152e13a87088a874b0c2b04541a092158229fc2750e1514ee97a8560827304e42b0453194ca1582131c2630ac114b639385608a2f4ad42b0451584ea4292289c275254d14269378560885b09d42164507a19a15821acc3590ac1140613a90e489fb09d44c042ad855a1582155c2ab0ac10a7e14f856084cf099c2b042a1854215821a2c275068909ae13a826a89f31c7c2b0433f867e158227bc2750e6109c613a827089df1c8c2b04205840a1582132c2650ac113ae225855888cf0784423401b88ce006a253c4650cce1402237d20b07951176164810a808f011c77d8f0506f23bf221bd11315a50fee28e846e8187251c061424f928e093a19ec947067905e64a3817887e7251c28b4233928e08ca1f5c947143104c64a3813087ab251c98243d3928e212a1cac94712450d0e4a38eb48323251c0c84307928e129a17fc947115d0b9e4a3911080fb251c03e40c1928e0302172c94723190b8e4a3926a8093251c02442e1928e14b216dc94711a50ae64a388728567251c85f4025928e0092151c669072a458c3314211849239da078c0f122f1069e1088a6316c106961e983ed1691014e4a380530ce2233449286770d020d9c06983cd084e0bfa0b5c3d507a60f941f589e480a7251c1e683670ce2233408f89250fde05ac0a1865700b2067421585fb23461a0433d86770c0a180408b90f90e624a2c0d282b3084e02740d389270b52014c3be8512834b195c1518343086e06e40e681e482d705ac3384059928e180402c81a521a200920b5c16b07290a6e228844b152d0406080829b071a1cba14dced1073239da083c1070ba60a6a083ce1b1c3a0dd470a4101860e388a07dc3f30e7e2a5207ac0f5184631541c18c4a81eb03d435b8c2a81eb0dd41c78c52811f3ebc77e83811c7d012e3b686bb1c1e0dd41bb84e6808f011c7df83751f69011e1c783831f5d00a61a185610052178c3c68f25011e011a014cd4d00960d0c2b080291e520a74790841908b9012e791804b1e4a041c73b404b81ea011e6eb80fb1ced00a63c680471e4a375c73b808f00963cac01482e71e460b9477783430682308c38585611a9a0404790829d1e52151c1fd80150852089432c80f082031c2c20c826b0e12026c2b6408f8686158477e802905be3cac3c085e2805300a473b404b868615841a0878123823ca46a6829d01ea3c8420c8f2280530d0c2b080db0eb204046a68cad011e00a415c804b0f0a1e0489f8f271e523bbc275868d05c5012e3ac8f2b0ab6012c4438844857335340478efd0bc61e2c3c08f271e56156c277876481eb0d0c15c80f51ced0ae616d82e11df903d66a6808f020232b41a1856101b603d4025855b1e561e143c08f270bc613ac89f82b91ddd03d60808cad068615844208845120a22cc07a8efd0bc61e2c3c084f681eb117c1a0834301ea0d0c3c28781227e3c9c79487711ddd0b8617082e71dde44fc79544f79e4e1d9479544ef9236210c02544e79c4a09ec68c44e3874e133413e82890ba1136e5518eaa89af0e1476844cd8e1a35b2262c4e9057112ee25d83a6894312842629027070a418a262c4a107220ddc81e44bb89760de480e8dbd04f63f7225dcfe71b2609ec7d944b78bfe231a250ce6d1ca60de472f4075a59e1eda032c075094201942c1858b17910196032807580ea12dc2c4858d136112de03a89af0b3a2ef2250cbd5136616545df449f9e920a546ad44999f4a35d2241cf65201e0a3c80b42b7856e45dc78941a1928e1a140d0926a879b120c4a48483079a203c4a6448f8cae20da18cc3190ac1120e1e6881d102e25621e6c94512aa20444a841f18fae07c40fa848702ba0f3223fc7ed26010fd61f3843f04950bc617883f4839f07cc0f7929d039d08a64a38229002a016c119447b928e) (ReplayFast.packedGroup 6 0x2c9c032877f094e03242678ca881930c5c15d80650efe129c06484f909de0f3416d834081930aec3bf80c901fe0abc1fc8314862f0c5c0f18317057601943bf84ef09f20324103c3cd05b6200c05583f5040e0ae218bc065094e0c5c86782bb24c24ab218ac31507f90c5e25382bb00ca1dfc27784f9004e0f34593831705b6200c93090e7030232a2267c3cd05b62b3218bc4a7057601943bf84ef09f2009c1e68b27065a0b6c401840121ce32a218ac315062d129e157802705760194253875307fd129e0d687891d66103a249c03b0a9205ec926406580ca0aec24982af0e9a1e62249c77d09f20abc20dc46922590a0609e840680cb2c9c013806501a20a040d68e7e8503009c0328b270502034201ac09100690a060d6828088230ec41fe43f981fa0792198cfd122ce3f6a191c3231e7a0e1478c432387320e0481742a99c9e38bc1c18e6681a303447a08f1b070a38ca068c0d1206e0e0473542819d7e0e0c774427f89de05861e680a481a30e0c1cc8e5081930aec27783cd07d50196157857b06460324068827f02c212ac1408bbd00ca161c27c846917590a06125857b07f10586068827f019205844d8427f81a209fc064832305520a042ce841112a6205c19844118b16166c2bd82af00ca124c5d442818552034406483230af60abc1888281019205864a9816086230c444a98411135216244d144118b3216144db4311935e16144d042a98af60fe4068827f0036032419182a90822168c188896a8553034413f801b12a61192140c49300c90346157857b06460aec249827f003603242bd80d1050216442c18a3b07f22eca140c0c904fe03440e289a70afa033c4da40d18b2a163c068427f819209fc2538f3b0b2a0aa213fc32301920aec4a984f90af60abc5c4899308d209fa064c41b050203242558b888193106c140857b055e006c0648a430957254c15d428185760c8c2bd82af09f211a4157857b083612ac00d80c9147615f414082dc8957129c09a82810575129e15d83230af60abc249c4f908d30f343cc82e70fd22b5a20dc3230af60abc064841b0afe11a424984a7050204d2253c4d505e9124e00d8485903a2002234c58f0b2615fc2bd8469003628f49448a4c88d3163c2c9857b24f64a245bf441b855e15ec06482bb12a6106c5168465902e292220dc2bb12a6006c5c6880f1715105616d90e2882310442ce859b147910464b4859912dd0fd60b881e481930324892433197ba162c4e443238e9a0aea18fca6b12ea006c08881e114190b8e157810c85bb292c00d8b8e8497290c00d8b88838b25b400d8998837b433c20040c7990a32aa041cfbb20b60a246cf401b803620741258083037a2c9c0638b1114160fd41918ab8828b370c6eb83811be9031e0638155037a1024089801b103a092c041819508ca2c9c21e8b110576071439b81451409071640e83cd03c601f417d89d705320d745dd8bd1038a17545ef812724c223f2125c32d018d05161f283e91571020e40b801b828a020c408801b16be1d4c3774145810629b4041881116162c9c0de84650106204418f843d032a0fa450289c505f605141918ab2828b2c9c0de808310220fa41e6843d0496129c504814503c60b7403e8ae4810706f40418a0705c610f4125801b16ba0aec3a9841a81071044171801b16ba06f40ca8465079a10f40aa833100fa2f842428469063e2fac16e87c10fce124c20a82bb1612102417d89d720163fec5db83b11ece0b6480f874b05322f5c0418bca89270f3400d8b5d02aa0cc403e8be1063e2fac32881bd0fce1f0416e84850b8210440ca84090cbe10f445488a50c5e24bc3fd82bb05f60a646c6852f17950c561d88314890b11a420dc41b161111a61e6801b16ba0554198807d082206f423282dd0f82121476f4331938611a41988ab088d310f40de8465032a0b8c4e18a051612006c5ae8629016e17bc5eb441185c606f40ca8465087a1044584846903c628144e1446988222c240de82e3087a281c125841b86462ac2208c01b16ba0cb63a982ba863f106c0de42e3964e0f9455842dd8f5e48841b840c78036031c00d8817048b20745b0420b903a2dda0dec20b037a205c40e8b770417006c105881d102e0cd45b0420b80360cd4063c21716bd006e10580c7103a006c1168ae88417006c1168b27029a11a41ce81bf087a0d440ca883910ca219c4538885082642843f287c925de0aea063c01b045a031c0decb7510222dca063cb270a6e2c9c4518bea80370aec00d80af8952044a00dc43d018e207459383d1102e006c57c831f217a2f7a00dc2bb0ab6006c21e80c7103a11a4593874b1006180c44b80af25f6035c45a82dd0ab20c7c538401b887a031c40e8b2708d2082c27589d9116a22e431380d7104e4bec39b881f0036104432d8113037a2f6c1228b0c837b12a405781bd11ba2bea105c32d0e6d031e0638113164e20441e88469087a0aec2548b09063e006c27590bd11ae22d45eb80d70e964bec8a780af1579031e15d8113081229fc59383d108d20e741e6843d02262c2c0ce855b063e006c4e280c705760b8c40280a50b8e195c8e785f914ce26fc10542e386e21f041ff904c818f133c585831f087a2c9c00d89c502260f4423480c7217a2f62063cbeb0dde2c9c1e6874b0b5a453c24986030c66148c2bb80c705c6)))) (q (q (q (ReplayFast.packedGroup 6 0xfe3698027055e00ae539840e802329cc2b388e880030044013802b0da60abc000803191d2103a008c055001a0194008816d02fe00c4110920b044a0ee41d886cf1fe646c2018c055001a00440bf816d00620aec1e6806107fe0ee410f8ff30f5a0d0a008c3cd057613bc02a8411014900060838055001a00ec0bd923500aa00340bd803b020e00ac15d875901fe2c9c092824300860e0c04080110d7e00fc6ca8d6d0df2000442a84e11a0e343a01fc6bf04861a4c529887110de21e488988e508021b6c1ce84e1007e341c6fc40119ede3d2c0088d5e808700ac0928055001a041c01882bb09de254c3ac80ff079a0f540218f571ad23e74008c0910022294a021c24302f600ec349804303fe47946db8d7d1232138400040438d7e21bc43c911311ca010c36d84e10802341c1ce803f1c250496018802b0d2603fc1578b270102056c1c18fad1b1a407c0928f6682b71a4c7ac8fe91afe3e7c092c231086e21bc8f241078102103c02a802b0da6003415d8027055e1e642d685b50156101c1ff817b02fe0d1a040c031057613bc1e683d480c73a641c18ea680ab0abc013802b00622c9c2e48243081d00468a680108063103c15d83f9001a254c57181af00561b4c03280ff004e0abc121823100623d7c53988e91e923574045817b007602441fe815f0926020466080db142100c604c810722e100ae0068065004e0abc0158063006201540d78099020e18ec672823f19a9041e87492108133022c0994055964e026402a8383204a313c099817f080d015662d901b23de09040998d0902fa101a018c02b00c60aec03280ff055e2c9c02a803107063f6c80d810721161dfc84782c70949041e015806300aa2c9c01883831b760abc80d80ff1fb60aec2778759079a03b48f083d5211d00c602a802b00c60aec27780ff055e0f3481d8d911fca3ec434e80310122424443790f500220f5481c409986ea0e3c81d40558056018c00682bb12a603fc1578b2715c6015404c83751b2240cc7f28fb1020e02440ff877f10de086481c40999fea413c6cf8fbb03fe024404c886f20aa43d43bf801120b9041e81a8d91206602647f240558056018c02a800c811717743e04055835e0aec2778065079a022c02a822107620292045c5f90265015615d84ef0f7e015402d82bb12a62b8c032867b0f4a088c1d892ad0576254c03280ff055e0b8c0458d2b063e06b4507408b8a1e404c6c4900d01163352031c2bb09de13e403283cd0efa1b241a186c9079a088c1ca88610f4a200a015c02b00c6103c07382bb0efa15ec00684f9004e0abc593822b047e041c07b8b2a820f15ec20d40e785761df42bd800d09de13e401382af164e039c2e480f788d245e41ff840701561b1c0bf86f081cf464456640638056003415d895301fe0abc59380631fca36247d4838306ea406c7fa8ae3201a1a7c2998403055e009c07340638056003415d8953004e0abc59380631eda35941c183751f363ddc5718f8f0132039e9a788e880c700ac00682bb09de254c3ac80ff164e08ac03180ed0132039c1608337112a224487890f509d5039e7d88383066102660768533062e07fa001d1070005018e11580ff1af20b0407b402b857603fc1578099005636240318d6481330aec03280ff055e1e243be80e7020e3d4404c8f94820f08ac20740e79ec23e9c80a82d915f100ae15d875901fe0abc07390131ec63ea43bf809120320b6436086f900560972073c2bb01fe039c031c22b00c603de03284a481cf0aec03280ff1f263d4c3bf8f9901330b1c57c406385820b347ea877f1fb100ce27286910065009641e886d0b2a160c5e9400d801a058415d84ef00ca03fc01382af21d2439c3e0919303be2b0459384010ef61aec04782230b621fe2006c2bb001a058488087a309de439c956400d857605843e084ef21ce08b43d7895300ca0abc387843d020e06a4215800d004a018c04c801b01ce05a421789f716d22bdc5d3864b0439039e00d8b27173e27d45b3843507de186c0a390ac8133008c24286dd146d00960f291010f4604342b78802804728cc52d8a58801b009c15d81610f8213bc8738107035210ac88087a321d206bc15783cd164e32dc0f18125001a12f426c80250132148c1138023038a0c2c00d81691339008e07b80dd0046039607380e118cd003615d810702c21f0427790e7035210ac874895309f20f348af800d05fe056a06ec0e501b903de12680ef91ea03bc07b410782c20aec3e084ef21ce08b44a98065079a4734083833d056a43f2083c027164e101c0834207838a0c442c7857f134505860138b271952083c0b081df080d05860138b27041e0aec1e68861068613bc27c83d5055e32a44a9806508860aa40b083b30a3e06140f180ab040e1b143cc451f964e101c65442a9891611841544443879a0aec27784f905b60f548a7432388860c8c72183831c910c8e1c0877285530c8c15445158c3e1f02107c20f248a388a275c90123c913566568c8b073233a2269cb2703ca0402253c11901e9102e768840b1d71054e09d82e102a606421fcc7a322010d067fc8fa105b23d6a032c4ab00c90c5e41d8002862b0c547198f4107223c9218ac3151cd60e3c72e4315871a0e6482c406580ca0aec27784f901930f343a682db082a1d4c91e880280cb0aec27784f9004e) (ReplayFast.packedGroup 6 0x95e1cc8ef484a30a3413b83991a35093e7ee824f1c8206b4141424f96523f4c1c883851f7a3ecc9aa8ccd025607fc7eb839d07561a3c7aa88bd0d7e08f4889920881fb03f41d6416382c6200a120c7c104b232da11dc1b1041d07e61a2810b1329030e20c841d0846030a014c10b068a07e401441f383e60e2c1bc8fe283e70efc7f641ef83de07cc13c41d994a21e4a08ec04713c1016602c811d113d01663f68481113e01640ec423982d228e2085c093067e00843a6810a844b1244010421b8102112410aca39174e05a45d041e9876e2d820eec6330c6a11640c941a58c7e1d2415c41938572158c16d8802831f1104227894082174bcc066cb27015f112c12040a981520f941f483d1150d02a60d28a9507ae2a0a050c607031e429a049c0af067d020e11d8251194901fe0ee8239001900b62f18083074e093c01680cd137601fc6b782871b3101fe144829d1f6d00b6127807f074e178c016809305123d3499f86731d4202a46f240939ac235bc5939341258a4cfc8d38da51a4219cc33b800b001e0e1434782251d42363c45e82f71a220dbc87a8da30812024a016c24f00fe00b4251868d0bc607a435f804d0216098410d839d014235bc14386f705aa095c6cc8d9b164e140412e8d8e8143093c03f823d09d202843b7819280ff0e9c2f1821505120a747dc807f1f6d08561d385e31b3a35bc03f82870429098644188e510fa22fc2748a690e22064a127c3a70bc63ef46d08285208a26ec066824f2686418a12ec35306aa2472127c285208a01fc8288b270f5e4b1499f91a71cbe128433986770016003c347836f03fe22f4204839d222643d410d8f79044a3a8417b8e0301264182050c4e91206241c45f883514d2028429a424d8cee2322120c451088905ee1788e4a829309040a48291052e307a0bac31d12b905b62ab82b2813f05540b6915e81231c1c3c9408d8b8e173494c407f96520aaa002c937000901ee5a583e313f1001603f935500fe01ec27085cb0b9a18c40bd8b2722d6000403680050a620dbc04681750122027a0bdc6310c7a01ec0dd407f8bea17f4288812b00fd05d65fe8c09070a301204fcc1518ba0e14628408d98b2304c1c28c4c80ff07bc2fa85fd0a22143435386310c7a01ec0dd800100da0aec3c186e3134901ee2fe85f500824b6c2e685c70082050c27081ef0c7a18e42e5863102f605d4962916b0e6608340dc807b0ce61a2c036822d011a027c952807f049a35dc41883c680ff3164604807f18b9093659385c715ce069c1e88c18812302441e0424184820522121c1ad131d0906601828b17fd08fe6a18d29070634c202ac055081508ce9698b5e84570f6c50a80b9149501ee03d82e081cb03944288972842b41141448d9880e714fc0398214844f01040da422187420e7a10fd2c5268225ea103c53f0852081a10ec21d1b761f7c6cf421d8fba1f8a10cc7010d5a13da103c53f0a961c6413541ffa34e4cfc007913c80e701cc2a341f1874a20220edc0970a8d02b60da92c50159071e19a877a83871f444928300835f065c6a041798a3215fc23580bb008e071c0e185f10abd05b629085c70c3a46a43ec87d302f20b9c28541618936008203ac5cf00e9057e40e8a9a82bb4b440e8415b83c2093a092c1f107a5041e23c806c82070ebc8b240ff83c6275a07dc7d103b503de05d898b115903be31a877681db0f340cb8b2122d208ca072c0db01ca191a073c08901aa259c0358c7481cb214452740dd8f461efa035c06b130502666a18ee901da3ada009c0dd002602640728c7a81bb037407740e388ae0d9c1b288cc805f019401740ad815a0fdc1488aa6815b0fdc75682971ce5024e37c809304c1026604c866d002501be473888311ca220441a86bf009a1a44274828f0db60cbc03740a79eca405c24180a1098902663368102812b09f424f84991ae635e422e8c6481032da45b38169144d019617980fa80c3038c001c003121d01564668ca9035a018402a8061119a32a40d68e8680c3233465481ad071e0dd4761405586f239d2023c0d711de21a4458852b0bd624aa021c3490fc100360ae80ac80030aec13f80011462003201ad01f1f5a0b647b340339eae0b347ef402787762dc2006c001001a019401382af005600c61dd832a801b0aec3be8789000213bc4a984f900ca03fc01382af079a2c9c16d80ab014a00fc40191990c6a18fc3d58c8105721d2495289bd09660dac1de91ed05ce003c36283151a6e132457c840f0bd2188c0f18207012a0c941f2834080030aec27784f9079a00c416d80010efa1b2415c88028003009c07f806505760004021803509de13e40068b27099e011c57c82c71e3a3cac1bc8f46801b009c15d8001008600342778953079a1dfc1ea8ae3035a34a473f8e81006639f201ac035008600c4000800d05761d6407f8027079a172c00284c717e22ffc1a180e90d961b2461480a723c100d6018800d00ca026402180310002003415d84ef00ca03fc01383cd014a0f5491781ad1ce23a0469480351d09010e1578001004e00340d68e7280630aec01382af00621e24207804315b6039c03282bb00621df407f800d035a3a2457c4043857600c400684f9055e1df43c480f68063009c0008031001a06b4740403f85b6453a018c6d3001a009c157803f008605ec0184043880e)) (q (ReplayFast.packedGroup 6 0x31b400e848d23e220141dd802a80df026c03740dd82ae0db432287e906b101ce3a9807281872b9c00d87a080e70ffc039408d8f824644203912d07fe32dc0aa84f3167d01ce02a8001054245fc02a806d0049015608980550226106403982690a7e044c21284230d3501ce046807326820f340898419066a340c85b842d0faa1f4438386890d460044207408d822601cc13d82ba80e7044c02ac0f500da023402a82b10cb201cc15f8b290aa218e42ae80c3060e0aea046c055051e108c5704055883a06f45938055051e037202ac1bd01ea01b410c828f03660a2c0468055018701b421282bb0216030a145c28f083203d40de828b1376429c681428b836603d4036855d0432109420c828a837b03d403692c503790a2e15d8d0322fe0a2a0dec0f500da4d541478419066a06f4681428f81ea01b42128419051e340c2ff81b1018503d619a83ff045a0aec25480f481a30f3405282ba80fb01f4068428f89520aea144cb27091611844c683690d3107661e681d884ff02a45898a7707c22c92099c5f70bfa04ca13ec1f905790246048847c84d7147452b802c84c30bec15d4043964e0ff4965804280c7018c738422f809e36fc1178dc084bb32e41c08e3b0492321a091c66111de23c446786e104b2048c260918515da02ec515425996ca28bc4f9869515e1095e5ca8b8d174213045c1425192f205d2127c721014907fe49f8449129901569a08b270f7601540ff404da6822c9c12e805526822c9c1d3804d0dd5091e1238391071e389a123c3dd1c91048e09189f0847308e45d040dd81ba091c71183771d85091e1bc83911c3507fe0ff8247052a136c69883791a85091e7608eeb06f23b3a11fd211197e0422001c00320c507fe75b89d11d55072e12882568087118402141ab845e3e6a07acb27084a107429f8ca901ea231a0c5c23f01d6326464983831945058e0e586eb006e041a041ccb3048e020a09fc3271f423fe416f8dec824720f44658b8c824315ac2b486551406481a063c65915c219040ce90c0814f1ebc91081a080fb031c0758d971a4e0e046ac405782aa171c09e8657196e187c03e86f1027e062c02b89d2812b28dc4078a3280df048c13940039b4a3efc0019052809b0e4414e4037873a2ca49aa83a903fe00dc037809505123e9424f8fa9198a08f402640959aba0b446c48d8518ce0136026826119f101be14a8094806f2ca4053824f0ebe0a3c6bd8db91b6a31c46b382c3006e01ba083c6eb164e041c12c824f0ecd041e3758107051209f409041078dce0e1426640cb820e12ea053cd8b201e335c06580a6824335fc6c683851a39041e271802d04d60de414a80be81bb3ae426b8e1c80ab107408340038dee000a012c025000208b40d5805502ca048435180dd21ce058c0ab869a82430484159802480ab048401281ad164e0b8c02a4121804a06cc0d5822d06d24a9408c87ab00020aec97090d50c8a055c1784035823e105c8f88804804b0bdc59382d5057632a4000822d01920a143a98025006a43543c2816504fe0d741b84035804a2c9c16a82bb195203243a9822d000218d43f58c8106160074139803302ca0bec26940338bce0682012cb2705aa0aec65480c90ea62be43eb822d050a0bdc00082f30c6a18fc3f58c810616005c00e8121241e09cc1e587ff006600d417d878f09a6137418a84fb0bce009217bcb2705aa0aec65482f70f6a08b414280c90ea62be417987eb1902103c00b801d07da483c1398f7b1f7e0e2416c878520c90bce15d8753045a000486a87850f061d0c0b29129247e06c4283809981321cda064c22d00020dac24686770d021eac3d4801d01920bca17bc5cf164e0b5415d8ca9069e00041e6843d045a0be45d38ae716d21f9c17b8a37032a0c5c31a863f0fd21fac640836b05ce003c3a98b81264e2be42a8847123ee104c308860c862f2da451b8195174e1f9c59382bb19520d3c21e831125c2435457c845b0e96104c5c988a90176115488d431186d61ea497742f7845a2c9c16a82bb1952000418582f685f308b459382d5057632a400d828305f20c2e3f48c8106d6005c3a98d372416230a17ccb2705aa006c141822d057632a400082f792762b041b5848d0d021ea400e82f384e6200c178c78502c90b5616a82e38d46439c8c88af505750b563518001045a0aec3e290e70f82464432b88030e9a44a40b240038d2e14e40018714858f2c9c157c2af19510ace59382af835a015214ec6e7017e093c368403380660b1c1608f9c8343068400d8ae6852f27dc17c89f4852327d400d89cc851f165c6d9827d1ae503866ac80e11bb90a361c7838d1a4e03846e2410183620402081c103219d0a2e2ff80c2818f031c6428cdf07323222143d0d702c90a162538b2684bb128412e829504ef09dc3e1425d84ba347a141c801103a296a13fc657225109ee1e684191a0602942fc824d0f8109e609e848e84ef09dc1c883771fd509de72483791c8509ae1d384bb0ba209f437984cc84bb09746cb83771b4909761c883851b1d096680e8e47070a3f9a11acb2926822c9c12782590d5209f43b38db51b7a105c01b83911b660e9c161935518e207fc6b3823500de04ac6dc41ff875607fa12cd341049e2ca45938d7b0dce346c1c283911ada0e9c20b9355025607fc1d58094849f2c9c13d8295049d) (ReplayFast.packedGroup 6 0xb4012804d0ab600b4012934100562c9c2ae80cb004a00d4104402d804a0aac089833507fe012c01282ab009e00b40f18188805b0094155812b0056071c016404fa68e0092025c02503f20aaa012c025164e0ffc3eb840700964d3c0c0805524c220141d4820e80970094025806b07fe0aec20382a7014e0bec39b8b27009e02343c2878f25220ea403181ad00f9018e012804b00d60ffc15d804f0f0a4a441d4878f011a0cb42038069054e029c17d873715f22c9c0c580631f2e0b64846404f804a0ffc196840700d20a9c053840f009e020c1208025080e103c1ff82a7014e0cb4034804f01061f0430f83cd00ae09348738072810734240d58f4480e70094025806b07fe0cb415d840700d2013c153840f05f61f5c59390d5100a1d2c1d4801f006208bc6fb83811bb501a60aa87d7026602f47f986350c8605fc0c281b6809f0094025806b07fe0cd415d8407054e029c20782fb065a2be401583cd00d208f4118804f196a49b406a87c103a6027a034c02507fe101c15380a7081e2c9c0348249198609043e0825d0cae179a034c025009601ac1ff82bb080e0a9c05382fb0e6e103c3eb83cd1dee306c6a28ca50f8201a40758057196e0c0c1b184f107e9013e11e8231009e0b5c653406b80960004015889280c700ac0318b268097044c0128033866a0ffa018c96701ca205c11581c4804b012c06482bb009600cc015800102ca08b40498025081e01ac0418073065600c423a929104be2012039c073058d01ae039806b2442012c0158001006605940128093045a074c14283cd01120bf406e8791010a0fcc8e984ec810b012c0398025045a0a140008b270ce619dc35a84c309be0dbc0428ca902a2023a06ec04b006601cc1168285005600040b28093004a01ac04482fd2442074c32c8b270e8e1e1c4ab92dd1922253c02884cb02a219dc1b78ca9011f05f437880a90511022632c822d00020f3431085af04aa255c3c884fb0e0a12e427a82b505b61822035c04b00e600040198025045a0a1432c83cd00d602242d7825512ae1e4438284b917ea140c16d855680d700ac025800100660594017840f004a024c04180dd011e01ac2d7879109f62b0490b406b881e1cdc03482ef00d5023e0258073004a00042079293164e339467484d521a61fcc07a8ba6806701cc59382af01f601cc025822d050a0aec00081450fae1d4c08080330fd23204952801702b2134c012840f137a023c94887910062020c0b782fc811f1f5c3ff846e8067012c15d822d01f6051408087530fae000401590d5100a1d2c01880d502ca1e143c3840f011e01cc39b840f164e134c18a803301c20a340b6d05f04623dea080c073164e06cc0804145862218d40a240fb80960094025822d057601cc0008b27023203ec6549097024e06b4054846c81f7065c00680fb03be06c40a28e2b1a6e121c3eb8a5c828b0f341b5848d0cee19ec34087ab05fe45f207dc00d079a075c0ea836b091a19dc33d868105fe4c3a07acb270096103c1f2822d00e6049c0d681d708d901ce02580c900e5020e04180f481930004015826102c901ce03980c9048214540c640c980e6012c0128001045a090415d87c10232171c30f8657049a179c18090e725de0ad41e4407380960094000802f00e60aec87487c1081e04641ad808901ba03d407d822280e703243578ae3009600bc01283cd028a0aec05290e90f8207ec207912315f217642ef82db02da088c07a835700e505b6243898701b9051602580250002046415d40c9809600bc012800101920aec874840f01ea037407d82230233042c8bf40fb865a32fc71540dd83ca037207accb301ea20bc65640f58492333a06ececd0422326a064c04b004a43a43e0840f0192486c19692108193022430e9249011f06b432e407380562c9c047814505ae1fe2025c07300562c9c4498e0f01ba012c8cc80c881bb00ac039824281930adc12381cb0722139a039c11300e600ac2f18b27066a02a2039c2bb164e1e042ad90d5081e02a4014406d878a22ec44d4055879a101c3e081870302171c4648657122647343d1816c80a3014450f4043909a0b1419c402b80aa08b415d8055000200ac2e382a10cae01b4039804301920a1c3f480dd035a0a9420340dd808600ac03980c90136195c14081b6808701cc02a82a1000201b4012879318da026c01586570b8e037402a82a1000201b401287931d2a00ac32b85c700e6055c07d817303b203d43578cb702321bfc2fd9297262e010a08cc055054201b40d68b2706be01cc02a8af9035a055c00082a100da00943c9802b0cae171c0b98e95164e34e41678dcd1b960dd46e340f580aa01b4163402b80aa01b459387c100560abc1ff80f500e6032404b80150f8200ac57c87d71c56030c0de81190762482c40441198232378c16682c91c261ffc70841bd8f82015403682a1164e0c8c0d68eb682330b4c16782cb1f1a1ffc7ce40f580e60154064809700562be43e08157054203d471580bd018604646248c0f059630ba08cc7c100aa01b400082a1164e231c11d828681eb032404b815700aa01b4593840102a24bbc25b82a8819331b417683fe80570154039806d00020a8408c806f01ba18d401580f5003a31b43c982ed019103d68f89313100900ae02a8073023201bc06e863500da000415080250f26))) (q (q (ReplayFast.packedGroup 6 0x9bc64b822d004a00b4942879b0f261d2c006916b001d0036006848d219203e4987400f804a00d40018009001e00b4942879b23c600641e68c97007a065c13787930e8e08a457c822d00562c9c013840f0152011468b87dd0035006632b9193013a04f486e80188037069c95084be801f000c01a8009192e065c137822d004a00b432c8543167a01dc0208369001e1f04076886100364a14028874f03b1006e0018009192e009c03b801b0e6d009e0018009192e0ffa00dc02d164e004e05481fc801f002403b873700062cf432c8c97005a0d6c09e84010ef600640fe4009806a000c00d80090cae003c4dc835b002600c40738003004a00ac1e681190e9a1a9c01383f28063002432b8035001e26e4001802d079a15a406390db01820482009c657045a0f3409e805724c20c04977400f801200d41168025005a003c2568cb700261e6c3c98307023215ec39a874b006212f449a90dc8063006c0188435008500c600d91f70c96096412b84c10209004e01a8003004a4a1401380370bf2200c3c183fb00261cda007c0090cae000c012800f0d4e009c22c80310dd900de00480250cae00c488b8003004e1164353801b23ee0f348d1866503f6200c17f8783026a1592018c0250c3a3f32007c003005a1e6c3c981190e96003c39b88f70062337450784ff1b9d003e01a802d0f261d2c39a8307003600240018759004a036c96c9117001e3b9435890e701a200dc771404385ba0a445198b7d0b862d9a01bc02d00563a7c75880430582373c748895b033647fa007c025222e006c12b87f31dc5002601a801b000608b4012802d0f82030c00486730d661a9c207830702320ca439b92d9053247dc0078037047e421c11b8f90806f47dc43f89d5135612bc082400f829e4072004c035003621fc06187c1000600940fb802b079a2c9c21e8009250a003c3c181dd004e0fcc01b845921aa47dc28281930ef61904577839a804f00941009260801f00b41fd8098801300d406887c1045a00b401283cd0f2604641ea848b0752009c20783730419000e01280090d4e0f34068800303c6077c39b80a70036004c055803705721ff43638171001d00de0129285100643541ff804a80270094942802d0f061d343a580d50025003e01286a7250a00b41e682b921ce496c3648037001e09fc2108b62809717e4050403799d23fec0748da4800700d401280090d4e03440d6822d005a2c9c0018af9065a1d3424483fd0ef61e5c00d806910fe2b9c14b87c124a1000e01280090d4e034494281b1035a00b41e682bf00060c0402590e721d207ec40182ff0f0600dc39b81e111c20432025c1b1035a000c01289370bd1006e00d8282808b00b401580399ef63fec1608fbe806f009401680db075a004a001c2bf004a002435380d1250a06b4016802b164e1f0400180db03ca0eb4715801307fa1dec3c1813f10fe2b9c928829680071f0401280090d4e0344016873703c2030c00180fd0f2e1d2c06c4003804a4a1401a8759005a00ac086914700e2101c0178002801306b401a822d005a0094593879b0f2615ec39a830702321d2c00485cf0f820114282803900961cdc96c85b303c244541b1803701860c34257810f0521012e0d680db0096079201cc02d004a0f3407e80a5040a00e4207830f080e24e2025c7c1045a00b40158b271c5610043bd804b009a09dc7d08b710f65013605c832701be08745c9404b8f8200b46f68e05064e2b9a022c02d03c6077c39b88f70062029c6f98325081d00260168793006a1d2c3a38119060e1cd43cd81b1035206b41168025009621fc2e3830100d6191403980090bca0ad40224009806a00b43cd87930e6a0c1c08c874b009608b400481ad03621d1c43f806b15820204180857b052e01540f24009804a06b40d8802d0f3600d43c98735060e04643a5804b10fe06a42e3874700d619140398301100a0164116875900562c9c03182970ef6345c03481e1158a03f40e68045081a013402785b7025a04a425186910a5212d4462883f00fa02e405889430166002203ecd111c0643dc6f240458b8e01142ec853d0c1213c43e340738bd214f493a406b804a0f343f482b924ee4a6a034c063036206b4180802503ca4bbc2d987e924ee49d2031c1b1035a0c0401281df0bca488497786b321cd016601a802d0f361e4c39a830702321d2c025887f0362009408d840680ab4b642d9825723ee194c04a81950d2a10c2025c01b0506077c203801b0506078439b832703be08b40168b2700aa012c40e881717be282c5bb80b907ce118c6f680fd1fdd012e00d828303c21cdc19381df005a0094015843d00b21ac494680d1024a117c07e877b2126012c6f68fe11f4222d416b80b9237622740f38b5480b30c9c00d828303be06b401683d911d6281c5eb80f305dd015601687c106ba0f645f0404f805a00ac7dc8ff1058a37f2026c02d0056391471f8e5b1a42397c6e182c51055012e0168b2702ea09444f689e713b628041a880b91bd500de593883d04961924091801b08c900d6016802500564d0401a812b006e012c0d68163080100de01a8037004a2ca465b812b005a4d0401587bb02ee041c0b184fd046a068405f4037804a00d41e681df199600dc02081b300b2044a01bc025025600b49a0802b0dd6041c01b8500809700b401587ba806b) (ReplayFast.packedGroup 6 0x2c9c21f844d04162dd2012c009164e10fc226802480430024593843f089a0084012c33502be2dda010c2bb002e0024593844b080a06140bb81e303be1cdc01288c90cae14c401040258576005c0048b2708960f343e0802d014e16bc4a98025222a01f2016c283001210fc22682bb005a207419d81e917a229e45bb84a9162100b621f844d0eb22fac5e68be300ea003c17280b6802f00b4593802f002e00da017c0450665005e016800905762c9c21f844d0896031c1d4802f1d520df41bd837f1c3239cc75b820122d6014c04d8017005a0c1419a923e805f00b41d48009164e03b4203803b005e0904027403b85760024593844b05f600b421f844d0112005e0af801716ed00de19a809c805f01541d48e7b07263882016c0e7018e00b41ff8eaa805b00b449b800905762c9c21f844b0eb2039c17d82ad01120ffc6998ecf1d92216c74d402d805a2c9a00ac2bb07aa1e4a005c0ad164e005400d803d001600ec05f809d013e0284132811f0c62195c0a1817d23e2054a00dc00b01ca101a00cc4ef0031002e00d84070015006e005809b008a00f409b813b02fe006c00a8305061211ec02e880b0bfe1bc41ff401b813600f409b813b002a11ec02e802f006e067400d8103076a034a01bc0a30d0648fa00bc0d90141002e04d8015001600f400b8427012100be06881db00f9005e08a80828017002c24a809b164e005c02d827f03d6019200bc09b002a025c00580bf007a0b84017401581320374028400b801602fc024849503d9002e0fe8737013600f400580170d0a00dc0628015010a0264037804c802b07f439b809b018a016c00a800b092a02fc01e930d0322022c5738f7b1ff60e2482682c914d500de24a809b00b60f0c01b873704fe07f201bc09b00b60f0c0698017001602fc24b803708c23b1c1108e8e813704245078736809703ac7fd40138a860036009800d00120674049401380260034321804b0d561c7416d85a08097004c085800d0c8618f431b84b10f0e201c103804b0d660fca009cb2900fa02fc594800d0d561c7402886430c7a18dc136809b0e9a004a049c18f03fd003659480930b66151400640939652024c058810b01ae1e04055811681af012c29f88a0816301f40748116812700243f680cc800b171c00291148123027c593408983f20a7a039cecb2096007c6ff406385de018c5c0880f1705018e1778b7c80a713e4048403780a60ff4015c02b00e600dc5108b4702d22d2201bc0730056018c58b8037089a0022031c0730056205c01bc1e916bd00ae015805300c627ac4ee816b006d018e01580890cae018c1f880370c4a027422585088057022432b8b1300560274070850881130224039805300c6024c06b80db016219441f88147006e00f409387f508ed036e4248b5681af09145af40b1902e279a049c203144901ce00480530ef601cc044cb4b168e203c5a4407383c20aec0638eab108e033417d405381ae04f409d81e300c61f041ff8b27034e02a406d8da500a624dc39990530112418c29c8b4480a702a41ff8f2d012602c40298073124a23cc195867f02d9036e96292ec81af078c01e4067842e2d1a031ca890c1e2a1202fc1bf01b6017c58580b5179a2dd450482bb027215540bb8543027a03543e092d51c09017e0338b0b016a017a007c00f089a10fc5ba881b033a018a007c529089a10fc06b83e901de2ee40078a091036127454081470be602d458540ef889a207406bcbeb14162eec32583e7083d018e0318be317d62ee403a80ed1502057c3068b0b16be236405a80d72239032e0df816903ca2eec03180ef17c902de06d8bd9093a2a0405b80d51be5010e0938043089a00f406581e301e6273c5048169141503ce09380cb007a04bc5f18a5502d22f92021c44b0cae14c4226843f16ee112c32b8531089a10fc0218197145200f40b48b74808b18d4321804481df0c341cb85d4810f2fac03c8a5e80030004043409180020242076c001044903ae00081f281d300040a440e780020582072c0011425038e00080e281c3000410f40df800206ba06ec001044d036600080ee81a700041d140ad800202b2068c00104e9032e0008f0c8193000429d40c78002114a061c00108fd014e00080528183000421940bf8002073a05ec00102b502ce0008182816300041b340a780020e1a051c0010ad90286000919a813f0004334409d80020d8204cc00102b9024e00088cc811f000423e408d800216fa044c00125d5021600090b8810700042a0407d80020af203bc00123a101ce000826280e30004296406b800248ea034c00102f5018e00092d680b3000492a4055800245ea024c0010091014600081d0809f00048ad404d8002028a025c00101a5011600081b8808700040dd403d800206d201bc0011d8900d60008438806334b46e6402d80020ffc151402b80020a8a013c0010c9d009600087da80431fa4511401b800206d40dc86310f95006600081ef0f2e1e4c17385b68027105413840078002001a007c92917710036000827c8013000401040038d8a0ae2000c2bb004a000c9a2800080070094016802b079a000c0048197001a1e4c35381dd040206da006c0030012065c1378c97001e1a1448f802d001a04443c180271272103a007c0030012003464b802d164e1cdc0138012801b00d40018009032e)) (q (ReplayFast.packedGroup 6 0x2be405c8335169211cc2e285d70382011c1ae87350042171c32b914f0632070c06040098576000400b87370046000c0038817000a2e4c2c580090fee00340058335113610ec3c087870ef6415a005c03b000d001615d874b000e001444d803a800b008c15d8001002e1cdc2078007102e000c0858af9009a002c13f80048017001c19a803a800b00145a440078006003c5d3400583e21f244104003801a000c00288c31a6e0c3c71540058046207400682bb0002042c0018005002e1cdc4078b950b16002c14b8af901720f3418d8b4b00f6052c00380210cb2004403185af00e6117c052824f0ce619dc17540118c3224f431640078046207415d80010006001400b8737101e2e542c5800b000e0a5a005c81d03be09e41ae803d024e44cc47d40058046203c40e800305761d2c69b8b4b000200140ef82970016008443d801f04a5002e15d8001002e1cdc011800787be103a002c2bb0e96000c44d800d013a2c9a001c0230c2a207440782bb0002042c57c80170e6e003410a804d016a000c3a580130042286c53c814116d5000e00b8737021603545ca80310b161e3c6e840018006000415d84a90091000e00082bb0e9a12a4004875109121e7449d80cf06261f4431f87eb07d6033400c82ba8003002c0078003009a00040118007002209fc002832b081e2be40068009057605a410a8b490fea0d341c484270a2e448a008c003001e0042002c00f00060014008c335000f00340048b2700360272002c40f001e000c0268af9001a09fc002848b00761f3c1a68b4a800b0f340078003009a000401182bb0fda067418c803504ce0994002803f00661d2c293869a800b003c13f8b27081e000c00680090ce6088c00283890fea085400540058d621a8c00880688007003c57c82bb0006001400380150cee19ec34386810fd21f4443082ff1006003484b8197164e00ec3e08b6b174e2d2c5ca80bd12b60d441eb8a1d0e6d00560068007212e0aec0008005001e2be420780150e6e0c94593827f009607ec88080b2802b07840054007857600340cb8005000e121c001800f15f22c9c01d8b71091a0da4965836b174e2d2c00e80e324ea1a041eb827315ce00e2003c1f5014a19cc33b90c300fe32fc461400591360f140468d0508ce1d2c98791f08007000415d80df0a86000c240808d006e3412001c0010576254c03e819700ee010404780bf0cb2009c0ab80710aa2095409280a50996178400285db06d207342158003002900060048001000e0332000c0090086003c57c8023057600ac0008021004a0bd4066804d0176008c19a802d023a2d22012c029004900ae0048043005600ba021c0c3012500be007804d00461cdc57c8321016a002406a8dc902d2086c0cc8b93066a008402385c5169100ae007804d00461cdc57c8321016a0aec3a582e500c6184c14980210027004c28d85a51586137200cc0710031008e011800f00762e82011c02b0046010c00382bb0fda068c0358481014a13bc19a806d005e103c00680090fee019c7c58f7909220f845cf402f881e0aec2548af9066a084c03382328057103c15d84a915f20cd4021806708e600ac39b80b50b8a00bc43487c9111e0ba48a7402f8b8a219c44291d51262039c5cf402b80860cd400682bb002e00ac022802f017e00a2017c02f171d011615d84a915f202ec2078335001a084c4f08867110a47545cf80c701ce37b490a8f5a8087003c5d04037833e47c2019c7ed006a0f54133803e801b00cc00683ff054e101a006c00f001a2d9c01b8b6a801b003c00683cf0086079414b804d0576011401e812700762e84412886308be116c8a88b4a8087003c021804d812a28e2021c00f001a1cdc00482bb079a2c9c01d804300362e9c3a987d700ae01148998af910061f0405a874b01aa3752024c75300872c9c007803b174e28e45a588a316d500ee0078b270012111c5b38037901e2da200dc081088e0852006c00f05760ffc0048017066a1e7c0068b270036203c2238b6880372e9c11c801a801b0ffc0048335001900be4088bd6800316cc000402d88ce0aec00b80bf00520bd42548af9033a203c30a8239169628e402c87cd029a11cc05d8021005a018c07f89f9008e22b2016c4d1039100a600b81310e9646842d682e504b603c43cb4025802e1d2c8d088fd0b5a1e5c35081a4804347dc0108bcd10222f2a010c81d13f500365d08b67088e2c9a000c01700020034028807d01922b0c2a3401782160bec593802101520ffc00b812b04d5008619a80af0011005e59380a907fe0024014829a801b00340644001800216cc15d4001926e00042a685130955003e01682bb00122c9c225800f05f61cdc0858017089a03b4073840f15f200941ff802f103a2d8410980210506021c410834b17a100be57c80ed01ce2fac5af82330f9a00844108282804301b42408f72801f00b401280c701da039c0108fef002e002415d8b27089a0f34254848115f20a0c0178beb16be003c1728bd9017627846f688671312217c0f1804302ce2822007c00905762c9c22683cd002e00b42548af9018e03b407380211fde1204141802f17d610fc225875900c6003c5e6805f12a636040308ff6801f018c226844b001e1cdc0f18131141203dc5ec402f833a1134225881d00f22f440bc8bdf05ca04c4065402d8012) (ReplayFast.packedGroup 0 0x1c01d8023000e205c004804d0576000400b8737000600145c9858b0216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27953 : (runProg 6 (evenMask 217) (s27953,get4 s27953 0) p27953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h90 h96 h112 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3255 127),Z7655,(R u1 Z3 1)⟩,⟨Z907,(R Z5037 u112 112),Z907,Z907⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R Z6050 u70 70),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2234 107),Z7132,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3505,Z7789,(R Z188 u84 84)⟩,⟨Z1101,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1101,Z1101⟩,⟨(R u127 Z1614 127),Z6742,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2515 113),(R Z7302 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z396,Z3793,Z396,Z396⟩,⟨Z1186,(R Z5569 u124 124),Z1186,Z1186⟩,⟨Z1877,Z6870,Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z608,Z4805,Z608,Z608⟩,⟨Z1315,(R (R Z5758 u96 96) u124 124),Z1315,Z1315⟩,⟨Z2052,(R Z6972 u70 70),Z2052,Z2052⟩,⟨Z2870,Z7533,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7688,(R u65 Z30 65)⟩,⟨(R Z983 u84 84),(R Z5248 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1499,Z6306,Z1499,Z1499⟩,⟨(R u107 Z2277 107),(R Z7180 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z263,Z3578,Z263,Z263⟩,⟨Z1123,(R (R Z5387 u84 84) u124 124),Z1123,Z1123⟩,⟨(R Z1646 u16 16),(R Z6774 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2549 113),(R Z7327 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3845,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1204,(R (R Z5611 u90 90) u96 96),Z1204,Z1204⟩,⟨(R u109 Z1930 109),(R Z6907 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2772,Z7444,Z2772,Z2772⟩⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1365,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1365,Z1365⟩,⟨Z2075,(R Z6997 u70 70),Z2075,Z2075⟩,⟨(R u49 Z2902 49),Z7568,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z7735,(R u65 Z69 65)⟩,⟨Z1001,(R Z5283 u126 126),Z1001,Z1001⟩,⟨Z1521,Z6434,Z1521,Z1521⟩,⟨(R u109 Z2326 109),Z7223,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z329,Z3635,Z329,Z329⟩,⟨Z1149,(R Z5429 u126 126),Z1149,Z1149⟩,⟨Z1775,Z6801,Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z7349 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4546 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1237,(R (R (R Z5650 u90 90) u124 124) u126 126),Z1237,Z1237⟩,⟨Z1975,(R (R Z6929 u16 16) u70 70),Z1975,Z1975⟩,⟨(R Z2813 u63 63),Z7477,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4894 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1403,(R Z5820 u124 124),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7039,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7597,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,Z7763,(R u65 Z130 65)⟩,⟨Z1068,(R (R Z5314 u84 84) u90 90),Z1068,Z1068⟩,⟨Z1573,(R (R Z6715 u16 16) u70 70),Z1573,Z1573⟩,⟨(R Z2457 u16 16),Z7255,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨Z1165,(R Z5513 u90 90),Z1165,Z1165⟩,⟨Z1837,Z6839,Z1837,Z1837⟩,⟨Z2654,(R Z7377 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z559,(R Z4746 u112 112),Z559,Z559⟩,⟨Z1292,(R (R Z5705 u124 124) u126 126),Z1292,Z1292⟩,⟨Z2020,(R Z6949 u70 70),Z2020,Z2020⟩,⟨Z2844,Z7506,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z805 78),(R Z4982 u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1422,(R (R Z5854 u112 112) u124 124),Z1422,Z1422⟩,⟨Z2201,Z7086,Z2201,Z2201⟩,⟨Z3067,Z7633,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7663,(R u1 Z18 1)⟩,⟨(R (R Z931 u84 84) u90 90),(R (R Z5049 u112 112) u126 126),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1466,(R Z6094 u70 70),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),Z7140,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R Z192 u84 84),Z3521,Z7828,(R Z192 u84 84)⟩,⟨Z1105,(R (R Z5361 u84 84) u126 126),Z1105,Z1105⟩,⟨(R u127 Z1618 127),Z6753,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2521 113),(R Z7307 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3800,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1190,(R (R Z5578 u112 112) u124 124),Z1190,Z1190⟩,⟨Z1883,Z6876,Z1883,Z1883⟩,⟨(R u113 Z2725 113),Z7424,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z612,(R Z4830 u90 90),Z612,Z612⟩,⟨Z1319,(R (R Z5763 u96 96) u112 112),Z1319,Z1319⟩,⟨Z2057,(R Z6977 u70 70),Z2057,Z2057⟩,⟨Z2878,Z7537,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7695,(R u1 Z36 1)⟩,⟨Z988,(R Z5266 u126 126),Z988,Z988⟩,⟨Z1506,Z6338,Z1506,Z1506⟩,⟨(R u45 Z2305 45),Z7191,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3595,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1130,(R (R Z5395 u84 84) u126 126),Z1130,Z1130⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6781,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7332 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z462,Z3861,Z462,Z462⟩,⟨Z1212,(R Z5617 u90 90),Z1212,Z1212⟩,⟨Z1943,(R (R Z6917 u16 16) u70 70),Z1943,Z1943⟩,⟨(R Z2781 u126 126),Z7449,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z700 78),Z4872,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1387,Z5789,Z1387,Z1387⟩,⟨Z2081,(R Z7002 u70 70),Z2081,Z2081⟩,⟨(R u113 Z2934 113),Z7573,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3394,Z7739,Z88⟩,⟨Z1005,(R Z5290 u126 126),Z1005,Z1005⟩,⟨Z1528,Z6486,Z1528,Z1528⟩,⟨(R u45 Z2330 45),Z7236,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z334,Z3653,Z334,Z334⟩,⟨Z1153,(R (R Z5440 u90 90) u124 124),Z1153,Z1153⟩,⟨Z1780,Z6809,Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R Z7355 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4578 u96 96) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1251 u96 96),(R (R Z5669 u96 96) u124 124),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z1990,(R Z6934 u70 70),Z1990,Z1990⟩,⟨Z2819,Z7489,Z2819,Z2819⟩⟩,⟨⟨Z750,(R Z4899 u126 126),Z750,Z750⟩,⟨Z1410,(R Z5828 u112 112),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7056 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7601,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z160,Z3464,Z7771,Z160⟩,⟨Z1082,(R (R Z5327 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1578,(R Z6721 u70 70),Z1578,Z1578⟩,⟨(R u49 Z2494 49),Z7276,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z365,Z3739,Z365,Z365⟩,⟨Z1173,(R Z5530 u126 126),Z1173,Z1173⟩,⟨Z1853,Z6846,Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7386 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4775,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1301 u90 90),(R (R Z5714 u96 96) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2029,(R Z6957 u70 70),Z2029,Z2029⟩,⟨(R u64 Z2848 64),Z7512,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4999 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1426,(R (R Z5864 u112 112) u126 126),Z1426,Z1426⟩,⟨Z2206,Z7102,Z2206,Z2206⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7640,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3277 64),Z7671,(R u65 Z22 65)⟩,⟨Z936,Z5224,Z936,Z936⟩,⟨Z1477,Z6182,Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z7150,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3545,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1109,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1109,Z1109⟩,⟨(R u64 Z1629 64),Z6762,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2525 49),(R Z7313 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3817,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1194,(R (R Z5584 u124 124) u126 126),Z1194,Z1194⟩,⟨Z1887,(R Z6891 u70 70),Z1887,Z1887⟩,⟨Z2750,Z7430,Z2750,Z2750⟩⟩,⟨⟨Z616,(R Z4859 u96 96),Z616,Z616⟩,⟨Z1323,(R Z5770 u96 96),Z1323,Z1323⟩,⟨Z2062,(R Z6987 u70 70),Z2062,Z2062⟩,⟨(R Z2887 u128 128),Z7550,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,Z7712,(R u1 Z41 1)⟩,⟨Z993,(R Z5271 u96 96),Z993,Z993⟩,⟨Z1513,Z6402,Z1513,Z1513⟩,⟨(R u109 Z2314 109),Z7195,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z303,Z3606,Z303,Z303⟩,⟨Z1139,(R (R (R Z5409 u84 84) u112 112) u124 124),Z1139,Z1139⟩,⟨Z1754,Z6787,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7336 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3874,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1218,(R (R Z5629 u90 90) u124 124),Z1218,Z1218⟩,⟨Z1955,(R (R Z6921 u16 16) u70 70),Z1955,Z1955⟩,⟨(R Z2785 u126 126),Z7454,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4878 u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1391,(R Z5794 u126 126),Z1391,Z1391⟩,⟨Z2088,(R Z7006 u70 70),Z2088,Z2088⟩,⟨Z2958,Z7583,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3401,Z7750,(R u65 Z115 65)⟩,⟨Z1009,(R Z5298 u112 112),Z1009,Z1009⟩,⟨Z1537,Z6518,Z1537,Z1537⟩,⟨(R u45 Z2335 45),Z7242,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z347,Z3683,Z347,Z347⟩,⟨Z1157,(R (R Z5470 u96 96) u124 124),Z1157,Z1157⟩,⟨(R u43 Z1789 43),Z6820,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z7360 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4698 u112 112) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1255,(R Z5684 u124 124),Z1255,Z1255⟩,⟨(R Z1994 u70 70),(R Z6939 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u127 Z2828 127),Z7495,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z764,(R (R Z4939 u84 84) u90 90),Z764,Z764⟩,⟨Z1414,(R (R Z5835 u124 124) u126 126),Z1414,Z1414⟩,⟨Z2175,(R Z7062 u16 16),Z2175,Z2175⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7613,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3489,Z7777,Z165⟩,⟨Z1093,(R (R Z5337 u84 84) u124 124),Z1093,Z1093⟩,⟨Z1586,(R Z6727 u70 70),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R Z7294 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1178,(R Z5544 u96 96),Z1178,Z1178⟩,⟨Z1864,Z6851,Z1864,Z1864⟩,⟨(R (R Z2680 u84 84) u124 124),Z7402,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z597,(R Z4781 u124 124),Z597,Z597⟩,⟨Z1306,(R Z5740 u124 124),Z1306,Z1306⟩,⟨(R Z2043 u111 111),(R Z6962 u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2852,Z7522,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5013 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1430,Z5970,Z1430,Z1430⟩,⟨(R u43 Z2223 43),Z7112,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3151 109),Z7645,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3281 64),Z7679,(R u65 Z26 65)⟩,⟨Z959,(R Z5241 u90 90),Z959,Z959⟩,⟨Z1494,(R Z6254 u16 16),Z1494,Z1494⟩,⟨(R u43 Z2251 43),(R Z7176 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3557,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1113,(R Z5382 u84 84),Z1113,Z1113⟩,⟨Z1636,(R Z6768 u16 16),Z1636,Z1636⟩,⟨(R u49 Z2529 49),(R Z7321 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1200,(R (R Z5595 u90 90) u124 124),Z1200,Z1200⟩,⟨(R u45 Z1892 45),(R Z6902 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,Z7436,Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4863 u96 96) u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1327,(R (R Z5776 u96 96) u124 124),Z1327,Z1327⟩,⟨Z2066,(R Z6992 u70 70),Z2066,Z2066⟩,⟨(R Z2891 u128 128),Z7558,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,Z7724,(R u1 Z45 1)⟩,⟨Z997,(R (R Z5275 u96 96) u126 126),Z997,Z997⟩,⟨Z1517,Z6418,Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z7206,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3618,Z310,Z310⟩,⟨(R Z1145 u70 70),(R (R (R Z5415 u84 84) u124 124) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1769,Z6795,Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R Z7343 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z492 78),Z4338,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1225,(R (R Z5641 u90 90) u126 126),Z1225,Z1225⟩,⟨Z1962,(R (R Z6925 u16 16) u70 70),Z1962,Z1962⟩,⟨(R Z2809 u63 63),Z7458,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4887 u126 126),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1395,(R (R Z5809 u112 112) u126 126),Z1395,Z1395⟩,⟨(R Z2099 u112 112),(R Z7027 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2971,Z7590,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,Z7757,(R u65 Z125 65)⟩,⟨Z1063,(R (R Z5304 u112 112) u124 124),Z1063,Z1063⟩,⟨(R Z1545 u14 14),Z6646,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7249,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z352,Z3707,Z352,Z352⟩,⟨Z1161,Z5484,Z1161,Z1161⟩,⟨(R u107 Z1819 107),Z6830,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,(R Z7366 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4722 u124 124) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1275,(R Z5695 u124 124),Z1275,Z1275⟩,⟨Z2002,(R Z6944 u70 70),Z2002,Z2002⟩,⟨Z2840,Z7501,Z2840,Z2840⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4949 u84 84) u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1418,(R (R Z5845 u112 112) u126 126),Z1418,Z1418⟩,⟨Z2195,Z7073,Z2195,Z2195⟩,⟨(R u107 Z3045 107),Z7624,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z174,Z3496,Z7784,Z174⟩,⟨Z1097,(R (R Z5344 u84 84) u90 90),Z1097,Z1097⟩,⟨(R Z1598 u63 63),Z6734,(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u113 Z2511 113),(R Z7298 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,⟨Z1182,(R (R Z5549 u96 96) u126 126),Z1182,Z1182⟩,⟨Z1873,Z6857,Z1873,Z1873⟩,⟨(R u49 Z2694 49),Z7411,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z604,(R Z4792 u84 84),Z604,Z604⟩,⟨Z1311,(R Z5753 u96 96),Z1311,Z1311⟩,⟨(R Z2048 u111 111),(R Z6966 u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z2858 64),Z7527,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z894,(R (R Z5019 u96 96) u126 126),Z894,Z894⟩,⟨Z1434,Z6007,Z1434,Z1434⟩,⟨(R u107 Z2229 107),Z7125,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3176,Z7649,Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7656,(R u1 Z4 1)⟩,⟨Z908,(R Z5042 u112 112),Z908,Z908⟩,⟨(R (R (R Z1463 u84 84) u90 90) u124 124),(R Z6054 u70 70),(R (R (R Z1463 u84 84) u90 90) u124 124),(R (R (R Z1463 u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z7133,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z189,Z3506,Z7791,Z189⟩,⟨Z1102,(R (R Z5353 u84 84) u96 96),Z1102,Z1102⟩,⟨Z1615,Z6743,Z1615,Z1615⟩,⟨(R u113 Z2516 113),(R Z7303 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z397,Z3794,Z397,Z397⟩,⟨Z1187,(R Z5570 u126 126),Z1187,Z1187⟩,⟨Z1878,Z6871,Z1878,Z1878⟩,⟨(R u113 Z2718 113),Z7419,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z609,(R Z4816 u96 96),Z609,Z609⟩,⟨Z1316,(R (R Z5759 u96 96) u126 126),Z1316,Z1316⟩,⟨Z2053,(R Z6973 u70 70),Z2053,Z2053⟩,⟨Z2872,Z7534,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,Z7689,(R u65 Z32 65)⟩,⟨(R Z984 u84 84),(R Z5253 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1500,Z6310,Z1500,Z1500⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7186 u16 16),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3582,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1125,(R Z5391 u84 84),Z1125,Z1125⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6777 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7328 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1206,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1206,Z1206⟩,⟨(R u109 Z1931 109),(R Z6910 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2773,Z7445,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z660 109),Z4869,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1371,(R (R Z5783 u96 96) u124 124),Z1371,Z1371⟩,⟨Z2076,(R Z6998 u70 70),Z2076,Z2076⟩,⟨(R u113 Z2921 113),Z7569,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,Z7736,(R u65 Z70 65)⟩,⟨Z1002,(R Z5287 u112 112),Z1002,Z1002⟩,⟨Z1523,Z6438,Z1523,Z1523⟩,⟨(R u109 Z2327 109),Z7227,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z331,Z3639,Z331,Z331⟩,⟨Z1150,(R Z5431 u90 90),Z1150,Z1150⟩,⟨Z1776,Z6804,Z1776,Z1776⟩,⟨(R u113 Z2602 113),(R Z7351 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4561 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1243,(R Z5653 u96 96),Z1243,Z1243⟩,⟨Z1980,(R (R Z6930 u16 16) u70 70),Z1980,Z1980⟩,⟨(R u127 Z2815 127),Z7479,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4895 u112 112) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1407,(R Z5823 u112 112),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7043,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7598,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7764,Z141⟩,⟨Z1070,(R (R Z5317 u84 84) u96 96),Z1070,Z1070⟩,⟨Z1574,(R Z6717 u70 70),Z1574,Z1574⟩,⟨(R u49 Z2490 49),Z7260,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3721,Z359,Z359⟩,⟨Z1166,(R (R Z5519 u90 90) u126 126),Z1166,Z1166⟩,⟨Z1844,Z6842,Z1844,Z1844⟩,⟨Z2660,(R Z7379 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z565,Z4747,Z565,Z565⟩,⟨Z1293,(R Z5709 u96 96),Z1293,Z1293⟩,⟨Z2021,(R Z6950 u70 70),Z2021,Z2021⟩,⟨(R u64 Z2845 64),Z7507,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4988 u90 90) u124 124),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1423,(R (R Z5855 u112 112) u126 126),Z1423,Z1423⟩,⟨Z2202,Z7093,Z2202,Z2202⟩,⟨(R u64 Z3070 64),Z7634,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3263 u111 111) 127),Z7665,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R (R Z5054 u124 124) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1467,Z6118,Z1467,Z1467⟩,⟨(R u43 Z2243 43),Z7141,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3524,Z7835,(R Z193 u84 84)⟩,⟨Z1106,(R (R Z5373 u84 84) u96 96),Z1106,Z1106⟩,⟨(R Z1619 u96 96),Z6754,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2522,(R Z7310 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z401 u70 70),Z3810,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1191,(R (R Z5579 u112 112) u126 126),Z1191,Z1191⟩,⟨Z1884,(R (R Z6885 u16 16) u70 70),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z7425,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z613,(R Z4834 u90 90),Z613,Z613⟩,⟨Z1320,(R (R Z5765 u96 96) u124 124),Z1320,Z1320⟩,⟨Z2058,(R Z6978 u70 70),Z2058,Z2058⟩,⟨Z2879,Z7542,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,Z7700,(R u1 Z38 1)⟩,⟨Z990,(R Z5268 u96 96),Z990,Z990⟩,⟨Z1507,Z6342,Z1507,Z1507⟩,⟨(R u45 Z2308 45),Z7192,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3596,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1132,(R (R Z5398 u84 84) u112 112),Z1132,Z1132⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6782,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7333 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,⟨Z1213,(R Z5619 u90 90),Z1213,Z1213⟩,⟨Z1949,(R (R Z6918 u16 16) u70 70),Z1949,Z1949⟩,⟨(R Z2782 u126 126),Z7450,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4873 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1388,Z5790,Z1388,Z1388⟩,⟨Z2082,(R Z7003 u70 70),Z2082,Z2082⟩,⟨(R u113 Z2937 113),Z7574,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,Z7742,(R u1 Z89 1)⟩,⟨Z1006,(R Z5293 u112 112),Z1006,Z1006⟩,⟨Z1530,Z6494,Z1530,Z1530⟩,⟨(R u45 Z2331 45),Z7238,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z335,Z3654,Z335,Z335⟩,⟨Z1154,(R (R Z5441 u90 90) u126 126),Z1154,Z1154⟩,⟨Z1781,Z6812,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z7356 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4580 u96 96) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1252 u84 84) u96 96),(R (R Z5670 u96 96) u126 126),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R Z1991 u70 70),(R Z6935 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u127 Z2821 127),Z7490,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z752,(R (R Z4901 u124 124) u126 126),Z752,Z752⟩,⟨Z1411,(R (R Z5829 u112 112) u124 124),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7057 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3002 43),Z7602,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z161,Z3465,Z7772,Z161⟩,⟨Z1089,(R (R Z5330 u84 84) u96 96),Z1089,Z1089⟩,⟨Z1580,(R Z6722 u70 70),Z1580,Z1580⟩,⟨(R u49 Z2495 49),Z7281,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z366,Z3741,Z366,Z366⟩,⟨Z1175,(R Z5532 u96 96),Z1175,Z1175⟩,⟨Z1856,Z6848,Z1856,Z1856⟩,⟨(R Z2677 u84 84),(R Z7393 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z592,Z4776,Z592,Z592⟩,⟨(R Z1302 u90 90),(R (R Z5715 u96 96) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2032,(R Z6959 u70 70),Z2032,Z2032⟩,⟨(R u64 Z2849 64),Z7513,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5000 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1427,(R (R (R Z5866 u112 112) u124 124) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2212 43),Z7107,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7641,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3278 64),Z7673,(R u65 Z23 65)⟩,⟨Z941,(R Z5225 u96 96),Z941,Z941⟩,⟨Z1489,Z6206,Z1489,Z1489⟩,⟨(R u43 Z2247 43),Z7170,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3546,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1110,(R (R Z5378 u84 84) u96 96),Z1110,Z1110⟩,⟨Z1630,(R Z6764 u16 16),Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R Z7315 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,⟨Z1196,(R (R Z5588 u90 90) u96 96),Z1196,Z1196⟩,⟨Z1888,(R Z6892 u70 70),Z1888,Z1888⟩,⟨Z2756,Z7432,Z2756,Z2756⟩⟩,⟨⟨Z617,(R Z4860 u96 96),Z617,Z617⟩,⟨Z1324,(R (R Z5771 u96 96) u124 124),Z1324,Z1324⟩,⟨Z2063,(R Z6988 u70 70),Z2063,Z2063⟩,⟨(R Z2888 u128 128),Z7552,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7713,(R u1 Z42 1)⟩,⟨Z994,(R (R Z5272 u96 96) u112 112),Z994,Z994⟩,⟨Z1514,Z6406,Z1514,Z1514⟩,⟨(R u109 Z2315 109),Z7196,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z306,Z3613,Z306,Z306⟩,⟨(R Z1142 u70 70),(R (R (R Z5410 u84 84) u112 112) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1755,Z6788,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z7338 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3875,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1222,(R (R Z5630 u90 90) u126 126),Z1222,Z1222⟩,⟨Z1956,(R (R Z6922 u16 16) u70 70),Z1956,Z1956⟩,⟨(R Z2786 u126 126),Z7455,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z716 78),Z4879,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1392,(R Z5797 u112 112),Z1392,Z1392⟩,⟨Z2091,(R Z7012 u70 70),Z2091,Z2091⟩,⟨Z2959,Z7584,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,Z7752,(R u65 Z116 65)⟩,⟨Z1042,(R Z5300 u124 124),Z1042,Z1042⟩,⟨(R Z1540 u14 14),Z6526,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2337 45),Z7244,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z349,Z3684,Z349,Z349⟩,⟨Z1158,(R (R Z5471 u96 96) u126 126),Z1158,Z1158⟩,⟨Z1807,Z6823,Z1807,Z1807⟩,⟨Z2628,(R Z7362 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4700 u112 112) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1257,(R Z5685 u126 126),Z1257,Z1257⟩,⟨(R Z1995 u70 70),(R Z6940 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u127 Z2831 127),Z7496,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z767,(R Z4940 u84 84),Z767,Z767⟩,⟨Z1415,(R Z5838 u112 112),Z1415,Z1415⟩,⟨Z2176,(R Z7063 u16 16),Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7614,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z166,Z3491,Z7778,Z166⟩,⟨Z1094,(R (R Z5338 u84 84) u126 126),Z1094,Z1094⟩,⟨Z1589,Z6731,Z1589,Z1589⟩,⟨(R u113 Z2506 113),(R Z7295 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1179,(R (R Z5546 u96 96) u112 112),Z1179,Z1179⟩,⟨Z1866,Z6852,Z1866,Z1866⟩,⟨Z2681,Z7405,Z2681,Z2681⟩⟩,⟨⟨Z599,(R Z4782 u126 126),Z599,Z599⟩,⟨Z1308,(R (R Z5744 u112 112) u124 124),Z1308,Z1308⟩,⟨(R Z2044 u111 111),(R Z6963 u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2853,Z7523,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5014 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1431,Z5978,Z1431,Z1431⟩,⟨(R u43 Z2225 43),Z7116,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3169 64),Z7646,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3282 64),Z7680,(R u65 Z27 65)⟩,⟨Z960,(R (R Z5244 u90 90) u124 124),Z960,Z960⟩,⟨Z1496,Z6294,Z1496,Z1496⟩,⟨(R u43 Z2252 43),(R Z7177 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3570,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R Z5383 u84 84),Z1114,Z1114⟩,⟨(R u64 Z1638 64),(R Z6769 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2530 49),(R Z7322 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z429,Z3824,Z429,Z429⟩,⟨Z1201,(R (R Z5596 u90 90) u126 126),Z1201,Z1201⟩,⟨(R u109 Z1918 109),(R Z6904 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2760,Z7438,Z2760,Z2760⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4864 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1333,(R (R Z5777 u96 96) u126 126),Z1333,Z1333⟩,⟨Z2067,(R Z6993 u70 70),Z2067,Z2067⟩,⟨(R Z2892 u128 128),Z7559,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7725,(R u65 Z63 65)⟩,⟨Z998,(R Z5280 u112 112),Z998,Z998⟩,⟨Z1518,Z6422,Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z7210,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z320,Z3620,Z320,Z320⟩,⟨(R Z1146 u70 70),(R Z5418 u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1771,Z6796,Z1771,Z1771⟩,⟨(R u49 Z2577 49),(R Z7344 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4392,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1227,(R (R (R Z5644 u90 90) u112 112) u124 124),Z1227,Z1227⟩,⟨Z1964,(R (R Z6926 u16 16) u70 70),Z1964,Z1964⟩,⟨Z2810,Z7459,Z2810,Z2810⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4889 u112 112),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1397,(R (R Z5814 u124 124) u126 126),Z1397,Z1397⟩,⟨(R Z2100 u112 112),(R Z7029 u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2972,Z7592,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7759,(R u65 Z126 65)⟩,⟨Z1064,(R (R Z5305 u112 112) u126 126),Z1064,Z1064⟩,⟨(R u78 Z1553 78),Z6682,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7250,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨Z1162,(R (R Z5500 u112 112) u124 124),Z1162,Z1162⟩,⟨(R u107 Z1827 107),Z6833,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,(R Z7367 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4724 u124 124) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1276,(R Z5696 u126 126),Z1276,Z1276⟩,⟨Z2006,(R Z6946 u70 70),Z2006,Z2006⟩,⟨Z2841,Z7502,Z2841,Z2841⟩⟩,⟨⟨(R Z775 u111 111),(R Z4974 u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1419,(R Z5847 u124 124),Z1419,Z1419⟩,⟨Z2196,Z7077,Z2196,Z2196⟩,⟨(R u64 Z3053 64),Z7625,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨Z176,Z3498,Z7785,Z176⟩,⟨Z1098,(R (R Z5346 u84 84) u90 90),Z1098,Z1098⟩,⟨Z1610,Z6736,Z1610,Z1610⟩,⟨(R u113 Z2512 113),(R Z7299 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z387,Z3764,Z387,Z387⟩,⟨Z1183,(R Z5556 u124 124),Z1183,Z1183⟩,⟨Z1874,Z6863,Z1874,Z1874⟩,⟨(R u113 Z2708 113),Z7412,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z605,(R Z4793 u84 84),Z605,Z605⟩,⟨Z1312,(R Z5754 u96 96),Z1312,Z1312⟩,⟨Z2049,(R Z6967 u70 70),Z2049,Z2049⟩,⟨Z2859,Z7529,Z2859,Z2859⟩⟩,⟨⟨Z904,Z5023,Z904,Z904⟩,⟨Z1439,Z6010,Z1439,Z1439⟩,⟨(R u107 Z2230 107),Z7128,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3183,Z7650,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7657,(R u1 Z8 1)⟩,⟨Z928,(R Z5044 u124 124),Z928,Z928⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z6058 u70 70),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u107 Z2239 107),Z7135,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3517,Z7821,(R Z190 u84 84)⟩,⟨Z1103,(R (R Z5358 u84 84) u112 112),Z1103,Z1103⟩,⟨(R u127 Z1616 127),Z6749,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2517 113),(R Z7304 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z398,Z3795,Z398,Z398⟩,⟨Z1188,(R Z5574 u124 124),Z1188,Z1188⟩,⟨Z1879,Z6872,Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z7421,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z610,(R Z4824 u126 126),Z610,Z610⟩,⟨Z1317,(R Z5761 u96 96),Z1317,Z1317⟩,⟨Z2054,(R Z6975 u70 70),Z2054,Z2054⟩,⟨Z2873,Z7535,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7692,(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R Z5256 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1501,Z6314,Z1501,Z1501⟩,⟨(R u45 Z2299 45),Z7189,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3589,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1126,(R (R Z5392 u84 84) u112 112),Z1126,Z1126⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6779,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7329 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨Z1207,(R (R (R Z5614 u90 90) u96 96) u124 124),Z1207,Z1207⟩,⟨(R u109 Z1936 109),(R Z6913 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2776,Z7447,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z663 109),Z4870,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1383,(R (R Z5784 u96 96) u126 126),Z1383,Z1383⟩,⟨Z2078,(R Z6999 u70 70),Z2078,Z2078⟩,⟨(R u113 Z2924 113),Z7571,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3390,Z7737,(R u65 Z71 65)⟩,⟨Z1003,Z5288,Z1003,Z1003⟩,⟨Z1524,Z6442,Z1524,Z1524⟩,⟨(R (R u109 Z2328 109) u111 111),Z7228,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z332,Z3641,Z332,Z332⟩,⟨Z1151,(R (R Z5433 u90 90) u96 96),Z1151,Z1151⟩,⟨Z1778,Z6806,Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R Z7353 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,(R (R Z4570 u96 96) u112 112),Z512,Z512⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5664 u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1981,(R Z6932 u70 70),Z1981,Z1981⟩,⟨Z2816,Z7481,Z2816,Z2816⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4896 u112 112) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1408,(R Z5825 u124 124),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7051,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7599,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z158,Z3462,Z7766,Z158⟩,⟨Z1076,(R (R Z5322 u84 84) u112 112),Z1076,Z1076⟩,⟨Z1575,(R Z6718 u70 70),Z1575,Z1575⟩,⟨(R u49 Z2491 49),Z7263,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨Z1167,Z5521,Z1167,Z1167⟩,⟨Z1849,Z6843,Z1849,Z1849⟩,⟨Z2666,(R Z7381 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z579,(R Z4749 u126 126),Z579,Z579⟩,⟨Z1296,(R Z5710 u96 96),Z1296,Z1296⟩,⟨Z2022,(R Z6954 u70 70),Z2022,Z2022⟩,⟨Z2846,Z7508,Z2846,Z2846⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z4992 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1424,(R (R Z5860 u124 124) u126 126),Z1424,Z1424⟩,⟨Z2203,Z7097,Z2203,Z2203⟩,⟨Z3105,Z7638,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3275 64),Z7668,(R u65 Z20 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R Z5194 u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1468,Z6134,Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z7142,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z194,Z3525,Z7840,Z194⟩,⟨Z1107,(R (R Z5374 u84 84) u96 96),Z1107,Z1107⟩,⟨Z1626,Z6755,Z1626,Z1626⟩,⟨(R u49 Z2523 49),(R Z7311 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3813,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1192,(R Z5581 u124 124),Z1192,Z1192⟩,⟨Z1885,(R Z6889 u70 70),Z1885,Z1885⟩,⟨Z2731,Z7428,Z2731,Z2731⟩⟩,⟨⟨Z614,(R (R Z4835 u90 90) u124 124),Z614,Z614⟩,⟨Z1321,(R (R Z5766 u96 96) u126 126),Z1321,Z1321⟩,⟨Z2059,(R Z6980 u70 70),Z2059,Z2059⟩,⟨Z2882,Z7544,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,Z7703,(R u1 Z39 1)⟩,⟨Z991,(R Z5269 u96 96),Z991,Z991⟩,⟨Z1509,Z6350,Z1509,Z1509⟩,⟨(R u45 Z2310 45),Z7193,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3598,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1134,(R (R Z5405 u84 84) u124 124),Z1134,Z1134⟩,⟨Z1731,Z6783,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7334 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,⟨Z1215,(R (R Z5623 u90 90) u126 126),Z1215,Z1215⟩,⟨Z1950,(R (R Z6919 u16 16) u70 70),Z1950,Z1950⟩,⟨Z2783,Z7451,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z709 78),(R Z4874 u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1389,(R Z5791 u112 112),Z1389,Z1389⟩,⟨Z2085,(R Z7004 u70 70),Z2085,Z2085⟩,⟨Z2942,Z7576,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,Z7746,(R u1 Z91 1)⟩,⟨Z1007,Z5294,Z1007,Z1007⟩,⟨Z1532,Z6506,Z1532,Z1532⟩,⟨(R u45 Z2332 45),Z7239,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z336,Z3671,Z336,Z336⟩,⟨Z1155,(R Z5465 u96 96),Z1155,Z1155⟩,⟨Z1782,Z6814,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z7357 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4582 u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5675 u112 112),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R Z1992 u70 70),(R Z6936 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u127 Z2822 127),Z7491,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z756,(R Z4932 u112 112),Z756,Z756⟩,⟨Z1412,(R (R Z5830 u112 112) u126 126),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z7607,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z162,Z3467,Z7773,Z162⟩,⟨Z1090,(R Z5332 u84 84),Z1090,Z1090⟩,⟨Z1583,(R Z6725 u70 70),Z1583,Z1583⟩,⟨(R u49 Z2496 49),Z7288,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨Z1176,(R Z5542 u96 96),Z1176,Z1176⟩,⟨Z1858,Z6849,Z1858,Z1858⟩,⟨(R (R Z2678 u84 84) u124 124),Z7399,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z594,(R Z4779 u112 112),Z594,Z594⟩,⟨(R Z1304 u90 90),(R Z5729 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2035,(R Z6960 u70 70),Z2035,Z2035⟩,⟨Z2850,Z7517,Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5007 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1428,(R (R Z5869 u124 124) u126 126),Z1428,Z1428⟩,⟨(R u43 Z2213 43),Z7108,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7643,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3279 64),Z7675,(R u65 Z24 65)⟩,⟨Z957,(R Z5230 u112 112),Z957,Z957⟩,⟨Z1490,Z6218,Z1490,Z1490⟩,⟨(R u43 Z2248 43),(R Z7173 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3547,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1111,(R (R (R Z5379 u84 84) u96 96) u124 124),Z1111,Z1111⟩,⟨(R u64 Z1632 64),(R Z6766 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2527 49),(R Z7317 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,(R Z5592 u90 90),Z1197,Z1197⟩,⟨Z1889,(R Z6895 u70 70),Z1889,Z1889⟩,⟨Z2757,Z7434,Z2757,Z2757⟩⟩,⟨⟨(R u45 Z634 45),(R Z4861 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1325,(R (R Z5772 u96 96) u126 126),Z1325,Z1325⟩,⟨Z2064,(R Z6989 u70 70),Z2064,Z2064⟩,⟨Z2889,Z7554,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,Z7718,(R u1 Z43 1)⟩,⟨Z995,(R Z5273 u96 96),Z995,Z995⟩,⟨Z1515,Z6410,Z1515,Z1515⟩,⟨(R u109 Z2316 109),Z7200,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z308,Z3614,Z308,Z308⟩,⟨Z1143,(R (R Z5412 u84 84) u124 124),Z1143,Z1143⟩,⟨Z1756,Z6791,Z1756,Z1756⟩,⟨Z2574,(R Z7339 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R Z485 u14 14),Z3881,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1223,(R (R Z5638 u90 90) u112 112),Z1223,Z1223⟩,⟨Z1959,(R (R Z6923 u16 16) u70 70),Z1959,Z1959⟩,⟨Z2787,Z7456,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4884 u112 112),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1393,(R Z5804 u124 124),Z1393,Z1393⟩,⟨Z2094,(R Z7018 u70 70),Z2094,Z2094⟩,⟨Z2962,Z7586,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,Z7754,(R u65 Z117 65)⟩,⟨Z1044,(R Z5301 u126 126),Z1044,Z1044⟩,⟨Z1541,Z6562,Z1541,Z1541⟩,⟨(R u109 Z2360 109),Z7246,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z350,Z3688,Z350,Z350⟩,⟨Z1159,Z5473,Z1159,Z1159⟩,⟨(R u107 Z1815 107),Z6824,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z7364 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4702 u112 112) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1258,(R Z5688 u112 112),Z1258,Z1258⟩,⟨Z1996,(R Z6941 u70 70),Z1996,Z1996⟩,⟨(R u127 Z2833 127),Z7497,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z4942 u84 84) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1416,(R Z5843 u112 112),Z1416,Z1416⟩,⟨Z2177,(R Z7066 u16 16),Z2177,Z2177⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7618,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z167,Z3493,Z7782,Z167⟩,⟨Z1095,(R (R Z5341 u84 84) u90 90),Z1095,Z1095⟩,⟨(R Z1594 u63 63),(R Z6732 u16 16),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2507 113),(R Z7296 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z384,Z3761,Z384,Z384⟩,⟨Z1180,(R Z5547 u96 96),Z1180,Z1180⟩,⟨Z1867,Z6853,Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z7406,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z602,(R Z4785 u84 84),Z602,Z602⟩,⟨Z1309,(R (R Z5745 u112 112) u126 126),Z1309,Z1309⟩,⟨(R Z2046 u111 111),(R Z6964 u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u64 Z2855 64),Z7525,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5016 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1432,Z6005,Z1432,Z1432⟩,⟨(R u107 Z2226 107),Z7118,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3171 64),Z7647,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3283 64),Z7683,(R u65 Z28 65)⟩,⟨Z962,(R (R Z5245 u90 90) u126 126),Z962,Z962⟩,⟨Z1497,Z6298,Z1497,Z1497⟩,⟨(R u107 Z2270 107),(R Z7178 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1115,(R Z5384 u84 84),Z1115,Z1115⟩,⟨(R u64 Z1640 64),(R Z6770 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2531 49),(R Z7323 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1202,(R Z5600 u90 90),Z1202,Z1202⟩,⟨(R u109 Z1924 109),(R Z6905 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2763,Z7441,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4865 u96 96) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1360,(R (R Z5779 u96 96) u112 112),Z1360,Z1360⟩,⟨Z2069,(R Z6994 u70 70),Z2069,Z2069⟩,⟨Z2893,Z7564,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7728,(R u65 Z64 65)⟩,⟨Z999,Z5281,Z999,Z999⟩,⟨Z1519,Z6426,Z1519,Z1519⟩,⟨(R u109 Z2324 109),Z7215,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z323,Z3632,Z323,Z323⟩,⟨(R Z1147 u70 70),(R Z5421 u96 96),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1772,Z6797,Z1772,Z1772⟩,⟨(R u49 Z2578 49),(R Z7345 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4440 u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1230,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1230,Z1230⟩,⟨Z1970,(R (R Z6927 u16 16) u70 70),Z1970,Z1970⟩,⟨(R Z2811 u63 63),Z7466,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4891 u124 124),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1398,(R Z5818 u112 112),Z1398,Z1398⟩,⟨(R Z2101 u112 112),(R Z7032 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7593,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7760,(R u65 Z127 65)⟩,⟨Z1065,(R Z5308 u126 126),Z1065,Z1065⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6694,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7251,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z354,Z3715,Z354,Z354⟩,⟨Z1163,(R (R Z5501 u112 112) u126 126),Z1163,Z1163⟩,⟨(R u107 Z1828 107),Z6834,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,(R Z7368 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u107 Z557 107),(R Z4741 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1278,(R (R Z5699 u112 112) u124 124),Z1278,Z1278⟩,⟨Z2017,(R Z6947 u70 70),Z2017,Z2017⟩,⟨(R u64 Z2842 64),Z7503,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4979 u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1420,(R Z5848 u126 126),Z1420,Z1420⟩,⟨Z2197,Z7080,Z2197,Z2197⟩,⟨(R u64 Z3063 64),Z7628,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z178,Z3500,Z7787,Z178⟩,⟨Z1099,(R (R Z5348 u84 84) u90 90),Z1099,Z1099⟩,⟨(R u127 Z1611 127),Z6737,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2513 113),(R Z7300 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z388,Z3765,Z388,Z388⟩,⟨Z1184,(R Z5564 u126 126),Z1184,Z1184⟩,⟨Z1875,Z6864,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7413,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z606,(R (R Z4794 u84 84) u112 112),Z606,Z606⟩,⟨Z1313,(R (R Z5756 u96 96) u112 112),Z1313,Z1313⟩,⟨Z2050,(R Z6969 u70 70),Z2050,Z2050⟩,⟨Z2867,Z7531,Z2867,Z2867⟩⟩,⟨⟨Z905,(R Z5031 u112 112),Z905,Z905⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R Z6034 u70 70),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2232 107),Z7130,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 Z3250 127),Z7653,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7658,(R u1 Z12 1)⟩,⟨(R (R Z930 u84 84) u90 90),(R (R Z5048 u112 112) u124 124),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R Z6066 u70 70),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2240 107),Z7139,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3519,Z7825,(R Z191 u84 84)⟩,⟨Z1104,(R (R Z5360 u84 84) u124 124),Z1104,Z1104⟩,⟨(R u127 Z1617 127),Z6750,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2519 113),(R Z7305 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z399,Z3799,Z399,Z399⟩,⟨Z1189,(R Z5577 u112 112),Z1189,Z1189⟩,⟨Z1882,Z6874,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z7423,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z611,(R Z4829 u90 90),Z611,Z611⟩,⟨Z1318,(R Z5762 u96 96),Z1318,Z1318⟩,⟨Z2056,(R Z6976 u70 70),Z2056,Z2056⟩,⟨Z2876,Z7536,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z7693,Z35⟩,⟨(R Z986 u84 84),(R Z5258 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1503,Z6330,Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z7190,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z270,Z3591,Z270,Z270⟩,⟨Z1128,(R (R Z5394 u84 84) u124 124),Z1128,Z1128⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6780,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7330 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1209,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1209,Z1209⟩,⟨Z1939,(R Z6915 u70 70),Z1939,Z1939⟩,⟨Z2779,Z7448,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z664 109),(R Z4871 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1385,(R (R (R Z5786 u96 96) u124 124) u126 126),Z1385,Z1385⟩,⟨Z2079,(R Z7001 u70 70),Z2079,Z2079⟩,⟨(R u113 Z2928 113),Z7572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3392,Z7738,(R Z87 u70 70)⟩,⟨Z1004,(R Z5289 u124 124),Z1004,Z1004⟩,⟨Z1526,Z6458,Z1526,Z1526⟩,⟨Z2329,Z7234,Z2329,Z2329⟩⟩,⟨⟨Z333,Z3649,Z333,Z333⟩,⟨Z1152,(R Z5435 u90 90),Z1152,Z1152⟩,⟨Z1779,Z6808,Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R Z7354 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4572 u96 96) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z5667 u96 96) u112 112),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1986,(R Z6933 u70 70),Z1986,Z1986⟩,⟨(R u127 Z2818 127),Z7486,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4898 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1409,(R Z5826 u126 126),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7600,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3463,Z7770,Z159⟩,⟨Z1077,(R (R Z5325 u84 84) u126 126),Z1077,Z1077⟩,⟨Z1577,(R Z6719 u70 70),Z1577,Z1577⟩,⟨(R u49 Z2492 49),Z7270,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z363,Z3735,Z363,Z363⟩,⟨Z1168,(R Z5522 u96 96),Z1168,Z1168⟩,⟨Z1850,Z6844,Z1850,Z1850⟩,⟨(R Z2675 u124 124),(R Z7384 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4774 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1299,(R (R Z5712 u96 96) u112 112),Z1299,Z1299⟩,⟨Z2026,(R Z6955 u70 70),Z2026,Z2026⟩,⟨Z2847,Z7510,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4997 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1425,(R (R Z5863 u112 112) u124 124),Z1425,Z1425⟩,⟨Z2204,Z7098,Z2204,Z2204⟩,⟨(R u45 Z3115 45),Z7639,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3276 64),Z7669,(R u65 Z21 65)⟩,⟨(R Z934 u90 90),Z5223,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1471,Z6162,Z1471,Z1471⟩,⟨(R u43 Z2245 43),Z7147,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,Z7846,(R u1 Z195 1)⟩,⟨Z1108,(R (R Z5375 u84 84) u96 96),Z1108,Z1108⟩,⟨Z1627,Z6758,Z1627,Z1627⟩,⟨(R u49 Z2524 49),(R Z7312 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z403 u70 70),Z3816,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1193,(R Z5582 u126 126),Z1193,Z1193⟩,⟨Z1886,(R Z6890 u70 70),Z1886,Z1886⟩,⟨Z2734,Z7429,Z2734,Z2734⟩⟩,⟨⟨Z615,(R (R Z4836 u90 90) u126 126),Z615,Z615⟩,⟨Z1322,(R (R Z5769 u96 96) u112 112),Z1322,Z1322⟩,⟨Z2060,(R Z6982 u70 70),Z2060,Z2060⟩,⟨Z2885,Z7547,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,Z7710,(R u1 Z40 1)⟩,⟨Z992,(R Z5270 u96 96),Z992,Z992⟩,⟨Z1510,Z6394,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z7194,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z300,Z3601,Z300,Z300⟩,⟨Z1136,(R (R Z5408 u84 84) u112 112),Z1136,Z1136⟩,⟨Z1742,Z6784,Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R Z7335 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨Z1217,(R Z5626 u90 90),Z1217,Z1217⟩,⟨Z1953,(R (R Z6920 u16 16) u70 70),Z1953,Z1953⟩,⟨(R Z2784 u126 126),Z7453,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z710 78),Z4876,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1390,(R Z5793 u124 124),Z1390,Z1390⟩,⟨Z2087,(R Z7005 u70 70),Z2087,Z2087⟩,⟨Z2946,Z7578,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,Z7749,(R u1 Z100 1)⟩,⟨Z1008,(R Z5296 u126 126),Z1008,Z1008⟩,⟨Z1534,Z6514,Z1534,Z1534⟩,⟨(R u45 Z2334 45),Z7240,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z346,Z3680,Z346,Z346⟩,⟨Z1156,(R (R Z5468 u96 96) u112 112),Z1156,Z1156⟩,⟨Z1784,Z6819,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7358 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4584 u96 96) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1254,Z5680,Z1254,Z1254⟩,⟨(R Z1993 u70 70),(R Z6937 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2823,Z7492,Z2823,Z2823⟩⟩,⟨⟨Z758,(R Z4935 u126 126),Z758,Z758⟩,⟨Z1413,(R Z5833 u126 126),Z1413,Z1413⟩,⟨Z2155,(R Z7061 u16 16),Z2155,Z2155⟩,⟨(R u43 Z3015 43),Z7608,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z164,Z3488,Z7776,Z164⟩,⟨Z1091,(R (R Z5335 u84 84) u112 112),Z1091,Z1091⟩,⟨Z1584,(R Z6726 u70 70),Z1584,Z1584⟩,⟨(R u49 Z2499 49),(R Z7293 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨Z1177,(R Z5543 u96 96),Z1177,Z1177⟩,⟨Z1863,Z6850,Z1863,Z1863⟩,⟨(R (R Z2679 u84 84) u124 124),Z7401,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z596,Z4780,Z596,Z596⟩,⟨(R Z1305 u90 90),(R Z5730 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2038,(R Z6961 u70 70),Z2038,Z2038⟩,⟨(R u64 Z2851 64),Z7519,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5012 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1429,Z5903,Z1429,Z1429⟩,⟨(R u43 Z2214 43),Z7109,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3150 109),Z7644,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3280 64),Z7678,(R u65 Z25 65)⟩,⟨Z958,(R Z5233 u126 126),Z958,Z958⟩,⟨Z1493,(R Z6242 u16 16),Z1493,Z1493⟩,⟨(R u43 Z2249 43),(R Z7175 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1112,Z1112⟩,⟨(R u64 Z1634 64),(R Z6767 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2528 49),(R Z7320 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3821,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1198,(R (R Z5593 u90 90) u112 112),Z1198,Z1198⟩,⟨Z1890,(R (R Z6901 u16 16) u70 70),Z1890,Z1890⟩,⟨Z2758,Z7435,Z2758,Z2758⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4862 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1326,(R (R Z5774 u96 96) u112 112),Z1326,Z1326⟩,⟨Z2065,(R Z6990 u70 70),Z2065,Z2065⟩,⟨(R Z2890 u128 128),Z7555,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,Z7721,(R u1 Z44 1)⟩,⟨Z996,(R (R Z5274 u96 96) u124 124),Z996,Z996⟩,⟨Z1516,Z6414,Z1516,Z1516⟩,⟨(R u109 Z2317 109),Z7205,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z309,Z3615,Z309,Z309⟩,⟨(R Z1144 u70 70),(R (R Z5413 u84 84) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1768,Z6794,Z1768,Z1768⟩,⟨Z2575,(R Z7341 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z486 78),Z4337,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1224,(R (R Z5640 u90 90) u124 124),Z1224,Z1224⟩,⟨Z1961,(R (R Z6924 u16 16) u70 70),Z1961,Z1961⟩,⟨(R Z2808 u63 63),Z7457,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4885,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1394,(R (R Z5808 u112 112) u124 124),Z1394,Z1394⟩,⟨(R Z2097 u112 112),(R Z7020 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2965,Z7588,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z7755,(R u65 Z118 65)⟩,⟨Z1045,(R Z5303 u112 112),Z1045,Z1045⟩,⟨(R Z1544 u14 14),Z6578,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7248,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z351,Z3694,Z351,Z351⟩,⟨Z1160,Z5475,Z1160,Z1160⟩,⟨(R u107 Z1818 107),Z6825,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,(R Z7365 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4704 u112 112) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1270,(R Z5693 u112 112),Z1270,Z1270⟩,⟨Z1997,(R Z6942 u70 70),Z1997,Z1997⟩,⟨Z2836,Z7499,Z2836,Z2836⟩⟩,⟨⟨(R Z773 u111 111),(R Z4946 u84 84),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1417,(R (R Z5844 u112 112) u124 124),Z1417,Z1417⟩,⟨Z2178,Z7072,Z2178,Z2178⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7623,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨Z172,Z3495,Z7783,Z172⟩,⟨Z1096,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1096,Z1096⟩,⟨(R Z1597 u63 63),Z6733,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u113 Z2508 113),(R Z7297 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z385,Z3762,Z385,Z385⟩,⟨Z1181,(R (R Z5548 u96 96) u124 124),Z1181,Z1181⟩,⟨Z1870,Z6854,Z1870,Z1870⟩,⟨(R u49 Z2688 49),Z7409,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z603,(R (R Z4789 u84 84) u96 96),Z603,Z603⟩,⟨Z1310,(R (R Z5750 u124 124) u126 126),Z1310,Z1310⟩,⟨(R Z2047 u111 111),(R Z6965 u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z2857 64),Z7526,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z883,(R (R Z5018 u96 96) u124 124),Z883,Z883⟩,⟨Z1433,Z6006,Z1433,Z1433⟩,⟨(R u107 Z2228 107),Z7123,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3173 64),Z7648,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3284 64),Z7685,(R u65 Z29 65)⟩,⟨Z982,Z5247,Z982,Z982⟩,⟨Z1498,Z6302,Z1498,Z1498⟩,⟨(R u107 Z2272 107),(R Z7179 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z244 u70 70),Z3575,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1122,(R (R Z5385 u84 84) u112 112),Z1122,Z1122⟩,⟨(R u64 Z1643 64),(R Z6773 u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2532 49),(R Z7325 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1203,(R (R Z5609 u90 90) u96 96),Z1203,Z1203⟩,⟨(R u109 Z1925 109),(R Z6906 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2764,Z7442,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4866 u96 96) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1362,(R (R (R Z5780 u96 96) u112 112) u124 124),Z1362,Z1362⟩,⟨Z2074,(R Z6996 u70 70),Z2074,Z2074⟩,⟨(R u49 Z2898 49),Z7567,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z7734,(R u65 Z65 65)⟩,⟨Z1000,(R Z5282 u124 124),Z1000,Z1000⟩,⟨Z1520,Z6430,Z1520,Z1520⟩,⟨(R u109 Z2325 109),Z7217,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z328,Z3633,Z328,Z328⟩,⟨Z1148,Z5423,Z1148,Z1148⟩,⟨Z1774,Z6800,Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R Z7347 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z500,(R Z4514 u96 96),Z500,Z500⟩,⟨Z1231,(R (R Z5648 u90 90) u126 126),Z1231,Z1231⟩,⟨Z1972,(R (R Z6928 u16 16) u70 70),Z1972,Z1972⟩,⟨(R Z2812 u63 63),Z7474,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z724,(R Z4892 u126 126),Z724,Z724⟩,⟨Z1401,Z5819,Z1401,Z1401⟩,⟨Z2102,Z7038,Z2102,Z2102⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7595,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7761,(R u65 Z128 65)⟩,⟨Z1067,(R (R Z5310 u124 124) u126 126),Z1067,Z1067⟩,⟨Z1572,(R Z6713 u70 70),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7253,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z356,Z3716,Z356,Z356⟩,⟨Z1164,(R (R Z5506 u124 124) u126 126),Z1164,Z1164⟩,⟨Z1833,Z6837,Z1833,Z1833⟩,⟨Z2653,(R Z7375 u16 16),Z2653,Z2653⟩⟩,⟨⟨(R u107 Z558 107),Z4745,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1279,(R (R Z5700 u112 112) u126 126),Z1279,Z1279⟩,⟨Z2018,(R Z6948 u70 70),Z2018,Z2018⟩,⟨Z2843,Z7505,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4981 u90 90) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1421,(R (R Z5850 u124 124) u126 126),Z1421,Z1421⟩,⟨Z2198,Z7085,Z2198,Z2198⟩,⟨(R u64 Z3065 64),Z7630,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z185,Z3501,Z7788,Z185⟩,⟨Z1100,(R (R (R Z5349 u84 84) u90 90) u124 124),Z1100,Z1100⟩,⟨(R u127 Z1613 127),Z6739,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2514 113),(R Z7301 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z389,Z3773,Z389,Z389⟩,⟨Z1185,(R Z5567 u112 112),Z1185,Z1185⟩,⟨Z1876,Z6869,Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z7414,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z607,(R (R Z4797 u84 84) u126 126),Z607,Z607⟩,⟨Z1314,(R Z5757 u96 96),Z1314,Z1314⟩,⟨Z2051,(R Z6971 u70 70),Z2051,Z2051⟩,⟨Z2869,Z7532,Z2869,Z2869⟩⟩,⟨⟨Z906,(R Z5034 u126 126),Z906,Z906⟩,⟨(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124),(R Z6042 u70 70),(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2233 107),Z7131,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 Z3252 127),Z7654,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27953 ok27953)
