import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s13782 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 134152566636692) (lf 17114718415) (lf 1144013269854748696)) (node (lf 43432789794827) (lf 97926681079912863791333380) (lf 3162371) (lf 11544100904)) (node (lf 10671579275) (lf 131955422757008) (lf 3391829) (lf 138552156323916)) (node (lf 1342130965958639626) (lf 15906709733) (lf 1335380) (lf 6494001601647080685604))) (node (node (lf 9463472261) (lf 35737953542169) (lf 7852679219) (lf 138546787287064)) (node (lf 26939175854089) (lf 7181295691) (lf 3326223) (lf 1409096)) (node (lf 10805821584) (lf 1007709) (lf 3228003) (lf 7600977398250670227520)) (node (lf 16040419471) (lf 62129453998121) (lf 9663873040) (lf 11140530214))) (node (node (lf 22541666230281) (lf 1432213955031851062) (lf 7986896951) (lf 589852)) (node (lf 82814444134824463330082835) (lf 100949364644900102929465358) (lf 3309863) (lf 139650057355316)) (node (lf 10847144904496058220550) (lf 8389402717) (lf 3383707) (lf 747672308692598792)) (node (lf 12953460905) (lf 68727060930661) (lf 139647641436176) (lf 12953460905))) (node (node (lf 9597722763) (lf 1441187619047669808) (lf 8389566573) (lf 11544018974)) (node (lf 2080579607) (lf 53331750395977) (lf 3506497) (lf 112163071557696)) (node (lf 31339370061861) (lf 193520556818524) (lf 13087604776) (lf 114359142055956)) (node (lf 1466419) (lf 8855504637150434525356) (lf 819741997224149016) (lf 1466419)))) (node (node (node (lf 1597573) (lf 93696104730989123407855654) (lf 62129856913489) (lf 12885426200)) (node (lf 9961593097067773902854) (lf 4899528711) (lf 3293443) (lf 105564391079976)) (node (lf 10478164980977407000588) (lf 64327135043605) (lf 3359067) (lf 131955220676686)) (node (lf 792728653582860428) (lf 16443613413) (lf 786499) (lf 91270471270436))) (node (node (lf 10000375941) (lf 4362510365) (lf 68727329415253) (lf 10603446300)) (node (lf 79724190736521) (lf 1679437) (lf 3408153) (lf 16912842876)) (node (lf 352291) (lf 614427) (lf 3482023) (lf 1080976068271767624)) (node (lf 855780697633505422) (lf 15638257833) (lf 11543904272) (lf 127555160834096))) (node (node (lf 79790579942186610048679940) (lf 12953575583) (lf 1999080) (lf 786460)) (node (lf 46730922074131) (lf 1071971074416656526) (lf 3309875) (lf 105565330604086)) (node (lf 127005875314855) (lf 6241820701) (lf 13087408144) (lf 114358336749576)) (node (lf 16174686353) (lf 139104127639757) (lf 918813495263854608) (lf 16174686353))) (node (node (lf 42333143965709) (lf 106115624206496) (lf 139105000063196) (lf 100066161770526)) (node (lf 3691241495) (lf 53331750395921) (lf 3227973) (lf 131954281152576)) (node (lf 57728185999397) (lf 1990885) (lf 12080021539) (lf 11409817642)) (node (lf 133602945179827) (lf 69826572574823) (lf 86867055984664) (lf 133602945179827)))) (node (node (node (lf 1335443) (lf 12752183474) (lf 13577312605488510992464) (lf 688152)) (node (lf 113810124972175) (lf 40136939708425) (lf 3211529) (lf 11274977320)) (node (lf 10551960982613777399830) (lf 680007) (lf 3408225) (lf 16107044948)) (node (lf 1062946280693858444) (lf 7449944167) (lf 16107044931) (lf 96768029491236))) (node (node (lf 13221798021) (lf 173731159212084) (lf 16980549875) (lf 1409052)) (node (lf 114909770817679) (lf 100344827939109294114947084) (lf 3522845) (lf 819754093865517108)) (node (lf 1400995) (lf 2056413) (lf 3252619) (lf 1080976068271931468)) (node (lf 1450033) (lf 1080992019110461608) (lf 100065222246416) (lf 114361960628286))) (node (node (lf 79174032212100) (lf 17114325175) (lf 8523833451) (lf 105557948629020)) (node (lf 46730922074117) (lf 53331750412365) (lf 3227961) (lf 12214599734)) (node (lf 1384489) (lf 16980353229) (lf 1597464) (lf 792721504877281294)) (node (lf 106114751766673) (lf 139104396091597) (lf 229400) (lf 106114751766673))) (node (node (lf 95117487743109) (lf 614467) (lf 14093884496544902398014) (lf 10603790366)) (node (lf 1261038683667218440) (lf 62127843385361) (lf 3539273) (lf 688200)) (node (lf 89464347826477860678582280) (lf 1990891) (lf 12214362166) (lf 11812470832)) (node (lf 3825639445) (lf 69826438291535) (lf 98967589650456) (lf 3825639445)))) (node (node (node (lf 1409359877) (lf 31339772813337) (lf 1085498367919587504) (lf 17046683672)) (node (lf 13892837519) (lf 12101532530700077023240) (lf 3293453) (lf 12081004596)) (node (lf 104464343359642) (lf 581655) (lf 3514795) (lf 16912449632)) (node (lf 12819194023) (lf 15638257831) (lf 17046683683) (lf 7674638259462424887334))) (node (node (lf 9597689991) (lf 69823350956087) (lf 16980549813) (lf 1144013269854748700)) (node (lf 114909770817677) (lf 8707854107422429315212) (lf 3490079) (lf 12080283700)) (node (lf 125906229502117) (lf 2056347) (lf 3391869) (lf 792721504474628104)) (node (lf 11879686313) (lf 15906726091) (lf 113259361976336) (lf 130857453863016))) (node (node (lf 1006739467) (lf 1581121) (lf 17114816755) (lf 1144052852273938460)) (node (lf 10000416900) (lf 44535523123217) (lf 3211583) (lf 864791189650931766)) (node (lf 31339370061863) (lf 1040479) (lf 1597468) (lf 10738630676)) (node (lf 132504104607913) (lf 139104127590573) (lf 139646432673816) (lf 132504104607913))) (node (node (lf 1171471) (lf 46734412161093) (lf 17114808558) (lf 10603986974)) (node (lf 1946378259) (lf 132505178579089) (lf 3359055) (lf 17046683720)) (node (lf 792726454291169416) (lf 7047258181) (lf 13087801408) (lf 13154648132)) (node (lf 99517749035156) (lf 16175194343) (lf 819754091852234776) (lf 99517749035156))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 9372026984762366017742) (lf 12214255640)) (node (lf 43432789794823) (lf 125357547602052) (lf 3195139) (lf 98967321215016)) (node (lf 86871821664394) (lf 696403) (lf 3490133) (lf 139651667968076)) (node (lf 11611234443) (lf 16443580645) (lf 1597524) (lf 747687701855387684))) (node (node (lf 10000343173) (lf 31339638497305) (lf 16443662515) (lf 139646433132568)) (node (lf 26939175837705) (lf 5302214667) (lf 3522833) (lf 1409108)) (node (lf 12886220958) (lf 761883) (lf 3309923) (lf 918839883542921280)) (node (lf 16040583335) (lf 13282160193960349040680) (lf 9663905808) (lf 1044931877552980016))) (node (node (lf 40133852274697) (lf 12953575607) (lf 8523800679) (lf 13690830876)) (node (lf 10403094675) (lf 100949364644900102929432590) (lf 3424553) (lf 9298023803242437673012)) (node (lf 12282306727) (lf 6510321693) (lf 3408255) (lf 792708304966385672)) (node (lf 11879653521) (lf 62129722662989) (lf 918813493921644560) (lf 11879653521))) (node (node (lf 1155085) (lf 106115624206496) (lf 14020088513050675347548) (lf 94568603779102)) (node (lf 1677910023) (lf 62127843418185) (lf 3522881) (lf 113262583201856)) (node (lf 26940786647049) (lf 193520556818512) (lf 1409059) (lf 130851816718356)) (node (lf 11289920813158069854242) (lf 1957999) (lf 10603446296) (lf 11289920813158069854242)))) (node (node (node (lf 1204359) (lf 93696104730989123407855638) (lf 62129856913457) (lf 589848)) (node (lf 9731956875) (lf 6912860231) (lf 3326211) (lf 11274879016)) (node (lf 1302559) (lf 12544308438262509879364) (lf 3391835) (lf 138552290541646)) (node (lf 1062946280693907620) (lf 15906676933) (lf 1597536) (lf 792723698129174564))) (node (node (lf 11074117765) (lf 8389140533) (lf 68727329300565) (lf 1134993975837704220)) (node (lf 88520417992845) (lf 42336231399437) (lf 3424537) (lf 17047060606)) (node (lf 417827) (lf 1007643) (lf 3506545) (lf 1135020364117164104)) (node (lf 1071953479747289230) (lf 16175145189) (lf 94567664254992) (lf 130853695766576))) (node (node (lf 79791760605864921497911300) (lf 17114341567) (lf 2056315) (lf 16107044892)) (node (lf 46731190509587) (lf 130855844044942) (lf 3359031) (lf 12214403126)) (node (lf 12282290311) (lf 8389369933) (lf 286744) (lf 720654015100207116)) (node (lf 106114751766697) (lf 139104127639725) (lf 8855355968876922372112) (lf 106114751766697))) (node (node (lf 9887580933094851559428) (lf 12953452704) (lf 1139548161054703836) (lf 7084369466302363254814)) (node (lf 31337759285257) (lf 62127843418129) (lf 3342663) (lf 138551351017536)) (node (lf 31339370061833) (lf 1876163) (lf 12080144436) (lf 96767761121328)) (node (lf 1089971177462849698) (lf 62129856897103) (lf 86867861291032) (lf 1089971177462849698)))) (node (node (node (lf 1597587) (lf 12282380454) (lf 13577312605488510795824) (lf 786456)) (node (lf 13892722831) (lf 57729259970569) (lf 3178765) (lf 11275075624)) (node (lf 10551960982613777399822) (lf 679959) (lf 3440993) (lf 16912449620)) (node (lf 11879637135) (lf 7449927719) (lf 16107724912) (lf 1044925280483213348))) (node (node (lf 1006706695) (lf 173731159113756) (lf 16443662517) (lf 819754091852234780)) (node (lf 88520417976457) (lf 130305886871693) (lf 3359007) (lf 105565196386356)) (node (lf 1466531) (lf 1810587) (lf 3449251) (lf 1135019264605683788)) (node (lf 62126769446953) (lf 7315742763) (lf 105562780467216) (lf 129755123646526))) (node (node (lf 92368171745412) (lf 140200551833759) (lf 17114833147) (lf 927853678659469340)) (node (lf 46732801155093) (lf 62127843434573) (lf 3195197) (lf 131953610063926)) (node (lf 26940786663461) (lf 16913244364) (lf 286748) (lf 10738581518)) (node (lf 132504104607917) (lf 139104396091565) (lf 113254932381720) (lf 132504104607917))) (node (node (lf 112711552868493) (lf 1614019) (lf 14093884496544365527102) (lf 112160789856286)) (node (lf 1261038683667202056) (lf 62128917192721) (lf 3162443) (lf 786504)) (node (lf 128104984289447) (lf 1925315) (lf 13087719478) (lf 11946688562)) (node (lf 7852204085) (lf 140203907735787) (lf 100067101294616) (lf 7852204085)))) (node (node (node (lf 4630585349) (lf 35737953558569) (lf 1085498367919390896) (lf 105558753935384)) (node (lf 1187857) (lf 12101532530700077006856) (lf 3162383) (lf 12215222326)) (node (lf 104464343359630) (lf 974871) (lf 3539297) (lf 17046683744)) (node (lf 11476983951) (lf 1908841) (lf 17046986878) (lf 8560081975002093977638))) (node (node (lf 11208302727) (lf 69823350956063) (lf 16443547829) (lf 12214255644)) (node (lf 114909770817673) (lf 8707854109071898083468) (lf 3522847) (lf 12080382004)) (node (lf 8412490009117514285188) (lf 137453719077018) (lf 3416479) (lf 10738532360)) (node (lf 12953460909) (lf 16846282987) (lf 9664364560) (lf 12953460909))) (node (node (lf 5033271307) (lf 4362592313) (lf 17114816747) (lf 92369580261406)) (node (lf 12080816274) (lf 62128917192783) (lf 3309887) (lf 1135007169977679926)) (node (lf 26940786663433) (lf 778271) (lf 94568940027934) (lf 792714902036152340)) (node (lf 132503030800529) (lf 130307497500845) (lf 756691601501437976) (lf 132503030800529))) (node (node (lf 17043571204107) (lf 55530505183301) (lf 17114808510) (lf 131951999451166)) (node (lf 1946378251) (lf 131955422773452) (lf 3408207) (lf 13690896460)) (node (lf 1044931881915957412) (lf 7852630117) (lf 1597512) (lf 13959954512)) (node (lf 134152566751396) (lf 17114734831) (lf 12080021528) (lf 134152566751396))))) (node (node (node (node (lf 1204357) (lf 34638441930803) (lf 1974385) (lf 918834384642424856)) (node (lf 9961376916589078724614) (lf 1026932878448541828) (lf 3227907) (lf 100066832859176)) (node (lf 1946378253) (lf 942163) (lf 3539285) (lf 13825114190)) (node (lf 15772000427) (lf 15638241477) (lf 786467) (lf 7674593222366639472676))) (node (node (lf 11074084997) (lf 35737953443865) (lf 137455330025650) (lf 139646433230872)) (node (lf 10035389090457605750792) (lf 99740291179273090748661770) (lf 3391763) (lf 1409120)) (node (lf 12886220944) (lf 1007699) (lf 3211625) (lf 8855365002464456196160)) (node (lf 16040386703) (lf 13282128667113555558440) (lf 86871082516496) (lf 11811618864))) (node (node (lf 40134926016521) (lf 106115691372703) (lf 8523800631) (lf 13825064988)) (node (lf 12013707411) (lf 130855844045002) (lf 3195179) (lf 98962489540660)) (node (lf 11342766215) (lf 6241820749) (lf 3506559) (lf 96766150443016)) (node (lf 12953460881) (lf 68727060930637) (lf 79171280240656) (lf 12953460881))) (node (node (lf 15944059559947) (lf 12953567408) (lf 139105000128748) (lf 918828892587393054)) (node (lf 3691192343) (lf 44535388905489) (lf 3547567) (lf 12885590080)) (node (lf 57727649128485) (lf 106994141370981130044981282) (lf 1597612) (lf 11007164452)) (node (lf 11289920812058490978322) (lf 69826572574827) (lf 86866250678296) (lf 11289920812058490978322)))) (node (node (node (lf 1204363) (lf 93696104730989123407757334) (lf 62129856716849) (lf 13690830872)) (node (lf 9731956871) (lf 5302181895) (lf 3547567) (lf 112161460944936)) (node (lf 34636696870927) (lf 12544200348022960848916) (lf 3318163) (lf 139651802185806)) (node (lf 8707655931444491223180) (lf 16443547813) (lf 16107044899) (lf 7674638258362913259556))) (node (node (lf 11074183301) (lf 8389140509) (lf 68727329169461) (lf 11274616860)) (node (lf 114908697059469) (lf 100344827939109294114947140) (lf 3522841) (lf 139649520484424)) (node (lf 1351843) (lf 104576584825608356753915930) (lf 3178869) (lf 131948912214088)) (node (lf 1071961176731369614) (lf 15638241449) (lf 1144008873016803344) (lf 13959299128))) (node (node (lf 92918464454791) (lf 140200686117023) (lf 8523849851) (lf 16912449564)) (node (lf 29139004497941) (lf 130855776895118) (lf 3506487) (lf 112162400469046)) (node (lf 15503646887) (lf 6241755165) (lf 1335320) (lf 7674512144379207122956)) (node (lf 97318390276241) (lf 130307900154029) (lf 1080943082923098128) (lf 97318390276241))) (node (node (lf 9887797105876965343236) (lf 1597507) (lf 139104597410012) (lf 819741999237611550)) (node (lf 1261021641035644936) (lf 62128917192777) (lf 3408201) (lf 139650862661696)) (node (lf 57728186064937) (lf 1925351) (lf 13087703092) (lf 855780696961564720)) (node (lf 1089971177395601554) (lf 69826572574799) (lf 1080950779503951896) (lf 1089971177395601554)))) (node (node (node (lf 7158066364012550996100) (lf 12752183462) (lf 13577312604388730732592) (lf 16107044888)) (node (lf 10671480971) (lf 12101532530700077023300) (lf 3195149) (lf 138549740404776)) (node (lf 10551960982613777367054) (lf 778263) (lf 3473761) (lf 17046683732)) (node (lf 16040468647) (lf 6912794663) (lf 16912449571) (lf 11006312484))) (node (node (lf 2617319431) (lf 1564735) (lf 139104664576181) (lf 12080021532)) (node (lf 114908697043081) (lf 130306960629901) (lf 3408159) (lf 12080185396)) (node (lf 99517413531813) (lf 2056395) (lf 3187075) (lf 720652915320127496)) (node (lf 62125695639569) (lf 16040960235) (lf 9664266256) (lf 127557308317776))) (node (node (lf 92368641532038) (lf 17114325151) (lf 16980599027) (lf 112155823800348)) (node (lf 46731190509573) (lf 53331750412361) (lf 3309885) (lf 138550679928886)) (node (lf 31338833174565) (lf 794719) (lf 1335324) (lf 792721505279934484)) (node (lf 132503030833297) (lf 132507057627309) (lf 5637373976) (lf 132503030833297))) (node (node (lf 112711552835717) (lf 1663171) (lf 14093884494345342271550) (lf 113260301500446)) (node (lf 1269787) (lf 114912858316945) (lf 3342667) (lf 16107044936)) (node (lf 128104447402121) (lf 1925283) (lf 12886237248) (lf 104464342564920)) (node (lf 7852171285) (lf 16175194347) (lf 1409048) (lf 7852171285)))) (node (node (node (lf 1409392645) (lf 35737953558553) (lf 1085497268139327664) (lf 112156629106712)) (node (lf 9346855575561) (lf 1663051) (lf 3211535) (lf 100067101638710)) (node (lf 104464276209806) (lf 12618104422855913029654) (lf 3162467) (lf 138554572243056)) (node (lf 16040419495) (lf 62129454243913) (lf 17046683715) (lf 96768163708966))) (node (node (lf 1122313) (lf 69823216672799) (lf 139104664461493) (lf 1135007169977434140)) (node (lf 6493974569610265067656) (lf 1695823) (lf 3162407) (lf 131953475846196)) (node (lf 8412526037914533249156) (lf 6510321749) (lf 3506557) (lf 738665109437841416)) (node (lf 11879686289) (lf 16040943787) (lf 131951059927056) (lf 11879686289))) (node (node (lf 2885804043) (lf 4362592305) (lf 2072701) (lf 756691603649003550)) (node (lf 12080816260) (lf 53331750412305) (lf 3350935) (lf 1144014369366638646)) (node (lf 57727649128487) (lf 1585320401457348688) (lf 107213927727134) (lf 96766955749396)) (node (lf 132504104607889) (lf 139104127393965) (lf 94568603435032) (lf 132504104607889))) (node (node (lf 17043571204103) (lf 46734143692805) (lf 17114710206) (lf 138549069316126)) (node (lf 2080595979) (lf 1080978823360118928) (lf 3457359) (lf 13690994764)) (node (lf 1044931881915957384) (lf 7315693637) (lf 13691805772) (lf 15839002732)) (node (lf 134152566751380) (lf 17114718443) (lf 98961684070424) (lf 134152566751380))))) (node (node (node (node (lf 1335429) (lf 93694038668630720082395158) (lf 62129856946281) (lf 100061195714584)) (node (lf 9961593089371192508422) (lf 5302198343) (lf 3252619) (lf 819747497601056808)) (node (lf 1946329101) (lf 679955) (lf 3359063) (lf 13825212494)) (node (lf 130303739125925) (lf 15638241445) (lf 1335392) (lf 8560036937906308562980))) (node (node (lf 13221568645) (lf 11511056563710617616424) (lf 2007157) (lf 810734797835190300)) (node (lf 10035389090457605734408) (lf 13893214411) (lf 3375385) (lf 16107536496)) (node (lf 319523) (lf 1007691) (lf 3457393) (lf 112156629106760)) (node (lf 16040583311) (lf 16175145191) (lf 819749699845537808) (lf 114361021104176))) (node (node (lf 40134926082057) (lf 140200686117047) (lf 7986798647) (lf 688156)) (node (lf 1220629) (lf 114363102478478) (lf 3227955) (lf 918833286473154612)) (node (lf 15503532199) (lf 8389369941) (lf 1597475) (lf 9127264264)) (node (lf 16174817457) (lf 132507057873069) (lf 1080943082922901520) (lf 16174817457))) (node (node (lf 15944059559941) (lf 12953567392) (lf 139105000128732) (lf 98966650126366)) (node (lf 2080563219) (lf 62128917192781) (lf 3178821) (lf 12885688384)) (node (lf 31338833158153) (lf 1925349) (lf 11543314467) (lf 11141382182)) (node (lf 100617462112403) (lf 62129856929871) (lf 918821190502694936) (lf 100617462112403)))) (node (node (node (lf 1597579) (lf 104465887019174) (lf 62129454063665) (lf 13825064984)) (node (lf 10671497359) (lf 98531217785703672605851654) (lf 3178761) (lf 113260972589096)) (node (lf 10551960965571011592206) (lf 12544308438262509879316) (lf 3375457) (lf 786516)) (node (lf 1062946280693907596) (lf 15369543845) (lf 16107462768) (lf 8560081973902582349860))) (node (node (lf 13221666949) (lf 8389042205) (lf 13724936101522781798452) (lf 98967589650460)) (node (lf 88520417992841) (lf 100344237589254090412032012) (lf 3391773) (lf 100067638165556)) (node (lf 1368227) (lf 1810635) (lf 3228021) (lf 131948912312392)) (node (lf 1071961176731336846) (lf 16175145129) (lf 98965710602256) (lf 107764890763326))) (node (node (lf 92918464454789) (lf 12819292319) (lf 8523833459) (lf 17046683676)) (node (lf 46731190542357) (lf 44535523156041) (lf 3178809) (lf 12214501430)) (node (lf 8486322021408760414342) (lf 8389369885) (lf 548888) (lf 792721504743063564)) (node (lf 132503030833321) (lf 132507057823917) (lf 98959536390168) (lf 132503030833321))) (node (node (lf 95117487743115) (lf 565315) (lf 14093884496544902529118) (lf 105563719991326)) (node (lf 1261038683667218452) (lf 53331750363153) (lf 3424585) (lf 13825065032)) (node (lf 57728185999369) (lf 1892547) (lf 12214255651) (lf 1098975076840013872)) (node (lf 1482805) (lf 69826438324303) (lf 11274616856) (lf 1482805)))) (node (node (node (lf 872488965) (lf 104465887019174) (lf 132507057856689) (lf 16912449560)) (node (lf 10671480967) (lf 12101424440460528091144) (lf 3244301) (lf 139649252048936)) (node (lf 87971601793166) (lf 974919) (lf 3490145) (lf 16107044960)) (node (lf 16040583345) (lf 16040927463) (lf 16913031292) (lf 792724797640802342))) (node (node (lf 2617368583) (lf 35738356211743) (lf 16980549861) (lf 864790088797028380)) (node (lf 97317584773261) (lf 8707800064226900869260) (lf 3440927) (lf 112162266251316)) (node (lf 99517413499013) (lf 1663131) (lf 3219847) (lf 720654014831771656)) (node (lf 62126769446929) (lf 16846266603) (lf 112159850332176) (lf 130855843250256))) (node (node (lf 92368641532036) (lf 1144019871287656606) (lf 16980599019) (lf 112156629106716)) (node (lf 46732801187861) (lf 62127843434569) (lf 3162431) (lf 139650191573046)) (node (lf 57727112241189) (lf 778319) (lf 548892) (lf 936836693356052500)) (node (lf 106114751733905) (lf 139104127590605) (lf 138546786828312) (lf 106114751733905))) (node (node (lf 918813498284261508) (lf 1613893) (lf 140204578824383) (lf 10603888670)) (node (lf 2080612379) (lf 132505178595473) (lf 3391821) (lf 16912449608)) (node (lf 128104984289445) (lf 8929278100447367282850) (lf 12885450816) (lf 1310776)) (node (lf 134702322573477) (lf 140203907735783) (lf 11543511064) (lf 134702322573477)))) (node (node (node (lf 4630618117) (lf 31339772715033) (lf 1990771) (lf 131948912214040)) (node (lf 26939175854093) (lf 5302231115) (lf 3244303) (lf 12886310976)) (node (lf 106113677910161) (lf 761931) (lf 3195235) (lf 139654889193596)) (node (lf 16040583339) (lf 62129454227497) (lf 17047249022) (lf 1044926379994841126))) (node (node (lf 13745036271623) (lf 1432179870104207390) (lf 8523800691) (lf 12885426204)) (node (lf 7674638247921714299016) (lf 100949364644900102929465414) (lf 3211559) (lf 138550545711156)) (node (lf 1368103) (lf 6510321741) (lf 3359103) (lf 90169080578056)) (node (lf 16174686381) (lf 1941613) (lf 138548129792016) (lf 16174686381))) (node (node (lf 5033287691) (lf 4362543153) (lf 8389615733) (lf 819749700785061918)) (node (lf 1677910035) (lf 62127843434513) (lf 3375425) (lf 12885491776)) (node (lf 57728185999399) (lf 1585320401457348688) (lf 13087522846) (lf 9932570644)) (node (lf 8855301943827363070096) (lf 9298240007368016167116) (lf 810734797835190296) (lf 8855301943827363070096))) (node (node (lf 43432789811215) (lf 55531042086981) (lf 140204511707326) (lf 139648580960286)) (node (lf 10671579283) (lf 131955422773392) (lf 3375445) (lf 131955086458956)) (node (lf 1044931881915941000) (lf 7852564549) (lf 13826023502) (lf 16375873652)) (node (lf 1098977826827436180) (lf 17114718439) (lf 98962489376792) (lf 1098977826827436180))))))
set_option maxRecDepth 524288 in
private def p13782 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4740d2821490f7070413248798486099243bc1630f4921d6020850a90e703dc294487181ee04423e7c7cf06c121be19382b090db1f2c1af486b853e0cb2434c3af1045219e143853490cb0cf417082791075218e1d78448812b025404b8014909f213c2354861877e105242fc7ed06bd2176229847890b70eb41bb44fd89fa145242cc2d10a69215e3f284f9089a0fb4237831705851206240822690ab094c08c44ed84f20d14276830c90a70f8c23745038a06118a3e8c7d1061d1ff614d829906121ff2428c34701a610b4187484f866a0ae2426c25308fd1466213851890971134237402580460092290c52101e515061278540879310941e4846a884b07a42124849864e11ba423c7d70fca1f763ee8528908b114c128847a80a3008c02843c18782118a1d1c3a309d61492421c0e101ee043a420c7d70a1e0d8241fc34306c203dc28787d7021d20f604980be90770c343e9851106bd20c622684709013095440647f9807a03b23eac35f0faa0c3a3f9c3bf0661133e1a680cf101209e426747d9891213ca3e8c52101d915060a182148a77050c0be453781e212ac28981e48a6b0a7c15f453386860d7a298c0af058d147628e806c899f148418644818902133a291c143041d147e11a880c8a3b121424b450b843e20c2284c3550fe512ce1aa84b289c30d5427044f786aa1f4227ac33d0fb10d8e1aa87f882270d6c08941e586aa0d8a0f1c12b03c5060609581e48283049c0a0412982520602140c26f05010c3e181830e86170c0c185447186b211c2087c35b021d04561ad811488e70d64239446f86b211ba161c35705850afe1ab82be85830d5c16044858a621212268c53109a113ae29b84ea88db14dc23644d38a6e134a261c5330985129629d84a4818314ec06044dd8a7613da196c5410659122e26e848a851f137414743658a6a0d92152c5350549120629a848089af14d426b449b8a6a126a1b2c51d06c913ce291836489d7147c1b2432d8a120cb2252c50b06590a9627982a4891713d4152428f89d60a3a060c4a5018100062458000890b1214000483981d204461ad811086bf0d541af447586b211d23e1c35b0f8504f6096813c850709cc141413b825a04ea0a7c12f029d07b609981ec83d704cc0f5445b848e20321fbc45b08b20fdc1d58433089120de11a882a906b07a41bb4833853e0ab2418c0e506bb0d5407887c706b920be3e0881988ca146a29ec355043e206226fc0f709bd140e281853c905b109c22447f786aa1fda1b0c35506c120ae1ad80e1022120a616a8820891f123c130445788ae11541bb48278d3e1a0441386a489df14cc2774827904e08942fa482786aa17d435086a3008e033c3fb84e58f8e03ca258c4e50961209622987ee8a7f15041ac853f08e1131e29884c6904710e4224430d86060c323e6c0cf0f9920861438298902b0d3440a481f843606cc130481d825a07ea286c279052900b60fd802d03f91226000850d0911206e1a180f709770d6c25d47bf81c203ba294c35b047a1efa28cc303018e0c3a016c02d0275140e28c85028947139425144f98a8213e2293c5290a4d206607287f2804b0094100481786a211aa3e4c3590f91205603481089027071c13247e786aa0d0422687e68f931f24088481186660462407c1dd04d5141e18182790615132e2a084ca863b1504283831c8fbb0cac3ee44e389ca138a27ec52909f92036229847a9017010c0784809819e03ba26fc35b047a137a403c3ed08211f9e23887e706c120161cc83b090070bbc0218748900308d43ffc1c504c91ff618c80ec8ff7010c07644df889a137c3df47f985de0d7a3fbc34306c1145e047812489c3138428c851706c11fd6199833908d512ee1b080e10a36044427284ba8fe70d0c1b087f181de1f1e28984ab8a6612aa262c5410989137e3e387dc8967137c27085410a3212cc28b811106460d82247c48f0a7d14be298852e8fdb1fb4259477588b611641bb476d8eea097c3b647cb8a32145a1f9c7cb01dd015e12a805587f611f2001c0550006015a1d5c3ab07e510ce219843b06ed1fbe1fd84788fd70d643f547ed8a82143a262c35909891fae1b0850f0a821316259853f09891f3618187cc8fd311343e087dd0fcf143c3f2c5410a7d1f8e04e81088fc30d64222823908e11f7e28787c08fbb0d64222823d08e114e612182108a0314ec29c44ed8536140429d84ec8fb70d243ecc303061e1f543e047cd861e03bc290c5010a7612a2262c111063611c225ec5010a7612d225cc7cd0a710fce1d3837708b60fcc23c4437886210dc1bb44af8a3212e2256c53b095d123e2a084de8097012c25e8535091d12560c2837685670acc15a833a891b14dc24a448386a2119a240c481000111b6241800088cb03c424684ac86631194198846c850b09cc142438f872e0ec215dc537098900c61398031071e0a0a15bc2bb065e0ada24cc50d093113a629884e8890f121c29083648faf150425943d787ae047408080148fab14443e9c53b0a011f461a1810906be1f3e25787cd8a76144218ac31b062a11c23e5c4b30a82129a3e4c4710f8f12e428c854487af03fc08e43c987920f5c1bb43d986b603dc3e143cb87960f641bb47c584de0bb417382808f8708dc3df47c186aa0cf41b047bf81d204423dec35505e60d8a3ddc02900ed) (q (ReplayFast.packedGroup 6 0x1dc439d81630ec9238e114864c91c308f4364443d887a10d41bb450d85c6143246fc0c70401237613c871291b7094423f405584a2015246cc14302f11c960dc8724878706e40a183c28a6b050c0e181a886230a7c27c832d062214d246bc6e704761c6a46ac1cb04d5234e3f2847491a309e4308400380061cea467c13504010f861b483e0919b04b40988188811b02340a281aa919704d40c4455b826a156a43fc1bb10fd23260dd8262918f0b4444a438d871a04f2462c6cb008616c2461c24704c9230609b8190917f0f1c1bb48bd8496015243fc24304c521b60d7886d03591c9609a887e84d3071c134438b85a21c92142c38b050922ee0dd8264917304b40fc45c785c2171a45bc88108e122d611b86d68a8b151433f486f864221ba1e1c13502f101be03780710029084e099812f042509ee17183c304f60ab2211c20103f2108c0f648b3849e046a2aec3450ab9136607284d8872708e41c947d5867a1f52060c30701810a9613882a4891709c424548b1889a1f8241dc33d10751db616a8287057d09763b6825b04ba1daa457c24b101922b621c83309157071413148a9837621e2088c31b0221229e0e8826a83630d240d8417782ee00b2079c0f3022106c606b80f70361229609a81cb02fd222e09a81fa8a070d1c281830e90b70ea442d43bb872e0eec1bb488186420cac25d413b82ee04ea1ccc4b304c105d60ba8398898f0a7c22684fc83c7131c0f1403b843e0fca01cc03b007206aa436c18311010e661cc814f8076053a2a2c23b047219a21c9c23d0cdd00d601a839282530174094439387260502284c3cd06ed0e1607b83430211082621c846a840f082418d820685070334111850881530084054888a804f0e14013828289fb0b6c1f6854508de0c5c1af84fd057d151643685449147033c29e4077800a01da450c0c503d922760e58264912f01a4053421981ae086244ac33f06bd224619f82e706bd222e0308076911322541b04887846a206a1c1c3830a2121861a0835e8117022c0468014809b013c02680148d5b047c3564837911220e23f9c4450fcd1fb607f81188fc70d441ee846884330d24174806906be13dc288832909ba1f4c1588219061d1f461ee82b88f9b03fc19d475181ca14223a5c29f05811cde1f6847487e7033c07b83f28d5b0924350c08f02351996126847a8cc7033c3ac465f869203943e645f181ee20aa2d6c3d306610f861b883e08b57092c23e43f381d20fcc41c45a787a6062a2b3c0e107e620aa142c02f05090e0e26e82b0802f0e0c00b44d189a20d7a2b1c0e501dd157613c830c8ab7072c0c8453f8e961cdc0518750800300043514505819a142226cc0cd112d134629f850e81e71fb444640dd808203ca06dc0dd000a036a258c2e900d213da01fc0cf0a11000631880010d3e17d435386a5019e0d243e084b10a22144c33087d309de12ac08f830f084e11241cd803e87ef11ec1fb847c897b20dc13244b1821612c40ee81208963224440d438181c203dc06783490fa20c3c27f85050fae12c43f1810e8433109c3f941b1822212f4187400180021a8a00dc0cd0432142200bc3810661000634f80170c621014000801b03621f0435241b1869214443e984d10362109c21c84d9061d06c612281b10429136606b85f089a314443e98245042a0d24067830f084e06c60d88448807f16a444586a1007e1ff20d8c399066209941c081730761006e35283490f8214443e984d1084e11241cd85f50f82109c28a85270d3e0cc41df866110361a8411a82ed03620992000c01b023e1a941a487c10a221f4c00084d1861e033c2fa4001884e00042fa445787021122000c7c10a2a149c14780010b4e0bcc19883bf0492112413283ad873606c60d8841480031f0428887d30692033c18685150a4e144c25584ad0a1e0d5418180e5000203b4084844909a20cc41cd82f301462182147c24d1019006e09086a506921f0428887d3003617742ad855d0cbe033c29e830f0d02109c2248663075a0ea443284570906199200dc89f0be9005e35185f5002e18c414786a50d3e198408f86a90d3e1fdc28886610692033c3e9830f061a0dfc137851b0946144c255850f0fca080c21485630b520bcc26c86ab089a00fc00d80ec89b3221c350428f802e18c4352869f113a033c3fb8513095616a434d80e501da00fe02186a080370c6c3f3846f07d20f9427584d9047d000607d80f90656033c1a487f70a221f4c186826f0a2612ac28787e506aa0c0c07280ed00361344021803f0d5a159c000844508de0c741f483ed051d13462d684d10b55227608f866089a31114148831c802f1a8c318810b024217d434f889d0406089c35286a9045e005a113c2470ffd005e07080cf06920c0c04d80f706b61fdc284850f0a22144c3eb84ad0fa612ac0878109061a03b402c80170d561aa4226832d055601b424b86a109a2011c113489d913a1a7a44fc8011035227634d86a501ee22744008838913b1f5c28787f6913710e41328417882e0cc244cc0d3112f08640774895908e143a20bc4170891224e13a833a83b307641324891846a0992447c1c710f1029628d84a30149223619e835e91171a8417786a491131fb43e048878086093423d8339023a01e405281b104c922161258883880211f2440c14b002921fe0a1817a90fb) (ReplayFast.packedGroup 6 0x165c42e83e306c501ae1b9836b08ba0f7c1e282d1067e0a7c1af83830a1e144426e82ad003e02042bc806b07c60f9c1f5810d01ee1562086c2d1053e0cfc1af851109ba0ab4280850f0fae151c13687c30ae6236c2a8844b01c20e8c231810f060a0c1c1bf808311cd020627c835704960a8c23d87b30e96112c086831080d70f1416881e508220a7c19f835f0a22137415683790706007c28784f910b20a2c3a58081082623bc0d983a50a4a1234116806a85f7164c1b9836f0806167c2bf83ed0afe0b4417d87b6852f157c2bf800f00260d8c1ce857d0af615e419f88c70a1e144c3eb87e509de12ac0e484870b3e0fc41f788890ae6154411d8547080a09b407088b7087e0a5c01e80470a761582243c0550ae60f642ac439d83ba15f4463850f0fae154425e855886c715f4167c57b059e13e43ce42d5845a15620e9c1d304c909f619f84c6834b0fb4222846e801f003c009c57f0af615642a4855106860d8c28984ef05ba010c41085830736033c41687d4801f09cc424857b0ab215fc16a859305460b6c2a8854701360aa4136800900260d0c3fb81e50a1e144406c858309f21f4c067830f1232003c1bf827d0b2e10a40d242a387c60fb42d5859e834b0b6c3b6832905420a8c27b806d08c2125c208839d090d003e2c9857f06e60dbc1a8800f0b3e100c0d242d58aa215fc2bc89090ab2160c16a803f044a08842b0856d045a165c46e856485ab15642bc827305aa164c424c7bb0ac90b56070855f0af60b54299850f0fca13e418d88490b3e094c406822d0b2d21261f68848921315cc2ac8551043a039401f8582917f08d443848b587422082446c81b10d7038412d803e90c3087401f484d819e158a0d2c3ed0ec5046e42681a50235217e031884e801f0a3c0074829846a23223efc3a10529003e229800e8f770be403989088f470924132479f83a212f2350c11f049a1a823cec50f118d1e6612588ba8f27217c43843a385a221ac2878860852f0a1c16a882901e20a5c1bc822507451e3612682668e6b047c44641d7823e1e4c0eb442d885a242a1e7c3cf117d0eb621c83ac813f027c39a4785846a1fca0ebc439115a229c407826b087611241f081d7005b04ec40e802c8e8705843ce401b81ca006a28bc2db07da145a0edc1db075e107221ac1550f45109621a84248e830c3c48c836586fe0d92239c4730fbd1cf611080d30f7d197e10e865e8907120c3c681590f09120e0aa81610f3107b63a1874102a61cf209dc8a103da0804002813a82ef05dc0fd43e188aa120c1f0479788721e5a030c0610f751e5e20b826a82cb1e7c0b287969127011c078482b81ee22d2081c0e51055003e00780130206224a276c047019e13b243ac2e910e9215608f88548acf03dc2b348058f8e158a0b9c1731009246e04a83d68a0b08842824473847611ca489c9130ab9213642a83391099223604788b287e708dc10e83f285b30a1c16c82c28a2f145c446442588aa1092424c8490ed92466067830c922f08ec40d48d391a61fda48ac03301c603b2489c4ff09f20b3a488c1d1023e098a187c349061d213e1a480cf021112f607b84bc8e9f0d441ee884e8a43089406780470a4113962728360813b027407643ad915a112413583bf07591ce63a7809d0e7104be0978131035506c607080f701ae159c0f981b08203040408b4317862e11ba134c24904d1243e0c9811a921b06ec135489587a622b23e5c13510b605ea28bc7cb0a1d10ee21d845687670b4444a886b0a1d046608c8517023904a61d9812892130f5415b47b5845a1aa22b1c21d0ac51ea607f81168f4f026409288b28e67041415845218a42157232ac3ed0f95102e19e833f068619521a7c34d069e1cca1c3c34b07070a7c16883c507060d7a09ec3870279102620587a908121e9a205c40d08161ed2482c31905311f2e27c87e512091e4e12282668f170164036415d8f161e4c0ae87828a57111410641e58a561f2c0f2486b86ae0cfc435490585860b0418b8848916b033c2b3411384761f943eb81128a8b22d42a24853862e214c16641f58682144c25585110a02118c48281f50f7d211e11d83ed08e51b7611b823b0db913164238908822b08ec26241138226045419583149217034c3ea47f18fe20792239c7d70fca11cc23a832b02212426287835e82fb051c0be49078f8e03b2482c1f308c5240e20088fe86cb0d94217453b875e14ea191c4a709561f5c289832291030bd405f482b8082240a3e4c2f310e912be3e584af06470d84191882a847b038411e84451112220419187c88a17011c2854903843e03c2480c0e10229234e469850e917304cc45c48ff812623f617a82a705910c2e19e830a8a6f0bbc021853691f70f8c20944d387b6064225fc4d3097d23e6121887a816f02e405b841c8f9f0d0c3e7838487170b9c1c5430f819e0c3a46ec3dd00e6237247bc1cd0ee117fe11485fe91eb08a435d48f385da0792478c25f0ee123be14381e50a1e13e442c48d191a21832476c0e9046e045210bc133025e085a45ac23b116923ae06a87d8806b056c01a4195832a0972474c22f0d65237609a81cd0321219e43382ed05aa1c22433c6ef05b61bd225dc341097514b637b88dd0e010d961b2852c859f0b3c43348e781021f62472c34106c11d9611686348e7708a4115864c82c7))) (q (ReplayFast.packedGroup 6 0x118c2138201026a060c348421f8c22160c2c082dd0df60d34135824d0cca0be423e83390e2221f437882e7043e1b3c2858690860f18443878677103608d445d86a2860b09140ba42fb865e0cd423342f9849a0fda147c28f08b619dc16a86ce830706d40c141d5823e07440ea41838082225a026c5350a460f0c0c181e7009905b60b6841485ef0d2c19487110fee0b9c1e2851109ba1cca175c1c510f10b76154801b0e1d0756122826283430914132418d848622aa013c2f907aa1eec03981d5083a00c401381a103190b3e11486b882a7054c08642c380ea230211fc4db047d076e166800e82db0e6c452401b8c8e18440ed86e50df6006c0b68283845a1c4a0b6c2830cee0b0c35c85810b0610e41278119042a0ce40a6816c858708a437242838dca245c16741db8c22006c37d81db0e260b0c1418245042207a410a85830b02239428d84a30e6a15040a5814d0b761a4402082dd0e220bcc0da86a3014a029c0dd807900c60b641eb8377026e134a16ec1d30d450a0e0ed82828587076c30887130cee03dc25d823505861ffc09042d9879a06140c742c391921a8a141c1f30e25076e308801b03b609140ba81db01b61ae4104c0cd048a1d7c11182650d22072c35141db8cee206c0b0c23502c205d435c416181c20a0c47c86908037076c00d81610e26191c11686e482c3184432386cf0fee144c25581610cee0b640728208843f227435141618b06160440d823d046a1c5410f847d08f60ffc1fe845902c1087e07287f70a2612ac3488209843e03c402386f08037191c10481db00361b6c11786b0849708d4409420983b61754310822f0bf9076e37d81db058608243234159847208740ac42098d9e1fdc1a886e50d460f74104824b0e29082628787e50fc2112c10442c38c8e076c16187f70a2612ac16e84d90d710b7636c82290d610b0e2ea861b045217f20edc6fb05861b3c32386110fee144c25582d50cee076c08f85bb02060b66348824910f5076e16a86770fee145429381d703b61c442dd82f307590b563fb850f0fae21cc167c81b0a3e1c52161c6cf0c8e184400dc01b0d7109ae389864703e708bc35c41db87a222b20bac89b087222b42248265042a10ec0b9416b808213920acc15904c20c842704161886607ca0acc7e1043a123a09ec047116904c609686b2805700ac09e412d8eca1afa05bc437066102ae20583608023077413581310b4e04b41e9818f00e20cc440780b9016e02ac20d801102b20e341fa843c82b309ac0ee813107a6063c40780b903b5055635285f50d361d44318401184ea00420a9c15902c205d40aa87a502a61e820aac1550e8505663ca879102d6056439f81750f1109ae0ee8259000209aa0b3c1610f2a1e440b5873e82c3059c3a381610e89059e0b388768263203c098825900010b06070830f09fe09943eb88be85470d14283413187a60cc409881dd04ca067c0c2841b08320bdc00782a2816f02e405b839708350046160800e800f001c00880d91171068605f81a108350b0617b82c685470e9c21b416581c2059208dc0430cb9029617980a50f7901de08d8214801b003403b428d81de11ea143c08908da1272125c45308d1091e06d80c503f507ce42d844881df03bc12581f311d203bc125822f048e22f435e4247851a07cc35982470cce1aec12585fb080a1ae406d80cf0eb2047c2d782f30ec2020417f424784960a3435d80f7021607cc35986b90f82143c3eb82470d3217ec06d80cf0eb20a1c0904247846a091c41c86ae851b03bc117824b8ba207cc31f8649110a22f412580ef0c96191416d842d0c8d092e0f986370f3218ba087c4b908c503be229864d01de16ac08740ef88a603bc30b410f83e6114c37540ef88a61c640f9824b021e0fec20080cd08ee114c146870b0e3a0b6c29985130956136407786d5044608540a18694851b114c19c80e1023a19f2087c07907c6114c19c828d05460b3c299850f0a261bac38585bf0fae13e425582c30582136418c83290daa043c42a867c859f0b3c1fd84530e390b3e22982db0e150a8e146845300f216fc048867d052f038441f428d80f210041f18453051a0bbc16e872a851b114c299850f0e1613e416c86f6849707cc22986c30496114c45d86a8850f0744132424b88a607cc12586c283e7114c0f986bf0eca07ce115845311c50446088883083e307cc0f884f484e7033c30b426d85de0bcc394426984d20bac17385c484d3170c1798726818b031406c41e5867e21d20e4c343069d05b61a883c8825f04bc4364169847623820b2c3430f25057e1e5815d829a08520abc601019e18e2086c157021a05740ac815f0f1d055e0ab816502c205a43cd41578f061e040b68786821b054c0ab843481ab126c249408184aa220a035c05901061472025c34900ce03540844013819e13d2007c58b002601ac007859f00961a842bc404b84aa203416a8596801f15fc007801300d615f4040833f059e0fb42c9857b011e07241f182d1013615442ac810d009615cc12782730b0609e43d7410d846a08e40d78573028615842908582810315fc2bc82cf023e0fb41348592809711141ab80e5043a0d7c268835d0a1e144c28d8325099612ac271831d041a158c1308287051a00d400c815b009501ae007857d001e004c14b855f0afe0bec2c9809b00d6) (q (ReplayFast.packedGroup 6 0x6dc0428349019e24643aa875704ee01f4127817b0a8222cc3d388110fda085c19b81df001e0bf404a80750fa101f63e085130956213411486ae80f723d4025c0090136096409281b7010a009c1a4812902aa03bc3e082f30a1e144428a84ad0fa6149c0af854f0a96178c2fa80f7047611cc3f5811301e609fc02583e507d2113c03e807b01ce17bc3ec839f082a0df41bd830a82bf026c12c81250692033c446866104fe05ac32d41558e361864446867e81df11740778612825302140f7800901360d240c9815f043e05542fa81290c0505563e085130956026c12c81250692033c426815504fe1a140b5c22502d509fe21c88cf026a06e444580c50052008c0c4825d033306640bc421f851e184a0c9c259024a093c4598215032609720afc02702be1f0428984ab0c32213436b415f804e0a3c312414b849e084410a81e70296246a08ac67104f219ca004c08508ba009c1a48259045200242d086130a9615342a8854f0c3217ec2fa81bd0f8210e428785130fae13bc0948603084a07940af81230bc617bc07b84730476045442381b307c60f941f48871089e183c3b788ff043e0c64184860d0c160b9c3ef41e5849e09fc0bd41298f82146c271850f0fca17ec21c854f0a96117422282390fc2207c23a8451089e17bc1f488cf018e087a004c08508ba0964004812301de22340948013032e16943308427037a057c32d81b3044a1daa0afc1350786233c027824681df033c114802704b21c6c35285850d76162433c80ef11ae038436885670be2089425b869309561fe41e14009819e08a41a48259051e1f040098511084e1f4c48c81e50a82093c0bd882706660ce407f846b07ba002435b82790d69002610b842502be00242a4856101b206f40d982250eb507963e08513095621341a485110fa6033c2d886af02aa0794342822509ca011c36541e591ba0792147c22908ba009c12c86a50e36161c2c585850d76162421c80ef0da20a16127817b084a09fe0af87f482ab1a6c067821d02a907e628c81f884a306e446540ef86b20c0c0728445109a129c18e8239043a132c29583950cbe082c21084a90fa61f941a4822901de1f8210fc7c10a221f4c27a83650619055e06b8156810b08b430b871d010a09ac3e080130a26109c27784ab027a1ed4224839b0dee0bb43fe803d008e0f0c34a4085810a185a0bdc24f02310526116871e826705240bd40ef88a21d0203bc7610ec610343ae405587b6142201bc7d30ab900ae0c5802b031d009e01b80ef006e015403b8037004e07cc1f98381084e04cc22487ef0ae611641d541f3841222542fa41978452199a077c0ef0fdd009e01b8055104a009a03bc197006d009e11682090f6a01dc36a8027043a039438084cf0ded07960f286cc826704cc40e419780ae209410f41958eea11e209ec259045204c2055c2290bf501de11685be806f00dc03b813d04a202aa09ec3490c260d8428785130fae12ac0f9860280ef04f401bc03700ee096409281970252094423e8195042904a60678128832f01dc12c812504d6203442e82350cf2065c478882a82531fdc4468128839b08743bb407784b20494404807683471b4c072821d007e1c5a03bc077045a021638c80850da901de12a8076833f219c38b88670de6219c16b870680bb1c2c37b89130e0100de01b805d027b20241044091812223f202ec05d019e04f43fb85130956158c11688090da904f611688090e31017602e825301572034104405d84a62034055819f0346094c40689030a8201743fb851309de219c11686f70e1604f434a41a785ae04f20d1c253101a08b438040ab84a62034055819f845a1c72055c2a9019e094c406805d05ce20ec116852c80bb094c406826a806f00dc02e880d046a2114055819f0bda179c2f081cd036617742ed822911ba177a0cfc0cf0cf21fdc094c5130956158c33440ab908a0964091880d046a114c07b828f015604a406d85ff0eb220dc06b85f8825308d421c881707ba17dc41b85f28157187441b860480bb0174104408581ca218202ec21f111a09aa01bc0ab006e178c40680f7046a094430188370c2500de055880d046a026c16a80cf04b2048c3ac80db08721dfc0f7875910ba203422e82a9108a068c0cf81a70ece1da43a9805d006e021424f849d0a5e0aec094877d050a1de413f842f083e1084450877285ab0964415881b044a097c3528693024623da0e6c2590692048c2f5877106c2146c271881f0bb607342ee428f84b220ac40d83f3044a048c34e8687039a23c2055c0ab04d708b438c40ab8156087e116867c81570aa4055850f0fae082443585f0841308b430b41f387b221342f141e58692180c36582791231075609e804708ca13c20c1c2e705c21cb206ec22301b9058616682fc80d3191c308870f05ba1bec3fb85130956060c0b0867700d2036c35c84d904121b3a034c1610cee0a3c38a87f70a22137428787e5115a075c18283bf0b761b3c03482e903ca1114437869108e208d443d416185aa206c0b086ce83071c3c16e8713060e087c38a81f30df61fdc288844d0d46137428787e5069a060c36784450fe611bc11a83e303a62324388811f05ce0f1413e85bb0e0a01a404c82b1053a0b320c1c6110fee144428086a30a36128c1a6824503aa074c2dd871105ee0ba425883c5018e) (ReplayFast.packedGroup 6 0x21635680e280f70024344402d80121b7a013c0a3005a041c013807b00121b2407287f70a2612ac0e686e5039e0ebc09a80cf0ff205fa03dc027020e1fdc28884ad014600b400482130af206fc127817b02ba01ec04c80f5079e04dc0c8885f0dc9009e08380a3005a042406f825501f200242ba85790fee14443e98343039a1b940dc81350026108c013842701b2008c450822902f20da404240df80121b24376844500121b2407287f70a2612ac28887d30a1e0d5406f86e48213041c3fb8513095613bc01680090a821ba434486e50026076c36f4107805a038e004860881bf00240f986de81470024016869e813307a4108402d805a071c3d1409783f2218a042c147033a0212016c0970f3200b204bc02d001200043c64051884e237a016c20f0fee144c2558051005a025c36980e502261fec37a409783f21fdc28884ad0492084410b815d042a07a435381bb0226164c0a58137045208040cd8029023a064407a8055102a1bfa028c02d0d5a16f2016c02d00a1012e1a1804a80ff026c0aa406b80fe01aa03dc2130295019603d812e80a307fc10780510d560bcc3fb851b0946144c25580650dae039408987fb0df101962cf859b037609240ae854104221a5c0f4814b036a010409b8897014e082c381405183fe1ab410781c10fee144c255810700a21b5407281130ff61bda028c1f90fee1444256850f0fca092408583430412069409a811304020144032810901ea0472032c2f30fee14542938513095607bc031855b077e019407280ed007a028c0b6406580ca019c3fb851309560d0c00485710ade1b2c46287fb09ca038c06f848080a301e404b809902d6014417f88030ddd06962268685088a0694425868f07c6026416683370239082617987f70a36128c28984ab001206d408180410ae215bc05280a700b2019c08980ed122a0c6c06f8489047e1f9a083c1bb05e61fdc28d84a30492085c0ae8541042207a410485970d2a052c0da8041026e225c053820b0e01022617987f70a36128c28984ab0a1e1f941a18355036a01040528897014e016408380ed122a0c4c18d832d08de0f941f6808909161282104c249042a08440f4854102ba085c0fc81bb0fee144425682090ac2052c09b8229022608040cd8029023a064407a8055102a1a32104c44d05e61fdc28a85270a36128c28984ab09de14443e98355036a01040528897014e01e402c8067023a03d4034801301ce10ac0db846103b60a0420984e707ca0fb415241c1841e07fc10482490686002434d87c90d02070400082628413092410a8209001200020ffc6ad0b82083c0ff821e845304dc1008029031107fe35681ff045a16fc3fb850f045211343f285b1088a069442585b907c60b2c18082a7059908b635681ff0b7e092410881e902ba085c3fb85110fa612b42878355089a08a408e833301ea0cdc034884f01ce06dc2a4806304ee0aac2db8055057108a603c809910ae16e210fc6ad0b5100b6124843910460c1443d8265002e06ec04f802c841f092413281bb0be9082e031805503210826124890f04c507fe17982ed0b6907e6213801300d107ce18180cf01ce0c7414880ec83d709cc32641e589be1b420a9c0090c9d053e0a9814f02cd078634d84df0cc105c61d0804702e1077e1e2864283b7011c17683a10ff90736364868911461b920dbc303068e12920d1c44d0c9905a62a2816880bb1c2c38983ed00b9065e0048628832716cc00485a282d31bb40b483930cd5060e1f685d282d70b7c32a4165917210ca04ac2750129027e218809e82bf0e2422b415988a61f8a0aac2f104d1052622a8017077505060ad8140827704ec09ec2e904d904ee09d82e70b8d04ee2e582ed0b8504b631f864f047218ea08dc2e30b91011608d85e5008a176a08dc0410235045608a8676825309e43204119853e0fb41698359094a13ec2a18317057d044e067806881ff092448840fb8956136207cc0ff023103ce11c873681df1cec09640e786922462050c13b03d5027e1f08330811714fc39c80a1013d02163ba847e80f709d40ed401b829a083a004c0850036002403d82ce8037022c04280090e1e006c42286770e2a245c308401b8e1e039c00d83430cee1b7440d86230c3e181c17384c481cf0964091870f0036203411a834303060d7c28787d701ce19b40e685e881cf05941ec8606815701cc440408b81560024167825901161b3c10982830b0610e421281e50d45022e3088239088a0874072822d0e1e056404587f70a0a1c4c063850f0a261ae426584ab0d4610e4105852b01e207840ad81ff026a1a42055c0090e2a20240424095858e003a045c21d0ea10216004828280fb003c045402783f207ea004c009004e01f411481f30bf501f612c80cf00fa1f6c21388630b5a209a03ec8f5112a1a9203dc259112a10e44318826804f04f410480270012052413587c10a2612ac27785110fa6143c3f281ef0692033c009891904de09dc11685950dee14b43da87bb0b7e0bbc02187fb09ca1ff418d825b11a60c541c88451089e1d02004c009010a08a435e8259087201ec2c9858f00fa0a14353407d8e2e1854446867a80f7068c30a404b86520cac07d80f909fa0a1a004c04b01560024025808501de22340cb4009809602ac004807b0f8214443e982f30096036c04d8259024a)))) (q (q (ReplayFast.packedGroup 6 0x13e027805880db01b409d85c502361732041c3a902f901fe0dd826504920484486406d827a01fc39782e50e6101ae10b81430a4607a43e54067840207f409c883480cb0b0c0c78065033a085202fc0d10192121202ec78503a50146151805110c9016e1e2810f11210166000864c804704d412382290046066202ac0550585013e3e085110fa617444288634808b01a431d864f0fd218a2020c0d309c900ee36886790076184a01fc67903ca1c6a00fc719045e1aea00bc6590c56175c11e863c8027038440c8360800f03844838360800706440c7813909290006034800100061f0400380f7004e026c09085f5002e099c11a8012802f009c04d812110fd001e28984ab0a2212b428787d701ee033c0708843013a213a001c001004e026c090800711aa01140014007804e1982000c001117a001c0138001003e01a401f87c1002e143c2e085bf0fae1f9407b824b0221005e0ee8879002d00fe01385a5004e00fc33f81dd118619a42f180cf012e14f432d403f804e004433e81dd04ca178c11a88e5019e025c3f385130cb60c6c25580ed008e19c200fc01102421e5a009c8370c0500060098001004e007c09085a1110e099a00fc227002f03dc03487c10a1e1f5c00b8801106d005e301879f0d35004e00080270f321982000c001000f01a401380db0f82143c0038017003e004c0908662802f1f0428984ab0c32055c00b86c0803f009c3e0850f113e004a00bc1f10f7d001e01385e30cce033c025400180d2009c0038001104610e400b87c10a1e1f5c00f867f0c32170440d8235097a05d40e88177013e028200fc069004e1f0428a85270a221f4c28787d708720bec45683bf10460e6c003801301ce00fc2d2855f003e04541a882f508ce0524162403f81ee206c29484bd046a05d40e285b0803f19ec33a82db100d004e3eb85e30b4203dc29482eb0c0500060348027008200fc3e0850f0a22144c3eb87d30956000433e861703d6038442180e70f9e03b403c8063038a00f405f82f50a5900060348027007e1f0428984ab0a221f4c256850f0fae0104181834306aa00040e8801f0cfe186407b80e11086033c00980e7109e03b403c845f00c600f419680bf05560bd4381401f80d20104003803f000207443e08513095614443e9850f0fae0af4181834306aa113402e80cf03f2039c02780f710861f3c196891500b2007c1558066809f009c3e085110fa6001c02e80e7009e0aa408a404f804e19ec3e085110fa6001c02e80e704ee004c0678513095613bc15e867305ea01cc15b83bf00b6041433882ed03b61d3432d8135048e013c41e405b802610ac3e085110fa6039c067844d0a2a149c28984ab095a143c3f2830306860d54196884f003e016c0368497092613a415287c505020f94425841106360a4c076405d889a009c3e0851309de143c3f2830306860d5430a85e30aa203dc3f487eb01260cb43018235009a0a742f788530c160bb41d082950532234401e80aa807f01a4020805f007e0aa4035871d03d6017438f406b804e0c0c035867f0c3203dc009845f076501ae181802704fa113433d80f70765017e01387c10a221f4c1aa80850c1e1c3433a870b0e12033c07380f7089a0b9c27b82ab036d010601381210b42169440d88290b5100fe0f78069004e00243e0850f0a221f5c25687d3011200fc020867d0c2e07ac42180e7070a08c400f84d509321e2a01fc0270f8214443e984ad0a1e1f5c004867f0c3216642ce80f71036210c07080cf01ce213c01f801f00d61e2c0608493040a135c1204041804e1f0428887d3095a143c3eb81ef008218542c8858d0cf6033c00980e701ee21cc42180e1070a10a400f806b0f1603040f18496808311343e085150a4e144c25585110a021f4c256850f0fca0d0c1f682db0a2e13f4425805f04e20a8418d8443087e029402080cf0026039c01f80ed08c200f4208839b02de0a4c452868a8083009c2a585e3010613cc24c8041070a20ec00f806c814b10ac1e040898d5200063558027001200040c681e0810b009c3e0850f0a22144c3eb87d30956183c33a80cf01ce210c3e78059122a007c033c06d01aa021a020c0cb11d5009e042802700ce002402080de810b0214020802700ce033400487f70a2616cc25580dd01e9019e02080e2804f009c0518041804e03ec06b80270082033403480db009707c43af404181ae010404280270b5e019c04b87f70a2612ac0254067804e035c02080850d32019c0e587a280cf0d0c2d786bd0d061f24357404181ae0104122821500d2004c0d08427082e0cc4224815f02e5010606b8085004e01042df87f70a2612ac35f80cd09b2037436a85410d290106117804101b2092406b87f70a2612ac01381d9111e012e34181030d5d010611780270d82036406b87f70a2612ac0138041020e1abc07287fb0d69010622680d70fee146c25185130956009c0858541020e1af42b585690d060bcc0da8041014a029c48a806700960222083c11301ad03660428027045e16ba06bc0d900d2035c04285a1045e13d430b84270432183419883dd0be903ee126828c81bf1fdc28980fb0d91036601385fa810b021435680090fee144c25580df01b2136436440df8d5a021400480d901be03d62a0868881bf002406683430446139402386de81b3009c051c0090d65) (q (ReplayFast.packedGroup 6 0x76194831f10821f0a007c00f0039008e00780228177003c05d4025801e0092077c00f02d103a6007812281b7003c31f40d9801e15da066c00f0d91032600786e0816f003c30440b1801e19ba044c00f04ad01fe00786ec8093003c0248644805b01fc0164083814202c40418201014a022204cc0a10195000e0ae809900050216025802a805b003c0164067801e049201dc0e9043a0e6200bc00f002d00ae04e8067005610641fc805d07ea0214048402b801e019c04e805d075e0e9c01580a5010a00ea033c00f00ce00ea048c00f00750196007806480d7003c0c94065801208ac06c403b826203bc01d404980121b8a01fc33d019100ee07986ea806b01ac0f481fa803b05a405b812c8033003c3278445040604b406c80190fce193200cc00f0c7e191c00c88690ba200ec31640198406192c007863f0f82146c27180190c5a00d440f821b0c5204b404085d101ca03ea00cc64b001e18fc3e0851309de144426e850f0fca1f5c19e80ff0b46080c2a9855702a20064327812d088a1f7423880db08ea18a41938451089e19141f183e90122190c00d8641019a219413d82af055a13ac00e8407092200c4286829b0512012200cc0190c52003c31f87c10a2612ac10185d10ac600fc06380d904aa03e405084228033003c31f87c10a2612ac28787d706aa154c2ab8237106e23b407e81010206174403287bf0032013a081c00f04be18fa080c00f0c7e1f0428d84e304c208742e840ff801e18fc2e880e5043a14dc3204041867a010207dc64b0c5a1904068864481ef00242e840f5877a0ed402c40f3845e18fa034c0690dc903b6007864d00121baa073c1830bb1036606c86368147003c05140e385a220ca06fc80511c90376112889281b7111407940d984b2028a06bc3a9026503560a8814e81a30b5c0ea40cd8252191a03fc0090c81000e03f809d000500b60168650819710e410040c986be1f1c01f4023880a0b9c16d802307160b6c39040c1801218ea051c0a30c6902ee32480090dcd02de00480270dcd00060ac800081630944000402b8056000203fc07f000102be3a7800080f701ec00040ab8e4a0002037c06f0001017e02f8000814f0f34000407580ea0002052c1850001028609a8000813f0f1c000409d837e000204bc189000101c60388000808b011400786e880e701cc00040038006000200ac10100290116004864a800701140014095808a052a044c04502c9021e0228194810b011405b407f808a0f3a03dc0450f9501be022806e80d70114219405f808a0f2a00ac0450029017602f805c80cf0f4c00040658f821f1c39e405f8012155202ec00f0ae9016e0dc800080b3062c0004055803223b201ac0e9046e00d2027c0e1046e087419180f0809b06f4000404b912a0002022c00f0af200242ac400f801e0002019c1270256081a00cc0330192006418180e500be122424f84c10066132c0438045063a08341458140808b13242608441088e06040a08206807f039444c4031867a0d8428d84e30a2612ac28787e5099608e4222856308ea034c018403b844a0cf41b0851b09c6143c265823901ca14ac130815b105d00de19e805a80031a94318800900021a7a01ac4b3103d00c63f980e5043a14ac13080f1046612fc01a40258e46002432b40238012194a00fc4090f561ee420787b6802f01ec3164011807a001a007c07f001e004400b871900fe074443c807f002e007c3cc86ad007d007e324801780fe03fc00088a90f32003c03f801f0022005a00fc8a90002003c31d879900ba193a007c07f03a2003c1328025003e10e401188ce803f01fc453811f003e19e400f80310c250096454807f03a2099411a88a7023e009400f803b00d100c6012800f00fe01a40e88265046a007c1608037084e00c201bc0cf036200dc2f8403b80761a4a018c07307ba1d3c0188190806f1b14363803709690096324801f80fe074443c8001003e003c03f802503ae18a2012c04b004a174200fc07f01fe012c00f80448097193c457800e808b18cc313823d0b9d007e00081ef00d2036c02580d30ba1003e03f80ff001d006e32582e70c85003e0228719008a003c00d8799003e19e40e480f70c261c6c01f87170dfa090c10b807f00d2162c226830302321c1c049804d0d261bcc17183a109d90116000801b8c92003c3cc864d0c520d042e8801b0c6a2394288850100fe011412182170c9e068c2ac864b0c8609f41e2864508c6024c026862d00d2239428984ab09de076c32040458c9e009611e863a8037193c0d1862911ca07d40ef864a801f016438c807f121a013c02280590f32074403982d9007e090c00d806b078609d400780bb0a61006e01f861300d2033c38d844d00d2090c03f807303a20b64466858b004a04dc032805503ee006c2194065818a14e202ac137048601fc03981d105b223340fe806703ce053403e8065030e06a2012c58b0d2601cc4668191077e0f6c281842703f608040f480c500aa00940a6810d0de60e3c02381af11fe07b4058819f0905016600080458c92013c03f81d100e624343cc82d900b201fc0e88085008a0f0c12180bb015e025403540858ba2239428984ef0a1e1f9403f864f034618b43258641008e069c17683a10c8a0a64153809310a5013e00f8649003e013c034401f8002007a03ec09300f9) (ReplayFast.packedGroup 5 0xa00ac04503661e92007c0270f9e00e2000c0bb00de013400a873b01da0024323802901760004019800f00ae00e200ac0bb009a0214000400f801208ac00c4001808a01bc004800101da239428785110fca13744588035001e014c00d801d00c6005200ec3c506820ac41c3801d0092020401c401581da239428787e5116200d40078053078a002400685150a4e144426e8023007a037c0638029002a012402c8647007e0c2401980a3006e00e402d844b04aa005c23f81b311f50056040806100a9003e10e80ed001a008c01e80df018e03940358021009200b4068801700b60192000c00f000200e40048809006a00c43234001847a000401a400f802a0114037800d043a039400480530036224419f835d0a1e00f43eb800f007600e40748901009f01e4027403b801220240368018801f080c007401580de080c004806b00360054007c2370076003a00ac009002a028c036c03f0c8d005600481ef002a006401dc8090071005600a803a804301b4030802080df002407f40518142014401640678136019a035c07300d501b617a806a80c3024c035405f80e201aa02dc05b010500ee11b803a80b30cfc071405381920024321404d81ee02da01cc197016100d60a9807e80530364004855680472394072821d1031008605f806a803f07ec0628200802b0c8c12f87bf018e021402281b30132005a006c04d00d500160a1805b0142001403d80d700690016052800480170ebc055400581ea00141ba836d06ce021a002c00d01ea0dd404b800500160234037400b80a60114005836d06ce0ec407a801e8017003407a8097015a06ac05a80b9000a0dd4037814502c6005a002c059012e0dd404f800d008a00a401083b901ea00e419982b500be001404480ef035a02b40498060800b0114002800b011e005405c82c900ee02ec01180270e921edc3d680eb01cd00e60108059076e0ee401c87cd011100e602c8097013e003401080f5035a02b4049808f01de011401c806180461ec202fc0a9016606b408b808880530db41ba837100b2025c01480c3076e0acc02f83b906a60cea029c09f00b100e603980968053025c0148021001a03d41ba807d03560db4037814501aa005a006c059014e016404f83b901ea00340b0806d00ce1dea006c0970042003402c80610846022a010c059012203d401c8097015206ac0a1802100a502a605380a8812323640b3801681170dc41ba836d00be0242021c0c101990096021804700d6070c00b402380460094169870680ab03a4027c0bd011601aa00ac7a9002900ce10e823706b620dc3e0803b095e037c02780fd0a1e13343eb803300a9))) (q (ReplayFast.packedGroup 3 0x274001806704b9007602388f305da0e8428984ef0956241406e4011809a001c00b8225005a011c05d80a300820052007c04d000e089401680470002010c05d800f06c2004c28980390986094c02b8215008a04fc0d98170801f02ec19e8014800f013406d802d002202ec0138039068601340038025001d00460678014801f02ec013803906860134008800e8037150401c4019814608bc11580da801b003400ac647001201a2006c04d002a036c067800d001f013405d8027001e00e40748063009e0a5a00ac0bb009a017400087c10086144c2558005001a005c1128015000600e407088930059000e04a824f00be) (q (ReplayFast.packedGroup 2 0x1d4057400d8006001c0008043009a038400d400b817600b4004804511e6144c25582ed009a202c07887f1007a034c00680a2801300ac00380010086002c001c04d0176001c0168017003a0114008800f006a089402380010086002402e804b01da068c1a088e50026143c28980390fca12ac06e8315046a) (ReplayFast.packedGroup 1 0x240768003000e0004021805d000a0062004c00d0006001c05d802d0012011447985110fa6013400a800b0442028c050843900a2007c0658053005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13782 : (runProg 6 (evenMask 217) (s13782,get4 s13782 0) p13782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h30 h64 h78 h87 h92 h93 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s13782 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1359 u92 92) u94 94),(R u87 Z2833 87),(R Z4990 u76 76)⟩,⟨Z315,Z1754,Z3317,(R (R (R Z5316 u22 22) u29 29) u93 93)⟩,⟨(R u109 Z659 109),(R (R Z2101 u100 100) u112 112),Z3708,(R (R Z5730 u29 29) u93 93)⟩,⟨(R (R Z1068 u23 23) u29 29),(R u113 Z2549 113),(R (R (R Z4530 u29 29) u93 93) u106 106),Z7399⟩⟩,⟨⟨(R u65 Z62 65),Z1425,(R u49 Z2902 49),(R (R Z5045 u76 76) u106 106)⟩,⟨Z359,(R u45 Z1904 45),Z3390,(R (R (R (R Z5455 u22 22) u29 29) u93 93) u100 100)⟩,⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R u45 Z2300 45),Z3769,Z5761⟩,⟨(R u87 Z1190 87),Z2647,(R (R (R Z4740 u29 29) u76 76) u93 93),(R (R (R Z7530 u64 64) u92 92) u128 128)⟩⟩,⟨⟨Z158,(R (R Z1594 u23 23) u29 29),(R u43 Z3015 43),(R (R (R (R Z5139 u29 29) u78 78) u93 93) u100 100)⟩,⟨Z429,Z2020,Z3505,(R (R Z5607 u29 29) u93 93)⟩,⟨(R Z959 u23 23),(R u45 Z2332 45),Z3881,(R Z6796 u92 92)⟩,⟨(R u87 Z1232 87),Z2745,(R (R Z4858 u29 29) u93 93),(R u87 Z1232 87)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1650 u16 16) u64 64),(R u30 Z3176 30),(R (R (R Z5211 u22 22) u29 29) u93 93)⟩,⟨(R u43 Z519 43),Z2060,Z3618,(R (R Z5709 u29 29) u93 93)⟩,⟨Z1000,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z4272 u29 29) u93 93),(R (R Z7282 u64 64) u128 128)⟩,⟨Z1254,Z2783,(R Z4925 u76 76),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1382,Z2846,(R (R (R Z5002 u29 29) u76 76) u93 93)⟩,⟨(R Z326 u23 23),(R u43 Z1793 43),Z3325,(R (R Z5363 u29 29) u93 93)⟩,⟨(R Z693 u16 16),Z2175,Z3733,(R (R Z5734 u29 29) u93 93)⟩,⟨(R Z1142 u94 94),(R u113 Z2553 113),(R (R (R Z4535 u29 29) u93 93) u112 112),(R (R Z7410 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z66 65),(R u30 Z1531 30),Z2952,(R (R (R Z5062 u29 29) u78 78) u93 93)⟩,⟨Z380,Z1943,Z3433,(R (R (R Z5462 u22 22) u29 29) u93 93)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2310 45),Z3830,(R Z5792 u100 100)⟩,⟨(R u87 Z1195 87),(R u124 Z2663 124),(R (R (R Z4802 u22 22) u29 29) u93 93),(R (R Z7681 u64 64) u128 128)⟩⟩,⟨⟨Z162,(R u87 Z1606 87),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R (R (R Z5143 u29 29) u78 78) u93 93) u112 112)⟩,⟨Z463,(R Z2046 u111 111),Z3560,(R (R Z5653 u29 29) u93 93)⟩,⟨Z971,(R u45 Z2336 45),(R (R Z4008 u29 29) u93 93),(R (R Z6873 u64 64) u128 128)⟩,⟨(R u87 Z1237 87),Z2768,(R Z4878 u112 112),(R u87 Z1237 87)⟩⟩,⟨⟨Z262,(R (R Z1675 u94 94) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z5247 u29 29) u93 93)⟩,⟨(R u43 Z531 43),Z2064,Z3635,(R (R Z5713 u29 29) u93 93)⟩,⟨Z1004,(R u113 Z2508 113),(R (R Z4425 u29 29) u93 93),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z1284,Z2792,(R (R Z4931 u76 76) u106 106),Z1284⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z2861 u64 64),(R (R (R (R Z5006 u29 29) u76 76) u93 93) u106 106)⟩,⟨Z335,Z1841,Z3352,(R (R (R Z5367 u29 29) u93 93) u106 106)⟩,⟨(R Z747 u16 16),(R u43 Z2216 43),Z3759,(R (R (R Z5739 u29 29) u93 93) u106 106)⟩,⟨(R Z1147 u94 94),(R u49 Z2576 49),(R (R Z4539 u29 29) u93 93),(R (R Z7433 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u124 Z2973 124),(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93)⟩,⟨Z388,Z1967,Z3458,(R Z5592 u106 106)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2316 109),Z3854,(R Z5828 u112 112)⟩,⟨Z1201,(R Z2677 u100 100),(R (R Z4838 u29 29) u93 93),(R (R Z7807 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u87 Z1616 87),(R u45 Z3119 45),(R (R Z5148 u78 78) u100 100)⟩,⟨Z474,Z2051,Z3583,(R (R (R Z5658 u29 29) u93 93) u112 112)⟩,⟨Z989,(R u109 Z2363 109),(R (R (R Z4080 u29 29) u76 76) u93 93),(R Z7056 u16 16)⟩,⟨Z1241,Z2774,(R (R (R (R Z4910 u29 29) u76 76) u78 78) u93 93),Z1241⟩⟩,⟨⟨Z285,(R u49 (R u1 Z1697 1) 49),(R Z3234 u64 64),(R (R (R Z5259 u29 29) u93 93) u100 100)⟩,⟨(R (R Z590 u16 16) u44 44),Z2068,Z3660,(R (R (R (R Z5719 u29 29) u93 93) u100 100) u106 106)⟩,⟨Z1014,(R u113 Z2515 113),(R (R Z4471 u29 29) u93 93),(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1319 30),Z2804,(R (R Z4953 u22 22) u76 76),(R u30 Z1319 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1416,(R Z2888 u128 128),(R (R (R Z5011 u29 29) u76 76) u93 93)⟩,⟨(R u87 Z346 87),(R Z1862 u44 44),Z3378,(R (R (R Z5432 u22 22) u29 29) u93 93)⟩,⟨(R (R Z773 u75 75) u111 111),(R u43 Z2223 43),Z3763,(R (R (R Z5745 u29 29) u93 93) u112 112)⟩,⟨(R u87 Z1185 87),(R u113 Z2605 113),(R (R Z4549 u29 29) u93 93),Z7506⟩⟩,⟨⟨(R u65 Z115 65),Z1579,(R u124 Z2985 124),(R Z5126 u78 78)⟩,⟨Z394,Z1994,Z3465,(R (R (R Z5602 u29 29) u93 93) u106 106)⟩,⟨Z927,(R u109 Z2327 109),Z3874,(R Z6767 u16 16)⟩,⟨(R u87 Z1228 87),(R u113 Z2713 113),(R (R Z4852 u29 29) u93 93),(R (R Z7847 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z1625,(R u109 Z3143 109),(R Z5192 u78 78)⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z2056,Z3608,(R Z5666 u106 106)⟩,⟨Z994,(R u45 (R u43 Z2394 43) 45),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z1245,Z2778,(R (R Z4920 u76 76) u78 78),Z1245⟩⟩,⟨⟨Z300,Z1742,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z5263 u29 29) u93 93) u112 112)⟩,⟨(R u45 Z625 45),Z2091,Z3680,(R (R (R Z5724 u29 29) u93 93) u100 100)⟩,⟨(R Z1036 u92 92),(R u49 Z2525 49),(R (R Z4516 u29 29) u93 93),(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1354 u92 92) u94 94),(R u87 Z2820 87),(R Z4979 u76 76),(R (R Z1354 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1360,Z2834,(R (R (R Z4991 u29 29) u76 76) u93 93)⟩,⟨Z318,(R (R Z1781 u100 100) u106 106),Z3319,(R (R Z5341 u29 29) u93 93)⟩,⟨(R (R Z665 u78 78) u93 93),(R u45 (R u43 Z2103 43) 45),Z3713,(R (R Z5731 u29 29) u93 93)⟩,⟨(R u87 Z1071 87),(R u113 Z2550 113),(R (R (R Z4532 u29 29) u93 93) u106 106),(R Z7401 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1427,(R u113 Z2928 113),(R (R Z5046 u76 76) u106 106)⟩,⟨Z365,(R u45 Z1905 45),Z3399,(R (R (R (R Z5458 u22 22) u29 29) u93 93) u106 106)⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R u45 Z2301 45),Z3773,(R Z5763 u112 112)⟩,⟨(R u87 Z1192 87),(R Z2650 u60 60),(R (R (R Z4757 u29 29) u78 78) u93 93),(R Z7647 u92 92)⟩⟩,⟨⟨Z159,(R u87 Z1603 87),(R u43 Z3016 43),(R (R (R Z5140 u29 29) u78 78) u93 93)⟩,⟨(R u65 Z437 65),Z2021,Z3510,Z5615⟩,⟨(R u87 Z967 87),(R u45 Z2333 45),Z3882,(R Z6819 u92 92)⟩,⟨(R u87 Z1233 87),Z2746,(R Z4868 u100 100),(R u87 Z1233 87)⟩⟩,⟨⟨Z247,(R (R Z1672 u92 92) u94 94),(R Z3179 u64 64),(R (R Z5213 u22 22) u100 100)⟩,⟨(R u43 Z521 43),Z2061,Z3619,(R (R Z5710 u29 29) u93 93)⟩,⟨Z1001,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z4325 u22 22) u29 29) u93 93),(R (R Z7291 u64 64) u128 128)⟩,⟨(R Z1276 u29 29),Z2787,(R (R (R Z4926 u29 29) u76 76) u93 93),(R Z1276 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1383,Z2847,(R (R (R (R Z5003 u29 29) u76 76) u93 93) u100 100)⟩,⟨(R u87 Z329 87),(R u43 Z1801 43),Z3327,(R (R (R Z5364 u29 29) u93 93) u100 100)⟩,⟨Z724,(R Z2176 u44 44),Z3735,(R (R Z5736 u29 29) u93 93)⟩,⟨(R Z1143 u94 94),(R u113 Z2554 113),(R (R (R Z4536 u29 29) u93 93) u112 112),(R Z7424 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R u30 Z1532 30),Z2963,(R Z5071 u78 78)⟩,⟨Z381,Z1950,Z3434,(R (R (R Z5463 u22 22) u29 29) u93 93)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2311 45),Z3831,(R Z5800 u100 100)⟩,⟨(R u87 Z1197 87),(R u124 Z2665 124),(R (R Z4804 u22 22) u100 100),(R (R Z7686 u64 64) u128 128)⟩⟩,⟨⟨Z164,(R u87 Z1607 87),Z3105,(R (R (R Z5144 u29 29) u78 78) u93 93)⟩,⟨Z466,(R (R Z2047 u99 99) u111 111),Z3572,(R (R (R Z5654 u29 29) u93 93) u100 100)⟩,⟨(R u87 Z979 87),(R u45 Z2337 45),(R (R (R Z4077 u29 29) u76 76) u93 93),(R Z6885 u16 16)⟩,⟨Z1238,Z2769,Z4879,Z1238⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z3209 u94 94),Z5248⟩,⟨Z579,Z2065,Z3651,(R (R Z5715 u29 29) u93 93)⟩,⟨Z1006,(R u113 Z2509 113),(R (R Z4427 u29 29) u93 93),(R (R Z7333 u16 16) u92 92)⟩,⟨(R Z1302 u93 93),Z2793,(R (R Z4932 u76 76) u112 112),(R Z1302 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z2864 u64 64),(R (R (R (R Z5007 u29 29) u76 76) u93 93) u112 112)⟩,⟨(R u87 Z336 87),Z1853,Z3372,(R (R (R Z5368 u29 29) u93 93) u112 112)⟩,⟨(R Z748 u16 16),(R u43 Z2218 43),Z3760,(R (R (R Z5741 u29 29) u93 93) u106 106)⟩,⟨(R u87 Z1180 87),(R u49 Z2588 49),(R (R Z4540 u29 29) u93 93),(R Z7448 u92 92)⟩⟩,⟨⟨(R u1 Z89 1),(R u30 (R (R Z1544 u22 22) u29 29) 30),(R u124 Z2976 124),(R Z5115 u78 78)⟩,⟨Z390,Z1979,Z3460,(R (R Z5598 u29 29) u93 93)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2317 109),Z3861,(R Z5830 u112 112)⟩,⟨Z1219,(R u49 Z2688 49),(R (R Z4849 u29 29) u93 93),(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1617,(R u109 Z3134 109),(R Z5165 u78 78)⟩,⟨Z475,Z2052,Z3599,(R (R Z5659 u29 29) u93 93)⟩,⟨Z990,(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨Z1242,Z2775,(R (R Z4914 u76 76) u78 78),Z1242⟩⟩,⟨⟨Z289,(R u113 (R u65 Z1714 65) 113),(R Z3235 u64 64),(R (R Z5260 u29 29) u93 93)⟩,⟨(R (R Z591 u16 16) u44 44),Z2069,Z3661,(R (R (R (R Z5720 u29 29) u93 93) u100 100) u112 112)⟩,⟨Z1022,(R u113 Z2516 113),(R (R Z4472 u29 29) u93 93),(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1320 30),Z2815,(R (R Z4954 u22 22) u76 76),(R u30 Z1320 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1418,(R Z2890 u128 128),(R (R Z5015 u76 76) u106 106)⟩,⟨Z353,(R Z1863 u44 44),Z3382,(R (R (R Z5443 u22 22) u29 29) u93 93)⟩,⟨(R (R Z775 u75 75) u111 111),(R u43 Z2224 43),Z3764,(R (R (R Z5746 u29 29) u93 93) u112 112)⟩,⟨(R u87 Z1186 87),Z2628,(R (R Z4550 u29 29) u93 93),Z7507⟩⟩,⟨⟨(R u65 Z117 65),Z1582,(R u124 Z2987 124),(R (R (R Z5127 u29 29) u78 78) u93 93)⟩,⟨Z397,Z1995,Z3467,(R (R (R Z5603 u29 29) u93 93) u112 112)⟩,⟨Z932,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3875,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R u87 Z1229 87),(R u113 Z2718 113),(R (R (R Z4853 u29 29) u93 93) u106 106),(R u87 Z1229 87)⟩⟩,⟨⟨(R u1 Z201 1),(R u30 Z1626 30),(R u109 Z3145 109),(R (R Z5197 u29 29) u93 93)⟩,⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z2057,Z3611,(R Z5696 u106 106)⟩,⟨Z995,(R u45 (R u43 Z2395 43) 45),(R Z4194 u22 22),(R Z7228 u92 92)⟩,⟨Z1246,Z2779,(R Z4921 u76 76),Z1246⟩⟩,⟨⟨Z302,Z1743,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z5264 u29 29) u93 93)⟩,⟨(R u45 Z627 45),(R (R Z2096 u100 100) u112 112),Z3682,(R (R (R Z5726 u29 29) u93 93) u106 106)⟩,⟨(R Z1037 u92 92),(R u49 Z2527 49),(R (R (R Z4520 u29 29) u93 93) u100 100),(R (R (R Z7387 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u87 Z2822 87),(R (R (R Z4980 u29 29) u76 76) u93 93),(R (R Z1355 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1361,Z2840,(R Z4994 u76 76)⟩,⟨(R Z321 u23 23),(R Z1782 u106 106),Z3321,(R (R Z5352 u29 29) u93 93)⟩,⟨(R u30 Z679 30),(R u45 (R u43 Z2114 43) 45),Z3715,(R (R (R Z5732 u29 29) u93 93) u106 106)⟩,⟨(R u87 Z1072 87),(R u113 Z2551 113),(R (R (R Z4533 u29 29) u93 93) u112 112),Z7405⟩⟩,⟨⟨(R u65 Z64 65),Z1430,(R (R Z2942 u105 105) u123 123),(R (R Z5050 u76 76) u112 112)⟩,⟨(R Z378 u16 16),Z1913,Z3403,(R (R (R (R Z5459 u22 22) u29 29) u93 93) u112 112)⟩,⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R u45 Z2307 45),Z3794,Z5770⟩,⟨(R u87 Z1193 87),(R Z2652 u60 60),(R (R Z4773 u29 29) u93 93),(R (R (R Z7651 u64 64) u92 92) u128 128)⟩⟩,⟨⟨Z160,Z1604,(R u43 Z3018 43),(R (R (R Z5141 u29 29) u78 78) u93 93)⟩,⟨(R u65 Z440 65),(R (R Z2043 u99 99) u111 111),Z3519,(R (R Z5620 u100 100) u112 112)⟩,⟨(R u87 Z968 87),(R u45 Z2334 45),Z3885,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u87 Z1235 87),Z2748,(R (R Z4871 u100 100) u112 112),(R u87 Z1235 87)⟩⟩,⟨⟨Z249,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z3206 u94 94) u128 128),(R Z5214 u22 22)⟩,⟨(R u43 Z522 43),Z2062,Z3620,(R (R (R Z5711 u29 29) u93 93) u106 106)⟩,⟨Z1002,(R u49 Z2505 49),(R (R (R Z4328 u22 22) u29 29) u93 93),(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R Z1279 u29 29),Z2789,(R (R Z4928 u76 76) u100 100),(R Z1279 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1385,Z2850,(R (R (R Z5004 u29 29) u76 76) u93 93)⟩,⟨(R u87 Z332 87),(R u43 Z1802 43),Z3339,(R (R Z5365 u29 29) u93 93)⟩,⟨Z738,(R Z2177 u44 44),Z3756,(R (R Z5737 u29 29) u93 93)⟩,⟨Z1144,(R u113 Z2557 113),(R (R Z4537 u29 29) u93 93),Z7428⟩⟩,⟨⟨(R u65 Z69 65),(R u30 Z1535 30),Z2965,(R (R (R Z5077 u29 29) u78 78) u93 93)⟩,⟨Z383,Z1964,Z3439,(R (R Z5480 u22 22) u100 100)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2312 45),Z3842,(R (R Z5803 u100 100) u106 106)⟩,⟨(R u87 Z1198 87),(R u124 Z2669 124),(R Z4812 u22 22),(R (R (R Z7758 u64 64) u92 92) u128 128)⟩⟩,⟨⟨Z173,Z1608,(R u45 Z3108 45),(R (R (R Z5146 u29 29) u78 78) u93 93)⟩,⟨Z471,(R (R Z2048 u99 99) u111 111),Z3578,(R (R Z5655 u29 29) u93 93)⟩,⟨(R u87 Z980 87),(R u45 Z2338 45),(R (R (R Z4078 u29 29) u76 76) u93 93),Z6911⟩,⟨Z1239,Z2770,(R Z4894 u112 112),Z1239⟩⟩,⟨⟨(R Z270 u22 22),Z1678,(R (R Z3210 u94 94) u128 128),(R Z5252 u106 106)⟩,⟨(R (R Z587 u16 16) u44 44),Z2066,Z3653,(R (R Z5716 u29 29) u93 93)⟩,⟨Z1007,(R u113 Z2511 113),(R (R Z4428 u29 29) u93 93),(R Z7335 u16 16)⟩,⟨(R Z1306 u93 93),Z2795,(R Z4933 u76 76),(R Z1306 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z2866 u64 64),(R (R (R Z5008 u29 29) u76 76) u93 93)⟩,⟨(R u87 Z340 87),(R Z1858 u44 44),Z3373,(R (R Z5371 u29 29) u93 93)⟩,⟨(R Z749 u16 16),(R u43 Z2221 43),Z3761,(R (R (R Z5742 u29 29) u93 93) u106 106)⟩,⟨(R u87 Z1181 87),(R u49 Z2591 49),(R (R Z4545 u29 29) u93 93),(R (R (R Z7452 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z91 1),Z1572,Z2979,(R (R (R Z5116 u29 29) u78 78) u93 93)⟩,⟨Z392,Z1989,Z3462,(R (R (R Z5599 u29 29) u93 93) u100 100)⟩,⟨Z920,(R u109 Z2325 109),Z3866,(R Z6715 u16 16)⟩,⟨Z1220,(R u113 Z2708 113),(R (R (R Z4850 u29 29) u93 93) u100 100),(R (R Z7836 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u87 Z1618 87),(R u109 Z3137 109),(R (R Z5166 u78 78) u106 106)⟩,⟨Z477,Z2054,Z3603,(R (R Z5661 u29 29) u93 93)⟩,⟨Z991,(R u45 (R u43 Z2383 43) 45),(R (R (R Z4146 u29 29) u78 78) u93 93),(R Z7176 u16 16)⟩,⟨Z1243,Z2776,(R (R (R Z4915 u76 76) u78 78) u106 106),Z1243⟩⟩,⟨⟨Z292,(R u113 (R u65 Z1723 65) 113),(R Z3236 u64 64),(R (R Z5261 u29 29) u93 93)⟩,⟨Z618,Z2079,Z3670,(R (R (R Z5721 u29 29) u93 93) u100 100)⟩,⟨Z1025,(R u113 Z2517 113),(R (R Z4514 u29 29) u93 93),(R (R Z7354 u16 16) u92 92)⟩,⟨(R u30 Z1326 30),(R u87 Z2817 87),(R (R (R (R Z4955 u22 22) u29 29) u76 76) u93 93),(R u30 Z1326 30)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1419,(R Z2892 u128 128),(R (R Z5031 u76 76) u112 112)⟩,⟨Z354,Z1890,Z3384,(R (R Z5449 u22 22) u112 112)⟩,⟨(R (R Z776 u75 75) u111 111),(R (R u43 Z2225 43) u44 44),Z3765,(R (R Z5748 u29 29) u93 93)⟩,⟨(R u87 Z1187 87),Z2634,(R (R Z4551 u29 29) u93 93),(R (R Z7511 u64 64) u128 128)⟩⟩,⟨⟨Z141,Z1591,Z2990,(R Z5136 u78 78)⟩,⟨Z400,Z1996,Z3498,(R (R Z5604 u29 29) u93 93)⟩,⟨Z933,(R u45 Z2330 45),Z3878,(R Z6783 u92 92)⟩,⟨(R u87 Z1230 87),(R u113 Z2720 113),(R (R Z4855 u29 29) u93 93),(R u87 Z1230 87)⟩⟩,⟨⟨(R u1 Z206 1),(R u30 Z1627 30),Z3158,(R Z5199 u100 100)⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z2058,Z3613,(R Z5697 u106 106)⟩,⟨Z996,(R (R Z2456 u44 44) u64 64),(R Z4196 u22 22),(R (R Z7237 u64 64) u128 128)⟩,⟨Z1247,Z2780,(R (R Z4922 u22 22) u76 76),Z1247⟩⟩,⟨⟨Z305,Z1746,(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R Z5266 u29 29) u93 93)⟩,⟨(R u45 Z633 45),(R Z2099 u112 112),Z3684,(R (R (R Z5727 u29 29) u93 93) u112 112)⟩,⟨(R Z1040 u92 92),(R u49 Z2528 49),(R (R Z4524 u29 29) u93 93),(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u87 Z2828 87),(R (R Z4985 u76 76) u106 106),(R (R Z1356 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1381,Z2841,(R (R Z4996 u76 76) u106 106)⟩,⟨(R Z323 u23 23),(R u43 Z1789 43),Z3322,(R Z5358 u112 112)⟩,⟨(R u30 Z688 30),(R u45 (R u43 Z2115 43) 45),Z3716,(R (R (R Z5733 u29 29) u93 93) u112 112)⟩,⟨Z1128,(R u113 Z2552 113),(R (R (R Z4534 u29 29) u93 93) u112 112),Z7406⟩⟩,⟨⟨(R u65 Z65 65),(R Z1435 u60 60),Z2946,(R Z5060 u78 78)⟩,⟨(R Z379 u16 16),(R u109 Z1918 109),Z3432,(R (R (R Z5460 u22 22) u29 29) u93 93)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2309 45),Z3829,(R (R Z5791 u100 100) u112 112)⟩,⟨(R u87 Z1194 87),(R u124 Z2659 124),(R Z4801 u22 22),(R (R Z7677 u64 64) u128 128)⟩⟩,⟨⟨Z161,Z1605,(R u43 Z3019 43),(R (R (R (R Z5142 u29 29) u78 78) u93 93) u106 106)⟩,⟨Z459,(R (R Z2044 u99 99) u111 111),Z3557,(R Z5627 u112 112)⟩,⟨(R u87 Z969 87),(R u45 Z2335 45),(R (R Z3930 u29 29) u93 93),(R (R (R Z6847 u64 64) u92 92) u128 128)⟩,⟨(R u87 Z1236 87),Z2764,(R Z4872 u100 100),(R u87 Z1236 87)⟩⟩,⟨⟨Z258,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z5236 u29 29) u93 93)⟩,⟨(R u43 Z525 43),Z2063,Z3632,(R (R (R Z5712 u29 29) u93 93) u112 112)⟩,⟨Z1003,(R u113 Z2507 113),(R (R Z4333 u22 22) u100 100),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z1283,Z2790,(R Z4929 u76 76),Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1407 u75 75) u92 92),Z2859,(R (R (R Z5005 u29 29) u76 76) u93 93)⟩,⟨(R u87 Z334 87),Z1807,Z3351,(R (R Z5366 u29 29) u93 93)⟩,⟨(R Z746 u16 16),(R Z2178 u44 44),Z3758,(R (R (R (R Z5738 u29 29) u93 93) u106 106) u112 112)⟩,⟨(R Z1145 u94 94),(R u113 Z2558 113),(R (R Z4538 u29 29) u93 93),Z7429⟩⟩,⟨⟨(R u65 Z70 65),(R u30 Z1538 30),(R Z2968 u60 60),(R (R Z5089 u22 22) u78 78)⟩,⟨Z384,Z1965,Z3452,(R (R Z5587 u29 29) u93 93)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2315 109),Z3845,(R (R Z5807 u100 100) u112 112)⟩,⟨(R u87 Z1199 87),(R u124 Z2672 124),(R (R Z4827 u29 29) u93 93),(R (R Z7802 u64 64) u128 128)⟩⟩,⟨⟨Z179,(R u87 Z1615 87),(R u45 Z3117 45),(R (R (R Z5147 u29 29) u78 78) u93 93)⟩,⟨Z472,Z2050,Z3581,(R (R (R Z5657 u29 29) u93 93) u106 106)⟩,⟨Z986,(R u45 Z2339 45),(R (R (R Z4079 u29 29) u76 76) u93 93),(R Z6920 u16 16)⟩,⟨Z1240,Z2773,(R (R Z4908 u76 76) u78 78),Z1240⟩⟩,⟨⟨Z276,(R u49 (R u1 Z1688 1) 49),(R Z3232 u64 64),(R (R Z5258 u29 29) u93 93)⟩,⟨(R (R Z588 u16 16) u44 44),Z2067,Z3654,(R (R (R Z5718 u29 29) u93 93) u100 100)⟩,⟨Z1009,(R u113 Z2513 113),(R (R Z4469 u29 29) u93 93),(R Z7341 u16 16)⟩,⟨Z1307,Z2801,(R (R (R Z4941 u29 29) u76 76) u93 93),Z1307⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1412 u75 75) u123 123),Z2879,(R (R (R Z5010 u29 29) u76 76) u93 93)⟩,⟨(R u87 Z343 87),(R Z1859 u44 44),Z3375,(R (R Z5372 u29 29) u93 93)⟩,⟨(R (R Z772 u75 75) u111 111),(R u43 Z2222 43),Z3762,(R (R (R Z5743 u29 29) u93 93) u112 112)⟩,⟨(R u87 Z1183 87),(R u113 Z2602 113),(R (R Z4548 u29 29) u93 93),(R Z7502 u92 92)⟩⟩,⟨⟨(R u1 Z100 1),Z1578,(R u124 Z2983 124),(R Z5117 u78 78)⟩,⟨Z393,Z1992,Z3463,(R (R Z5600 u29 29) u93 93)⟩,⟨Z926,(R u109 Z2326 109),Z3868,(R Z6732 u16 16)⟩,⟨Z1221,(R u113 Z2712 113),(R (R Z4851 u29 29) u93 93),(R (R Z7841 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1621 u93 93),(R u109 Z3139 109),(R (R Z5167 u78 78) u112 112)⟩,⟨Z478,Z2055,Z3606,(R (R Z5662 u29 29) u93 93)⟩,⟨Z993,(R u45 (R u43 Z2393 43) 45),(R (R (R Z4147 u29 29) u78 78) u93 93),(R Z7182 u16 16)⟩,⟨Z1244,Z2777,(R (R Z4919 u76 76) u78 78),Z1244⟩⟩,⟨⟨(R Z295 u78 78),Z1731,Z3252,(R (R (R Z5262 u29 29) u93 93) u106 106)⟩,⟨(R u45 Z622 45),Z2085,Z3672,(R (R (R Z5723 u29 29) u93 93) u100 100)⟩,⟨Z1028,(R u113 Z2521 113),(R (R Z4515 u29 29) u93 93),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨Z1342,Z2818,(R (R (R Z4961 u22 22) u76 76) u112 112),Z1342⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1421,Z2893,(R (R Z5043 u76 76) u106 106)⟩,⟨Z356,(R u45 Z1892 45),Z3385,(R (R (R Z5454 u22 22) u29 29) u93 93)⟩,⟨Z811,(R u45 Z2299 45),Z3767,(R (R Z5752 u29 29) u93 93)⟩,⟨(R u87 Z1189 87),Z2641,(R (R Z4552 u29 29) u93 93),(R Z7526 u92 92)⟩⟩,⟨⟨Z146,(R (R Z1593 u23 23) u29 29),(R u43 Z3011 43),(R (R (R Z5138 u29 29) u78 78) u93 93)⟩,⟨Z402,Z2017,Z3500,(R (R Z5606 u29 29) u93 93)⟩,⟨Z936,(R u45 Z2331 45),Z3880,(R (R Z6792 u64 64) u128 128)⟩,⟨(R u87 Z1231 87),Z2734,(R (R Z4857 u29 29) u93 93),(R u87 Z1231 87)⟩⟩,⟨⟨(R u1 Z207 1),(R u30 Z1636 30),(R u30 Z3165 30),(R Z5210 u22 22)⟩,⟨(R u43 Z516 43),Z2059,Z3614,(R (R (R Z5708 u29 29) u93 93) u100 100)⟩,⟨Z998,(R (R Z2457 u16 16) u44 44),(R (R Z4212 u29 29) u93 93),(R (R (R Z7256 u64 64) u92 92) u128 128)⟩,⟨Z1253,Z2781,(R Z4924 u76 76),Z1253⟩⟩,⟨⟨Z309,Z1748,(R (R Z3263 u111 111) u123 123),(R (R Z5267 u29 29) u93 93)⟩,⟨(R u109 Z657 109),(R (R Z2100 u100 100) u112 112),Z3707,(R (R Z5728 u29 29) u93 93)⟩,⟨(R Z1041 u92 92),(R u49 Z2530 49),(R (R Z4528 u29 29) u93 93),(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨(R Z1358 u94 94),(R u87 Z2831 87),(R (R Z4986 u76 76) u112 112),(R Z1358 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13782 ok13782)
