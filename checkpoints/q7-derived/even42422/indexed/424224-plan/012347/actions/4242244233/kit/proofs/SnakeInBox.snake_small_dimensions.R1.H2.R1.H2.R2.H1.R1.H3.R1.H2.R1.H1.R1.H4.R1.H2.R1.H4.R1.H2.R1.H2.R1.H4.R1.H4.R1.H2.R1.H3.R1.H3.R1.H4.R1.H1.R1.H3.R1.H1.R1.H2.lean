import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34483 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202021) (lf 3589) (lf 3589)) (node (lf 14105727527) (lf 30106239006) (lf 14105727527) (lf 14105727527)) (node (lf 5840189336398889988) (lf 16797525927972) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124647) (lf 9020137608869902) (lf 124647) (lf 124647))) (node (node (lf 27015844487) (lf 218453) (lf 27015844487) (lf 27015844487)) (node (lf 5442533085787212814) (lf 33871689786) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 10891856397) (lf 15971287879740) (lf 10891856397) (lf 10891856397)) (node (lf 61707947) (lf 8597240898675748) (lf 61707947) (lf 61707947))) (node (node (lf 10884489741) (lf 99880) (lf 10884489741) (lf 10884489741)) (node (lf 32932981427) (lf 34124390440) (lf 32932981427) (lf 32932981427)) (node (lf 14390073069712) (lf 6626087655197704) (lf 14390073069712) (lf 14390073069712)) (node (lf 64342741) (lf 6697972791801898) (lf 64342741) (lf 64342741))) (node (node (lf 14863981684872) (lf 34142485616) (lf 14863981684872) (lf 14863981684872)) (node (lf 16021037) (lf 28358748172) (lf 16021037) (lf 16021037)) (node (lf 42571) (lf 12941557517324) (lf 42571) (lf 42571)) (node (lf 6886012574028586078) (lf 7331431348993084) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 83595) (lf 220463) (lf 83595) (lf 83595)) (node (lf 31590275755) (lf 66649128) (lf 31590275755) (lf 31590275755)) (node (lf 60658375) (lf 16383598976038) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 6626776460582932) (lf 26511909) (lf 26511909))) (node (node (lf 44899979) (lf 207209) (lf 44899979) (lf 44899979)) (node (lf 29647405) (lf 30118821966) (lf 29647405) (lf 29647405)) (node (lf 6020685853485732878) (lf 14527778299972) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17075330607) (lf 8599302482993188) (lf 17075330607) (lf 17075330607))) (node (node (lf 4938833749578622995) (lf 54101582) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 10915272581735446) (lf 33855430702) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 32941386389) (lf 6697143594672136) (lf 32941386389) (lf 32941386389)) (node (lf 64868023) (lf 9023989657692202) (lf 64868023) (lf 64868023))) (node (node (lf 15281266963606) (lf 30102568976) (lf 15281266963606) (lf 15281266963606)) (node (lf 97855) (lf 31999187980) (lf 97855) (lf 97855)) (node (lf 128715) (lf 16378886643724) (lf 128715) (lf 128715)) (node (lf 8989227831901374) (lf 8176268870715454) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 43324037) (lf 219451) (lf 43324037) (lf 43324037)) (node (lf 8200149517) (lf 52465710) (lf 8200149517) (lf 8200149517)) (node (lf 5912387943877871624) (lf 17620550615082) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64869095) (lf 8599300335509524) (lf 64869095) (lf 64869095))) (node (node (lf 10615537167) (lf 215971) (lf 10615537167) (lf 10615537167)) (node (lf 5516420955310679586) (lf 12528165346334) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 107089) (lf 17624993693812) (lf 107089) (lf 107089)) (node (lf 17343766097) (lf 8597103728156710) (lf 17343766097) (lf 17343766097))) (node (node (lf 28635900563) (lf 51175464) (lf 28635900563) (lf 28635900563)) (node (lf 92825) (lf 15420572614732) (lf 92825) (lf 92825)) (node (lf 114393) (lf 8386818101245960) (lf 114393) (lf 114393)) (node (lf 32831035) (lf 8175854674803760) (lf 32831035) (lf 32831035))) (node (node (lf 84643) (lf 21246262296) (lf 84643) (lf 84643)) (node (lf 8470158879) (lf 14523470733332) (lf 8470158879) (lf 8470158879)) (node (lf 66435789) (lf 16795500060684) (lf 66435789) (lf 66435789)) (lf 197891))) (node (node (node (lf 52240007) (lf 206149) (lf 52240007) (lf 52240007)) (node (lf 8468586023) (lf 33870116916) (lf 8468586023) (lf 8468586023)) (node (lf 8177645701663940) (lf 14525089216562) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12673603213496360) (lf 6204153822991396) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 74257) (lf 221567) (lf 74257) (lf 74257)) (node (lf 8527424342803602) (lf 17475986579486) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15192072777) (lf 6202638236395528) (lf 15192072777) (lf 15192072777)) (node (lf 64874163) (lf 8388196517322790) (lf 64874163) (lf 64874163))) (node (node (lf 40185479) (lf 14595423774792) (lf 40185479) (lf 40185479)) (node (lf 25416263323) (lf 14522125405192) (lf 25416263323) (lf 25416263323)) (node (lf 23374361) (lf 9023572777425928) (lf 23374361) (lf 23374361)) (node (lf 6849983639570135100) (lf 9023578146135088) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 15692243223684) (lf 13764315336728) (lf 15692243223684) (lf 15692243223684)) (node (lf 33848893) (lf 14522669618212) (lf 33848893) (lf 33848893)) (node (lf 17622443342040) (lf 7330050785432590) (lf 17622443342040) (lf 17622443342040)) (lf 203021)))) (node (node (node (node (lf 9739) (lf 197927) (lf 9739) (lf 9739)) (node (lf 14103628297) (lf 45111336) (lf 14103628297) (lf 14103628297)) (node (lf 27567426181) (lf 14523475451942) (lf 27567426181) (lf 27567426181)) (node (lf 120515) (lf 9023573582732302) (lf 120515) (lf 120515))) (node (node (lf 27017945737) (lf 207763) (lf 27017945737) (lf 27017945737)) (node (lf 6589012521) (lf 28506630216) (lf 6589012521) (lf 6589012521)) (node (lf 11687544482993164) (lf 16797532219452) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 66439885) (lf 7331290688813092) (lf 66439885) (lf 66439885))) (node (node (lf 23794622089) (lf 99886) (lf 23794622089) (lf 23794622089)) (node (lf 49638037) (lf 8954170937243692) (lf 49638037) (lf 49638037)) (node (lf 43603) (lf 8385306272746504) (lf 43603) (lf 43603)) (node (lf 34021419701) (lf 8386822664648746) (lf 34021419701) (lf 34021419701))) (node (node (lf 41760403) (lf 7891764060893200) (lf 41760403) (lf 41760403)) (node (lf 16017965) (lf 28364526604) (lf 16017965) (lf 16017965)) (node (lf 114397) (lf 12117457523724) (lf 114397) (lf 114397)) (node (lf 6885977045520137278) (lf 7331843665856572) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 6836920372497540) (lf 207153) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 16103487915146) (lf 25009615916) (lf 16103487915146) (lf 16103487915146)) (node (lf 60657287) (lf 15348110221354) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 8597101312237588) (lf 61196965) (lf 61196965))) (node (node (lf 13904191757451) (lf 209263) (lf 13904191757451) (lf 13904191757451)) (node (lf 15179469329) (lf 30120394836) (lf 15179469329) (lf 15179469329)) (node (lf 28105873039) (lf 15971293122640) (lf 28105873039) (lf 28105873039)) (node (lf 6597218146260130862) (lf 9023164218658852) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 47001235) (lf 58803808) (lf 47001235) (lf 47001235)) (node (lf 48064151) (lf 7473129837336628) (lf 48064151) (lf 48064151)) (node (lf 8600134121530516) (lf 8385993467518984) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 126697) (lf 8175030041076784) (lf 126697) (lf 126697))) (node (node (lf 15897) (lf 7892176377756688) (lf 15897) (lf 15897)) (node (lf 33324603) (lf 14521858541582) (lf 33324603) (lf 33324603)) (node (lf 113245) (lf 13081949796364) (lf 113245) (lf 113245)) (node (lf 17347437153) (lf 9023992342046782) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 51726981) (lf 209815) (lf 51726981) (lf 51726981)) (node (lf 25412589221) (lf 58769454) (lf 25412589221) (lf 25412589221)) (node (lf 31327621831) (lf 15349722413104) (lf 31327621831) (lf 31327621831)) (node (lf 62770887) (lf 9023574388038676) (lf 62770887) (lf 62770887))) (node (node (lf 4866635143709728262) (lf 212349) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 24609384083) (lf 21235784734) (lf 24609384083) (lf 24609384083)) (node (lf 10892384785) (lf 12112894105608) (lf 10892384785) (lf 10892384785)) (node (lf 17343762993) (lf 9019453635322918) (lf 17343762993) (lf 17343762993))) (node (node (lf 28635900549) (lf 27431573550) (lf 28635900549) (lf 28635900549)) (node (lf 8471737899) (lf 17344989552718) (lf 8471737899) (lf 8471737899)) (node (lf 108231) (lf 7331424369671176) (lf 108231) (lf 108231)) (node (lf 66451179) (lf 7331842055243824) (lf 66451179) (lf 66451179))) (node (node (lf 84517) (lf 24199063576) (lf 84517) (lf 84517)) (node (lf 25684700831) (lf 15349715073044) (lf 25684700831) (lf 25684700831)) (node (lf 65119) (lf 17624163474444) (lf 65119) (lf 65119)) (lf 203659))) (node (node (node (lf 70153) (lf 218441) (lf 70153) (lf 70153)) (node (lf 14914708015) (lf 27428165686) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701663880) (lf 14527773581362) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197001) (lf 9018903611069476) (lf 61197001) (lf 61197001))) (node (node (lf 10876100109) (lf 51195928) (lf 10876100109) (lf 10876100109)) (node (lf 15719492147) (lf 30089960488) (lf 15719492147) (lf 15719492147)) (node (lf 6056784125626454032) (lf 6203737748031496) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 16807930421) (lf 8600952018882598) (lf 16807930421) (lf 16807930421))) (node (node (lf 41758343) (lf 17344739735628) (lf 41758343) (lf 41758343)) (node (lf 25684694683) (lf 15348101308424) (lf 25684694683) (lf 25684694683)) (node (lf 59093717) (lf 15962004790284) (lf 59093717) (lf 59093717)) (node (lf 66451189) (lf 8175717504284722) (lf 66451189) (lf 66451189))) (node (node (lf 5299825684777029154) (lf 20430478360) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31281) (lf 14523743364132) (lf 31281) (lf 31281)) (node (lf 54885) (lf 6626775655276558) (lf 54885) (lf 54885)) (lf 197903)))) (node (node (node (node (lf 75397) (lf 214313) (lf 75397) (lf 75397)) (node (lf 87595) (lf 48788520) (lf 87595) (lf 87595)) (node (lf 8036632798268098) (lf 14525086070822) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 100003) (lf 6625951826855956) (lf 100003) (lf 100003))) (node (node (lf 13764332424324) (lf 217441) (lf 13764332424324) (lf 13764332424324)) (node (lf 6589010449) (lf 34143796296) (lf 6589010449) (lf 6589010449)) (node (lf 54893253) (lf 15350799829054) (lf 54893253) (lf 54893253)) (node (lf 33884326092) (lf 9020140561659940) (lf 33884326092) (lf 33884326092))) (node (node (lf 23660403848) (lf 51211318) (lf 23660403848) (lf 23660403848)) (node (lf 64318101) (lf 24993887278) (lf 64318101) (lf 64318101)) (node (lf 124627) (lf 6696731277808648) (lf 124627) (lf 124627)) (node (lf 126707) (lf 8176266186360874) (lf 126707) (lf 126707))) (node (node (lf 49100427) (lf 37772304) (lf 49100427) (lf 49100427)) (node (lf 25416264365) (lf 28366627852) (lf 25416264365) (lf 25416264365)) (node (lf 113307) (lf 15965762901004) (lf 113307) (lf 113307)) (node (lf 34560929471) (lf 8388199470112828) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 18092549) (lf 207155) (lf 18092549) (lf 18092549)) (node (lf 6588487205) (lf 28499290156) (lf 6588487205) (lf 6588487205)) (node (lf 10890807817) (lf 14525355555882) (lf 10890807817) (lf 10890807817)) (node (lf 64342725) (lf 8597238751192084) (lf 64342725) (lf 64342725))) (node (node (lf 4830535838627795972) (lf 216433) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 46487696) (lf 58777696) (lf 46487696) (lf 46487696)) (node (lf 27836386959) (lf 16386429344872) (lf 27836386959) (lf 27836386959)) (node (lf 34154075366) (lf 6626366559638566) (lf 34154075366) (lf 34154075366))) (node (node (lf 11422411283) (lf 99952) (lf 11422411283) (lf 11422411283)) (node (lf 48058007) (lf 17479744675898) (lf 48058007) (lf 48058007)) (node (lf 61017) (lf 7330599735944200) (lf 61017) (lf 61017)) (node (lf 125657) (lf 6909079831214128) (lf 125657) (lf 125657))) (node (node (lf 12817) (lf 15412515331088) (lf 12817) (lf 12817)) (node (lf 16539167) (lf 15349713500174) (lf 16539167) (lf 16539167)) (node (lf 24422989) (lf 16380497262604) (lf 24422989) (lf 24422989)) (node (lf 33880689) (lf 8389851421921360) (lf 33880689) (lf 33880689)))) (node (node (node (lf 10228231) (lf 217409) (lf 10228231) (lf 10228231)) (node (lf 46488229) (lf 24474840116) (lf 46488229) (lf 46488229)) (node (lf 31327621829) (lf 15971284734000) (lf 31327621829) (lf 31327621829)) (node (lf 8671741968485542) (lf 6274247689784356) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27821153927) (lf 219517) (lf 27821153927) (lf 27821153927)) (node (lf 32662447763) (lf 8949358694788126) (lf 32662447763) (lf 32662447763)) (node (lf 15192072783) (lf 17610473216008) (lf 15192072783) (lf 15192072783)) (node (lf 12956660217204784) (lf 8175715893671974) (lf 12956660217204784) (lf 12956660217204784))) (node (node (lf 7471476828873860) (lf 33874049070) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8471209515) (lf 17347405471840) (lf 8471209515) (lf 8471209515)) (node (lf 126687) (lf 7331836686534664) (lf 126687) (lf 126687)) (node (lf 66975419) (lf 9020691928090672) (lf 66975419) (lf 66975419))) (node (node (lf 5263725831013024772) (lf 27420301336) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25684438174) (lf 14527765717012) (lf 25684438174) (lf 25684438174)) (node (lf 130783) (lf 5992632319232014) (lf 130783) (lf 130783)) (lf 220075))) (node (node (node (lf 9808654857) (lf 213327) (lf 9808654857) (lf 9808654857)) (node (lf 14910510631) (lf 33870641206) (lf 14910510631) (lf 14910510631)) (node (lf 54368971) (lf 16797529598002) (lf 54368971) (lf 54368971)) (node (lf 122603) (lf 7330466055086116) (lf 122603) (lf 122603))) (node (node (lf 12853775) (lf 14044985595928) (lf 12853775) (lf 12853775)) (node (lf 8201194005) (lf 26872942632) (lf 8201194005) (lf 8201194005)) (node (lf 30253883081) (lf 7329637663262728) (lf 30253883081) (lf 30253883081)) (node (lf 13097123361892404) (lf 6626779413372970) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 78361) (lf 17483252431956) (lf 78361) (lf 78361)) (node (lf 6697975103968410) (lf 14527762571272) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 59093705) (lf 11704333781004) (lf 59093705) (lf 59093705)) (node (lf 67500733) (lf 8598067411450930) (lf 67500733) (lf 67500733))) (node (node (lf 30917873314) (lf 41442334) (lf 30917873314) (lf 30917873314)) (node (lf 22007428708400) (lf 14525353983012) (lf 22007428708400) (lf 22007428708400)) (node (lf 58987) (lf 8174888038719502) (lf 58987) (lf 58987)) (lf 202005)))) (node (node (node (node (lf 75399) (lf 207147) (lf 75399) (lf 75399)) (node (lf 5372023466279846922) (lf 55617576) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036632797480068) (lf 14526159816742) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 9018489146722324) (lf 27576901) (lf 27576901))) (node (node (lf 3938827) (lf 197987) (lf 3938827) (lf 3938827)) (node (lf 15179472401) (lf 53534796) (lf 15179472401) (lf 15179472401)) (node (lf 106063) (lf 16385215880254) (lf 106063) (lf 106063)) (node (lf 17348774959276) (lf 8176265381054500) (lf 17348774959276) (lf 17348774959276))) (node (node (lf 14317311564936) (lf 52528712) (lf 14317311564936) (lf 14317311564936)) (node (lf 93751) (lf 15421642156078) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 8385581150655496) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973427) (lf 9021515756511274) (lf 66973427) (lf 66973427))) (node (node (lf 25677346455) (lf 26881331216) (lf 25677346455) (lf 25677346455)) (node (lf 25416001708) (lf 29980392460) (lf 25416001708) (lf 25416001708)) (node (lf 114331) (lf 13080339177484) (lf 114331) (lf 114331)) (node (lf 9024756340350174) (lf 9023167439884348) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 9710085) (lf 217399) (lf 9710085) (lf 9710085)) (node (lf 6051088909) (lf 34136456236) (lf 6051088909) (lf 6051088909)) (node (lf 5911824443228325896) (lf 15971283161130) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29151847) (lf 8597925945964564) (lf 29151847) (lf 29151847))) (node (node (lf 73231) (lf 202101) (lf 73231) (lf 73231)) (node (lf 91699) (lf 66649200) (lf 91699) (lf 91699)) (node (lf 7825252091006094) (lf 16799551514734) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17486886587598) (lf 6697147621204006) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 9716666117399556) (lf 66684542) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8668436843023510) (lf 14183085153352) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 36375) (lf 6697968228399112) (lf 36375) (lf 36375)) (node (lf 119513) (lf 8597929704060976) (lf 119513) (lf 119513))) (node (node (lf 18979) (lf 8881874289082384) (lf 18979) (lf 18979)) (node (lf 8471211551) (lf 17622153887758) (lf 8471211551) (lf 8471211551)) (node (lf 59095757) (lf 15969252575244) (lf 59095757) (lf 59095757)) (node (lf 34560932577) (lf 9023994757965904) (lf 34560932577) (lf 34560932577)))) (node (node (node (lf 43848327) (lf 198981) (lf 43848327) (lf 43848327)) (node (lf 6589011495) (lf 27696077876) (lf 6589011495) (lf 6589011495)) (node (lf 31325522569) (lf 16795918460976) (lf 31325522569) (lf 31325522569)) (node (lf 15194165801) (lf 8174203796737060) (lf 15194165801) (lf 15194165801))) (node (node (lf 14175577117830) (lf 213375) (lf 14175577117830) (lf 14175577117830)) (node (lf 6556824359486610) (lf 14040009054238) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 15187876425) (lf 6624438387743752) (lf 15187876425) (lf 15187876425)) (node (lf 124531) (lf 8175853332626470) (lf 124531) (lf 124531))) (node (node (lf 14429715) (lf 17480967322678) (lf 14429715) (lf 14429715)) (node (lf 25685227179) (lf 28355598344) (lf 25685227179) (lf 25685227179)) (node (lf 126615) (lf 9021511193108488) (lf 126615) (lf 126615)) (node (lf 129661) (lf 9021516561817648) (lf 129661) (lf 129661))) (node (node (lf 30783396517) (lf 39903256) (lf 30783396517) (lf 30783396517)) (node (lf 34141465758) (lf 17620544847892) (lf 34141465758) (lf 34141465758)) (node (lf 6345578553394901072) (lf 6626088460504078) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 206089))) (node (node (node (lf 4758337233296296964) (lf 209233) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8468057615) (lf 27697650746) (lf 8468057615) (lf 8468057615)) (node (lf 54367883) (lf 15349993995324) (lf 54367883) (lf 54367883)) (node (lf 65920747) (lf 9019315927932964) (lf 65920747) (lf 65920747))) (node (node (lf 6581131785) (lf 17343520503832) (lf 6581131785) (lf 6581131785)) (node (lf 49638067) (lf 28483561512) (lf 49638067) (lf 49638067)) (node (lf 28105347729) (lf 9018487536109576) (lf 28105347729) (lf 28105347729)) (node (lf 34021435093) (lf 8597104265027626) (lf 34021435093) (lf 34021435093))) (node (node (lf 40185481) (lf 17347424090208) (lf 40185481) (lf 40185481)) (node (lf 8809037429298330) (lf 16383591111688) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 56988313) (lf 14315683858444) (lf 56988313) (lf 56988313)) (node (lf 66435773) (lf 9023166097707058) (lf 66435773) (lf 66435773))) (node (node (lf 6587436581) (lf 26885001246) (lf 6587436581) (lf 6587436581)) (node (lf 104131) (lf 15971281588260) (lf 104131) (lf 104131)) (node (lf 124645) (lf 6697969033705486) (lf 124645) (lf 124645)) (lf 203041))))) (node (node (node (node (node (lf 5637) (lf 204069) (lf 5637) (lf 5637)) (node (lf 14103629321) (lf 41476126) (lf 14103629321) (lf 14103629321)) (node (lf 5840189336935760900) (lf 17620549042212) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118467) (lf 8386956345506830) (lf 118467) (lf 118467))) (node (node (lf 20573393541) (lf 214359) (lf 20573393541) (lf 20573393541)) (node (lf 5444222897855681550) (lf 34140126266) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 12502469133) (lf 16383604743228) (lf 12502469133) (lf 12502469133)) (node (lf 66442957) (lf 9019453366887460) (lf 66442957) (lf 66442957))) (node (node (lf 12853769) (lf 45172268) (lf 12853769) (lf 12853769)) (node (lf 32930883237) (lf 12392604916780) (lf 32930883237) (lf 32930883237)) (node (lf 15421268400272) (lf 6696456399899656) (lf 15421268400272) (lf 15421268400272)) (node (lf 64342709) (lf 6909079025907754) (lf 64342709) (lf 64342709))) (node (node (lf 79387) (lf 17488621141116) (lf 79387) (lf 79387)) (node (lf 32799291) (lf 28362950668) (lf 32799291) (lf 32799291)) (node (lf 63051) (lf 15965226028044) (lf 63051) (lf 63051)) (node (lf 6886012574028577854) (lf 8386962519522364) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 99979) (lf 198961) (lf 99979) (lf 99979)) (node (lf 31586604683) (lf 45112364) (lf 31586604683) (lf 31586604683)) (node (lf 52792967) (lf 16795915839526) (lf 52792967) (lf 52792967)) (node (lf 119525) (lf 6697145205284884) (lf 119525) (lf 119525))) (node (node (lf 53288587) (lf 209257) (lf 53288587) (lf 53288587)) (node (lf 15179471377) (lf 54059086) (lf 15179471377) (lf 15179471377)) (node (lf 6020685853485730830) (lf 15971289976900) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195741743) (lf 9021514951204900) (lf 15195741743) (lf 15195741743))) (node (node (lf 39660179) (lf 55658068) (lf 39660179) (lf 39660179)) (node (lf 10915272581729302) (lf 34124390446) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 32939281045) (lf 6908249828777992) (lf 32939281045) (lf 32939281045)) (node (lf 126709) (lf 6626917657633840) (lf 126709) (lf 126709))) (node (node (lf 15281266963598) (lf 37806096) (lf 15281266963598) (lf 15281266963598)) (node (lf 16545335) (lf 32804497420) (lf 16545335) (lf 16545335)) (node (lf 104091) (lf 16791205077004) (lf 104091) (lf 104091)) (node (lf 131713) (lf 8177093504442430) (lf 131713) (lf 131713)))) (node (node (node (lf 51712645) (lf 198973) (lf 51712645) (lf 51712645)) (node (lf 8199096845) (lf 53516334) (lf 8199096845) (lf 8199096845)) (node (lf 28104298181) (lf 14523746509872) (lf 28104298181) (lf 28104298181)) (node (lf 61198023) (lf 9021512803721236) (lf 61198023) (lf 61198023))) (node (node (lf 4865508142411944966) (lf 199555) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5516420680164066322) (lf 12803044301854) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10892384841) (lf 9776422983688) (lf 10892384841) (lf 10892384841)) (node (lf 17343766065) (lf 9019316196368422) (lf 17343766065) (lf 17343766065))) (node (node (lf 24333593221) (lf 34142485544) (lf 24333593221) (lf 24333593221)) (node (lf 47802520) (lf 17482160595020) (lf 47802520) (lf 47802520)) (node (lf 111303) (lf 8597924335351816) (lf 111303) (lf 111303)) (node (lf 33355323) (lf 8386960908909616) (lf 33355323) (lf 33355323))) (node (node (lf 85667) (lf 39866392) (lf 85667) (lf 85667)) (node (lf 17062194735) (lf 15348104454164) (lf 17062194735) (lf 17062194735)) (node (lf 17347430951116) (lf 17620136927244) (lf 17347430951116) (lf 17347430951116)) (lf 199555))) (node (node (node (lf 43855495) (lf 209221) (lf 43855495) (lf 43855495)) (node (lf 6589009423) (lf 34138553396) (lf 6589009423) (lf 6589009423)) (node (lf 7614145052117128) (lf 15349722937394) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12674084653010984) (lf 6626366291203108) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 2285640201) (lf 42803216) (lf 2285640201) (lf 2285640201)) (node (lf 92725) (lf 24172846120) (lf 92725) (lf 92725)) (node (lf 13040390673) (lf 7328538151626760) (lf 13040390673) (lf 13040390673)) (node (lf 65922739) (lf 8599302751428646) (lf 65922739) (lf 65922739))) (node (node (lf 48050839) (lf 17344202864712) (lf 48050839) (lf 48050839)) (node (lf 33738290867) (lf 15346759126024) (lf 33738290867) (lf 33738290867)) (node (lf 25473609) (lf 9023985094289416) (lf 25473609) (lf 25473609)) (node (lf 13378874296023100) (lf 9023990462998576) (lf 13378874296023100) (lf 13378874296023100))) (node (node (lf 8034429470852228) (lf 11840163174424) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 32305) (lf 15347303339044) (lf 32305) (lf 32305)) (node (lf 17622443342032) (lf 8174475721856014) (lf 17622443342032) (lf 17622443342032)) (lf 204045)))) (node (node (node (node (lf 4650039322884967428) (lf 200999) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14105727497) (lf 23592) (lf 14105727497) (lf 14105727497)) (node (lf 30791799493) (lf 15348109172774) (lf 30791799493) (lf 30791799493)) (node (lf 120483) (lf 5851895635134484) (lf 120483) (lf 120483))) (node (node (lf 10464723799172) (lf 211297) (lf 10464723799172) (lf 10464723799172)) (node (lf 12869165) (lf 30117249096) (lf 12869165) (lf 12869165)) (node (lf 11687544482990092) (lf 17620555333692) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 66439853) (lf 8175715625236516) (lf 66439853) (lf 66439853))) (node (node (lf 28089589385) (lf 47269428) (lf 28089589385) (lf 28089589385)) (node (lf 64322229) (lf 12806265531438) (lf 64322229) (lf 64322229)) (node (lf 42515) (lf 9018624975064072) (lf 42515) (lf 42515)) (node (lf 8883330578753716) (lf 9020141366966314) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 41760395) (lf 21244165136) (lf 41760395) (lf 41760395)) (node (lf 32799285) (lf 29975139340) (lf 32799285) (lf 32799285)) (node (lf 113363) (lf 12942094390284) (lf 113363) (lf 113363)) (node (lf 34560931567) (lf 8176268602279996) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 68101) (lf 197939) (lf 68101) (lf 68101)) (node (lf 8245948021818506) (lf 26888671276) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8106588688450694) (lf 14523744937002) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 125669) (lf 9019313780449300) (lf 125669) (lf 125669))) (node (node (lf 10346568203) (lf 211313) (lf 10346568203) (lf 10346568203)) (node (lf 29647377) (lf 55631956) (lf 29647377) (lf 29647377)) (node (lf 32132931271) (lf 16383609986128) (lf 32132931271) (lf 32132931271)) (node (lf 34288293583) (lf 9023576535522340) (lf 34288293583) (lf 34288293583))) (node (node (lf 47003283) (lf 58769475) (lf 47003283) (lf 47003283)) (node (lf 64843443) (lf 15417351389236) (lf 64843443) (lf 64843443)) (node (lf 8599858840176788) (lf 8597099701624840) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 67496681) (lf 8597242509288496) (lf 67496681) (lf 67496681))) (node (node (lf 25443865) (lf 19356733456) (lf 25443865) (lf 25443865)) (node (lf 16543279) (lf 14522663851022) (lf 16543279) (lf 16543279)) (node (lf 25475669) (lf 13494268229644) (lf 25475669) (lf 25475669)) (node (lf 33881713) (lf 8388200543854660) (lf 33881713) (lf 33881713)))) (node (node (node (lf 13491068014725) (lf 211265) (lf 13491068014725) (lf 13491068014725)) (node (lf 45438629) (lf 57390) (lf 45438629) (lf 45438629)) (node (lf 28104298121) (lf 15349990849584) (lf 28104298121) (lf 28104298121)) (node (lf 62770855) (lf 9023986704902164) (lf 62770855) (lf 62770855))) (node (node (lf 21378702987) (lf 213919) (lf 21378702987) (lf 21378702987)) (node (lf 32662973107) (lf 17338547067934) (lf 32662973107) (lf 32662973107)) (node (lf 13040393801) (lf 12937530972168) (lf 13040393801) (lf 13040393801)) (node (lf 15194169905) (lf 6697972254930982) (lf 15194169905) (lf 15194169905))) (node (node (lf 12389946041476) (lf 42786862) (lf 12389946041476) (lf 12389946041476)) (node (lf 8202774059) (lf 17482429030478) (lf 8202774059) (lf 8202774059)) (node (lf 126675) (lf 8175849306094600) (lf 126675) (lf 126675)) (node (lf 66451131) (lf 8176266991667248) (lf 66451131) (lf 66451131))) (node (node (lf 7125357093) (lf 24467500056) (lf 7125357093) (lf 7125357093)) (node (lf 34275686071) (lf 14525349788692) (lf 34275686071) (lf 34275686071)) (node (lf 48671) (lf 17624968783884) (lf 48671) (lf 48671)) (lf 204035))) (node (node (node (lf 9808646663) (lf 211277) (lf 9808646663) (lf 9808646663)) (node (lf 14911036943) (lf 27696602166) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701662856) (lf 15971285258290) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31333140680) (lf 6626778608066596) (lf 31333140680) (lf 31333140680))) (node (node (lf 4464137) (lf 26212326424) (lf 4464137) (lf 4464137)) (node (lf 7126927893) (lf 29383720) (lf 7126927893) (lf 7126927893)) (node (lf 28105874121) (lf 6274106492733448) (lf 28105874121) (lf 28105874121)) (node (lf 13097123365570612) (lf 9023164487094310) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 48053911) (lf 17482178690124) (lf 48053911) (lf 48053911)) (node (lf 33738815147) (lf 14525078206472) (lf 33738815147) (lf 33738815147)) (node (lf 56994505) (lf 17611278523404) (lf 56994505) (lf 56994505)) (node (lf 66451133) (lf 8386823738390578) (lf 66451133) (lf 66451133))) (node (node (lf 5299825134215644166) (lf 7472851201331224) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33847857) (lf 15348377084964) (lf 33847857) (lf 33847857)) (node (lf 58981) (lf 6697144399978510) (lf 58981) (lf 58981)) (lf 206095)))) (node (node (node (node (lf 83589) (lf 197931) (lf 83589) (lf 83589)) (node (lf 7931189803) (lf 52465704) (lf 7931189803) (lf 7931189803)) (node (lf 7473132551373956) (lf 15349719791654) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8530729332999330) (lf 7329639273875476) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13764334260870) (lf 218465) (lf 13764334260870) (lf 13764334260870)) (node (lf 15179472425) (lf 27702369356) (lf 15179472425) (lf 15179472425)) (node (lf 58041037) (lf 14527776727102) (lf 58041037) (lf 58041037)) (node (lf 33884326060) (lf 8175853064191012) (lf 33884326060) (lf 33884326060))) (node (node (lf 27955371144) (lf 48842298) (lf 27955371144) (lf 27955371144)) (node (lf 32932981397) (lf 17479744648238) (lf 32932981397) (lf 32932981397)) (node (lf 108179) (lf 6907837511914504) (lf 108179) (lf 108179)) (node (lf 130807) (lf 9020691122784298) (lf 130807) (lf 130807))) (node (node (lf 12803069781130) (lf 24196966416) (lf 12803069781130) (lf 12803069781130)) (node (lf 34006726325) (lf 28369254412) (lf 34006726325) (lf 34006726325)) (node (lf 114387) (lf 16378081334284) (lf 114387) (lf 114387)) (node (lf 34560925375) (lf 9021518172430396) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 5511685) (lf 210231) (lf 5511685) (lf 5511685)) (node (lf 8200149547) (lf 30109909036) (lf 8200149547) (lf 8200149547)) (node (lf 14112033289) (lf 15349989276714) (lf 14112033289) (lf 14112033289)) (node (lf 64342693) (lf 9019451219403796) (lf 64342693) (lf 64342693))) (node (node (lf 9434640309819914) (lf 218023) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 46487696) (lf 33881651296) (lf 46487696) (lf 46487696)) (node (lf 32132404879) (lf 16798746208360) (lf 32132404879) (lf 32132404879)) (node (lf 32139496654) (lf 8174478943081510) (lf 32139496654) (lf 32139496654))) (node (node (lf 11422413333) (lf 66143868) (lf 11422413333) (lf 11422413333)) (node (lf 64843431) (lf 7262026287585352) (lf 64843431) (lf 64843431)) (node (lf 45591) (lf 8175024672367624) (lf 45591) (lf 45591)) (node (lf 67490521) (lf 7331292299425840) (lf 67490521) (lf 67490521))) (node (node (lf 49689) (lf 19356736528) (lf 49689) (lf 49689)) (node (lf 33324591) (lf 14525348215822) (lf 33324591) (lf 33324591)) (node (lf 32815701) (lf 17617452562444) (lf 32815701) (lf 32815701)) (node (lf 33880673) (lf 8600957656027216) (lf 33880673) (lf 33880673)))) (node (node (node (lf 10231303) (lf 219457) (lf 10231303) (lf 10231303)) (node (lf 49636013) (lf 25011713076) (lf 49636013) (lf 49636013)) (node (lf 28104297097) (lf 15972895346736) (lf 28104297097) (lf 28104297097)) (node (lf 119401) (lf 6626091413294116) (lf 119401) (lf 119401))) (node (node (lf 27824824975) (lf 221565) (lf 27824824975) (lf 27824824975)) (node (lf 32664022707) (lf 12803058463774) (lf 32664022707) (lf 32664022707)) (node (lf 13040393745) (lf 5780013451320328) (lf 13040393745) (lf 13040393745)) (node (lf 12956660217192496) (lf 8386822127777830) (lf 12956660217192496) (lf 12956660217192496))) (node (node (lf 14592727393412) (lf 34142485550) (lf 14592727393412) (lf 14592727393412)) (node (lf 5660817894048293914) (lf 17484844949600) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114327) (lf 8177086256685064) (lf 114327) (lf 114327)) (node (lf 65922747) (lf 8177091625394224) (lf 65922747) (lf 65922747))) (node (node (lf 5263726380768838660) (lf 27688737816) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 34141467830) (lf 15971277393940) (lf 34141467830) (lf 34141467830)) (node (lf 114335) (lf 6203738553337870) (lf 114335) (lf 114335)) (lf 198921))) (node (node (node (lf 4757210232804084740) (lf 216399) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8468059663) (lf 34139077686) (lf 8468059663) (lf 8468059663)) (node (lf 61709003) (lf 17620552712242) (lf 61709003) (lf 61709003)) (node (lf 128747) (lf 8174890991509540) (lf 128747) (lf 128747))) (node (node (lf 21242383) (lf 14594741413912) (lf 21242383) (lf 21242383)) (node (lf 15719492133) (lf 27409815592) (lf 15719492133) (lf 15719492133)) (node (lf 28105872017) (lf 8174062599686152) (lf 28105872017) (lf 28105872017)) (node (lf 66448115) (lf 6697148158074922) (lf 66448115) (lf 66448115))) (node (node (lf 6564361) (lf 30107557984) (lf 6564361) (lf 6564361)) (node (lf 8809175004832938) (lf 15352396292104) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 115417) (lf 12116652214284) (lf 115417) (lf 115417)) (node (lf 34560391869) (lf 9020279879662642) (lf 34560391869) (lf 34560391869))) (node (node (lf 30913938566) (lf 24200636446) (lf 30913938566) (lf 30913938566)) (node (lf 35395) (lf 15349987703844) (lf 35395) (lf 35395)) (node (lf 6381115388755739682) (lf 8597100506931214) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 205077)))) (node (node (node (node (lf 83591) (lf 208171) (lf 83591) (lf 83591)) (node (lf 5372024290913567754) (lf 58769448) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101959) (lf 14527770435622) (lf 101959) (lf 101959)) (node (lf 27576869) (lf 6626089265810452) (lf 27576869) (lf 27576869))) (node (node (lf 11278859) (lf 202083) (lf 11278859) (lf 11278859)) (node (lf 12868137) (lf 33876408396) (lf 12868137) (lf 12868137)) (node (lf 14919441935) (lf 16795922131006) (lf 14919441935) (lf 14919441935)) (node (lf 33882740908) (lf 9020690317477924) (lf 33882740908) (lf 33882740908))) (node (node (lf 27963499144) (lf 53560908) (lf 27963499144) (lf 27963499144)) (node (lf 8470160935) (lf 30094180398) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 9018899852973064) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874167) (lf 8600952555753514) (lf 64874167) (lf 64874167))) (node (node (lf 25677346447) (lf 27418204176) (lf 25677346447) (lf 25677346447)) (node (lf 33872508084) (lf 28371355660) (lf 33872508084) (lf 33872508084)) (node (lf 108235) (lf 13492657610764) (lf 108235) (lf 108235)) (node (lf 9024756340341950) (lf 9023579756747836) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 18098693) (lf 220471) (lf 18098693) (lf 18098693)) (node (lf 8199099917) (lf 47212590) (lf 8199099917) (lf 8199099917)) (node (lf 5912387393181747208) (lf 16383600024618) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 27577895) (lf 9020138414176276) (lf 27577895) (lf 27577895))) (node (node (lf 10615529999) (lf 205173) (lf 10615529999) (lf 10615529999)) (node (lf 7933291059) (lf 34157427836) (lf 7933291059) (lf 7933291059)) (node (lf 8389164252632206) (lf 17624185241710) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17343766121) (lf 7330466323521574) (lf 17343766121) (lf 17343766121))) (node (node (lf 9716666118187524) (lf 17587240) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 48065177) (lf 17344184246344) (lf 48065177) (lf 48065177)) (node (lf 60951) (lf 6909074462504968) (lf 60951) (lf 60951)) (node (lf 17625267687640) (lf 9020142172272688) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 20003) (lf 8952243033784336) (lf 20003) (lf 20003)) (node (lf 17062196791) (lf 14521860114452) (lf 17062196791) (lf 17062196791)) (node (lf 66437853) (lf 17618526308364) (lf 66437853) (lf 66437853)) (node (lf 67501793) (lf 9023585662327912) (lf 67501793) (lf 67501793)))) (node (node (node (lf 52236935) (lf 200005) (lf 52236935) (lf 52236935)) (node (lf 8468586027) (lf 28501387316) (lf 8468586027) (lf 8468586027)) (node (lf 31329723081) (lf 16797529073712) (lf 31329723081) (lf 31329723081)) (node (lf 12674084653025352) (lf 8385310030842916) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 14177456430730) (lf 215423) (lf 14177456430730) (lf 14177456430730)) (node (lf 8527424343074466) (lf 15414398599198) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 15192072781) (lf 7328125834763272) (lf 15192072781) (lf 15192072781)) (node (lf 30729779) (lf 9020278269049894) (lf 30729779) (lf 30729779))) (node (node (lf 14433815) (lf 14044994508858) (lf 14433815) (lf 14433815)) (node (lf 25685227163) (lf 14519709476872) (lf 25685227163) (lf 25685227163)) (node (lf 8670640303869078) (lf 8389841758244872) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17346914877) (lf 8389847126954032) (lf 17346914877) (lf 17346914877))) (node (node (lf 12392634598532) (lf 33862776856) (lf 12392634598532) (lf 12392634598532)) (node (lf 17480431529118) (lf 17622155460628) (lf 17480431529118) (lf 17480431529118)) (node (lf 34553049809) (lf 6696457205206030) (lf 34553049809) (lf 34553049809)) (lf 208137))) (node (node (node (lf 4758337233298133510) (lf 211285) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14914706983) (lf 28502960186) (lf 14914706983) (lf 14914706983)) (node (lf 61707915) (lf 14526165583932) (lf 61707915) (lf 61707915)) (node (lf 62772939) (lf 6626916047021092) (lf 62772939) (lf 62772939))) (node (node (lf 10876099081) (lf 17480959458328) (lf 10876099081) (lf 10876099081)) (node (lf 47539877) (lf 30094180392) (lf 47539877) (lf 47539877)) (node (lf 30253882001) (lf 5992768952880136) (lf 30253882001) (lf 30253882001)) (node (lf 66448101) (lf 9019316733239338) (lf 66448101) (lf 66448101))) (node (node (lf 40184457) (lf 17484863044704) (lf 40184457) (lf 40184457)) (node (lf 8809174868251802) (lf 16795907975176) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 111257) (lf 15964957591564) (lf 111257) (lf 111257)) (node (lf 9024618900863164) (lf 9023578414570546) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 5513169417) (lf 27421874206) (lf 5513169417) (lf 5513169417)) (node (lf 100933) (lf 15972892200996) (lf 100933) (lf 100933)) (node (lf 117443) (lf 7331287736023054) (lf 117443) (lf 117443)) (lf 205089))))) (node (node (node (node (node (lf 5639) (lf 207141) (lf 5639) (lf 5639)) (node (lf 6587435529) (lf 33864349726) (lf 6587435529) (lf 6587435529)) (node (lf 28642218693) (lf 17622159654948) (lf 28642218693) (lf 28642218693)) (node (lf 118435) (lf 7331837491841038) (lf 118435) (lf 118435))) (node (node (lf 27015844485) (lf 218455) (lf 27015844485) (lf 27015844485)) (node (lf 5444222897855679502) (lf 27432884296) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 11687544482993220) (lf 16385215355964) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 66442925) (lf 6697971986495524) (lf 66442925) (lf 66442925))) (node (node (lf 21242377) (lf 51206188) (lf 21242377) (lf 21242377)) (node (lf 32930883221) (lf 14041888102444) (lf 32930883221) (lf 32930883221)) (node (lf 15421268398224) (lf 7329775102217224) (lf 15421268398224) (lf 15421268398224)) (node (lf 64334517) (lf 7331291494119466) (lf 64334517) (lf 64334517))) (node (node (lf 15482395) (lf 20438855696) (lf 15482395) (lf 15482395)) (node (lf 16793237045) (lf 29973563404) (lf 16793237045) (lf 16793237045)) (node (lf 38427) (lf 16789862894604) (lf 38427) (lf 38427)) (node (lf 6886012574026480702) (lf 8598068753628220) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 83603) (lf 201009) (lf 83603) (lf 83603)) (node (lf 12804953031818) (lf 24204306476) (lf 12804953031818) (lf 12804953031818)) (node (lf 60661447) (lf 17620549566502) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 7330463907602452) (lf 64344805) (lf 64344805))) (node (node (lf 44906123) (lf 197999) (lf 44906123) (lf 44906123)) (node (lf 12866065) (lf 33876932686) (lf 12866065) (lf 12866065)) (node (lf 6020685853350202382) (lf 17620557430852) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17074789935) (lf 8389845516341284) (lf 17074789935) (lf 17074789935))) (node (node (lf 40708755) (lf 55674452) (lf 40708755) (lf 40708755)) (node (lf 50163379) (lf 17488603052078) (lf 50163379) (lf 50163379)) (node (lf 8600134121530564) (lf 7330462296989704) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 67497705) (lf 6697286402335792) (lf 67497705) (lf 67497705))) (node (node (lf 15281266961550) (lf 33860679696) (lf 15281266961550) (lf 15281266961550)) (node (lf 16545327) (lf 34415116300) (lf 16545327) (lf 16545327)) (node (lf 128667) (lf 17615841943564) (lf 128667) (lf 128667)) (node (lf 17347443313) (lf 9021518440865854) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 43330181) (lf 203069) (lf 43330181) (lf 43330181)) (node (lf 23801976485) (lf 54041646) (lf 23801976485) (lf 23801976485)) (node (lf 31325523653) (lf 15348380230704) (lf 31325523653) (lf 31325523653)) (node (lf 61197991) (lf 8600949602963476) (lf 61197991) (lf 61197991))) (node (node (lf 4866635141830415366) (lf 201607) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5516420955041973266) (lf 14177439079454) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040393805) (lf 11425696716808) (lf 13040393805) (lf 13040393805)) (node (lf 15195742769) (lf 6626916315456550) (lf 15195742769) (lf 15195742769))) (node (node (lf 28628560517) (lf 23128202284) (lf 28628560517) (lf 28628560517)) (node (lf 95803) (lf 15420841050190) (lf 95803) (lf 95803)) (node (lf 126681) (lf 9020136803563528) (lf 126681) (lf 126681)) (node (lf 66976507) (lf 8598067143015472) (lf 66976507) (lf 66976507))) (node (node (lf 87715) (lf 23125317656) (lf 87715) (lf 87715)) (node (lf 17062194719) (lf 14523739169812) (lf 17062194719) (lf 17062194719)) (node (lf 49759) (lf 16798721298444) (lf 49759) (lf 49759)) (lf 199939))) (node (node (node (lf 52252295) (lf 213321) (lf 52252295) (lf 52252295)) (node (lf 14911036967) (lf 25012237366) (lf 14911036967) (lf 14911036967)) (node (lf 8177095005538440) (lf 15349991373874) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674084652486696) (lf 7330053738222628) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 4464141) (lf 51191824) (lf 4464141) (lf 4464141)) (node (lf 8201201189) (lf 24441805864) (lf 8201201189) (lf 8201201189)) (node (lf 15187874321) (lf 5851894024521736) (lf 15187874321) (lf 15187874321)) (node (lf 8813030826419378) (lf 9021515219640358) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41758355) (lf 15420585984076) (lf 41758355) (lf 41758355)) (node (lf 25684698795) (lf 14522662278152) (lf 25684698795) (lf 25684698795)) (node (lf 25473561) (lf 12113699413004) (lf 25473561) (lf 25473561)) (node (lf 13378874294450236) (lf 6697973865543730) (lf 13378874294450236) (lf 13378874294450236))) (node (node (lf 7394316839) (lf 11840180475928) (lf 7394316839) (lf 7394316839)) (node (lf 33848881) (lf 14523474927652) (lf 33848881) (lf 33848881)) (node (lf 17622443339984) (lf 8385581955961870) (lf 17622443339984) (lf 17622443339984)) (lf 206093)))) (node (node (node (node (lf 69253) (lf 202023) (lf 69253) (lf 69253)) (node (lf 10421727417093156) (lf 47212584) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 28641168005) (lf 14523743888422) (lf 28641168005) (lf 28641168005)) (node (lf 124611) (lf 6203739358644244) (lf 124611) (lf 124611))) (node (node (lf 7047339141565572) (lf 213345) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15179472429) (lf 52486216) (lf 15179472429) (lf 15179472429)) (node (lf 54893259) (lf 17622165946428) (lf 54893259) (lf 54893259)) (node (lf 60136109) (lf 8386821859342372) (lf 60136109) (lf 60136109))) (node (node (lf 28097979023) (lf 51210292) (lf 28097979023) (lf 28097979023)) (node (lf 47532693) (lf 17341768297518) (lf 47532693) (lf 47532693)) (node (lf 109267) (lf 6204150064894984) (lf 109267) (lf 109267)) (node (lf 126583) (lf 9020278805920810) (lf 126583) (lf 126583))) (node (node (lf 49102491) (lf 37769232) (lf 49102491) (lf 49102491)) (node (lf 32799277) (lf 28366102540) (lf 32799277) (lf 32799277)) (node (lf 113355) (lf 13079533868044) (lf 113355) (lf 113355)) (node (lf 34560931519) (lf 9020693538703420) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 3412485) (lf 199987) (lf 3412485) (lf 3412485)) (node (lf 16105366963338) (lf 27425544236) (lf 16105366963338) (lf 16105366963338)) (node (lf 102985) (lf 14525087119402) (lf 102985) (lf 102985)) (node (lf 117445) (lf 6626913899537428) (lf 117445) (lf 117445))) (node (node (lf 9432437527680004) (lf 213361) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 5480321169996402704) (lf 33878505556) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 28105870991) (lf 17620560576592) (lf 28105870991) (lf 28105870991)) (node (lf 34288291535) (lf 9023988852385828) (lf 34288291535) (lf 34288291535))) (node (node (lf 7400970914441363) (lf 58820192) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50163367) (lf 8949636793922614) (lf 50163367) (lf 50163367)) (node (lf 8600133718083732) (lf 9019312169836552) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 131829) (lf 9019454977500208) (lf 131829) (lf 131829))) (node (node (lf 15889) (lf 7259819748120592) (lf 15889) (lf 15889)) (node (lf 16543263) (lf 15348102881294) (lf 16543263) (lf 16543263)) (node (lf 25475661) (lf 14318905096204) (lf 25475661) (lf 25475661)) (node (lf 33881697) (lf 8600956045414468) (lf 33881697) (lf 33881697)))) (node (node (node (lf 69127) (lf 213313) (lf 69127) (lf 69127)) (node (lf 49633963) (lf 66123822) (lf 49633963) (lf 49633963)) (node (lf 31325523593) (lf 14526162438192) (lf 31325523593) (lf 31325523593)) (node (lf 64868007) (lf 5992772710976548) (lf 64868007) (lf 64868007))) (node (node (lf 27821153931) (lf 215421) (lf 27821153931) (lf 27821153931)) (node (lf 25146254995) (lf 17475986545694) (lf 25146254995) (lf 25146254995)) (node (lf 15187877449) (lf 14311925749768) (lf 15187877449) (lf 15187877449)) (node (lf 17343750705) (lf 6909078489036838) (lf 17343750705) (lf 17343750705))) (node (node (lf 14588969297028) (lf 51175470) (lf 14588969297028) (lf 14588969297028)) (node (lf 8202774043) (lf 8952252160589908) (lf 8202774043) (lf 8202774043)) (node (lf 108183) (lf 8386955540200456) (lf 108183) (lf 108183)) (node (lf 66975475) (lf 8387373225773104) (lf 66975475) (lf 66975475))) (node (node (lf 5262036981152760836) (lf 25004373016) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 34275686047) (lf 15349983509524) (lf 34275686047) (lf 34275686047)) (node (lf 115423) (lf 6202639041701902) (lf 115423) (lf 115423)) (lf 206083))) (node (node (node (lf 5509489161) (lf 212301) (lf 5509489161) (lf 5509489161)) (node (lf 8468059687) (lf 30112530486) (lf 8468059687) (lf 8468059687)) (node (lf 104011) (lf 16383602121778) (lf 104011) (lf 104011)) (node (lf 120427) (lf 6697147352768548) (lf 120427) (lf 120427))) (node (node (lf 6581132809) (lf 13424765463576) (lf 6581132809) (lf 6581132809)) (node (lf 15717393957) (lf 34124356648) (lf 15717393957) (lf 15717393957)) (node (lf 30253883085) (lf 6625950216243208) (lf 30253883085) (lf 30253883085)) (node (lf 13096641922902068) (lf 9023576803957798) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 48049799) (lf 15421659725908) (lf 48049799) (lf 48049799)) (node (lf 25145726619) (lf 15349980363784) (lf 25145726619) (lf 25145726619)) (node (lf 111317) (lf 14313536366604) (lf 111317) (lf 111317)) (node (lf 67500789) (lf 8597929972496434) (lf 67500789) (lf 67500789))) (node (node (lf 5299825683971458054) (lf 41439262) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 66109) (lf 14525085546532) (lf 66109) (lf 66109)) (node (lf 51779) (lf 6908250634084366) (lf 51779) (lf 51779)) (lf 218387)))) (node (node (node (node (lf 99973) (lf 199979) (lf 99973) (lf 99973)) (node (lf 5370334616419582986) (lf 53516328) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036082504795268) (lf 14525354507302) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117349) (lf 8174064210298900) (lf 117349) (lf 117349))) (node (node (lf 13764334260868) (lf 220075) (lf 13764334260868) (lf 13764334260868)) (node (lf 12869137) (lf 28507678796) (lf 12869137) (lf 12869137)) (node (lf 58038981) (lf 15971288404030) (lf 58038981) (lf 58038981)) (node (lf 31466821804) (lf 8598065532402724) (lf 31466821804) (lf 31466821804))) (node (node (lf 14317311564936) (lf 51213370) (lf 14317311564936) (lf 14317311564936)) (node (lf 32930876053) (lf 15420836846638) (lf 32930876053) (lf 32930876053)) (node (lf 109141) (lf 7330049980126216) (lf 109141) (lf 109141)) (node (lf 126695) (lf 8177090820087850) (lf 126695) (lf 126695))) (node (node (lf 81439) (lf 24465402896) (lf 81439) (lf 81439)) (node (lf 34006726317) (lf 29979867148) (lf 34006726317) (lf 34006726317)) (node (lf 114379) (lf 17615036634124) (lf 114379) (lf 114379)) (node (lf 34291441343) (lf 8389848737566780) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 9705989) (lf 213303) (lf 9705989) (lf 9705989)) (node (lf 6588487181) (lf 45146156) (lf 6588487181) (lf 6588487181)) (node (lf 14114132489) (lf 14526160865322) (lf 14114132489) (lf 14114132489)) (node (lf 60132005) (lf 7331288541329428) (lf 60132005) (lf 60132005))) (node (node (lf 9434640309031940) (lf 219505) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 90768) (lf 34150087776) (lf 90768) (lf 90768)) (node (lf 32132402831) (lf 17623379935336) (lf 32132402831) (lf 32132402831)) (node (lf 34154075342) (lf 9018903879504934) (lf 34154075342) (lf 34154075342))) (node (node (lf 9714463336047620) (lf 66160252) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 25683650215) (lf 7895344989902920) (lf 25683650215) (lf 25683650215)) (node (lf 42567) (lf 8597237140579336) (lf 42567) (lf 42567)) (node (lf 131817) (lf 8175717235849264) (lf 131817) (lf 131817))) (node (node (lf 49681) (lf 17336668019728) (lf 49681) (lf 49681)) (node (lf 33324575) (lf 15349981936654) (lf 33324575) (lf 33324575)) (node (lf 32815693) (lf 17617720998924) (lf 32815693) (lf 32815693)) (node (lf 33874529) (lf 9023170124238928) (lf 33874529) (lf 33874529)))) (node (node (node (lf 37556871) (lf 220481) (lf 37556871) (lf 37556871)) (node (lf 49633957) (lf 26890768436) (lf 49633957) (lf 49633957)) (node (lf 31329718981) (lf 16383601597488) (lf 31329718981) (lf 31329718981)) (node (lf 15194180169) (lf 6696460157996068) (lf 15194180169) (lf 15194180169))) (node (node (lf 27824823947) (lf 210303) (lf 27824823947) (lf 27824823947)) (node (lf 32662972051) (lf 8949633572697118) (lf 32662972051) (lf 32662972051)) (node (lf 15187877393) (lf 5850382196022280) (lf 15187877393) (lf 15187877393)) (node (lf 6633810031208865840) (lf 8597928361883686) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 14592728181380) (lf 14044993460278) (lf 14592728181380) (lf 14592728181380)) (node (lf 5660817894048289818) (lf 8954177916565600) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 8388192490790920) (lf 126663) (lf 126663)) (node (lf 65918651) (lf 8388197859500080) (lf 65918651) (lf 65918651))) (node (node (lf 5263726381305709572) (lf 28494047256) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17480431529118) (lf 16383594257428) (lf 17480431529118) (lf 17480431529118)) (node (lf 115297) (lf 6625951021549582) (lf 115297) (lf 115297)) (lf 200969))) (node (node (node (lf 4758336132710927364) (lf 218447) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14914706987) (lf 26892341306) (lf 14914706987) (lf 14914706987)) (node (lf 53843595) (lf 17622163324978) (lf 53843595) (lf 53843595)) (node (lf 120523) (lf 8385997225615396) (lf 120523) (lf 120523))) (node (node (lf 10884489743) (lf 15419375140888) (lf 10884489743) (lf 10884489743)) (node (lf 15719492117) (lf 27678252072) (lf 15719492117) (lf 15719492117)) (node (lf 30253883025) (lf 8385168833792008) (lf 30253883025) (lf 30253883025)) (node (lf 64349909) (lf 6908254392180778) (lf 64349909) (lf 64349909))) (node (node (lf 9857674860046344) (lf 30115946592) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8809175004832922) (lf 15971274248200) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59093657) (lf 12941289080844) (lf 59093657) (lf 59093657)) (node (lf 66448093) (lf 8599304362041394) (lf 66448093) (lf 66448093))) (node (node (lf 15829951136902) (lf 24469072926) (lf 15829951136902) (lf 15829951136902)) (node (lf 101059) (lf 14526159292452) (lf 101059) (lf 101059)) (node (lf 118501) (lf 9019312975142926) (lf 118501) (lf 118501)) (lf 206101)))) (node (node (node (node (lf 99975) (lf 210223) (lf 99975) (lf 99975)) (node (lf 5372024291182003210) (lf 57384) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20746823) (lf 15971282112550) (lf 20746823) (lf 20746823)) (node (lf 30722629) (lf 7329776712829972) (lf 30722629) (lf 30722629))) (node (node (lf 11279883) (lf 201065) (lf 11279883) (lf 11279883)) (node (lf 15179471401) (lf 34144844876) (lf 15179471401) (lf 15179471401)) (node (lf 6020685853485732934) (lf 16797532743742) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 122479) (lf 8177090014781476) (lf 122479) (lf 122479))) (node (node (lf 75283) (lf 53577292) (lf 75283) (lf 75283)) (node (lf 10911423350197270) (lf 17347405463598) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 6128983214411523092) (lf 6274931126460424) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973415) (lf 9023165023965226) (lf 66973415) (lf 66973415))) (node (node (lf 25677344399) (lf 27686640656) (lf 25677344399) (lf 25677344399)) (node (lf 33872508076) (lf 28374507532) (lf 33872508076) (lf 33872508076)) (node (lf 128723) (lf 14317294477324) (lf 128723) (lf 128723)) (node (lf 9024756338244798) (lf 9023992073611324) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 18106885) (lf 210235) (lf 18106885) (lf 18106885)) (node (lf 8200149541) (lf 47737902) (lf 8200149541) (lf 8200149541)) (node (lf 5912387942937561096) (lf 16385210637354) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 29150759) (lf 9020275853130772) (lf 29150759) (lf 29150759))) (node (node (lf 10615528971) (lf 207221) (lf 10615528971) (lf 10615528971)) (node (lf 7933290003) (lf 21218480158) (lf 7933290003) (lf 7933290003)) (node (lf 8389164252630158) (lf 17624188387438) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195755089) (lf 8174891259944998) (lf 15195755089) (lf 15195755089))) (node (node (lf 24333593235) (lf 26221245480) (lf 24333593235) (lf 24333593235)) (node (lf 93877) (lf 7895482965728332) (lf 93877) (lf 93877)) (node (lf 6165082517612825622) (lf 7331286930716680) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128635) (lf 6909217270168624) (lf 128635) (lf 128635))) (node (node (lf 22051) (lf 17336668053520) (lf 22051) (lf 22051)) (node (lf 17062196783) (lf 14522128550932) (lf 17062196783) (lf 17062196783)) (node (lf 58043085) (lf 15970863194124) (lf 58043085) (lf 58043085)) (node (lf 67500769) (lf 9023997979191400) (lf 67500769) (lf 67500769)))) (node (node (node (lf 39657095) (lf 202053) (lf 39657095) (lf 39657095)) (node (lf 6589011471) (lf 30112006196) (lf 6589011471) (lf 6589011471)) (node (lf 29180138121) (lf 17620552187952) (lf 29180138121) (lf 29180138121)) (node (lf 12674084653025320) (lf 8596416264948772) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 14177456430726) (lf 217471) (lf 14177456430726) (lf 14177456430726)) (node (lf 8527149196461202) (lf 8881876168130590) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040392721) (lf 8172550771186696) (lf 13040392721) (lf 13040392721)) (node (lf 64875251) (lf 9020690585913382) (lf 64875251) (lf 64875251))) (node (node (lf 40185491) (lf 15419384053818) (lf 40185491) (lf 40185491)) (node (lf 33738816187) (lf 14521856968712) (lf 33738816187) (lf 33738816187)) (node (lf 25473621) (lf 8600947992350728) (lf 25473621) (lf 25473621)) (node (lf 13378874296035420) (lf 8600953361059888) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 15692245060258) (lf 34131213336) (lf 15692245060258) (lf 15692245060258)) (node (lf 16546353) (lf 14522132745252) (lf 16546353) (lf 16546353)) (node (lf 9022690991124688) (lf 8174200843947022) (lf 9022690991124688) (lf 9022690991124688)) (lf 198925))) (node (node (node (lf 4758337233298133508) (lf 212309) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14910508559) (lf 30113579066) (lf 14910508559) (lf 14910508559)) (node (lf 8247326714725514) (lf 14527776202812) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772907) (lf 6697284791723044) (lf 62772907) (lf 62772907))) (node (node (lf 12853773) (lf 42810398) (lf 12853773) (lf 12853773)) (node (lf 47539861) (lf 17347405463592) (lf 47539861) (lf 47539861)) (node (lf 30253879953) (lf 6203875186985992) (lf 30253879953) (lf 30253879953)) (node (lf 66448085) (lf 6626916852327466) (lf 66448085) (lf 66448085))) (node (node (lf 56963733) (lf 33865660528) (lf 56963733) (lf 56963733)) (node (lf 96829) (lf 17620541702152) (lf 96829) (lf 96829)) (node (lf 47691) (lf 17614231324684) (lf 47691) (lf 47691)) (node (lf 130687) (lf 9023990731434034) (lf 130687) (lf 130687))) (node (node (lf 14103629349) (lf 27690310686) (lf 14103629349) (lf 14103629349)) (node (lf 11428729413) (lf 16383598451748) (lf 11428729413) (lf 11428729413)) (node (lf 117411) (lf 8175712672446478) (lf 117411) (lf 117411)) (lf 198949))))) (node (node (node (node (node (lf 9735) (lf 208165) (lf 9735) (lf 9735)) (node (lf 14105727525) (lf 34132786206) (lf 14105727525) (lf 14105727525)) (node (lf 30789702341) (lf 14522670142502) (lf 30789702341) (lf 30789702341)) (node (lf 124651) (lf 8177087061991438) (lf 124651) (lf 124651))) (node (node (lf 27017941637) (lf 210267) (lf 27017941637) (lf 27017941637)) (node (lf 90673) (lf 27701320776) (lf 90673) (lf 90673)) (node (lf 11686719445829644) (lf 16795921606716) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 61708973) (lf 6909078220601380) (lf 61708973) (lf 61708973))) (node (node (lf 10884489737) (lf 83502) (lf 10884489737) (lf 10884489737)) (node (lf 49638053) (lf 17477865627692) (lf 49638053) (lf 49638053)) (node (lf 15421267873936) (lf 8174200038640648) (lf 15421267873936) (lf 15421267873936)) (node (lf 34021427925) (lf 8175716430542890) (lf 34021427925) (lf 34021427925))) (node (node (lf 15480339) (lf 5569595485728784) (lf 15480339) (lf 15480339)) (node (lf 16793237037) (lf 28363475980) (lf 16793237037) (lf 16793237037)) (node (lf 6237280849675981850) (lf 17614499761164) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6886012573489609790) (lf 9020281221839932) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 99987) (lf 203057) (lf 99987) (lf 99987)) (node (lf 16105367230114) (lf 24472742956) (lf 16105367230114) (lf 16105367230114)) (node (lf 54365831) (lf 14523476500522) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 8174888844025876) (lf 61196997) (lf 61196997))) (node (node (lf 53302923) (lf 205711) (lf 53302923) (lf 53302923)) (node (lf 29647401) (lf 34145369166) (lf 29647401) (lf 29647401)) (node (lf 32132931275) (lf 17622168043588) (lf 32132931275) (lf 32132931275)) (node (lf 6597710796861000750) (lf 8600951750447140) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 47000211) (lf 58769443) (lf 47000211) (lf 47000211)) (node (lf 48064167) (lf 6556824327711796) (lf 48064167) (lf 48064167)) (node (lf 7755433910044820) (lf 8174887233413128) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 131831) (lf 7330605104653360) (lf 131831) (lf 131831))) (node (node (lf 7824008685366414) (lf 34129116176) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16545311) (lf 14519711049742) (lf 16545311) (lf 16545311)) (node (lf 8811378329097370) (lf 17616110380044) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33881725) (lf 9023580025183294) (lf 33881725) (lf 33881725)))) (node (node (node (lf 51718789) (lf 205117) (lf 51718789) (lf 51718789)) (node (lf 46488235) (lf 55617582) (lf 46488235) (lf 46488235)) (node (lf 27030030985) (lf 14525088692272) (lf 27030030985) (lf 27030030985)) (node (lf 64872167) (lf 9023162071175188) (lf 64872167) (lf 64872167))) (node (node (lf 4866635143709728266) (lf 211325) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25146780339) (lf 15414394379294) (lf 25146780339) (lf 25146780339)) (node (lf 15187877453) (lf 11700575672328) (lf 15187877453) (lf 15187877453)) (node (lf 17343763025) (lf 8175028698899494) (lf 17343763025) (lf 17343763025))) (node (node (lf 28635902613) (lf 26220194862) (lf 28635902613) (lf 28635902613)) (node (lf 8471737907) (lf 8952251355283534) (lf 8471737907) (lf 8471737907)) (node (lf 111255) (lf 6909211901459464) (lf 111255) (lf 111255)) (node (lf 66451187) (lf 9020279611227184) (lf 66451187) (lf 66451187))) (node (node (lf 91811) (lf 39869464) (lf 91811) (lf 91811)) (node (lf 17062190623) (lf 14525081352212) (lf 17062190623) (lf 17062190623)) (node (lf 48719) (lf 17623358165004) (lf 48719) (lf 48719)) (lf 201987))) (node (node (node (lf 6977933276680327) (lf 214345) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8468585999) (lf 26891292726) (lf 8468585999) (lf 8468585999)) (node (lf 8177644761352328) (lf 14526162962482) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61198025) (lf 8174478674646052) (lf 61198025) (lf 61198025))) (node (node (lf 6581132813) (lf 42807320) (lf 6581132813) (lf 6581132813)) (node (lf 8201201173) (lf 27669322792) (lf 8201201173) (lf 8201201173)) (node (lf 15192072721) (lf 5992631513925640) (lf 15192072721) (lf 15192072721)) (node (lf 125557) (lf 8389845784776742) (lf 125557) (lf 125557))) (node (node (lf 48049811) (lf 27431592012) (lf 48049811) (lf 48049811)) (node (lf 25684698779) (lf 14523467587592) (lf 25684698779) (lf 25684698779)) (node (lf 23368217) (lf 12938336279564) (lf 23368217) (lf 23368217)) (node (lf 67500795) (lf 7331292567861298) (lf 67500795) (lf 67500795))) (node (node (lf 5298136284355380230) (lf 12802238995480) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 66111) (lf 15348108648484) (lf 66111) (lf 66111)) (node (lf 52837) (lf 6274931931766798) (lf 52837) (lf 52837)) (lf 208141)))) (node (node (node (node (lf 71301) (lf 207143) (lf 71301) (lf 71301)) (node (lf 5335924437551695880) (lf 47737896) (lf 5335924437551695880) (lf 5335924437551695880)) (node (lf 30791801541) (lf 15348377609254) (lf 30791801541) (lf 30791801541)) (node (lf 124579) (lf 6274108103346196) (lf 124579) (lf 124579))) (node (node (lf 13763258682500) (lf 215393) (lf 13763258682500) (lf 13763258682500)) (node (lf 12869161) (lf 33875359816) (lf 12869161) (lf 12869161)) (node (lf 53843653) (lf 14526166108222) (lf 53843653) (lf 53843653)) (node (lf 66427565) (lf 8597928093448228) (lf 66427565) (lf 66427565))) (node (node (lf 28097979017) (lf 47793718) (lf 28097979017) (lf 28097979017)) (node (lf 64318117) (lf 17479207775278) (lf 64318117) (lf 64318117)) (node (lf 108227) (lf 6626362533106696) (lf 108227) (lf 108227)) (node (lf 33353271) (lf 7331841249937450) (lf 33353271) (lf 33353271))) (node (node (lf 49100435) (lf 23123220496) (lf 49100435) (lf 49100435)) (node (lf 11126790997698604) (lf 29976715276) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 128733) (lf 14316489167884) (lf 128733) (lf 128733)) (node (lf 34560929519) (lf 8177093236006972) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 9703941) (lf 202035) (lf 9703941) (lf 9703941)) (node (lf 88621) (lf 27693980716) (lf 88621) (lf 88621)) (node (lf 14114132549) (lf 15349720840234) (lf 14114132549) (lf 14114132549)) (node (lf 117413) (lf 7330601346556948) (lf 117413) (lf 117413))) (node (node (lf 9434636550935556) (lf 215409) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 90796) (lf 34146942036) (lf 90796) (lf 90796)) (node (lf 32132931215) (lf 17622171189328) (lf 32132931215) (lf 32132931215)) (node (lf 17486886587598) (lf 6204154091426854) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 76309) (lf 83568) (lf 76309) (lf 76309)) (node (lf 50163351) (lf 8952248670928954) (lf 50163351) (lf 50163351)) (node (lf 45639) (lf 6626912288924680) (lf 45639) (lf 45639)) (node (lf 125673) (lf 6697973597108272) (lf 125673) (lf 125673))) (node (node (lf 49695) (lf 7893138450438160) (lf 49695) (lf 49695)) (node (lf 33324599) (lf 14525079779342) (lf 33324599) (lf 33324599)) (node (lf 32817757) (lf 15968178829324) (lf 32817757) (lf 32817757)) (node (lf 17346912865) (lf 9023580830489668) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 3936775) (lf 215361) (lf 3936775) (lf 3936775)) (node (lf 25413638821) (lf 66649134) (lf 25413638821) (lf 25413638821)) (node (lf 29180138181) (lf 14527773057072) (lf 29180138181) (lf 29180138181)) (node (lf 60657319) (lf 6203878945082404) (lf 60657319) (lf 60657319))) (node (node (lf 21378702983) (lf 217469) (lf 21378702983) (lf 21378702983)) (node (lf 32664021683) (lf 6556821374921758) (lf 32664021683) (lf 32664021683)) (node (lf 10892382737) (lf 15961199482888) (lf 10892382737) (lf 10892382737)) (node (lf 12956660217204816) (lf 7331290957248550) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 14592728181394) (lf 33865660462) (lf 14592728181394) (lf 14592728181394)) (node (lf 16524801587) (lf 17483234336852) (lf 16524801587) (lf 16524801587)) (node (lf 114375) (lf 9020274242518024) (lf 114375) (lf 114375)) (node (lf 66975467) (lf 8598479459878960) (lf 66975467) (lf 66975467))) (node (node (lf 5263726381306497570) (lf 26883428376) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 34275683999) (lf 14526155098132) (lf 34275683999) (lf 34275683999)) (node (lf 114383) (lf 5851894829828110) (lf 114383) (lf 114383)) (lf 207763))) (node (node (node (lf 9808650761) (lf 210255) (lf 9808650761) (lf 9808650761)) (node (lf 6319525391) (lf 47767606) (lf 6319525391) (lf 6319525391)) (node (lf 20748875) (lf 16795918985266) (lf 20748875) (lf 20748875)) (node (lf 29152811) (lf 6908253586874404) (lf 29152811) (lf 29152811))) (node (node (lf 10876100105) (lf 13425302336536) (lf 10876100105) (lf 10876100105)) (node (lf 15717393941) (lf 14595394670632) (lf 15717393941) (lf 15717393941)) (node (lf 28105874065) (lf 6696318960945160) (lf 28105874065) (lf 28105874065)) (node (lf 6705727163172169780) (lf 9023989120821286) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 6414433838244998) (lf 28505333844) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33737762475) (lf 14526151952392) (lf 33737762475) (lf 33737762475)) (node (lf 56994457) (lf 11429454825484) (lf 56994457) (lf 56994457)) (node (lf 67500765) (lf 9020142440708146) (lf 67500765) (lf 67500765))) (node (node (lf 24471487622) (lf 23126890526) (lf 24471487622) (lf 24471487622)) (node (lf 66097) (lf 15349719267364) (lf 66097) (lf 66097)) (node (lf 54887) (lf 7330463102296078) (lf 54887) (lf 54887)) (lf 198933)))) (node (node (node (node (lf 71303) (lf 203051) (lf 71303) (lf 71303)) (node (lf 5372024291182269986) (lf 54041640) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632260609156) (lf 15349988228134) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 8596276678510612) (lf 30724709) (lf 30724709))) (node (node (lf 71179) (lf 221537) (lf 71179) (lf 71179)) (node (lf 29647407) (lf 30118297676) (lf 29647407) (lf 29647407)) (node (lf 15146256012484) (lf 15972899016766) (lf 15146256012484) (lf 15146256012484)) (node (lf 33884313772) (lf 9020278000614436) (lf 33884313772) (lf 33884313772))) (node (node (lf 27963499150) (lf 52512328) (lf 27963499150) (lf 27963499150)) (node (lf 8597930391455892) (lf 17344989535278) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 15725791765) (lf 8174474916549640) (lf 15725791765) (lf 15725791765)) (node (lf 126647) (lf 8388197054193706) (lf 126647) (lf 126647))) (node (node (lf 16530959) (lf 25002275856) (lf 16530959) (lf 16530959)) (node (lf 34006723245) (lf 28369779724) (lf 34006723245) (lf 34006723245)) (node (lf 128735) (lf 12942899699724) (lf 128735) (lf 128735)) (node (lf 34290392767) (lf 8600954971672636) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 18094597) (lf 214327) (lf 18094597) (lf 18094597)) (node (lf 8199099941) (lf 33868019756) (lf 8199099941) (lf 8199099941)) (node (lf 5912387943877872708) (lf 14527771484202) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 118375) (lf 8175713477752852) (lf 118375) (lf 118375))) (node (node (lf 9434640309819908) (lf 221553) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 46487696) (lf 66123888) (lf 46487696) (lf 46487696)) (node (lf 8389164252632262) (lf 17623383081064) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34154073294) (lf 6626778876502054) (lf 34154073294) (lf 34154073294))) (node (node (lf 9716662359303172) (lf 66668158) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25683644055) (lf 14045646198856) (lf 25683644055) (lf 25683644055)) (node (lf 60999) (lf 9019449608791048) (lf 60999) (lf 60999)) (node (lf 131801) (lf 8386823469955120) (lf 131801) (lf 131801))) (node (node (lf 19804102078480) (lf 15412519550992) (lf 19804102078480) (lf 19804102078480)) (node (lf 8471211567) (lf 16385203297294) (lf 8471211567) (lf 8471211567)) (node (lf 59095765) (lf 14319978842124) (lf 59095765) (lf 59095765)) (node (lf 67501821) (lf 9023582441102416) (lf 67501821) (lf 67501821)))) (node (node (node (lf 39654023) (lf 222127) (lf 39654023) (lf 39654023)) (node (lf 12942929384612) (lf 27427641396) (lf 12942929384612) (lf 12942929384612)) (node (lf 29178038921) (lf 16385212210224) (lf 29178038921) (lf 29178038921)) (node (lf 15194180137) (lf 7329778860313636) (lf 15194180137) (lf 15194180137))) (node (node (lf 10877042234502) (lf 211867) (lf 10877042234502) (lf 10877042234502)) (node (lf 32664020627) (lf 13765131145246) (lf 32664020627) (lf 32664020627)) (node (lf 13040392777) (lf 6202225919532040) (lf 13040392777) (lf 13040392777)) (node (lf 12956660215619632) (lf 9020140830095398) (lf 12956660215619632) (lf 12956660215619632))) (node (node (lf 14430743) (lf 17343528368182) (lf 14430743) (lf 14430743)) (node (lf 25685227187) (lf 17488603052144) (lf 25685227187) (lf 25685227187)) (node (lf 102039) (lf 8599298724896776) (lf 102039) (lf 102039)) (node (lf 8954181570909370) (lf 8599304093605936) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 24338844293) (lf 30104666136) (lf 24338844293) (lf 24338844293)) (node (lf 34141467806) (lf 16795911120916) (lf 34141467806) (lf 34141467806)) (node (lf 33866321) (lf 8174063404992526) (lf 33866321) (lf 33866321)) (lf 201993))) (node (node (node (lf 4758337232222555140) (lf 221519) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14910510607) (lf 27429214266) (lf 14910510607) (lf 14910510607)) (node (lf 61710027) (lf 14525360274492) (lf 61710027) (lf 61710027)) (node (lf 120491) (lf 8597103459721252) (lf 120491) (lf 120491))) (node (node (lf 4463113) (lf 26212360216) (lf 4463113) (lf 4463113)) (node (lf 15717386773) (lf 17482429013032) (lf 15717386773) (lf 15717386773)) (node (lf 30253882057) (lf 8596275067897864) (lf 30253882057) (lf 30253882057)) (node (lf 64349877) (lf 8174891796815914) (lf 64349877) (lf 64349877))) (node (node (lf 40185493) (lf 17347415701600) (lf 40185493) (lf 40185493)) (node (lf 8809175004828826) (lf 15972884860936) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 111305) (lf 13491046991884) (lf 111305) (lf 111305)) (node (lf 66448061) (lf 9021516830253106) (lf 66448061) (lf 66448061))) (node (node (lf 15829951136902) (lf 25005945886) (lf 15829951136902) (lf 15829951136902)) (node (lf 102083) (lf 14527769911332) (lf 102083) (lf 102083)) (node (lf 120549) (lf 6626913094231054) (lf 120549) (lf 120549)) (lf 214297)))) (node (node (node (node (lf 75403) (lf 216367) (lf 75403) (lf 75403)) (node (lf 25144153739) (lf 66123816) (lf 25144153739) (lf 25144153739)) (node (lf 54366919) (lf 15972892725286) (lf 54366919) (lf 54366919)) (node (lf 30722597) (lf 9018901463585812) (lf 30722597) (lf 30722597))) (node (node (lf 40705675) (lf 202089) (lf 40705675) (lf 40705675)) (node (lf 12868113) (lf 28508203086) (lf 12868113) (lf 12868113)) (node (lf 6020121941324106766) (lf 17622166470718) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17075330639) (lf 8388196248887332) (lf 17075330639) (lf 17075330639))) (node (node (lf 13380115) (lf 54085198) (lf 13380115) (lf 13380115)) (node (lf 10915272581735462) (lf 17484844941358) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 29718055573) (lf 6626774849970184) (lf 29718055573) (lf 29718055573)) (node (lf 66973367) (lf 9023577340828714) (lf 66973367) (lf 66973367))) (node (node (lf 15277104901262) (lf 28491950096) (lf 15277104901262) (lf 15277104901262)) (node (lf 33872505004) (lf 31193878540) (lf 33872505004) (lf 33872505004)) (node (lf 108187) (lf 15966568210444) (lf 108187) (lf 108187)) (node (lf 9024755801373886) (lf 7331843934292030) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 39129733) (lf 212283) (lf 39129733) (lf 39129733)) (node (lf 6588484109) (lf 48788526) (lf 6588484109) (lf 6588484109)) (node (lf 5912387943877872648) (lf 16795916888106) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62771943) (lf 8177087867297812) (lf 62771943) (lf 62771943))) (node (node (lf 10615528967) (lf 203659) (lf 10615528967) (lf 10615528967)) (node (lf 5514450355327091730) (lf 12390725868574) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8389164117101710) (lf 17624990548084) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195755057) (lf 8385997494050854) (lf 15195755057) (lf 15195755057))) (node (node (lf 28628560531) (lf 30107549736) (lf 28628560531) (lf 28628560531)) (node (lf 93849) (lf 14183622024268) (lf 93849) (lf 93849)) (node (lf 111315) (lf 8175711867140104) (lf 111315) (lf 111315)) (node (lf 33356411) (lf 7331429738380336) (lf 33356411) (lf 33356411))) (node (node (lf 26147) (lf 17474107531280) (lf 26147) (lf 26147)) (node (lf 17062196767) (lf 14522665423892) (lf 17062196767) (lf 17062196767)) (node (lf 66435797) (lf 16383181627404) (lf 66435797) (lf 66435797)) (node (lf 34560669920) (lf 9023998784497774) (lf 34560669920) (lf 34560669920)))) (node (node (node (lf 43851399) (lf 204101) (lf 43851399) (lf 43851399)) (node (lf 14911036971) (lf 47243316) (lf 14911036971) (lf 14911036971)) (node (lf 31327621769) (lf 17622162800688) (lf 31327621769) (lf 31327621769)) (node (lf 6489131342348980264) (lf 9018628733160484) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 14177456166022) (lf 219519) (lf 14177456166022) (lf 14177456166022)) (node (lf 8527424074368146) (lf 17338547101726) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 15187876369) (lf 9016975707610120) (lf 15187876369) (lf 15187876369)) (node (lf 64349875) (lf 8177090283216934) (lf 64349875) (lf 64349875))) (node (node (lf 41759383) (lf 17480968371258) (lf 41759383) (lf 41759383)) (node (lf 25416263339) (lf 15346490689544) (lf 25416263339) (lf 25416263339)) (node (lf 23374409) (lf 9023160460562440) (lf 23374409) (lf 23374409)) (node (lf 13378874296035388) (lf 9023165829271600) (lf 13378874296035388) (lf 13378874296035388))) (node (node (lf 15691169481860) (lf 7892177451498520) (lf 15691169481860) (lf 15691169481860)) (node (lf 32317) (lf 15346766466084) (lf 32317) (lf 32317)) (node (lf 15491736383696) (lf 6626363338413070) (lf 15491736383696) (lf 15491736383696)) (lf 199949))) (node (node (node (lf 20573393543) (lf 214357) (lf 20573393543) (lf 20573393543)) (node (lf 14914706959) (lf 48816186) (lf 14914706959) (lf 14914706959)) (node (lf 105037) (lf 15352409923644) (lf 105037) (lf 105037)) (node (lf 65918635) (lf 7330603494040612) (lf 65918635) (lf 65918635))) (node (node (lf 21242381) (lf 51199006) (lf 21242381) (lf 21242381)) (node (lf 64318131) (lf 33855430696) (lf 64318131) (lf 64318131)) (node (lf 15421268400328) (lf 6274243931687944) (lf 15421268400328) (lf 15421268400328)) (node (lf 66448053) (lf 9019454172193834) (lf 66448053) (lf 66448053))) (node (node (lf 56963721) (lf 33874049136) (lf 56963721) (lf 56963721)) (node (lf 16021045) (lf 17622152314888) (lf 16021045) (lf 16021045)) (node (lf 63069) (lf 12116920650764) (lf 63069) (lf 63069)) (node (lf 17347436095) (lf 6909218880781372) (lf 17347436095) (lf 17347436095))) (node (node (lf 6587436553) (lf 28495620126) (lf 6587436553) (lf 6587436553)) (node (lf 5840188786643076100) (lf 16795915315236) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120551) (lf 8386818906552334) (lf 120551) (lf 120551)) (lf 199973))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x811c5fe6ab85c617e99c645d832d55fc846014517736c8c0e2fc8f86678837230f80720ea90064539176400917e3f08dd63ac8d2234988fe123999a68a865704d81690f3ceb66ac439f1f98a2e200432f6928f86678832e0fc9a0a193838e1039aa632283e10cbda4a0f3a046193838e0cb83de1a2864e0e38f86678803202f85ba66d85f269e86563fe9186409a08a68a84ba04ea0d90cbc68a193838e5b896e630085ae3708dbe16783ee6ab801a03280c602f8ab666d839e68a86be1b286da8309a920d384ce0cb957d0e7cf866788c3e0dc84ba118813a10a902e45f90020e785ee67182fa0a560470f3864e0e39fd630083e17f5c38e19385c200c83dd7e2ccde7e243cf692838e68283ce1319fd613284c266d9aaa6a4814233e86ca11643cf6928f8667883720f391863fea0de571a0b60e855c73e1a04667846573e199e21be847a5719aae0e38dbe83385fe3e199e20dc96e25b98c56834839a0e89a523108c367e19aa26a986561fa808e291888a20b60d33e199e282dc06a66655c70dc8c3e179839d0f3da0a692838e3e199e20dc90260f395c617185fa17c85fe6719a7a6ab847a834a0e668aa0e21a49a9283c8eb66aca0f66aa8c7a337a0b583dcf261e960f33e199e20dc80720e69006453917630fa0ea10c8be237560e73e199e20dc9a4a69e847a01c839a400917e3f0999a3e199e26929a7a11e80728359fe266d60d704c81ce05660d33e199e20dc9a4a11e9a0a1a2a0e28229a290f3d026404838e3e199e20dc8632834864a0f38bde31e9a9200280a66aa99b6837843268a8cfa050845a1afa0d5837cf86678847e66655c76829a4a0e38f8667895c616ca0e63e199e21a28372837a0e3409901210b842a2f7800a0f5608b1b2a089571d026692838e3e199e20dc8022013823a095824e6718072571a0e216d8bf23718dbe6ab8c3e17b83a6401914e3f98f8667885ee01c96e25b9827228a8a2e83bdaa2823883183ac13666660e33e199e2838a0e711e846271b60e31a28f86678837210ba0dd571cf8667890264049a0a69283722f783d600295c61a2a0da837da2a1b286be8359a91836c3721188429571cf86678824e671838e16d8dbe6ab85ee57160d71ee9a79834cf86678837218c864e68283f20f4604730f8c368119aad833c5fe194825216e60cb2b58ab50fac0ca0fa60c73278ab57edc08e7ed60c317183863e199e269e9a5217285e66989aae1938dbe7e1513f45f913d82fcce234960bb0c8831e01460b70de901240983d600284313efd18a3ef60b32e08ef582bcc0e3584f833e0801582ac31e1ba607b31fa0793e2cf8a00560a736f9aad828cc5e349609f0ce81ad826c7e630e8a2e20160973f8917e3f060932b58a51823c92a2478b4d822c7ba6a45057461905545ecdde09c8f9e45e6087417917e40b4f878199a7a3e187d2692608307e815981fc7ea20c607b3c98d6181dcc7e33560731f98806377a06f42fa06b4539175819c60e317838212a83b9818c0be0f9605f3ef918a412605b0f783e200b8bfe1166057319838218783b9812c3828125a9b0e09a99814d186404604f0e08c5e12583b9812cc5e0ee60473979aa5406c3820248c6a0f04f933e490193fdd14e3fd60431fb80c225a8c922155c6f71b9a2980fcd2280ecce680dccea2d360333388d61411d012461904580bc13611a84293e1c4a23e1602b405902b4629029809c01a00783e62ff8451808c23e15f50878039085807e00e3ee601b1fa809231a8829805c7ea0248c6a20b60132b68a553e7cf9e3fa600f4619025802ccee34a6007405905b4629059003c37e003809a16186320fa60034448fc97ffcfc242ed17e42e5ffb36f85bd3e1c3827fc9aa27fd801e015808a6718c5e0ee85c617d861e1839a626ab9a7a0df823e36d8a2e09c8fde3e19056162868a1a5844a68a5ff70e08c5e0ef5ff30e0809231a83bd7fbd17e4005feb340814e1155c6f1af9a7944dcf9244d8be570ac14233e84516a6c5b216d80222fc83c534dcb6e2b48bbd34bcd2e2fb8d3506ec37a02984de0f541b706d802e06e5a536789a7a17899c5690da4270a85ea7455a4317985ee71b5a330288c760f55a236889a3269084ea6945a3312f84b66a65a236869a321349a217f9c14e2d35fe30508cee1165fdf3259fdb3388d717f5da0a69284b268a5fd32e68ae227e8bbd7f3c4020fc99e57e9cb9e7e9488b22a888a2ad5fcb33e8d655cbd72e5cc8ab57f1cba21ec97e57f0c6f27efceaa3a98c257eedfa20d388d70c58051232c8d62a188c97edc7ea2918c6220c4cf333d8cf22d35fb34468ccb46590f9331ccca2f38cc57ebc31605450eb46591193e8cfa243a5fab2e7883e23889d625c5fa720f897935bcea23ce4d6b33e84591b9cd6e2ff8d691b8c6e62d286e1354cc723378d517e8c2ca0c4834d7e7cd063448c257e6d4fa1c094657e5cd0a3458c257e4c31a0d05f8f1d185761905f8b0de84ea1a4842d7e1c24e16e5f830dc83a1) (ReplayFast.packedGroup 6 0x19161c346e903f459903d86fca1a85f61bb43f909970acea21e5831a86d9c2a1bb42830a4828201461b72e982d60c6834d86cc8e22d361af193862d3b0c70a3b061ab2c78b221ba60f72e9a0f5830c79683061a704180fe01461a30c286421a9906a41fd19641f619f28487fa28c619b39fa0f9419d1ae419619738c8e3a3094a532b78a5142ad0ae42a619346e90e745990e5863ce122df8ef5862cba61e69f91861cf72860cb762f0617f0a38a5185ecac62708bb185dc1a67ea61732888b4d85bcc8a335616b31483b9859cb7e29446bf28686bd858cb7227d8bbd857c5e6741506f460906d3fbd1823fb615b38a8e22309519346591923b1615746ba155838e0e246a615742587e145cd17e45c61533a78e9a309614f2888e9a3726013286a011852c4ee79b61472e88ea21e68f41850c1a625c613f2868b7a294613b2868a5184dc80a292613327788e224b612f3118d2584aca1a292512744a9125849cce271b412b09385b1049c1260068129848cb763bd611f31fa11b3118cd5381cdee3818c25845c58e1b8611315d9ec9843c58e1ba610b0c581960cf507742b9075837c716837610746b91a9840cb92387875e3c160ff0c68ba67e486ea0b282d616e60fb2e48e1e1e28f0583cce1e1d7a0f1839cb9a839519b20f88d143fd19646450fb43f8ec24609199432d0fa46590c983dc7920b59f9183ccb9239f8f4e8378f0683bd19246591b1839cae683960eb31f8f3143ad0ea4644df73798df630960e72dd8f7a2f060e346b9095837cf4e836ce7e3b060d30af9f9123dc32223d8b4d34dcb9a34d43a301e83a1833cb7a2028a4d404c0ee3e9d0124618fa5831ccfa35860c33a8a0a738f8f35811cc2e32e43eb0e18c9e0fa43db0e1a0461998ab632783d9811c3860f8a03738aa0c57f5d0563fe5c6f3118d296a8c1ca0575a0b3258d61671c14a2d356e73158ef5571caee2ad517733b844d423ccde13b813a10c508b322a061409c0ba2ad5003453908d1b3c6ce0cd87a13facc7e3584fcb04e84de10c46bf2db8a510f6c0ca0f943cf05084510cbc3ce192a0460f3864e682864a6a483da163868a0cb838e57186be1b186c268a84da4098f8667883725b896e6129999a01a8fea10a902e40c917e44490023f283a20fe9aa6311856e070816223f873e34a8ef280d50270f3864a6a483da163845e1cf8ee21f39ab120ce00e3fe43cf3e199e220c96066ab8c3e0f6868a0e3837242283ce1b086da1b39a7a68a9a92829846e45da0d20ea8ffa461902683a8429581c38e17f8dbe16e517713984da45d99b602f9a09422c8320f6832e0e38f86678837237186c61b785ba69e9a2a17185fa17f846e6719aae01c8c3e0ea900245f8fc26668fea83043cf20c83da0cb838e3e199e25b896e60f388fe8239aa26668c4201e8fea5819089430d11243056073e199e211c848671b508b1a2838e3e199e20dc816a3f08fba45f918640090260ea85c682985ba69e8c021af86ae68a9a9210a84da0f89a093fac12e04d9a2a1238dd733b84510f3c8320f6868a0cb8f866788372581845e129848e69e86ee68a999a01a81367f584363368bd22f88cde6aa8dd66a98fea400917e42283ce1c7a0a70e38f8667885c6179a0a616e43cf3ac8d222fa8c563589aae3c983cd830cf86678806a833832d375cf86678806a0cb8c4615a8d220708eb2397815a6ab8fc2179917e45c8dd57f5cf86678806a0cb90324448fca8335a538148ff9581c55e0cb4feb3e199e230d83720ea83a2830a0893f8cbf23038d2920cc3da3e199e23f8883269e86be68a84726664fe33e199e209399c601c83da16b859a095823a01380221a283725b896e65819a7a6949fd66ab8c563fa8eb23a5871e422917e4008fe20ea82723108a2a83b4feb3e199e201c83723858e5e28a9aa609c8c363fa83aa44490097f5cf8667880720dc8c3e0ea90064538fe609a82e21a156073e199e209399c60f6859a00c832e0e386be1ab9a2a6a4917658185ee7f59aad822c3fa6825fd71298eee1cf5607129960545dc4da0f79a090f6c32e3e199e20f6838e82285b636f9aae16c824e67185ee7f59175822c3da0cba08a1298731822c64a811da921ef9a797f5c3da11788321cc9a7920ccf8620c99e10f6cf8667885f269e83da20cc48666643db8118f86678837217f9aae30f85c617e99c601c83aa401914e3f9900245f8fc20e396e25b9999a7f59a0a0f683fa6a9867a1708022013823a094827228a8a2e6a88832313882e2228c8230948332fba08a23f88310f6c5fa671a0463e199e20dc85fe6ab8c3e17180720ea900245f8fc20cb838e0f6a0da116803e19e85c1836d99a68a813683343db66685fa671a0463e199e20dc85fe6ab8c3e17180720ea90064538fe6400917e3f08ffa46190120cba08a23f83da833c15a82dc1c215a43db3048bee3e199e201c838e0dc800a004813609c9a2a28a8a2e33e9aa26aa883231e80220f68632170608b05a813633b9a29)) (q (ReplayFast.packedGroup 6 0x2d58aba26b87fa8a36313316882d8c3c0be0fb630b3db8e8a8c1ce263cc63031698dc98bfce1e8a062fb31aa07d8bdd0e644862f3262a0598bbc83e28162eb3388d298b9caaa25f62e31e783418b7d0e646e8f0d3e5cb920ab8e1e3e591be3c062db24ea1923c062d72c18eb98b4cb660998dd228e62cf38f879e3d0411b02a81198b2c79a8b062c700c82958b0cea23cd4a7b46d82ae29e62bf8868b4d8aecd423c2459738d859637262b72c18f01462cad246262b31b78b4d8abc31a0d350cb00f8295164d0ca28c42cf0b3859133cccfa114496733c896623e62ab20f89718a9e21a3bd62a323a892d461c08620948e72398b4d0b6c2da461629f2b9a1618a6cae63de8bb97ecdfb228c629786489398a4c9468648f098a3ca36332911a2ec628b24e8d9e3e8cfa245a62870b280518a0ce7e3c1627f0d2a27b0cf831a1e94593164825989dc8e225b627320e894589bcd46251626b0b28259899cc960fb469f1a78b0d3f7dfd61614f833e08fdd871c09231a83c581cce8a3cc605b237893980bcb063b160270238829808c8e225c5fcf35087863c35fc72468b4d7eecd3e24e5a33402a00205b40b702a80b625c51af01f8086293519702d8ab5207c81e84a518b2db8bb9461c2ce0144a4b2868a49460cc3a81c400f0e1800d45fcba67ee5177387a1c5454cba67f143a331083a1453c38645d514b0e2a059451c38a45d4fcb0dd8fc944cc3fe7f3512b0dfa021444c40668c510f0dea02d442c38a80945870df8585160c37e160458b0df858915fc37e15f43d70dd83d50f4c3760f444330de843110ac37a10a44370de843510bc37a10b443b0de84391ffc7e61ff48031f98801201c7e620143ab0dc83a924fcb8e24f4a3b2848a3928cca1228c4bb32e28bb13c1cb923c14f0b2e48f093c0cb923c04f132e48f11252cb8e25249472e3894524ecb8e24e49432e389410e9c3720e9439b0dc83993e5d12a3e5424344a8241434d12a4344f8f45f8f8d3ebd17e3eb4f8b4628f8942dd18a42d4fff4628ffd29ed18229e50234609021436d1964364b0f46b8b0d41ed1ae41e503b46b9039424d0924545107424914543cd09243c50c742490c53f5d1123f54fb34448fb13f9d14e3f94be74618be53e0d1863e04fdb46191493f4d1863f44be744c8be52c3d10e2c34a7b4418a793e5d10a29e42433f68241005cf960054f8f3e3801585ecb8a85e626317f8dbe094865216e60cf2b58b7a83362270af83413c3cb923c361d32dfa1d183acba283a61632e6a161855caf2855412b0e38129861cba2861609b01da099423c37a42343cf0e283cd818c3868185fe30e29fe17fec38e7fe59e33259fc935bcba235b4d6b0e28d690f1c3820f143c30e083c1208c7ea208482f1fa882d372ca22372425b28982590eec3820ee43bf0e083bd0edc3820ed43ef0e183ed112c38a1124bc72e68bc52efcb9a2ef4bbb2e68bb90f9c3860f943e30e183e10f7c3860f74a5b2868a59293ca1a2934a572868a5523ec7f223e48271fa882520ac7ea20a49732e789712f2cb9a2f248571fb8855116c38a116444f0e2844d115c38a11544530e2845125dcb9e25d496f2e7896d25ecb9e25e497f2e7897d3d0cba23d04f332e88f313cecba23ce4f873e199e1698c32e69845bf0e385bd170c38e17045bb0e385b916cc38e16c45b70e385b57e1c38e7e1434b2e983490cfcba60cf43432e983413cdcba23cd4f3f2e88f3d873cae288961b71e4a1b5853ce8a8734e3338ca14d422c3864225feb0e29fe97e8cba67e8625f0ae83012f0cb9a2b98bc10d3cba60d3625b2108ab521cc7fa21c625783d8685894c83e27988d1893c0320a8624b84280510d1cba60d1624727c88c5874ca1a383a1d183ace3a83a62430b58ab588fcb9e20f8ab5842cba6842489b2268ab588eca2e62c62272e6a22587ccdaa433e1f2433623744091a188ccc52335622f0f29dad88ac1960678051889cb7227b8bbd834cb9a834616b0e0a169888c3ca75b621f83887e1886ce923a38c25885d18243361570af81120c051ab46a851e85562131848731883d1ae2e491aa3c161832e6a181417d17e417620b3a18b921dd8e1e3c162072898ab5880c67e1e95a132e69a11850cba620f89e68505d7f35183ca75f4e132b78e11829cba61e7a0a528dca1228d61ff2e99a132dd9a11292ca4a833881634a61fb2e68bc187dc83a21f61f3460915d859cada85950af1fe886d3e6c0164448f99384ce1242b61ef3118c25294ca1a2df8a51830cba283061eb2ab8301440d12a44061e72e69a132ba8bc167adab667a83fa68450df46b90dd878ce961c98dfe3bd61df31f8d5d375c38a37561c71e1a1c5876e1064556167286a16584dca662988645833ca1a84d5167286a0cd458d16645861d73a5879a87361d32058a49873cba23db8e263cd60932868b7e384a09170ace3e70aa145872c79a2e8a0d1859cdfa859617f2e9a0d17e4cba67e450af2868b7e85f504342b9041871c3ca) (ReplayFast.packedGroup 6 0x959869e930a56a60b84ce605656b13c84c662565672e694922e9a5630d793e1843cb322cba10d957cba22e9a55b19e87b1955d7de62483f26096553322a519953c0b20f9654b0f883de32280b25bb654702c83dd950c0b294fcc8a0f956032e78ba29349fde580a53e5ef840e60f653f10083f25fd56035f398a60fe981557bcb9e2e896025768b9e2e8960235195ed580cd4234f95cd57acb9e2e896025758d4a57a653b072815994dc1c602780e5942c85a27f6507694a4dd1a7c69e5dbd76e134a5095dbe506625469f5db993213398ad1a6c69a1a76533500836a4c5652f0d6835e4d0652b62587d263c65271da875e1d4959d948d59a1d6961d947db12056651b0f9803a30965178008159944cba64f68b9a943c35e50d64cb028a4c9942c4fe13d975a61e9815941c4d6132976a61e982d940cc960f956ab3da8f563d896a993fcba22e987661d8874a56a64fb050a4f193dcb9e2e9a4f302a81bd93bccde10c64eb35f8c7232f64e72e88b9a3df64e319687b1937c0a613ea4c992ecba22e9a4ba1ec64db55e878a57664d71dc9625934cc7e2e78ba27f664cf3e483d5932cc7a0f564bb92e87ad1dfcba22e9877d931cd0e30964b319da4b1930cb9e2e88cfa3258d71877cb9e2e88cfa87764bf0508d6992ecb322cb858e1bc64b71a0a4b32e6a4b692c943592dcba64f664b30d5938592bcc9681864ab01a839961ecb9e2e9863d29dcb9e2e984b6133987a5db863f05080be06f463b18f8a7618e64a72bb8af604864a301b87fe7ff815d927c462926c05e7e0649703280be25c649333b848e0f363b331ca3b140ac13640a63b330da3b2922648f3388c962578d65922c06a7e06487229a01940accde12f855a40a843191fc0a691f6483156a05e058647f31d9047131855a41183d591ec13612c843191dcaea85864733528f0959fcd4659cc9a2250566f59c966e265967d599c9b6599566b263899a59a566726889c2599567326289ae59c646f3388d2191ac96e25fa4670858a0d918cada2df8dfa84a62bf2e0a2bd917c8b2313808620b645b3118c5639d64572b189962ec64532b1a44f2d78bb18d4ce868d4644b02fa3d1911c9a234fa4423c08a6229b8bb28bd8939910d1ba46f90e6449893a2978bb18b7cd3e7ee8e1e8b7643f2b781060a2830190ecac627082a990dc08631388b220a643333b8c5e1258d2990bd162448642b2df8b8281f63fb217966d67ed9fa103840210599c967ee3fa10483fa67e63fb8fe99d1763dcf21219b49699da667459b5e11f9e69699da666cf847a6bd5a67121848273959ff69984120fe99fd699dd8e0fd9a65909c07e04864230bd829d732dcca74484726d65ccb11d846e6bc5b1f7829b1e1219cc9907c01e00f8299906c01a00c8299905c3fa1009cd5904c03600ea1957fdc0827fd640f6d98472785640b7449b5a11f9e65901cb7e3838c5a84a64031769c958ffccfa11363f70f2a3f58fec40672763f71449c9d8fcc03e0a9630f325a30d8fbcb6e2b4a1f93cecf3a3cf8e3a85463eb2d68bb18f9cb5a26d8bb18f8cb5a26b8bb18f7c08a0248a4d8f6cc063048d658f5cbee35963d30fb8e3a3258f418f3cb0624e63c784aa3c684e63cb84ea12a093a3c702382958f0cb1e2c886ed8efe0360fb517f7e8a3ba0d3917e2d1884e25c63bb2ab82d225ca3b723c8051459cad6459629733a88f93c4cd4a20e88de8a58f1188ae39e88a88d78e7834a0d182d223563b332fa3af441900d8eac31a0d163a72a38aae23363a321381a225c639f0c482ca0d0639b174864189ac31289a63973ec91418e4c3122d3638f2578a058e2c8de25063872d08f398a1c2d28a15fbb26c88de20e9fb92f1cb722f163837f884ad8dfcae227e8bc92f1c9f62f1637b3a08ec58ddc8fa2d35cc33a78f416c4dfee3f05ae36b8a3767309de21219b118ddc46211f847a6c55cc311b84726cb5ae36b89cd66b984767305ae38dd9ae21209cc58ddc46a1199ae9091c2460b7624f006a24d1e3cc660f1477f8dd877e1e3877a567477f560877e58563771db87761e295851e0cd427d3476f1e0876e1e195a922dc08e81f489322d88922ad62373218c822ad615f2d58a39836e0da88da15e7b7623717485da74860db756a3767ce42ab0aa8bb1644c1a60cf47b72e98ba21ed58e31fe8a35631e236836580304e84ba10a57d75f599125f785da63157d760098e217997d5600c5d217298018ddc5ca7be620f1108c2541dd076470502b40a90490aae20e445429f0aa80220a763738bd89458dbcd423c3636b05080518d9c9727f24be72f990b1828ccee82863633a1877a3c1635f021a07d8d6c7f22d34ec33748ec18d5cc7e85463531dea2b98d3cc568d2cce23094ec33a08ec18d1cea21ba63437ff87fd8cfc3aa431900d8cedea228b9c558cdcd5a3558c258cccc5a20a41ab0c581aa0cf632f05c833d8cac8562ad63273a08b0d8c8cea23d0631f20f896d8b5e2d6242631b3888dc98c5c83a816628f))) (q (q (ReplayFast.packedGroup 6 0x358896d609cd6225f581f3529299605cd4634f92a55f1dab677383f6752513367e97c644c9cb21029a0d5fddcca6c757e78f6a3051b4c6d22d357cf1fa87ee0448af223157c767e9a4e73983f675e57873da97855efcaf628787ee38b82c62ad579b1238d295e1d25a3095733266a1f64338dad5c2c19a23c89715bbe46e3488ce63cc56db2ae8bb15b1c9be3694a4f2db8a4d291ca4620b4ecb3d3a1013afcebe2bf8ec95afcaea86156930508cf14a8c922806529f006801e06f51134a792a230950470ef801a0f94fdf02990450ddc3764444b337f5858920cc8325ef97f610196bd20cc8325b183fa5bb48330fd841260f457f3f7883109ac26a15f855d09ad70a1718b9a2e996da5cc969217d861a187979a624978662298b61c0806608f8db616290623e78b3209a579b5c2853694457335c787d25ca570b15f8b9a2e993de0d794655b6cba22e6970a5cc96da62587ce62f97733b88f7d5b6c60e15f96d95ccc60e2e88ba61f1847e14d846a5f9a4b25dc97c55c2c60e2e88ba65c7970a1f18536118973292c97165dcc6b21ea576f196976b32283e15d6cdb616256db5d696925da97ce11a96da5f1576b11f84725b698515d6d71e5c2847a118972a5c596db33b86b211356d35a4971e5ca847a5c256935a497ce12097dd5abc40e5a8c47e5044a7701a8a755a4c47e1219891592cc5258bc0820ef56274028fb2039561b03b96033ec9009566cbfe34a558f1878ef540ac46a40a558b28b9461454cc3e56250875ab8f5a5a84fdf3f796ee10297f53f7c40e5804eb7019a0d52ccc3662c4c3525004aa301a813229de51e0ea48335f396d210498a51ebcc8a0fb477f20c83a91dbcc8a1a3c0b20fb457f15f872292d845e171860e18485f2185868e959469f58793e11a3cba62e887ae1a386321a797e664e979a6328c3e01c8db608f8fde0ea468f2e98ba21eb869e5f9993a5e698ca30f807236d823e0ea8ffa41585860f2982e56583de452993202f986613b976915fe4b62e88ba64218aa215f868e0f883de29d8c8a02c87b2605468f45485f615f8aa2421a4b62e88ba61ec8b322cb86ea1a3982e10084ca12c992e64ca1de619468f2e88ba6130876e1df9826607868e5964a77134959629d457f2a89152421857e92d958e1718b322cb8b122a085f6187861a84e959a1ba8eb660b993a5e698ca0ff840236d823e5b6992e917992201d8a2e30e9179566cba22e987b1563cba22e983e20f78c8a02c85f61ec8b322cb86ea3ad98152a8caa245490861438b322cb85f619686ea1a7a5292a8d1522a88aa617d8672125a4b9454c67a92d9086143958e9558ba22e991520fc87b21ee982d454e4b6421958e143a5561ee9151563d58e0f883de32280b256697f6580c4165af559b103840a952558f196a10e1a797e6103840a64ba5425b6558b01a83a9421e4b62cc8b2e2e88ba6421867a1ec9896657869e1ba85f658098ae5db9599421cb9e2e886e692d8b322cba55e42184a2123867a39a86ee1a797e664b83fa104975a95196d9421d61a957857e11785c62cc8b2e2a78aa22a98b122a0958a3bd848e17f86ee1a798f25cb98666328136337869610d90861c7558b586857e2e78ba2562958e592964234f962d563cb9e2e8958e5ab8d4a5a4558f2e78ba22e68d463508f6a5a3558b957857e64f869e843958a1d8958d586cba22e9a55a2cc8b2e64c869e12386ed565cc960f8558b2e88ba659295961e296191f0c8be088457f15f87c22e8857e3ac8b9a3df962695787ba64f457f562857e5d89892957867a5dc5fdf02f83dd5dce4b62cc8b2e63c9fde3ad86ea1bb843e17d987a93d97717f7c4c212d982661e985d605d6da105992d5d6cb322cb86ee1a7982d1f0d75a957958a92d87c2657987a050981693d96d21018e6a629595f6258b322cb86ee1a7e4fe1a747c3562a55e62587c262f57735dc83f20ff96bd5dcd6c610297bd5d6d58a15fa55e5d687ba5da558b15f958a2e78ba21b98eb22e68f7e589997a5dc8d4a35095455dccb9e2e8954e3519571589cba22e68f4e3d88f665a9558f2e78ba22e9997a5038d4a4fe558b3ac8b9e2e88b9a2e98f7e15a96265dc9fde086958e5629592268995d589cba25895fdf2e6961f0d7949115fc57e957961e3ac8ba22e68f7e64f96273d88f4e591457f957961e15f8b9e2e8848e61984ee1b99931587e55e58787662e88ba61d8a4fe1d5a10e568561f9578ba22e9869e843959b948876a1d795811a7cba22e9869e589876a561469f2e88ba61d38752566457f9578b322cb869e1bba4c215f961e625457f957869e9308b322cb86ee15f961f19e8eb72e88ba61df959a935961d15fe55e3aca4b663c857e60b83f25f9861e3ad457f957869e61998f23aca4b61179fde64c908e40b905e15f8eb764e8eb6939993d354c936354457f171861e5f9862217f840e102979a632a54a08f869618c857d7f7cb9e2e89fdd930e4c213384ba61964c362584e6614469f9578172) (ReplayFast.packedGroup 6 0x35a624f02e80c22ad82fa2b6a24d9bec5b216d803230083ed9bdcae63dda1f9340cd02114638b3348cce854569f3da969d207ce022b6881d56ac98e8e255a356a95a15cccf625cc49672d18965857caba857630338da301965c91e96558e32af98e1843c312843659f340a59d90ecf5290e4f132618f118eec2ca8ee60ff99ea0fd62fcf5262f57332da97318b9e2e63cf66f33338e759bbcdfa833537f3d68f6a4df66eb20d89499b9cc9635966e332c99f99b7e59212b66db39f8ec59b5ca2628885b99b4cf0e29b9ab59b3ce7e3c266cb212897195ac8e295a66c72b6a13d5c2c9e65c266c323a81518d6ca1e8d666bf11d9df59aec9de9adc8e225d66b343a8ec59abcfe642f61b32e7a1b19aac5520379a4d9a9c8e2275a31d85ccc267efa1716a9daa674e83f676f66979a591b19a8c84a2ad657f2d6a57d9a7c02601282959a6e13a2968ad6806669741f86a94f4cc5a81f53cb02282a5291c08e29153c74f193d214593c9585c75a58566931d3876a541431f09e831d9a3c75a1da94e5025caf20a280951a6c69a190493f088823605c898224f55ab1da95a99a2c35e545668790b8da99a0d4ba1c4946599fc3fe932667b0e3838a1b8667727c823599ce25e014666f3168c5684a666b266883a0608d463e86023277a021999cbfe349626f20ea26d28ecb6628e661727c880a24b5027030902528de61628d62d72daa2d510ec4ee10e64bb556951e1fe95350c7c31e92e63138c4892d998c9f634d56171d89615997c8da64f665b30d83a9995d5561539431994c58a2f583a9993cc420ea51af1d8875a51e490b242a5da3ae409720691ae8f78095992c51e50e6317261a315991c35e55966430d493a198fc35298ec35e4eb66372768bbd98cc9fa34d662f2ba8bbd3e8cdaa3e8894598ac9562ad66272da8ec62c18909988d162467661f505a61b1529321985c7f623266131bf87e1983db4a69681c66fa660b390a259981ce3e1e5a321980c5361f865ff86e87e197ec83e279a47d97dcb6a1c68ec597ce1c214165ef3e48fc197ac54236950af26c90ad23ecd0223e65e74568dad194c6522ad46bf2b486bd55fc7ee55f65e33168c4623065df3ef8fa9976c7f637398ad404c9ea34d4a3b0998a390ddc3760289011574e5da58d854e57465db147852e57d65d726381828e24b0f23790de2c38a6a816565f1d3876a59765d308d895e08865cf0fb884a325897d962cbea96248f323c8b4d609cc061fb8c121fc9825972c48e34b57b760297b617598e98bec0928be65c733b8459970cc5a20865bf186a5bb02283c196dc08a0ed65b309385bd96bce4238d9f9596acbfa3058d29969c3de0f880c680d65a30b68ab5967c14e11655eb57a9979245c3820e284ad243c90e2be891567ad9ea467659b09385fa16e49532548b4d965cc5a33a8d21964cc5e0f0658f33b8d21962cbfe34842eb03882e9961c0aa04565831288d2d2fcce3e3cf4b972fc8c0e348430b2e5830995fc8de2628d4a95ee4423c36577262a3e995cc43e1bb656f31983c195ac84e25f65672e7883e65762ef233a2ee232655f31688b55c2c83e5c25fb326b87fa7ec8bb1956c97625f883e2835fe72e88ea27f986ed949c4261aa4a4b2b58a49596d1ae0c050a345890a14f1c52e15093c556ac75a1d39659568e52656895a9954c7e286e8ebd952cd468e28fa2369653326f8d468e28fa25b1638b351a38906bc01a00781ad94acae22789199948c7ee2878ab5946d1ca944c36a49664ff47f835e496625f2b7827e89764f7494a4d70d791f9930e52e94c64bb166825992dca7e2a68301096c2ba09664b30b080cd927de6279c8a2e71061eb2a1a1e9568c74e568647f23488c6313a07d491d1b241f86a5488d246492805121bd2224878051164cfa236a40fb164886d03dc0f600080f991ecd3e8c9cf0e864a3890c2c30a8c961db8768da5911c9e68aa63cf2b889e22ef63b70d283462a38b222ef637b1d4874653962e334f898e36962d327a8bbe2a18a8e25c8b460cf58e32d898e1568c7461d495a14efc3624c4c3664d0530f4c3835a0d793114c3d3be0da930d8a6c38694661df0e1a551874c40291f61873d4a4455e6cb6a8de49672c6896557bccee5e655eb57b95e959bc46a91e5667599966d59ac9a259a5fcf3879fcd843c2ca0cf4a17102a49d090ca1609058f32e898f15b6cb565b64a473188a453b2ce7e3b260cb02083b5773c2d68b85ccb2b0a2d10e8c3720e8514f123914d371cdc23038c023598dc63d04a4f2b48a4d72dcb768a65b1f2b5a1d16adcd3e8f38f09683c97a25d884e8ed59fb85e89c244899eb4588dad657ca1a832593f265883a24e593b2d38967051896564bc31a2e98e962e08b4d648c31a0cf58f328787ee2bd98cb3898ab562fce8691157331c1a37943ec0e25cc4a3b37490fa28e58af2b48b6e84a582f1fc8c121fb8c0627a982d5f1d7c667a84061049cb5629cae6625cb7287e586727c97cd60fc45a12b582f)) (q (ReplayFast.packedGroup 6 0xa39cb7287968e327aa2791e3e3de1e368df2dca6f58d7cc628d740fb2af87fa261883a03e6393289a391a36ce2e2ad68d722f8a0d182cdbe18268d30ab917582cce8e82c8fe19c1c0629c142df00e804e0b7a5218d5ce269aba3563cd68cf2c7a6f5583d60e51b8f6251a68cb75b9bd21379de170dcb3a8c15a9b15d870a76285b604a9a9a36f9c3672985ee76a560f583a8ca5af94663da9469a32e0e6519a8c70d99389a30c65a56556130238825583d60e3d3946e839a8c1583e8c283996123d8960da30d4663d69471a2fc2fa0bb8ab538ec3e25658e3a81c4327011804e0c9a359844c74684461a315da1a1a2ec3624c76397027886603ba39633163fb240a3f9a2dc6ae17c85b5a2cc8a233568af58d8f663d696428c29645a2acfae03968a72b7a1290e7c0760e768a302b82f2045689f08f9759a26c0868cc68972aa8e75a24cc0e385517b28b807608f8db61779179a23e00205865271c0a525a22ddce2d2a2cda21e2862ad493f20e88de24f688320e899e2516293352a291a1fce863c267e39f896d9410d04243b62b79158d4a44590de841a2b664f687b286a166918808e823a331a1dce268b062b305c83451b6c6da8ac6387389a2c98b9e3868b966c7382a6c5a1cc28284e686f2df8b4d86fce0a86f686b88d8cd59e5c2be842a79686968673d6876695f68632fa8c7e3858e75a17caee88f67f32d6898a9fc66172d18b22985685b2d18b2227c881224b4c6725786e518acc6618a670730ca705a15c31a3a8879a1bb67bf07b81593f2cc7a33784e29ef41bb814a00e06e8bde3f268537839da21379bf9703de2e1379dc1702dc0a72b84066a95c0b0e484126a959b770399b62199c09787de1e2199a29a13cc46348684b2b98bc9a11df3678584e276b68431498d46142683f7fa8cee6718455a0ee01e10c683728885bda0cc2be0cf559f17a87e1561c14606c55835859586567874a56055871d18756561682f7ff8169075c1d60729991a0ac2c246556171d39615999cbea999682766b81ee6b268230b182be1e849530cd8951320cc8288d888aa07cada20b55c73358e2e571681b0c5833da05cc7e33897858cfc07a8cf87fd95cc05282ea571a04c0fe04482f28ca60432bd8e260af8ba63dda1e62c58b1e2c88ab68c1a0420cf680f3099fbe37b859e8c6680b0bd807e084a5850f6e5a619883d9a01c2be648680334f89aa39f96c6455a7ff437a1068168a6e3c066372dca6359fec07e0a961db350a1d943ad0ea8fa524715d924688267f7969a22d8aece7e8ae67f335288de910a4719fbcb4a77348e72398c259fac0ca0f967e70f2909641986399f8e71644567df1c587e19f6e0e2882458f16386f59f5d0fe9ec67d339f8f4a3c0671b9c68e3e92b86719abce263cf4b332f48be22cc83a9994cf261b94de330e8de1941cc4e20b627b2ba8bc981bc45e34a4de328b839e81b8de17b6ca2e0e7a06e376569724d8d825a55d032a3866271c5cf740b9fee417a6515a5d68a3d69695127c49e18383b971cc3ea0fb80c62ad5c630fc83a794183a5716e27a1ec4fdf31e83f23f75c2f00b801e0475c231259649707dc1e7b69c5a17985ca7185c1f7079c2274785de73d5c2317385ea7405c1f7079c221749c2d716deda71685da71c5edb17b85e21759ed9055de6274383f2766401717b8a2e0dc8c3a1f9a7d60ea81569f48015055c1569ab82719f5ca2e401a7d33f982719f3cdb616167cb30f85ee01c83a59dac0629da80ed9f1c13a423818a3f590319f0cc360e967bf0f5800a10c67bb0b5a71a9edcb4a0d367b33d3a6d99ebc9fa2b88bb99eacf4a5b167a714387e1252c94a9e8e19291c679f1e2a2dd9e6c52e952679708583120cf62d327aa2d18a8c2c2067833d025c1122bc8b7a202916627c8096231827e8a8957d91ec98e91e66af9ab8805460ca2e36d918164ece8a64e8f319e4c3f61029d859e3e78e9e49c321739d059e4c5e21729c659e3dd2271d85d67b7678b6a288667c6678721088cd182c60a7e167832bb8ae6283677f23b897d9dec03200f81b19ddc5b204a82520c0677334fa7159dbcb562d695299dad6020e8676796983e2322857d9d8c1421164d6f1e6831a8b08d6e2ac96920d3675f0f29db59d6d1a244996d99d5c08231483c19d4c142112674f2898a1a0a965bb96e9ebe35e9eb196ecd8a35f9f69596cade0a2965918ac62a96e674b027805a07180ed912c01e06c63d30c68ea285196921bb42d38f4a44a0b4834d86fcade86f674733f84559d0e6d66396717437a1069c5673f0f285099cec02e0f9673701981599ccc61e95b672f103a4899cac0a613183d59c9c0b2048565328b85ee59467233a28b763dc8ef5191ce1e1914f8333f844d09bcf8209b42ab3878f5a0aa424b09282959c7ca1a2888e158dbc7668db670f0afa27a9c3671b38f8f419c5c9462508a6e8ad62d3069a2d22c68b2225ca7132ab833d9c3c2be0d2670b3a88f319c1c8661ff670304e84299bfc6ca) (ReplayFast.packedGroup 6 0xf2927935cd2420608eae3048c0635c8e263dd8d669c24d7300e8c06011802a06f92423048d721ec9c0649c4d5f1c5924900ac02a0c2922a4bc97e5269cf4aa3e402b00a92422698d5e3ab91de34f981d477d212839926a4988f4e39f898e14ba7fe476d1568b851d7086a8493abc02a4964d5f4968ae68589239269c02a2698d5e4bda29e4b54d5f00a830a7ec92baa3792b5269c30a2699fb248a49a723f802a3048bf64bda0e6348402b269802a3ab9fb23ab92423048c064c08d5e60592a63068c222fd8baa3048c065e18ba600ea0f64ac83ee0d991f62bd82be94892860f28e4e7764eaf0c292be63c8366477402b0c2802a48a4aff2ac9d0100ac02a2698afe4908f5a2628b5a23791d64768e1e95e8d3e3ab9299476ceae83d928d475c7423ab898a2d6a3aa85f91d605c8aca2ec91169c58d3e4a64eaf2628b5a352986639f8a6295fa2b61d087868ea81729c5a7e24458eae95d8aee2b2a96285f91d9298c98a2d68a6229b8bb28bda0592bfc30a49092b64b3a0f64aa9fb24a492d635287863878f5a2bf8f0e46e91be43991262ec8a5e2b289464788172a0152cf49089a24b34aff2ea8b522bf8b5e8d692d164bc11223358672d688de910a7fe3c091162988bb14c1cb5a2378e7e861402b0da802a47251eb5e1926100ac02a0c29229474c75e6ad404f32ca1f500ac9a649087f2287992e7ec930683d8baa19087f2287992e00a804e011803a49a91ea49c886e484875e3878e7e8ad82aa48c8aca61991d17ecce268f6a1454c1cf5a3d99305757c7ea1fc89f62dc892d701cd4a1e19c054bcc04600e81b2a0145130f2851275752d34bc92d29fc93053c1cf563c157e7a5c91d15f3c35247452e383ba7b14b7c74a94952c71e7a7b94b0c79e4abc2d60d251f31e7a0a60b5a7b547bcaba7ec51eb2689261190c6424964eaf1fa92c291892c5190cb5e47b430b190830a83992690c2d7e60c291d10c9c02a013804600e886d0c2c64247a91fe490830a0d6923a91d91c90c2c8de2da8326284830a463973249843271c18eb22e6868a3048c1a4ab91f23dd8eae4b78b6e0c952df2da92e2a3f92dd47cc02a013804600e91f248852af3d18f624b791f32dba1e5190c64249651eb19097e647a91f2498524b374a0f147ac7521d1a96638998f247aa95e47651f35f991d219091f2496521b15387e147cd8f2839921a2e997be00a804e011803a47c886d486cf563d8930547ce0e649a91f288291c242a91b243f87065cc923a91d91ca15587e147cd8f249c51e7153a5fd190c6422694f071d4a97d269c35e47f46435f9a982a6197e649089a64748e822e98af60afa52219091168418f068829271190cb5e91586422ea96da26092325f3a519190cb5e9158ba65ef8b5e1c187ea00a804e011803a49c924a21b923283c8dcea43a0ce486864248e49a7a618ba65f991e64c191f25ef92ae88291be44989a647bcb56a5e49a7490a4564b191ee26089a626897ce4de51ef5b6a979479e9865f992421faa462a6291f64798e861d491ee5b69116841a47247551ef49089a247b698b4908ba65ef802a013804600e886e1faa46200a804e011803a48887462ea8aba2d5a51a49c8e860aa898226597ce48c69873d692725f9a98363c91d1a5cc36247257e75f9a971a5fce8634f8f09a5cc352a5f926a839a971a59d2f64ac82d6a59697f00a804e011803a47f9272a5c8ae6a58886e3b291b20d890fe472a162498973248e4f073868e2e4ac87523c1697b1fa802a013804600e92229189269a5dc79e85357e7a5c8f769bd8b1e5f969730d99259a59ce2ea59695f2b9a95d8d6ce968d6696f2b0871628e696b830a2ca0b758f30af98f18d6cba60c6a359188ca4e18898ada43cadea4369672e68ae6948696338ba95f2e982d6948695b3b68d21a55c10a08d695333b83cd598c74e598694f2dfa129a52cb722ee694780ea12d9d6cc2e219839d3b0cb5e9d68ec1a50e73239d693f52094861fe948d912c2a6006a44970bc0aa70b81b1a4ecdd2857693767683fe729693371d82e66a268c706986e58dce45620ea371984d4729848766511661351a9c2a5839466a31a0f6511945214ba35247090aa0d9938a19da61251268c7a31944ea4c82be481920a58394461e98d420d2a22a05c81a690f945e51889a29f8693358394467f38d4246e90e60d9938aa018172069945e26889462508a5e2c18afa0aa692f34fa7fda4ae21e8d469272688d3e9f8692319fa8c5299c78695f464315da20a46f912646d906e1dd8e1e95d8a66190691f0cf8b46850691b46e90e68c550a34288da5a45cdfa3bd69131b99ec170ae0e651b495725586e5163e1b60c6a6063a89c2a5a4858e1cf690f0a38a55a42ce1ea1969073509f5da40ce0a1af66d384190de34f89aa9b456c746e91625b168ff2638e7e9ec8d3e9ff918da3ece7e2da89be2378d3ea00a7fe07e90d624468f71549411a3cd456873a0e634b68ef0afa8eb1e983413c4ce1e1e18f11)))) (q (q (q (ReplayFast.packedGroup 6 0x1178072331987230d85ee0ea900a800971204c81591f2e36e1178072331987230d85ee0ea8f9e61a98621f2980e15a8cc661c83a6021900e4418a1a6138c5a20b885a2299652365986d1f2c3a602180b204788a661b87ca2878a260e980860e180b2014812e8db845e331987230d83aa402a0020589711618c3a60218a1a23f93d1594cc360fe8c7632f4f9f8db845e01c8cc661c8c3617b83aa40290c24018fe60e98a2e6184cc70e9a36e1178a1a917986a01e8c4233196525df8e5e61f8a2e17b83aa40290c23e798630e7885a04982e209d565333183a6286a45e61a8c4201ea36e1178a260bd807e0a88126171885a22f83aa61b900a43087fe2409711331c3a6286a45e61a8c4201ea36e11783920709712586977e331985a12b85e2084821e0ea975661b900a04c8902a234cc70e9961a5df8a1a917986a310807a331986e08788be085a11a61397568f48c8a31f987e603987617b9c61331c3a6586977e5c48a1a917986a2cd8b16260890224b8cc654a86168ce561b2868a260bd807e0a6504b28ba09a0e789ae5544cc70e98a1a917986a397965261f47cb07f97110e9c7ca61b96ca4129756077809e01783a62168cc6586a535331ccc629f8a921f283a62318c4e8db96ca2888a1a0fd980e322a1de0f9801a343a07d0e9e36e1f2986e5b2904a5d581de0278cc611783a661a88629da83f695f43a73318e5e61f8c3e41297565b2805e2868c4e941a16e335808e6038c7e5df83f661d85ee0e9504b1f2986e33196ca017908a60383f6028a5364028fb241281c203980ee0b9885a218977e61a808e20947cb1f2984e8d187ca613856a5b29756331805e8db845e070971204c98620fd980e322976a1939856620a5320ea8c2a310a8b261a65331768e5e61f588304ca51d618d6ca017a36e117a51e94d504b1f2856a6134cc761c8cc694c96c9331d6ca01787ca6138c36104a5364028fb24039106331986e9528cc661b80ee027a3465d54cc721a80ee02780a25d5980e818a4ae31b987635e8cbd1f2d6ca017a36e117840a94d8ffa4038ffe814910641287ca61b820e3319876362a576156980e13498625db987230d886a93a4cc75b287ca61b805e102a53640391066208cc661c634b0d980f5620d6ca1f2986e083805e102a5364028fb22868c7e8d28386009980e02880ee216886294198691f2d6ca620a54a61c87ca31f885a84647cb5b2988295287c9620d6ca017840a94d900a3ec850e8c497565c481f203b80a2603a72692387cb61c96ca61d87ca6206727613a36e1179712923987635fa3b199fc0ee00281591f2c05e102a5363fea05295d87ca603976e618657f603a57b322a11995dc4ca99f4cc71028d9621a8cc5952ca1a216886661a892297065378db845e7e08c3e30d987e397987194cc1ee5c4652731fa349948cb1629f821e2ef41172878a260e180b20148b3e2cd8116084815190ec65a951636f157a36d8f6c68a60b63d3185a3018edc30247d636f613a36e11f97118dbd84e504840e0fc840a61c980e5b2876e19687c6618588339a98818d2ca222878c468d2635b3388d658d1c21a15a633b28b987d8c4c09e07680ed8c0ceee8c048272cd8a1a2c5a3122094fd74078fd60626303315a71d8aecbea2fb8d61867cabe86749632e78a922588b4d8adcb3625b5603017839a58080f187dcbd210d602b216a3314daccde138842d4d9cb722dda46d4d8d3663d88f6a4da8b764d846d733784e2932a02a10c46d31b586d1864c05a07d80ed861e18614a855658d61874d8852e4db60a34ef93ae0da93097fec31a8d15fe78cda3097eccf4aa004de301d8de17b6c4ee9f1401701c8015740c79a8f45caf0198271460c5de46052f314c92f1701c05a94d52430829241478c4664785bb727ca95545ecc3a45e40fb2d880f96adc47e9cb58f33d5a36d47bcb5a47b48073108805625c496828582f177a89d609cce284b581f192a8b50e7cc3a0e75817020a7255f3d82600a57bf60b8029259cb3625948fb020a731053c14e23e4d030538d01207cb7a2074b8f8188bfe0f34b0f2e38b0d4bdc98e95252f305da5314b5c3227f9480701e88053c0cf02864a8814b4cdaa90b96d94b3c7b671c52bf0afa43e88a4ea73a9a3014aec0b294052b7022861a0ed52b33c98c65180c6021b082567fe52ab17585de75652a78ce9ec54a6ca026258a094a4d2924a69ce21009d394a6c3fa0fc9ea54a4ddbe75d840e72b528f30e9ed94a1cbeea24527b0e2801e01181422355273007845549ace1e90e524b2a68b4d043caf20438301490c20607b9b392f3df822f3a72948acfd23ee51ff50683ca5284857216885547de63e4e0836650051e312f8cde1a5842d477cf621d9a2b93abc9f68ed4d731fa87ee2308216233432735287663c3403b8518ab2862402b00a91fe3ab803a2e697be5f3403b00e8325357cd3e3d58f0d00ec03a484430b2d98d5d00ec03a30183ee011802a06f875a0c292420608d721e89bb6) (ReplayFast.packedGroup 6 0x64098ee5d787ca60843b333e838a2888a1e3258c260eca3fd1f2c23e18d8402412a0069f3477f2888a1e31f8c5230945ff5e58eb65d9458711f84825f6400f003846a108858617c850e17d9091161c00e17c84221438bda00385fe1618d4e1df846a58381362888a2617da8f65f698069cd87ba3ee97e2803864a4ac85c25d4868a60045ff003877e0e3a52617f846a01a813617187ca99683aa30f9965424c4ae51a4d4f00385f2353504f01a80665dd50372868a9229f90353e6cc3630b97fd353c00e0e3877e11a81362cd8a222878b1635397a20808ce294997a63658f9a23f892e3168c2631b8c965de84b2100855a920904e000a4cd3e6c00e0e3877e353a5265e8846a1088a1a2a48a7e3e689025e790374f4a5c202188d13e6d7a20e3a5265e98d961438bda5824d4f003838e1df846a04d85c69498d4e65485f601997ee1f2a659353c00e1df82020e3a526019846a04d85c60568fc27fb8d4e640a65a17d97d9353c136019820211a815a3f09fee1ee8d4e3e6838e94985c664a85f65fc839a0fca8c260e4d4f108850e2f6c5f612b400f1df800e11a8136108850e2888a1e5e28bda35398d2080a7368009052338903612b83b20e08c269498c96635981a36584b2100855940dd20694998d63e6cd9651a4d4f003978a1df8bda019846a04d81fa9cd8fc242e9fee5e284221718d4e3e689f223f8922633a09a637a11e6358c320ea861e5f44f9b108850e3e698d6949838212ba5a93e6dfee1718f9a99697d13e6cce22888a1e0e08c5e3098c9660684b21009415353cce21438a22287931e47184ae0eca526309931a6358c9610098192f6c06611a81361f28d4d1dfcbda1f4800e11a813617180663e685f617f85f264197da643849e30f877d3e6c46a04d98da630849e40b9fee353c5c618386165f48bd66374bdb003846a04d85c65e297aa12785f617f902e5dd97ae7fb91512f5cc3e0ea458717d9775160c65a7f7400f1f4846a04d85c6160868a1a8800e01a85865e3979618597ae30f83aa3fea052803849e5eaa8c25de83f212c966e2f783d218c87a63c987de5ec4587003806a11a81360de85c608f8d4e127902e40c9fee417839a0ea840e0fc8bd62f68c3e1618f9a18c809a424861640d509360887ae640503765987ae6114d4f003903601a846a04d85c6424806a11a813610383f260e8e5e353984540dc00e01a85821a8846a04d85c640d98ee1858d4e64d5037003a8c240d50931f2a4a940dc06a11a813617199061859972353cc3e0ea87cb1f290092f8ca22287a34d2cccc7a0f4400f11a81362cc8be23538cde127902e40ca00211a81360de85c6286860e187978e643806608f800e63da2fa23f8162248820263e400f36d905e1f98c3a3e6913631b800d353c5821a8860e63ba8c26414be32cc85821a8868a11a81365f8865a1e98be212f84ba5fea30e5d44be35db97f23be865a2f895965fe4be3337849e35f8c7240d90923534b33160846a04d8b325ee97da5dd861601997fe19e91122f897f9444c0661a897e21a2846a04d93d612c846a59b8cda2f795de44e961a5fca5263118c7e288a07a4a29296601872e3d89111586c4021e98f266018d9281155df019846a04d8fbe8204f9f10097f12ccc5821a8868a183978e19e860e608806611a81362cc8be34f5849d2ccc4b263b8382641a52664084021e98f265758d92645458311a81362f885822cc860e187978e608990e12c982e82184292ccd7ba5f6977612c861610a97fe40b905e60b458311a8136171839201a8b3208f85812f8cbe211a81361718582019823e2cc8f9e5f6902e185905e60b97fd3e7d8025d4a4ae12797f92cccb3273d8435160c46a04d85c65e39776185806a5eb8c3e0ea8ffa803858212797a92f8cbe2183978d2f8c46a04d80663e7823e019846a04d85c61628be210d93d71f2903145ec60e5b54583803905610d842a6008be212c8582162863208f974e8c397793e7d0621f2e002820449f12fa4ed0e9c3a65f0849e02087ca183a591127c3a65f087ca183849e12aa169127c3a65f087ca12a98720e997c21f2860e2a48a7e87188ce8f4a5b661f977e5b283a65f087ca183a1c661a8866127984e1058a1a28b95dd1f2c49e61387d2616470f216a015127c3a65f084a20e997c2815987e12783a64ad97c1127c3a65f08b3e2ce8a1a5df9ff261a8a2e1f29872314a16a12785f661698561bc917a53d870e51847cb5df83a65f09ff261a8a2e1f28a9a29f83022a48a7e1f28ca623396ca61a886628682e64f547cb0e997c27fd83a612897c10e9c7ca5df961a0e94cc72868a260a647cb8db83921f2987e3318b3e2a68f9e0cf83a62cd8a1e289856a948815247da4f6869504b31da7293e7c3928db83a61f2987e3e7a3d215a84ad3e7c212331e3d212b47cb01c8cc661c8c360e9a36e1178a1a2c58a7e17b83aa402a00243087ca0708f9e085971261b8bbe412816e61a88fe5d5c0864f44f9f5d587ca070a36e)) (q (ReplayFast.packedGroup 5 0x412cc4633b97ea41291823ac8d25424dff645e50631f2906242484821839821430e00207e816d424d0621f2977a00383a628684967fc960e60c984a6258eda5629845418c7ca00383a62ce8a1a2c597ba11f840e102983a5b0a45e60c8cee311906223fa84e34a8e6a397849a3bd506317197ba5de806631083aa40290c28268e5e61147cb00383a61f28c8a0ecc38a2888a1e0ec504b23f8cee1269c6d1f2c7ca3e7867a9514f9f3e7840e10296e93e7d6ba10597f11f2c00e0e987ca32dc38a2888a1e33b8c5e30947cb1f2800e0e98a1a3228cb6105861e183996664084821259ff25188a2e6514cb71f2800e0e98cb645e848218796f61258f9b2869ff25188a2e5b74cb72fa800e3e283a52f6d13e32d47cb00383a61f28bda2fa8c8a5e984165ad8f8b0208eb712583bd2f6c00e0e987ca0e28a22287a54e5ad84165e98c5233b8c251f2c38a2888a1e5dd840e5e98c8a0ecccee87b437f0df83b25dd87ca0fc840a5de92ba5ad47cb0df904e0ec977611f87ca5d385c60e6900a800a0d51f2c3b200383a65a4a4be1c887d25e343b30df904e00383a60e285c60ec969292f845e1c8a52692b87d260897da35387c663b87ca1b2862e1f799163b68bd9353c3f23e74be3396862d2f6cc6e0e68bda23fa5892f6d00a8008ffa814816a05b800a14a83d51f2c00e0e9838a5a4837e92f8722949814233e8a222878a9229f8c262f88d1a3169fca18b895e9bfa5e2649992a6478d968fe43b31f483b11dfc40241243b30df904e00383a60ec877e1f2849a5f647cb11785c60fc839a402a002835849a5d7477f0ec837e00383a6126838a6088c962f8862e1c3c64e0f843b30df904e00383a60ec870e1df98211c3c5c617c86161df984660697ba11f8c3e0ea8ffa415870d1dfcc969ce8cf10ecc37e413800e0e9838a0ec83f2100877d0ecc38a0ec96a21dfe5265fc43b31718c760ec85f2185877e5ab97511dfcf9a31da72a4058ffe4169ab65f497fe1c3d82e1a2a3fd0ecd7da5d7847e0e69a529ca437f00383a633e838a1df85f6187860e0eca8c21f498c2643978e64098220df823e019840231d870e5d7813213180a69ca901649d8f891c3c0660e28cfa1df99022878a1a28981425a4a4be0eb868a014982e02680aa418917a4308fb207ca75a17fc0ee1c398f50ecc60e18785f600383a60e28cfa1df85c62cf8b3a1baa4be0ec87ca17f87ba60a45ff12087ba5d9992a17f840297b90491f2d8c2643978e) (ReplayFast.packedGroup 4 0x32297ba286a45e5ae81f295d80a2405901e4168fb203b885a94185f200786165f4844a8f697fd2e3cc4633b97fa2868d263b88eee60197fe3618f99287c00e0e985fe33b837e11f97fa11787ca0e28a222878a922a597f235f8cb63098ca22e3975213595d532dc47e17f800e0e9837e1f2845e32d97ea5fe97f235f97762868c565ff8f9b28b95f132dccee5fe838a2cd8a222878a922a58c5a3098ca22e3897e5d484d62e39752286910a57393d224d89225fb45ff0df87ca17f860e00383a632d84965044cb72a48a9611784827fc978e64199023178cb663d806635f83be32880822e396d65d781f28e54d4f817855917fc5fe00383a6625860e2ce8b1656345ff00383a690c88fe6258cb63229c221f2837e2868ee23b68d4e60896d65e3990664381f2016a576028901640790b63eca09a17f4d4f00383a612587ca12094111f2c37e00383a62a48a961f290620ff91123538cb61258ca2583964a5be96b63968f9a5bd4d4f41883fe0fc800e0e98a1a413977635396ba91791525f685f2185849a5f4904a5ff51534188d4e0fc87d739a87d660151373978ef5444c48211790620ff83f200383a62869092413977635396ba16185f218597d25ffa45e))) (q (q (ReplayFast.packedGroup 3 0x5de400f1618b8e17f800e0e9837e32d8be10dfc37e1f498ed0dfc37e0ec84d21ee99050ecc37e2a58b3a3d083b21f283d218c8b3e2a69fde0d3a4d90f4c67a57243b30ec87ba60843b33e685c61f285fe41383b21f5839a3fea0520df84c24078b320f48c76658501f1f2875e5764f9b39a8b8d32dca2228986ca19285c12e3c5861f787d264545871f283b200385860e94b331328b311f5c5fe0df97fa1f597f235f87ca50e4a1f3d395711f5c5fe0ec87ca00383a616187d65f6458712694110ecc5fe41387ca0df800e0e9845e11f85865dd97fa28783b22e397e90ecc3b2) (ReplayFast.packedGroup 2 0x3c69ede2f8940a32d8b8d3e6d07a4254cb71f783662eb836a79193b67b3934a086a8312f8ce8a2c7835e2e3e6f65594b332c7a7ee9bd8e8a99194091f5da3e1019e691f2c41272947bb502835a4d245ff1bf9501161c70652944d3289a8350f4c75e887a2fd0ecd9ea5cc437f5dd83f6)) (ReplayFast.packedGroup 1 0xb8f13e84e26fba76277e4b333a88e8a17f87363a68b4a2c795022cc85b6538874615d9eca))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14524141822477),(5,2110114892727458310),(10,105667),(14,34288006815),(19,3027304756852862243336),(37,7508385767961233),(45,14321487254151),(61,9293627408785417),(62,4088545417140809),(67,13833189533829),(69,3807277424125743748),(70,7047339143139972),(73,26883465353),(74,12806297577109),(83,27702433451),(85,1811173830022269007913),(106,27824827531),(107,21244223109),(109,27690344591),(110,13689750181400079),(117,12112894108175),(144,15097535095384083),(145,6414433838246534),(146,12390349482628),(150,12252776573075),(154,114357),(155,397288140450902393228292),(160,3843905110712587398),(167,28501422229),(170,1173569424516829969463),(179,12599998097555),(180,4602480794112179866),(182,6838365632402564),(183,4439367833563511960),(186,5047132829430066196),(194,8744173071925),(199,25146241683),(201,13449243307580975),(203,14317711826952),(207,21381065870),(208,25543128214),(209,25543128206),(210,25543126158),(211,13078081645710),(221,969752721797568008708),(223,3806889981136611337),(230,10277415978813956),(231,22280832846357),(232,20075359784997),(233,55399466),(234,10280715588487684),(236,1182847403522725803568),(237,24204364420),(238,30648916133),(239,30646815364),(240,30648912516),(241,15692245060228),(243,31452124815),(244,4512343793888816),(245,10351220965264902),(246,29853066407),(247,47795846),(248,60386471),(249,60378758),(250,52260007),(251,30917873286),(266,10488934797694474),(267,10492234943715371),(268,10492233332577802),(269,10492234943190538),(270,5372203513187933706),(274,25009673866),(275,31455795371),(276,31452124810),(277,16105367230090),(278,31455794826),(295,10492577332614666),(308,28368791731),(324,1626381770624710497321),(351,8178122433302569),(352,50155151),(353,12806014663220),(354,10774259677816338),(355,2356506195728203334815),(356,6039334880395960368),(357,17212682104501),(364,12806297577106),(365,16655125670067),(366,16654588274322),(367,16655125145234),(368,16655125669522),(383,17342305172021),(384,32932980379),(386,32931145365),(392,30254926005),(394,64309909),(398,21311373730854),(399,14179207298191),(400,58820189),(401,10915891057019926),(404,4439367835580985011),(405,9434640316897796),(419,30917873289),(422,262153896110553747752500582968854),(423,58801198),(431,32808217236),(435,13149894686351),(436,4006951489216804523),(437,2001149307240846345),(438,4006951489215751851),(440,13081982624938),(441,66707150),(451,60384935),(475,31320526473),(479,20217631886863),(480,2365477362123944524847),(483,4421283068725254309),(491,31320526470),(493,29980718262),(494,33864360060),(496,8212348091310734),(498,1736990110541903318025),(501,2143215221273492738599),(511,11406618723912196),(512,11406619797654020),(513,22276404709925),(519,60140237),(520,15696548434117),(521,14527779408516),(522,15695473642116),(523,15696547383940),(524,8178121091125289),(533,15833180736585),(539,6413607321012278),(540,3026854291336740506632),(546,4439755275991616150),(548,4439755275993715350),(550,2273154701721233337481),(557,15696548432533),(562,15970888681608),(565,6838846670838916),(569,310071218169265385156247110810),(572,4511425704499164299),(573,4511883240118253195),(574,64309897),(578,471221006172015757205782436426),(579,22825623914508),(581,25279158947),(590,11759150178276422),(591,6023011534253103689),(592,11759150178276366),(593,11759150178274318),(594,310085877600426506040401422),(596,1182643179880373492203151),(597,34154062535),(600,8811239142405263),(601,16453804856975),(603,16383207118022),(604,14321487285390),(605,16383207117966),(606,16383207115918),(607,16383071587470),(617,4477020377225745),(645,10280715185572361),(647,34125183600),(652,11970670340647492),(653,1607748180564536662731284),(654,1182847719083229604377),(657,32935873173),(658,8601096731071148),(659,30254925972),(660,17418832654996),(661,16796599290004),(662,16797136160916),(664,4511792034520653),(665,1182883607760434654767),(669,1803272466924050954),(670,3534680502528812543513),(680,1803272466924051981),(703,15835331120791),(707,3811454284453059009050),(708,30106239001),(716,17557202466869),(739,1106771107883002601430567),(741,66184908),(748,12393708111573072),(750,17622442815696),(751,30256771280),(752,67224284),(753,34418825873),(754,34418831568),(755,1391069854854830647156228),(757,10281883819592196),(758,13975906420312136),(761,5858697831980762146),(764,17626474052791),(793,34154062479),(800,2153215047963650632836),(817,28359862916),(818,213845),(828,32123213450),(832,53303467),(843,66164908),(845,59091664),(851,4849817222164533264),(852,3377775690813640562191),(855,13449173378833982),(858,32126883466),(859,9024747865200287),(860,8177644760539791),(881,17556135574707),(882,17212950832818),(885,45176458),(888,4370911999584277),(893,8918513877615778),(897,8636282440346274),(900,34013014681),(908,34289608370),(910,17626477980839),(937,32812922551),(939,7930596755841678),(941,30646553220),(943,26130613856316),(944,2310247732943550005),(946,51304528439),(960,605636479971938971951630),(961,26267915427387),(962,13449243308645438),(963,13449243307596862),(964,2292126543291641391),(972,17626477227246),(973,17626477227198),(974,4620674419198098594),(975,17626476174526),(976,17557085609150),(992,33737496747),(993,14311925762056),(994,30646553225),(995,7154040715702963204),(996,203559),(997,605636479688952568639001),(998,164667),(999,8177296181584425),(1000,605507136095998096990222),(1001,151305),(1003,203529),(1004,207625),(1007,201485),(1010,5378642594998538279),(1012,199439),(1013,5316995104567464966),(1014,199535),(1015,1035018993425420918799),(1016,63805612),(1017,204565),(1018,34154075369),(1019,215833),(1021,204577),(1023,201509),(1024,204605),(1028,30254931601),(1030,51734693),(1032,215849),(1033,8670640303840903),(1034,2021521471400058893),(1037,15971293173957),(1038,211759),(1039,217903),(1040,171823),(1041,15836126465701),(1043,14521860102661),(1045,199475),(1047,203571),(1049,211767),(1051,215863),(1053,196407),(1055,213819),(1057,8954177917352048),(1058,61165199),(1059,20493313791503),(1060,7436363864766472),(1064,11302994729017392),(1066,222017),(1067,3027305320353377849926),(1070,203589),(1072,14254899964418564),(1073,208709),(1074,12389946037892),(1075,189257),(1076,219977),(1078,213837),(1079,211791),(1081,217935),(1082,13414054901096525),(1084,208721),(1086,605507027446587556123161),(1087,213885),(1088,219989),(1089,208745),(1091,10488935200871949),(1097,220001),(1098,10770410850248213),(1100,8174891275718697),(1101,9024618897979580),(1103,203625),(1105,48847019),(1106,25012295335),(1107,25010984615),(1112,217969),(1113,28642218644),(1116,203637),(1117,10915890115400214),(1119,1922197203003926977668),(1121,14595962014345),(1122,34418830032),(1124,14680696063309884),(1125,4439367835568378503),(1126,8177645703238280),(1130,13484418940296745),(1131,47742495),(1140,1807026913035714494762039),(1141,17622431507087),(1142,7426444528094845488),(1143,26267918590511),(1144,10492578945065515),(1145,13414057041754153),(1146,2236279510273811629185),(1147,4511584128113225),(1148,17626459618958),(1149,58801304),(1151,12531117612583),(1158,11267810344335401),(1160,7469138483677268),(1162,139021),(1168,27963433481),(1169,605636477998175472085530),(1170,8811378326975639),(1178,1173569987810915810359),(1180,16105367230085),(1182,25546276491),(1185,17350253193396),(1187,2111700601104509444),(1188,4186670920545378345),(1190,9022070767325328),(1191,27690344069),(1192,28104034981),(1193,2365585662922591349296),(1194,4620282292405036565),(1195,25549422222),(1197,45173397),(1198,62738057),(1199,3843905729190507153),(1200,34273574542),(1201,17555458440846),(1203,2273100447004601445543),(1204,1182631125189779562544),(1205,4601426638418310795),(1207,11056284543244826),(1208,26336638056508),(1212,4511375551651345),(1213,2309824282445766158),(1217,4477020381945421),(1219,15414409109528),(1220,30102532624),(1240,15206365551632),(1241,32137921245),(1242,10492578540574247),(1247,17474108310032),(1263,58794009),(1265,23125320216),(1266,14592731589266),(1375,7085755747341444),(1376,25012288575),(1377,14183496228486),(1381,62745767),(1382,31064168620),(1383,5769119171175800853),(1384,17479759379519),(1386,11759356201950734),(1393,2153197033565141429910),(1396,58769457),(1402,17624188387368),(1403,30655210155),(1408,665021086242160251398),(1409,32931145362),(1411,45154860),(1412,14595962014357),(1413,25012239903),(1415,58743839),(1417,5279627789579062276),(1419,30646815369),(1426,31317904009),(1428,12674084645129765),(1430,15146913442949),(1431,8952248663047711),(1432,8949629274062367),(1433,14183645102673),(1434,7895344994361935),(1435,10492233734966797),(1436,6020792508395328526),(1439,6020791612624887310),(1444,32123213455),(1445,4583552694311756303),(1447,8951416386798164),(1450,17488628744817),(1455,34291958425),(1457,6904026008844001297),(1460,15349722466349),(1462,24206461151824),(1465,9024618896931004),(1467,9024756608780492),(1474,27835835019),(1483,4439155489700871180),(1484,26130208037435),(1493,28507736713),(1494,10774465836246546),(1498,61172903),(1499,61177511),(1500,34560655549),(1505,2236279510273802961521),(1510,13378874284210235),(1517,4619544387520626741),(1519,34150385297),(1521,4295601049061874729),(1523,66684558),(1525,8600336512665653),(1529,51196048),(1533,7331291516149805),(1536,10488935200347663),(1541,13766353039497),(1543,32530856627),(1545,33885639340),(1547,21043878585877),(1551,4221996718661912714),(1561,1182883749393692925517),(1566,29975465615),(1573,66148005),(1577,67224269),(1579,32808217284),(1583,2291811122908271675),(1585,6147422235541944380),(1586,8987299652668566),(1592,23376050819604),(1596,26267916755503),(1604,14246312750225),(1608,25140472974),(1611,4186954117812400785),(1614,620176561048315331697783951),(1615,11759152459977801),(1623,8670639898856598),(1645,2143576213353649967630),(1649,4511425704497862283),(1656,32132126375),(1662,2309826003128586800),(1663,4185614698131509797),(1666,34154075303),(1667,2198916836179791387780),(1668,34426176153),(1672,4294123993434185224),(1676,10314249612040708),(1680,4185966406041653301),(1688,14311925769224),(1689,8175717251600429),(1702,233183308924559308390580120102),(1704,9434636416717828),(1705,2143575159334322085929),(1709,10281065629633037),(1720,12942928594989),(1732,150285),(1735,34017225417),(1773,14114516705925),(1793,9291426235685385),(1794,2143575159334315774473),(1795,2198915532426882080271),(1799,8597929985124405),(1800,31317641865),(1802,30244141100),(1803,14183093575305),(1805,34426707155),(1814,17480430464142),(1819,31468132524),(1820,4439649723683007655),(1835,9716666117399565),(1837,66437840),(1840,17556546639550),(1842,23381421615641),(1856,4602339919857270415),(1879,30252828305),(1887,1125549530772884854693417),(1891,4617889755105091629),(1907,34273574554),(1927,1921998196476869644842),(1974,2002345645007969798),(2016,10280714513697284),(2017,16654588274325),(2018,10492579216119851),(2019,10915272179083798),(2020,25550470806),(2021,8918307172866722),(2022,15418172424253),(2023,8918307175761058),(2024,25543124622),(2025,16383207117454),(2026,27836912270),(2027,13904193068171),(2028,2292234433139597329),(2029,32936921749),(2030,11760322838567497),(2031,8847113526539938),(2032,1088250721305268557792410),(2033,4511425704499714714),(2034,32138435755),(2035,13449243306257967),(2036,30256763537),(2037,157477),(2038,34154073294),(2039,47795855),(2040,48846479),(2041,4602589926825755810),(2042,27295045803),(2043,203557),(2044,51730597),(2045,45173385),(2046,8985096865277087),(2047,166669),(2048,207629),(2050,30655207595),(2051,199467),(2052,32805062804),(2053,28506688165),(2054,27432946341),(2055,153357),(2056,14252498297486),(2057,15695473642133),(2058,27432126537),(2059,13378874288150076),(2060,66707174),(2061,8142874722520726),(2062,16178931147930),(2063,4547665746532604058),(2064,17553718066841),(2066,47274149),(2067,47273637),(2068,199463),(2069,64313509),(2070,11759150178277958),(2072,60378767),(2073,96933),(2074,204661),(2075,31466821677),(2076,17626478013678),(2077,32139233480),(2078,17693045019327),(2079,15696548432516),(2082,1921456566119264700936),(2083,8811376985606810),(2084,17414668774036),(2085,142093),(2086,22280833894933),(2087,6730611074864262),(2088,58798224),(2089,17626477194911),(2090,8809175004832915),(2091,34155126502),(2092,9024618095278252),(2093,90641),(2094,6838640511356036),(2095,33885636780),(2096,34426681015),(2097,34154073259),(2098,24204364425),(2099,32805067465),(2100,15487432736409),(2101,9432784883685892),(2102,4620283948412502069),(2103,13378805574973493),(2104,196417),(2105,129761),(2106,17626477220583),(2107,196477),(2108,4477020783278135),(2109,49114783),(2110,13449243308617247),(2111,4512127327398619295),(2112,26268053337143),(2113,211839),(2114,21380014731),(2115,41756302),(2116,3429362618889694773),(2117,6697975105284778),(2118,61197512),(2119,62771912),(2120,9024618900865724),(2121,32139221164),(2122,16797136956100),(2123,33884328620),(2124,15146121791633),(2125,21314999447078),(2126,16797136956052),(2127,16796599294612),(2128,14252096437905),(2129,17556546614943),(2130,2198555448270330287631),(2131,66976446),(2132,8989294401258658),(2133,13833995626641),(2134,17005177570466),(2135,23380216818196),(2136,30255717009),(2137,66431636),(2138,31320004773),(2139,31332602023),(2140,566865534806481813436712090),(2141,14252499091089),(2142,12393710260369481),(2143,25550470809),(2144,34426176216),(2145,30102569009),(2146,34274623126),(2147,9024618892720309),(2148,4758656093816885766),(2149,8989020060222626),(2150,13449243309403679),(2151,11970670339856969),(2152,577218187818277337841174),(2153,3500503712831706249),(2154,15212555105970),(2155,4402140498267818132),(2156,8811239547181722),(2157,25146769038),(2158,195393),(2159,29583829657),(2160,196399),(2161,26488166565),(2162,34274623129),(2163,59087561),(2164,2021310365301481487),(2165,34291938975),(2166,6904026971320115247),(2167,16661581514919),(2168,17626200897205),(2169,34418833561),(2170,26749511816),(2172,5931248489339068464),(2173,10491891345806858),(2174,34418833624),(2175,17626202193561),(2176,34141467801),(2177,8670640300698771),(2178,26268053304887),(2179,2236207379969595496098),(2180,25415997589),(2181,215881),(2182,8918925657080994),(2183,26336755742768),(2184,1737170321802696613417),(2185,25543128217),(2186,6838846670840452),(2187,2364575797764532493865),(2188,31333126309),(2189,8213862748890262),(2190,4402949244878872597),(2191,8670227180917398),(2192,4439367835580984991),(2193,3898336713567707784),(2194,1792258112351080090756),(2195,4439367419224727175),(2196,8177645567419016),(2197,25145982616),(2198,4439684908055106198),(2199,28628559496),(2200,64317079),(2201,32125832838),(2202,23932512403),(2203,6020790444393520654),(2204,11759150178275854),(2205,16383207119558),(2206,34418827417),(2207,17479216475278),(2208,13449243309435966),(2209,6836922120737924),(2210,1182631125187496285254),(2211,4510276845343252),(2212,605636478632801317969422),(2213,27702433418),(2214,16661580728487),(2215,59087505),(2216,10947106513543),(2217,1211263736361292946569378),(2218,14321487286926),(2219,13081841052814),(2220,25543128079),(2221,16383610035910),(2222,66707173),(2223,612804715951486085588665498),(2224,17626476149947),(2225,12389946035844),(2226,17626476148383),(2227,17557083483807),(2228,30253334161),(2229,3510866666515115055684),(2230,605636479971939107771462),(2231,1182883430601354148919),(2232,6633810993677638192),(2233,9024754719489166),(2234,32137910444),(2235,2143865151686605611144),(2236,11759152459979334),(2237,181071),(2238,28507736741),(2239,13449243309407287),(2240,32938752692),(2241,34426713326),(2242,66976494),(2243,32125832847),(2244,4758337853920645636),(2245,22967089928777),(2246,33618519730),(2247,16383207118025),(2248,17556546616507),(2249,605636407630808374082574),(2250,1163827537165161588665478),(2251,21381065743),(2252,27432946308),(2253,4602202692574348450),(2255,1804118820303951909),(2256,9471478259026436),(2257,54878863),(2258,9295349694865417),(2260,13449243306260015),(2261,4620674075600714914),(2262,62770382),(2263,16864779537033),(2264,13449243307570735),(2265,4313547970161759886),(2266,3500820990655270020),(2268,1182576623770496963086),(2269,1182753896725525078029450),(2270,34139045435),(2271,34418823825),(2272,6627467443128463),(2273,34426680991),(2274,8989294796833954),(2275,8424486197076111),(2276,8811378326978195),(2278,2861375151289443052054),(2279,49888915),(2280,14321487258247),(2281,15969947823752),(2282,25550470798),(2283,185125),(2284,1035020965675075127821),(2285,7896164000671880),(2286,1922197201079376878724),(2287,4006810749037784198),(2288,15212555105962),(2289,4403268670215762066),(2290,4403268670215775896),(2291,30256766665),(2292,64333501),(2293,32138447566),(2295,15147331832453),(2296,12393708110518857),(2297,12393710260367437),(2298,12393708110520397),(2299,67224277),(2300,14592727389828),(2301,1626309642661928391204),(2303,32126884011),(2304,2365583970761425308180),(2305,34017226965),(2306,3753621668585568301),(2307,4618312379886754341),(2308,17556679805063),(2309,3392910653373043239),(2310,28494080647),(2311,28494080651),(2312,28501420681),(2313,13764335571590),(2314,17416687291012),(2315,189281),(2316,53565093),(2317,31326309001),(2318,50155145),(2319,14657823253125),(2320,3534861210083680886346),(2321,14252096430734),(2322,3826312854203080847),(2323,12393711870980176),(2324,12393711870976073),(2325,12393708111568457),(2326,34424343256),(2327,31328406153),(2328,66431684),(2329,7895689151454857),(2330,2199205067248520760457),(2331,33885636812),(2332,6886012574018337839),(2333,30252806801),(2334,1182883608859946286094),(2335,1996074744839839223940),(2337,14389802781321),(2338,10280714513697293),(2339,32132910735),(2340,46487183),(2341,14321487269511),(2342,10280714513697289),(2343,2254040225876890908720),(2344,1804118820294498826),(2345,29161229444),(2347,62738063),(2348,6977933679333511),(2349,28360124552),(2350,8881057728362565),(2351,32126883471),(2352,58801296),(2353,4367592540481346210),(2354,10351839440555529),(2356,62771935),(2357,42810465),(2359,20218434833935),(2360,34141458078),(2361,67500255),(2362,6489096157701104168),(2364,14177456166025),(2365,58803870),(2366,14179204931209),(2367,58820254),(2368,62738054),(2370,15421268400201),(2371,58740767),(2372,58820113),(2373,14252696503849988),(2374,58820240),(2375,10312046829900804),(2377,32139224738),(2378,15973171958408),(2379,58794015),(2382,9432437393462276),(2383,61165190),(2384,61165193),(2385,47795849),(2387,60378761),(2388,4512205147502640),(2389,4023837646518253609),(2390,4295322396969738382),(2391,28507736725),(2392,41468462),(2393,16933634019990),(2394,16383072345223),(2395,32930613892),(2396,605380804738976608546262148),(2397,20218437193225),(2398,61182119),(2400,33876435621),(2401,10464725373572),(2402,66178764),(2403,33882740907),(2404,47270532),(2405,66164421),(2406,32528492181),(2407,53310635),(2408,595841864647958124672128132),(2409,15284770008231),(2411,8918645935528610),(2412,16655125145237),(2413,24204364437),(2414,4619863110059090543),(2415,59853461),(2416,28507738309),(2417,48846474),(2418,33876435627),(2419,7297070828166278),(2420,16451784221320),(2421,11759356201950751),(2422,30254885445),(2423,137993),(2425,14645510075883568),(2426,12956660217192493),(2428,6903389177123722254),(2429,13378874296015405),(2430,1996074709655453241476),(2431,26199316789296),(2432,11267803498699305),(2433,34288006839),(2434,4169151857939541654),(2435,4617888244367908881),(2436,8948671639255084),(2437,14664815949457),(2438,19340221481),(2439,37773870),(2440,195441),(2441,3510866666510282426428),(2442,2273262788112292355734),(2443,30256767129),(2444,30254928529),(2445,30255718093),(2446,30104632856),(2447,58798111),(2448,27420301343),(2450,29385263),(2451,10278585284708868),(2452,34556714175),(2453,55617585),(2454,10281059185871364),(2455,11765545120865865),(2456,30254930577),(2457,66178732),(2458,1182630912362329169439),(2459,30793642197),(2460,1968078747561822850180),(2461,14114516705928),(2462,25550747299),(2463,1268030486214350562660868),(2464,15417367117885),(2465,6363594053566636080),(2466,30117236767),(2467,34139045407),(2468,34140093983),(2469,6903811391202546714),(2470,8600133716494996),(2471,24201998485),(2472,4439684908055109270),(2473,31998188233),(2474,2142997639541859570193),(2475,34426707134),(2476,12428896249624636),(2477,16383207119502),(2478,16383072346766),(2479,2364359765720039447053),(2480,14110350187659),(2481,28642208404),(2482,15902170780814),(2483,13449243309431870),(2484,7444458926604319761),(2485,28367743155),(2486,13378874565244988),(2487,6627055126271108),(2488,2309825521416167465),(2489,32139484327),(2490,11765270238237710),(2491,34013027017),(2492,9024137055809737),(2493,66962140),(2494,12806297577127),(2495,16449637537418),(2496,10488934797694479),(2497,22279223282185),(2498,17626476174523),(2499,17479216476814),(2500,26751087758),(2501,7444458926201937422),(2502,4602480794249276559),(2503,17350251357876),(2504,17557487731388),(2508,64309892),(2509,9432438199556618),(2511,2787442124183280833038),(2512,9021723539210290),(2513,17273598334602),(2514,9293627406424585),(2515,28367202948),(2516,25009673871),(2517,31320001161),(2519,2364611826561819893289),(2520,31455794831),(2521,1996037799320428285993),(2522,665327331016819347974),(2523,28507685469),(2524,7444458926604590606),(2525,3897666902407590536),(2526,27687461007),(2527,16386830994574),(2528,29180139664),(2529,8178677567555720),(2530,2364720687567690043964),(2531,4618312934497517621),(2532,4617889892538796553),(2533,3771846210603000457),(2534,2309824351441280526),(2535,1182883430601354145311),(2536,6039335844072684591),(2537,22014022679612),(2538,3396493143999857844241),(2539,17622442807953),(2540,26130479626300),(2543,9432437124239876),(2544,10281059184822788),(2546,20081801185813),(2548,13449174319686254),(2549,28673100265532),(2550,22076165223991),(2551,11267811954944560),(2553,11298451443179049),(2554,60395175),(2557,317450435092427792590277729833),(2558,14592727393417),(2559,3811562971044052508237),(2561,25140474510),(2562,23795670665),(2563,4223477350927264418),(2564,1163827537165161576342153),(2565,2236369687819466637937),(2566,21380013195),(2567,15697218472580),(2568,25684423319),(2569,6202225919533582),(2570,4439367835569164935),(2571,11440149518095364),(2572,21381067406),(2574,9471886542001674),(2575,4511425704493668523),(2576,2787496765994035334158),(2577,2365477294646656792623),(2578,67224272),(2579,33884328652),(2580,2143215012239865051183),(2581,17548748608671),(2582,14114511200901),(2583,16933231366806),(2584,1211254549441022972242100),(2585,4476537193404975),(2586,4205392174315573398),(2587,4566454200288515226),(2588,1154290462286006700283014),(2589,34426682555),(2590,8918855859933338),(2591,13449243305475131),(2592,11759150042456590),(2593,595841864647958121852769412),(2594,34288004767),(2597,17624996098247),(2598,27432946313),(2600,20304695940),(2601,16797136160921),(2602,7153125234565188612),(2603,16385334108206),(2606,23123220505),(2607,8670639495393941),(2608,62750375),(2609,17486866883215),(2610,1737170469836129591343),(2611,66975457),(2612,10915890115400217),(2613,8213379964543113),(2614,7825802248416918),(2615,66962125),(2616,17622439375505),(2617,34418825881),(2618,8949636802622614),(2619,8949636802622617),(2620,30244114476),(2623,1182883855152296270396),(2624,30254918292),(2625,2365477573230177060911),(2626,4475091667938863),(2628,4620637028806089776),(2629,9024618894568124),(2630,26334344288841),(2631,7296999017226894),(2632,24606982700),(2633,2310319202811289102),(2634,1182883429430837665839),(2635,3811562971044455161421),(2636,4618310869149841433),(2637,1736990112672209195556),(2638,11971289486223892),(2639,14595961948718),(2640,9024135441238660),(2641,4547841668393031834),(2642,17622441763021),(2643,17418833472196),(2644,45176463),(2646,17693850323148),(2650,2365785583695040444056),(2651,4512205958834713),(2653,34291936927),(2654,51181652)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34483,get4 s34483 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34483 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cf886a10493c111be4920e9805e422a5265c3974202883f613880e63e9a4c90e6c2125ac805e08681c2209885a234908a924970e0e980a20fd80ee3ea8ffe33197020b9a7ca5d1a3d25c9846e4e240f308496b2017821a0b88302023882621688d2422970e02883f603c8faa3ff855e2868a26117839a17182a5058c9062ad8a1a28995ae058808e33186820a94163084837e0c081610dfc4a27fc41632c5821a92483a604d88fe2ef8212070904e0df908a234816256c977645497a556cd04e04d961a56c915311c91524b255b356c97ed586d9520b993ae4ec89c24e752cb30d84127e0416341381365ae96b65ba84720588fc27fba65a17185e217b96d68c096f50dfd04e2c5821a92483a604d88fe2ef8212070837e5ae96c211c81623f08fba7fba00e4b696f24b296ea30d83fa7e052cb9498c7e49491ce8d6835606991f90dfcb16086a4920e98bbe08481c24b2837e20988d231fa35a06991f50dfd04e92483a604d88fe0098812949961a028964e41381365e897760df97a611c886a058a5de864564f0b993ae4ec939e05789c23f09c0aa2a561b5de983660e95b30b9886a4e752cb23fa2764b2961a56c98425de82e658e561b11c97760b993ae4ec89a24e955b3028904e04d81623f08fba3eba00e4b697fa5ea83f60b980e556bc9062ad8b160868bbe08495b2009805602383025869632286a2fa084821a070a4920e9813640d908a94992ca05696423f08fba7fb8fae80395ae0b996f24b696c156bca1a8be96b65dd95ae5de56434eb89b64ec563b4ec938e35193a558cc45e157561b2ad8b16241821a08495b202383022ef961754b83664e855b3286a47e20955af02883f603b9f822168c2a208559b02883f603b52db33784e210c52cb5b897ee65586d660d4bff006a07d261cbea566437710184e20dd4907084821a2ad89865b899425858b362c5892e23189065428866654821208696e22cd8b1624b88c68479956422983692483a61b597ee128a2322ff9c6d1b5c1360fd84721b54907084821a2ad89865b899425858b162318bbe28692ca241951692483a628688661fe99524b6908a949983665584e258c4907241821208696e214395ae2198f6a67e55af56b835e4fc55af0868b3e0d081a63da995a99499565438d4652052cb55587fa54649872ad96160868b362c5892e08488c62ef95ae58e96de21a99464b289ae26189b25a292e658652cb08496de21a99460868b362c5892e4b295b158ec21a0848b362c5892e240886221796ea58e95b35a0835e59981a656c563b0868b362c5892e4b2c9c259a92ca59e961b949896d585c21a2cd8b1624b82122318bbe5ce96b25cd886256bd50a545966626d81a60d795ad582cba22e786e5577cde637255db34797550ddc05a0dd53d78d193d5168c5a237253d731fa35a15a81a64f555cf4a59636572cf6258e53d79588e6a4f5558f2dea1b1562cb768f355832b68ab53cbcc7e3388d623cb8f2a9348c4e562833a56081ae04f8b4e823a42a91b558b313888a2ad8ada20ba5c206b8336823558302ea09d4f5e84a52453d36e181ee6ac53cf31fa3594accaee23152973d98f6a59050cb3d790c949de3c60a746a37c386a27b75183006a2c51a8c6a278551536c4816143ac2f608850cb26d90ea5e647cb1f29a01418e66e3484e9f00790c9380c2be8a8a249312cada3128e0239d4c833208cd5312cc4e312a1290b0ce8a0b094c20b08e9e51d504b0d693253a7e8ce3a28ea21cd82c21619112454927641291823a78b4a52e928a0af90623c6833e9d89fdea11506346082c2a3394ba418928b0d793e549dd1822c78f468798f663d882c259551830b093920b0a8ce45ec36652e51531d2875659351132c7a6f62d29dce42dc67e47d507b80d92cd2f8c4ae2ccdae258342c32cc87163a28ea21cd8e9a2c7a6f60b08be247d907a19f85b684494da0d793e941ed1f63a8905b19f87a12f8cea218dd3ee0d794f90b0cb1e9bd8b321c58e8a3a887362d28b3a2e89dce0b094ca53e8f660d9939a8898af63c69422969a22e51f42c33a88e9a2d29dce16d86362cc87163a287360b08f660d9836a4128be2844a2264e54be32d29dce3a78ea22ce8ba23c69ede15d947a4e5932a2bd82be842a5a6116a8450b0cea23a68b4a77385b62c7a6f62cc87163a287363a794da84485763ca9ed65248b8e76283de7f786860b0833d1f2c7ca76847cf869830118dcb4a2c786361f39dce2f84e7b09993ad1f3c67e18dc74218d874a3a28ea21cd8b321c58e9a16da11251e46372cc871641e90b639e905a3a88e9a16d87423a287362d28b1e0d083468e78ab20afa3c6396915218d87ce44451531f39edd416d05a3a893ed39ed05a3a893ee41e87422d283420af8ea253d87562cc8ea239e87cea5b93cd42dc7422d28a8e0d090b5444cf3e442e30e76b50b73a8958141ecea253250632d2a225416cea2585504b3ca8f167c3501f13784ee7694cb775b84fa79b4be39bd91f5) (ReplayFast.packedGroup 6 0x28ecac228e462745986268335c470c888ea85c59bf07399bd185e23e359461318486161af459334f85927ee58db35298d9390cb9e390a6a11f3c95a2ad460f0afa10a1f345f37979d72185860e17c86120f29e8a7369e4a711982e7f5a7c960ac7ee1fc98295aac7563d396a98a2e5da11b62131d4a3294dce1d688453673dea3ed320cf763898ae69169365222c88a3204c4b91887ea8598dfa2df8ada2868ba2389a14e8c28e8a3db8c4a39d8ef6338a0ea4dc95de309a69e0bb888a84753731ab8129464d3723d8936d2c1cd9e8a2915a2c1919189ccada382a871884e21289c537b3da8f664de48e7286881e2de9fbe239634f3248ab58cec75e8b762db38b8ada286a2d98cacd4aa46a4718c0cd4a298a86580fca1a99ba03d8a4cdfa2df8a1a2e9831a3a5a2923bd872a80e8a498b6c3da19c62733db8e8a3898ba62868ada2df8dfa859a4629018ef639da026184888a0afa2718b1c97200a62932e9831a3a5a87989cc2c28298685884e16637e8b823db8e8a347a2123bd583f343983d894e03a349624b6598bbd87bc612258619f1ec86f5852df1e74483fa7676133069a805838e0e20c958331d98f5614b983184ac52ea4a60af7f391c242a852e1d987e182ace96388859e577609f2e0a131599c9aa34fa6d2599583360c87e1821c98289c60832ada0369fa605f9f69219811c746486602f14ba21d808e8e24d4c11239a9351801e21e47756ab46a8ec9421d6aa4215ffb7219c923629c55421d0863d98f4e5a95e1b346a4c577ed09a1f85def38e9dad77ac2128ea5db7114801e0ef5b2b6caa145763c4c279d5cf781c8d0a8655c636f4a14a7784cb732d9bd16fbe2ca6cac79a2aca2ad6acc79a0c686f55ead7aa9305a5300c82ba8ca4c0f3008c0d67ec3ca761557b14b854e55e59eb854a305588c7461d5962165ccb3e0cf59672c8833d658e3460cf595b9888da5655c75614159532bb8e75303cc0e35959471579df5650c1a69ae5937069a02164bccb236a404f266804d56ece6e2ad55b756e95b564ac9f6a5255bf351993d56ecf6a3d995bd56dd5ba3d895b5649e0e647d591f14b89b636a590726d8da5637cd46636c176a2058d72dd8bbd428d0a21f840cf06780cd634c79a8ea58cf369915645690de43fa02e25058830fc9d1161fcd4236958773028c163595873389986f91696ed299ce1e299586b9568a05618cb422d186e9617c97e616cb1a2d08ef5615c17256a585335e9e693e6c7461bf85763e687e1613c11299d58470d993a93e6cf9a1a956d738796d5610cb1e2d0892d60ec11233558373d49fcd60ce0e27f3453714585355a7cf5a5a7582b25f8029606c9a29c5580f3898f4159ccd3e59c4d6f35ba855561c1124d450d78878f093e5c14e1b4478b39f8e1e0ad878a83e91b246d90fe41b8eba8e68ec52c0e2da2c08f95242cd3e39f8b6a237a7fe435918e242404f2b380e201349632ba904d030c0c22a48b4e25895855ffdae212b941117fc71617f458716194c15feda8a74884127cc57ef55a8f4e55957eb0b586855f8c36647357c32c886f15eedec6756840a6b157af70685ea73b57ab0bfa8115e9d7765f485de5ff57a37f7a546088579f78484d66ef57973a586f1054cb1a2c881515dfddee6cf847679a577b7989b3611d9de95d9c46a1209e0d130c4c278584826ca44c311a84666d944b71309db612d9d69130c4b21309e195d4c7ee1fc896e00a574f52494020609541166c59a82a573f2a1a8955cacdf2309571f0d593d92d8cb628674df32df8e8e37c8ef53a7ce9e763847a1209af93a7db66748847e79d4a5b3a7803e0078b7e8f18a5a2b5a3315c5d716624971e11d98515c5d72a61784825c5572b11a84665ca573b1319d615c4ca1aa1b45ab3078e3616a80515bdd3aa4ff835655445ab16a8dc95bcc02601282a55bac03200682a5144ce3a144478f2b7878d243c9b21fe890d5b7c44a9d4814a0cf56d73a184261dea6968d8478f2dfa1c61e3a94d296cb7e2964463118847e6ca56cb73c9df611c9b493facce23fa56c3007a3f15aedafa73c846a73456b701f8295092ce9e092a3755abcb7298b56a305d95a959ed43a50f8f4a510566b300a0ad599d15636956573898f35593e2262c8a1e5586ce260b08f35580cb423ca897d56cc1768a455af2b98bbd4f0e50e4f653532bca2514c3e77a91252d739f8eca83ba5f5454cb462c889de069892e02182250aac75e0aa504f0af83013e9cea21bd453715085365754ebf9308ebe47d439b4c383620e64ebf2aa8a8a64b444f1148d0211383222d34cc711392d61144a030da931d241c51e1f8482762ba0261af446f3d88ebd0e6d30e0d983524d4437f1e69ff9058c95e28040f32ad890605880f20df970503cc2125ac821a2868a2603c846e209839a21688d211784a642297265c3829a02883f65c082e6178960111bc2125ac821a070802602397020b98cc611b9035331c2125ac808e5c082e6009821a5ce81c2204846e)) (q (ReplayFast.packedGroup 6 0x10283a29da900a002a515912c4a23199a8a1fd885a7c988ca860a16a30ea58237f9f39224cc662249f324b2a622402489331988aa2ea99166468c4657b9e16912815a3f09fee92683f676b8c8a2bf8e52224644b07081c62819c02257908a9a4618307d890292858034229c013f5c1321df80a63f5568f7858136127476f7488c4201b83a22ca83aa0fc9f3276b876e1938e5e836563704d806e08096364168fba7cca00e44e849e7cd51436d9806e79d88aa2ea9d223a79142402a0028359c0258da4667c95637080a00a05b51430e88b2a0fca66e7cc513b31fa23140ac00a86443cf10581f240a9e1633b886630ca4ea44e91423ff8fb22caa74a7489c0212583cd416c85e41651870878a0d416c90230ca4a1319c13604ca18278548ab319980222a9b66319952e5a3821e7c989027c6a4367cc9186316a6d2044905a5588d7a7cda46e8a491f522ac8aa79d8c6657448ab4618c665a3905a22a89e60869c02550949258d81828e1940122acc6654b9b667c989027c68c5a4619562263954222aa2ea91248ab6a2991664684a250d9d225fe83f622a83da76b600b240a89a7c651874618c66545952e5a3956226c9f2608798035749e75461cc6646156633168c4695951875249a8a5459916646943603893ae19f8af69fd94d9319d68e8df8c65442ccee1304c676d98c669a59e765a3910a27a8216700a3ee4619f1aa4f98029ae510b7c9966254c8d963629f324429f35319d68e8df8c666d95803a4f84c61359dae6789f35442cc463389cb63484c679a5905a3198d2e3ac8b763a58ef670a8c568029d8d319da8a016a69679d968e070905a1a2845e9b9a70278581360568fba8039802127910e7009f36442a0c231967036a2805a5a381c2117a69679da3ee9c084969709d227c6840aa4f83a2402a002056800a9da87fa14b95559c0d532521852650a66e79a582365a366975a3a696087a8499a5d68e8df905a9a59b665a3845e6a2905a1a2805a9c589ea0869c0204ca5f23eea00e1239e169c0908e10d84de7cd8cda9b99dad9c5e27a598950a4e880e250a66d324097567c666bb12e9e159a8c1ca70056135849b659a5cd2e3ac8b763a58ef66d99c2a31595ee78584726ad9d219a4df361b59dad99cda8a74897fa0fda66f311a16e76b66470fe9f31988e0029ef566346296627c9661b0d6940597cc132071815997be4ae76b65e3147a619598c90259861839249c01659c95e7f2561307b9a89475d38e109938946ac67e828407736d8075416d05a46a968e8dfa3ee584a2d2659968e8dfa3ee475961354c951a55587fa7c6a3624619612a4c93b1475d68e4759e7661bc52e1539415475d86e475a5e20cf586f2a3a18261b65e32c8a6f58dee37a541875e53265db117856d96ac3624ee6563958947e1d1947995fe57e1d28766541657f51f875252765679e29f31958c74a1d594c95a3e5624d1949614a968d958c56a79da48392085564c8648314ca481952c3624cd65374e383624c864831499319659c6e67cd96a79488d3e3509489597c2be65951ab41694fa55894921d29f0e50d965e1e7956a46aa3515a3c56a79d4cff33fa76158dd6361b99f365a2d68a350a4815a2d68e351963d58dd68a5a986e67cd8d4a58d59270809b65597d4da52494360f29dae5659fde4529f3670084ee785505b597905a649652355c949e351954d442c4b212e84be442650733ba59e684d9c6116505b5979a1241694fa500874e94d505b597905a853565f597a522597a50650393ee1d4a535597e5065978af661c565f941a54a597a535956c67e534654b61ba69294ddf0e19f87a994cc35a4cd652361b9401941e50661b91f5943c35a4c2586f3898ae661b650747da4ee8fba37e94393f64ffa5064fc650f0d493b64ee93b24e8a84a4a389ea4e965071fe96639709f19570cb6a9b655a7569876a59855a7570875256964ef93693160d89381936c35a0d49309934d34e3509321933e01e12764cb4cfa4c739f8a3992ac3fe72f648334f962991fe0f647d644b34a8cea8c7640732c9ebd08cc9fa08c5aaf3e19aae1769a617a2dfbe7a263fb46d906e45d4b032668ace3878b01242c98e2424b0334f883a2c0632783d8735264c5269cf4177352899205da3258fce7a256a63db0b6a5658f3cd7e755510b7cd910a70063c779685d673c639b0a1810d5f3c02a06997cd8e5da3e0719bd18dde43e99c581b34f98198dbd03e41c4d5f1d78d5d575c52a575636346196122585967659a1e563cc52e63c8d4297c5e8b88386ed792c98e7a2586726298654a3cb6a792407701d928d491ce864915a0f5d49a0d868c5fe1615fd7086a38d354cd7a3544aff2a68afd6accea26ac52cb01792c9577ce225775ab7128a0552cacc366ad49672ca89656a6c68a6a651d33d591d11dcc772868458f1e4858d64ecba264e5e8b3d8a799792cf4ea3f49532e7895175ccc46a0552471dd9245736cba2a5a4d5313b8d51702c0d27025167016a7bd) (ReplayFast.packedGroup 6 0x31784969b785c696f85f671d9ede019823e809a09609c4c6f6d98bda7c98c6e7cc86d60f3a01a8029f1a21795092f6c3ce1b5808231783be32f885a0f386d69219f1a6d98c6e7cc8c3279d88aa2ea845e1258bd932fc3ce1b5808231783be0f386d66d98c6e7cc808279d88aa2ea849678589fe2838932070821670084ba3f59dae60586829b74c6f1b59e760f39c22592a436785845e7c69b6631b9f269ae885a58d4c6f1b583ce6d9a4367c6806e22a8baaa3588be07097291b5de760f388aa645991a74886d67c99b663a7806a3309f1a1faa4363169756a2680867cc8ad6216888e30d8d962ca840e8ec900a4039f368009106338a0d699f965232f9c0204b9dae31b83868c38c2638da5a1330dd2201a99260f3890205b8fc27fb876d31cc3664e946d77489e760f388aa2ea9b663a7806a1b5885a22f9f3230da4e91b5c3cea2691427c643cf6a283ce1b584a26d98c727c9913e912a75931cc3ce1b59b6631784a28ba9f366a2a58290c898634a9e1633988927cc8c722168faa33081c20dd904676b4fab8bea18e8714cc30f386d631784a28ba88aa2ea8c7296089862249f368bb8a8a81c9612934934531cc3ce1b58c5e128a58226188927cc8d2a33aa4327859b668ba9f366a288aa2ea9916646a01a27f8a0e9e281c2086837625f9dae2a18aaa71c898b19ea049224ceb288ca16a0ef9ff221685c637f808a7c69f3a3789c751b5c3ce6a29d222249f266d98c662629f321b5885a40b9f1a310a181262da8a2249f266d981f60f38c66748905a26b9f1a31695991b5cc4685b95ee76b9e161b59029224da8a748805e0f39b66262885a40b9f1a310889211784725668fe27858c56311a4927ce9f325fe9c029d28faa3ed8ffe441a7c29f285c68369c763309f861938c7676b498b0f39b663199a8a748805e22a8baa283a672070821a700809e2629f3226b847278595ee598942526bc05e94792c9262c8aa2ea8a0e0869c0227f89320709b663198c4685b95ee76b9e161378472062922a05643cf6a288aa79d89ae6d983ce7c9913e9599f3223284161faa2fa2b5919a23488428d28c7244289898d2d13e21681f201688aa8098fc23eba349959da8a6d983ce79da73a08aa73e959a95213065670f39f2679da73e6a289ae6d9913e959a75b7fc9f199cfda8a26b9b660f39f2644f9e7607c805a31783821178496809a5667858fba7c6813680387ea8be849e7cd8c7e91b8df27e5673b7c99e7607c88aa4cd89b64d1513f8069f1a240886254243cf6a29e766d981f201689ae0f3885a9ce9f32105a4327859d8e04d815a3f08fae44f80f630c8c2e0b99f1a7ce9fb671d673b21689826d99e7622a8ca6228a4327c69e1676381360568fc23ee90ba80398021278cda2f49f362008c7e5b691224588d9e4d189e635964670d794050f3da8a79d9b6607c805a26b8c5e8069f1a5ca9f329e28c3244f8fc2809a2ea7cd8d7e0f3602711784960568136785572b6d99e7690c9e1676381360568fba803849e40ae11e7cd4c7331783825ca8d31262d45a262945d26bde766a29d22102a73a07089ae2168c727c99b663a7902a4028b2a922971f7cc8c3e3979f3931cc85a0709e76748840a0179b663a7a4667c688a27cc8c362ca913e4028fc231c49af6a2971e7c99e76748840a509840a22a89ae50a571f9ce81c26a29e76748840a0179b663a7971e7cc8b2a402a0023ec815a00280e603ba78a0b98c5a8099c755c7c8aa2eaa73a3a79b666a29e76748840a01789fe5c7a48a0e88c3e7c69f3a970941212b8cee37ea84d5c7c1c222a900a8008fb297c815a700800a069971e039673b6a29e76748840a6d981f24c6672f54289c254c672b228a0199c9c45e0ef671712c9dad9c0cfae03a642f90ba3e57c3c65a7c346671998ab59b9c8be46166d312e84b297be5ee700667f05689ba05a502b016a0023ec902a0566313016a5f2977a31140bdd226d99a8a0168c5a1fa885a566902e07d9f2622488a230d9f31566dd2211c95ee785502f6d98c66748805a0568fc23ee9fee3eba00e4b29f3240b9c02422959a76b502f57b9e167489b669d2908e0fd9f3676b8c7e0e1a8c28d5a03131ccfb299f4bdb78581369b49c02085a38e7cd8d7e31c849e2f6902d9b4c13601ba0d63f08fba3e4a00e1df849e76b92ba7cd66bb79d9b667c9a69290c9d8d9a4c902080806e9a4816e2f48c323ee9f328039c226009e159a5cc5e128962d93acb2a103900a403a002441a0d693a9c027cd82168e3669301b820299bc9028d0e34205b4fcb074905919bd91664680aa19b83fa76ba0620f7866280d466f337991664683a23fea0528038fca10c9dae13aa0627f79f0e19ba03506edfd64ae9c0276b83fa06e8ffa0e8662301ba82e1ff513f105913e3eba4ea03ba3127cd80a2700a48e76b65672169a8a07c806e1fd9f26232890205b8fc23ee90ba80387fe2f4980290c9e15600c13659b843276b84ba60064676d99e7607c806e7488e9e))) (q (q (ReplayFast.packedGroup 6 0x158418b7cc806623f9a8a5fe81c609c886a9e289227c940a705a9d22903806602c9d22195816a08e9dae7cd88fe9249c0202984fa6d98c6601a81ca0578fc23ee8f923f4a4de06283f624c89366a29f2608788be39c929908ecc4685ba6a600aa40e32283863118cee453a12e8a6976a37d8ea505add2201988fe08e9f3230d816a785837276b83fa6d984331319b1292243737cd8cde02c806623f9b6631984c63eea00e423843270084ea7c39fdd098c06623f92ca098900905add2208e9f3230d86567cd80b29249c0205a9dae0fea4de4058ffe9229b6505add227cc8c3601988fe645991a3759b6600b801e00f812e01a816a3f09fee7e0a65a5fe85c60f983de326864e198a0829e382fe0a5423b7489f3602c806623f823a7858cde0dca8466d98c66a0e84c50dcdf3601988fe4229c024239032098e002156423b02c9d227cd806623fa49270086a29509dae02984fa6d98c6601a816a3f08fba3f4823a7c689227c98936074818908ed0ba7fb83721f98c422018f8e0ea8a2a08e8262171a7fa71d46a30199d2219580b233ba12e2e0838a311991a6a294120fda67276ba6a64538c8a00a9c4637546577cd80b201988fe117848e6d99e163198cde1318fc23ee9fee8038432423a846700908a7cc92ca0399a89156db66131c06a195411b8268db62f940e7084856902cc0e61b58082317a72679d811a7c9876e7cc8d961b584c6039806623f9b660808c72785a6d204d81663eea0028039052443855a1009dae02ca266a30864e1a8476f1b584c60469f260399e76592845e8479b6621688b29a49f191b5ce9e7489e761db9f320469f2601988fe1b5476f7488e9e79d806603984c61df9dae0fc811a7c988fe1db9e166d9806a080816e3f08fba7fba00e7e08bd259b476f131811a7c980e679d806623f9b6601a820205b8fc27fb8f921db9c021df9dae0fc8bcd1dfcc7e953476f0e2991664680aa92f908a3fa9dae3a883f20e89f1a1fa808682ea08d131c0e6131845e7fd8e9d131c11a7c99e767cd806623f84c67859b6608081361db849d131c11a7cd84c67c99e76362849651a476f2f79031131c11a7c99e7601988fe74888aa748811a7c99e767cd8d8a1db9c0207a84c63f79dad1dbc11a7c99e767cd8d8a01988fe4229dae0fc84ca6d9806a0808d4e05b411b039876e31780829c9876e03980820199b662489f1a01b9e7623f8c6e7cd88ba7cc8c3232f9e1604d816a9888fc22168f924ae9dae1df9c02085895e046a8e62824cbf039876e31ccc5e3e24c6f1db8c5e03980820199b662489f1a01b9e7623f8c6e3ad9e1531bc13693381691dbc0663a79b662489f1a01b80e679d88fe1db90c24024bdf80081652f6c1ce87448bb22f913922adf321b5db66080806a68c8b2919bc85a04744c795080e50f5c2f6909427301681329d281bb977815d039de7606e80e611784c2061ccee3179db5039c1ba6a29e7601988fe0399f260839b66016816e3f08fba3eba00e06182727cc841621aa1928c480a297b427301981ba79d9a8a0399b6601688fe7c9820e05b8fc23e48fba803818609c9e166008bde1319dae02883fe12c83d5131cc7e338a4ae84783cf7ea8d6509cc06606e9e766a280e66d9805a23f9f26083816e3eea00e0618fd212596926259c0208a82723ac809e04c9dae70a83fe131935e8c4899606241876d99e767cd968e7cd9e766a29f260838496a549c0208aa6b624d9359039c06623f89227c69b6601881f205b8fc23ee8f9242e8fae803a7067cc818676b80a20ffa5767cd80e6785980212c8bde0f541876d989227c6838223f8c8a846885a27587fe00a8bd230e98027ce9e1633b8e0681340e73f481f20168c7e6599c02027813209c9dae0ff84c60398352061427331f8c526789faa33541bb6a29e7601988fe748805e1029b663a781f205b8fc27fb8b2a5c7a499019c3ce019a69601983ce6d98c6622a9d2206e9f2609c86d619b9f3222e8472785a49270081d23f29f1a316a2ea7cd9fa624d933a0448c7122ec6d606e9f2622a945a26d946919bc1ba7c982722169d2201983ce6d98c66311a43657b9f1a785847219b46d706e9f2609c885a74883ce0199b6601a8c6622a9916646845e123a67e7858fc23ee9fee3f6866e7c6a43602188ae7cc8c3692283fa76b92ba7cd8d527008212818a8a280d466f310890298842730f39b6622aa00a9cb41bb74883ce0199b6614388aa2ea89820879186281889606e8d2e09c93464c78472785a49257b8c566c7933e5b691224588da634e985d09cc0667489b6609c8472785a4929a8427306e83ce22a8baa01991862299f1a22e88969b99f320878a066d98c6609c9fd69a8427334b9f3609c897e9df8b1a2d096e634a4273924866e78541bb0f388aa2ea806646188a67c6a6e67cc88ba6d9806a319845e1239e1606e9f3619b9c024239032800a539019c3ce1b58c5e02083be1b58bda0f38c6e216a6ba7c6a2fa28a9b6679d9f266498082) (ReplayFast.packedGroup 6 0x75b4b332cc8be72f9856a1578fca08682123ea97522eb8f9205b88ba49f910f3459cf53e4cf923609561442cdf68a94be72f98fcba2b8fca8c291073da8f5658f4d533549bb1430c7ca430821e8528d823e550f34de9191430dda67ca83fa7464eff3bf97693f5cc96831418b0629c6102cc0b27359a3e1049e691a8c6a28c34eff322a53e0328fd513fc4fe3bf505f83d8459416e4a6a50505338f8e3924ccbae13941270498931411cb4e1b4814a35a47d70da956112ec85a28340af02b9195100c4baa32411f3948e72a28889a04743ff1f584020ff9a7d096c25a86949d302989d2735502f5e1928113cc4f26c04eff3bf9645082c20a665502b0ce91f5405c0929caa2fa8068ad6a50500f87a833e47d4fff5a18f5a5a0482b20a8f623da95653f8d4363da94393f7c2be0d34fbf1a091f53e5cbae5584f8b3e58f8905bcfbe05b4fdb1a0a0a13f5c0c65714fcb4a595c93efcf623da95f93edce2632f4cf731f86e6358a2ba33da2aa81d4e3738d9a793eadd9e78284e27c84f973d88f6a4bb4f937699d1a0fd9a813e2d2fa3d992e53adc8e2925439b2e9839938ddd120fd9d9d137ce367c5886a69d44db13684dd38dc85e2189a7d354dbfa0fe9ba913cdaea0fe9b5d139df1e744841269e44db1399bb21369bbd139c4f21399d61137dbf276584de7804d4f7ca9e0e13b9bf9330c3e20f78bea00683bd32edb626c084e26c54c777469baa13f9d09110d14a0f783e2110a70a2faa41131bcc7630d8cba8eba4891f2cc6e1f24cbf3cca70a3e04c6f31b83fa10199d931eda1e6a084ee66c4c6f7459a7e0fd9da1319ca1a56044f731984f676984da7844c677809f061389d952fcdc362e88bf23cf8a8b2a2a5a513dc4f613a9d612f9cbe67699d6213b9bb12f9cbe640784e26ff4be778484fa6ef4bd350f8bd25264bdf3d695712f4c3ca5384bcf0d993b5059cd568cd978605949d30fd9a3d24ce3966cb48bb50d8f5a51048ab5248f5a5274893992949520ad56e3d99561201c5f637247ff00b801e048414f0538f9668447af987852a14793191dfd34a3d3934d1dcc35250244c75e184c51dbc76e0fc8402745476f729840e76846d797895d64d5452386192963da816e14886d51b7cc02a1846d74de936d1a8e0c292f46572e9a885158e2860d3455b050833a06f44bb12e9bbe12c9bb112ec4ba5ce420f08381f26d644c74c08f5a4ba416f57d8f6657f41674bf8f664ba4007059800605b440b0ad87710f5c00e5c94127049999607399b1049c1da07c9acd047c11e0498af6a0a43cf10583fe76843a32a18e75098d90e63d8a2e5e3418b5e784be12e9bfd05ade0e12f9f2902cc0b2676841674540b3103840a69f40a7a4d840a0fc9a01019c85a20a406302c80a6338816a9a584a23179a8a349818a7cc806210183be76b801a940406302c80a605a84a23178ce2349818a7cca6966a2806623f9b66319805a0189dae02882622489f2607d886a057a5de03b426301988fe02c80a605a84a29a59a8a3178ce2349818a7cc9b663199f1a9e28c3207ba4a1062cc7e224416b029806623f9d2205a82626a292ba76b83fa7cca11e21688be22c9f267c6818a01e8c421ff9e164318fce6d9827311c84c5098dd2233880d20fd97fa99c9dae31f908a0f3416b74880a601988fe05a9a8a0989f260629e166d9806a11c84c63f09fee7e083a230d9f1a7cc88b2847418b02980b20199916646848e9248dd60629c026d9812e2e0892a07498267c6905a7cc426302980b201988fe645991a24889267c69b660629e1611c84c66c483a1062cce212391461138e963a8a2ba349416b74880a601988fe034816a76b80a209c9f260629e166d9847213182623f09f323eb8c4631fa1920dcc85a335418b02980b20199916646838a123a4923758d027009b66011814a0628c4631fa2be60942730349d2201988fe2489f1a6d98c4209c9e1611c84c66c4a49909cc0666d989260298ce202c9916646848e9248dd6451844e700814a3a5a946062416b03480a60198c968d688e205aa4960f9416b0298c968d6806692389d66d99c0295e8189026c21e15a40630348c960f99ff20269f1a9e2a70601890c63ed816a03b411b39ca081029c11a7cc80b2029a696128806623f9ff26d99f1a9e28c6630ca4a205ac1c2158411b02c80a631784a27cd806623fa16a0ef9ff20229f1a71d87e605a9e160de8cde09c9dae31e9ab617d9f3a7b78c3a046427302980b21288c5e0ef801a85a867a1eb423b9c08fc105ac0a602c84a231783be0078066625844a2e08e966ad8ef5029c0b2748816a0299c02924a40d029dd220299f3208e9dae0fe9f3602c806623fa4de4058fbe6d98c6601a9aa108edd2205aa40e0299f3205a9d221959f3602c806623f9916646a4924539c021a28dd63409b6600b812e052806a062a54e9518c9e18c897e08e9f260748d7a41689360579f1a3f08fce823942e41790f21b783962749ede44a885a0f59c7508ec21e)) (q (ReplayFast.packedGroup 6 0x1288e263a28ba20478ce231fa11e3e493d63598aee20f80f20b7802697ea42aa4542df1fa811e31f8d16080a14e1d08e263388d3a37d89d219785723f88e362eb956253683ca264a36e18e414f0b7814e029855e128848e3f883bf22aa1490b7c11e3388c7e8478d82359414f029855e128821e047814e07dc7ca3f8414f3388d71029c14e080811e853844e02989668e382de389845e24581ae0ef86d613181f602a84f507dc1f60f3935506bce263388c7e847a5263598aee25aa23e3cb92b20ce81aea2840a704782021138e2605380a62fa8c5e315a45a2f8985a2a1a7828d940a70478202113814e8ba891602983fe05583be4d143ff0808e260478ce2281a78235683fe39d8dfe33540a70478202113a2ea2458ce231fa11e02981ea37d985a8aa8d65029c11e080844e8ba891631f814e338a8d604984f210084960298fe113cd21240b414f080811e11384f205382df5a4a2ea3178be1053c14e047820211384f20b783be389845e15b80aa13d87de131456f05382350b7c9668538e263a28ba23388c4631fa11e8498d662bb8916069819a949823660e810a0b7a6de92f90469bf9cda41642df19e87a20b7a80d13cc22e053c2020478ce2389844e053895e0858d6627f8bea31f8aee35483ce388a78637e97fe81fa4be8b2929d113ce8a2e88ce22e08d1e3bd8dfe812844d053c11e0808e26053a2ea317a45a2f88af635b414f04782021f0a14e3898e8a2e88ce21178d162458bda13c8d6627f856e3ba8dfe388814e33597fd13cc11e08087c21178bda3458916356894e2798222405a89a9188916345845e080a14e3a28ba20478ce212590461db84f23ba83fe5e18e322bd87fe9bf50170808e8a0478ce22f8840202094960f0978617d95dd2f6d8225d7988e5c999023648bd91f0c7c284748ab2eb9562363a852405420b22a81fe082505b3ba89d140bd362442502b0d291f5113cbe22e08d1e5838be61134d6f8ff8d6e47d50173da94913eac22e9304f933388c7e8478d6625a92b1360cd829114f2b2e88f2a4114e232bb901623ea78535ccc7e35989e68474d5338999512ccc25216c48ab6d681ee69e44f357995f2578a5c21fe8b310e8df1e69e88667c442030e88202047908622e84f23fa83ce02a8d7113cc8ba3fa876d0e8c3a222e43bf13c8d9a3639e690e8c3a2080876e0f38c5e02083be125840222a49d38868dca7e5456f00a89fe856995113cde663649f1d0ffc3fe39d8de640b8df5080c3a2080856a08488ba15784a21f242030e8914e08088ba1f2821e8528bae157848e5588d8ea149105080c8ba15b89d212882010e8cfea047420335481ca13c415705582020e844c71319b2d335c76e0f38c7302083c12ccdb567669d0e31b9f15148df026d489027bf41eb1fb87f28b1415707a9acd047c11e061815604785227f88ea28c1452360a8522055811e33b838a2cc816e1db80a6389a3068e2a70a0b0845a1a087fd2cce30a05543a36f481d2799420f33b820e451415705583a22cc811d07adb2e07a9b592ccc8ba1db8c720f343a34218b32047848e055912a0e890c222e43a30e2a49260aa4326ad83a132ed1425584b33047848e15b49d344f937e3d59375061c49606144c71db9d6e7358c6e79a4157047815613198962e098961258c4633ba04e0efa1e249c44c7055a432047420308081ce6fd415738889d242184c6347a436047848e31188ba0558cba2cc88be27f82163358c8625f8d832c68b4244d4b333608b322408ffd388c9d242184c6347811e123a8d6360913e3888b3222e4e233ff89bb26e9561131c9d2311811e58384c633388ba157a5562f98e222bd82f288d4e231ff8dd5361d90a63f96965d84cbb6cb9b020fc9ae92f9d7da623847e5c944c74218cee0e28d2a44a84c67e749d314880a622e4523047848e157420f3a5844d07dc52207d9e660839a7907dc1f60809a3d148db2e0839995132ccba36143ff388902e856411f2748c5e0e0918613283fe0208f924218faa389a3065bb8b1e2d085229d5811e085975224ba38a917a1be048452338984f70209059047dc362e8808204743ff13291862748c5e3e490860ff9c36389a3065bb84f614890862e88e720b0868299d8cd640aa23513dc4ca46184f5148c3ce05b44f73f285222f944cb46189d213284f63e48faa35cc08231783820efa5929298d0a1a0a942961812235ca15913dc4ca8c291860f388b90ffc4f63f243cf0ff83ce75b44cb8c284ca34789d24618c5e96f8e5e859a2fa465969e5588f565a651971f7a49d132d60e46184ca3f251933d58f6a55a5187274914f128855d361de6e35d9e690f5c3d66234cbb3618d927ca43cf0ff83ce68044cb2f98cba11a9d621329e11360d14e3608d9a79b514f7998d867c851433638d827ca43a33418d127e7a15a0e88ca144fd37e4db512b379a0b13eac0aa3e4c4023f24be775b9de21389e6d2ccde666209d9d1dbc76e75ba41679a49d32f984ae2cc40a727480a6) (ReplayFast.packedGroup 6 0x87ba5a924fc542155931d135cf4608c84d61a0a4ed22ed33a0d693f9135c4d61bea1ee1ffc7fe1d9a5351ffc7ae801a535133c3624ec44c73dd82323ac8f461be84c613c87361f087de1ff94c6503953a0d493ba19fa68e22e949d11bd0fe133846d22ec52e1f8a5524258dd2437955e975901255347ff22e893e4e8867e1ff493f0d493f522ed5c2463a1064778eca51e95c2463a10647788ba19f938d22ed5c2463a10647788b91f7e2d283d87de54e954e94894e6527898e14b875642847df1b594d260c94851f0d57252f953239f87c250183524ec867e537830a83e83d255591ba143901298c90e6551893e54647c339fa2d283d954653794960c28f12555a63254644f313c87c21f7940e0d4894f1a093b91f7c6fa39f894e4fd876a0d493a219d94d21f7a0f9253c6fa570918e84191de3b2867a51e48bb0d493e11f0c4f23ac87c254e88aa22e89331c88d2d22ec6fa54186cf8de973246990aa1b348ab8b4954e263a0f6541949e948973214b99591f0c6fa13c86d61f087ff5348eca1d787df47090aa48694291f0e2d254986fa83d94ee95f948680b8f051b5e2d2570928e463a106477948913cc4f21a093b113cc40255c8e7e54c86fa139c4e653784eb3b2875e47090aa22487e1139e2d255188de55c8ae62e6a0f638b82d695f9496352a4728ca91ba54690e67f489fa2c5a24a2ad81729ba44c73dd82323d184e613a86d613c84c650344f31be84f24c29336570918e8418eca19d932913cc6fa19e876e57084f11dbd18e8418eca0d693e91b5c6fa87b93ba4e895c2463a1063b284f719e939513acf760ef84ea1398f7608c8f4639f867a13f87220d8931e4cd932a13da5f513fc3624cb93364ca973213dd0fe15b44eb13984d74d184d64eca1ee98644e73dd82323ac8f461be873613984ea13d865e1b590fe13f846d1b5c31a42691b219993ba88987421b3d21a51046674778eca83d9479197d53a4cda0f615583d253444f71be8f4608c8f763ac873613984ea952865e11b90fe13d465f1be8f4608c8f763ac873613984ea95284fe13dc56e83d84f515bd1b23b283bd13dc3624ca44eb13a856e160846e468919e440916213d940e4f993164ff928e15589be37493fa36b8b62329a52a4fc446f570846e5318dd2557458354e93a252b952a0c2a55915bc4ea13c84fe46c84f6503938239fa102148c67e4fa44f713da4ed13fd0fe13395c226f934d13dcb6a19f835a4c9934e1e29329133d0fe8a284cd13ce5324fd44eb0b8a4ed139c2323ac87363dd8f461be95724d1835a50184df83d94de1eb83d1135c3624d144cf43690fe98944cb46c90fe57042333de8231131c35a4d3444f502a0f611342333dd957655b82321be867e113d4e260c949908ccf7a1058f461be956e3dd835250282323dd95763d1844383d94e282b949908cd56e55d835250286fa5408e861d483624d2a2d28a7954a54d8d3e3c1898e237a7fe46e909643987e27ee8942143951e05c8231105cf7a4ed440b4ec84030d494050ffc83a2e48e1e29e8ec90f3d24269281fe66443bf0d8934d0e8c3624d242032daa0f106be036818416f1da93e105acaae25e416766e99aa0fe99a5018c0a6018412708da4c103cc4967fc40a703c816a039816e04980a603c816a422a4ae15a816608681ae22e4127029816a128812505ac0a603c816a0809fde19f8be291f9fe1080e06232680be94f84f505ac16a05bc0a603ca4ae42185822fc416b02980f292b816602fa53e05b80a603ca4ae05980be94f820216088ba3f29a2205a9de279784ea79b416b10581690b7c4de0e84203125a951047cce268240f303c856a04741f7198866506bc4e624c8cb905bc0b222e414f3878e8610241272628cc103cc14e029811e03ca6ae1578fca059848e12881ae05b865a5dba546353841231e40f3047814e60a80a642188ba1578fca12384a23478d0a03c8d4e06b841231ea54e087a546327812625e865a19386623ff8d861b8a2da0d295da569852103cd76a19380f106bdd1a6ea84ee731411f05380a63f2818a0478bf23ed865a1104167414a071047c14e3f2818a0618cee60a80a60e1908622e811e3228c465daa1de886864e577411f13280b2951865a31d811e6f4840e6fe40f30e18c8a31180f234a414f0298c963388d625658e3ea3091123cd41274508d767c8411f0479e6e13f9e5d047c4d61339f0503ce15a37d89d1029c0f2029856a05340a703c856a047a11e33880a6a138c7e31180f243c8f8a0808126359895e05988e230681ae8d5412705588be04940f303c814e029816e157848e12887ca08782120ef414f08080a6389816e1db83ce62584f602a840257340f308080a63898f8a2e8811e3388c4631fa84e847a52627c8aee03ca35a059883e7eaa23e3068e9a084a3564ac8e5e197a08e1b38e3103cc11e8478ce2029a84e31f8d6620f9936311a67660e91f5029c0a615a80a615784a2053821207d82120868172080855e3458d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x16544d74e287224e644c78ff96de2ac8cbd113c0c247d441785d93a5058c9a263340c383980c21318ae661c81610ffcf4a57043bf5ac800e5b3416383980c205884c61be83be55d957210583fe8df8be10ffc1620ef957610584c613c43bf030816213186fa0efa8e28fba37e0ff867e2eb844e135841613a893219794be1849555135d53655b94e2502954a5478f569e7444f1a083bd0ffc162030a27a13186fa0ca964e597821619fa1ee1e983fe10587de1f043ff113956d0efc6fa03084c605883be139a84a27a83fe28c93b50ffc7720d484d50efc0c205886fa8dfa3ee0ef83fe11be0f619e87350ffe2d20ff954a547956e5388f568ce43ff8b4841628c86d60ff95550efc0c2058a3ee8b4a37e13186fa54d93a2549950a54c952a1b38e7e2c087ba534a0f615b416383988aa0ef85821be81624d2930a4d395c2463a1063b28965058c3be1608a1e05893ba55c855626284c6030a27a87989e22db9522557a3621fe9ea21298d2d058ca1e0ef858213180c2058846e13d86fa570867e1db44f7943938111bcae60308b9a1be846e89e964e59782be87987422568b162ad8e1a132a28111bc6fa4ec95c2463a1061998eca13d8735058d3b611b956e89e965e87989e20588b6e92ea362a419499287c5822878d4e55c4a1f2f080c216083be28784c61be835a1354bc30ca80c216083be28784c61be8a328798b6e1a0873634aa0f652f8ac3555830a5374a334e9928e4ec4a1f55b93b6552846e593965e1d0817291e8e1e284c67e538496719f9329184cb6a184493352a95120c294cd0efc3be0d8877d22ac41655d8f5655b44ff66f99a10efc3be03086fa13f83628fb932693293491aac3fa68544ff16084c61aa83624d2934619e84fd1ffce7e3a195011aac72219e8362a2e934a4b59329160e0e613180c2160a3ee54a458313185821b39535160c4c61aa953628a87fe13185811ffc6fa13186aa54d87bb54ea4c652b46cf3d395391aac4c61aa86824e846ab131a549184c7fa2af8dd26318a3113ad52a52b830a53444e799093f5135ccd650144c72dc80c22f0444332c9385105cf6228743ff2b08a12551951a55c83fe537440b3a186a9030c40a0308f7655c8f7a55b8e7e3d186fa105a29e1399531105c0c210584d5102c0c2102841703084163de956d105c0c23dd95723d186fa13a83a319f94dd030cf7a3dd83a210580c23d186fa11084c61cd86128a787dd184cae650393e64e0a4c64ffa16234d89ea33544433d19576502a2d28a7954a54d86121109501184c98e34f87523a1a7fe425921a50f44c73d186fa131a29e24ca29e15b953a54188aa1b3456f8a786d619e94ee1d48cba50a44c71058f461be940e13187224f7854219e8bd9131c4165038ae63d186fa85884c6463a10647793e10e8c56e3dd8f7a1be8f4603086120e887fe0ef461310580c23d186fa4ed93824c293ba15583d2259939515bcf7a3dd86121ee86fa19e83a20ef83624cf932a2d9a7d615b47bb18480c24ee93b61be93aa2d9867a4e592e23b244173dd83521ee80c23d186fa10593ba8a793a2570918e84191de4e347bb93680c33de80c1148e1ce52a446f0d69409030c6821cd80c203486fa14881123dda4763d1846e55d9536113943e547876a15389b232c87e2164909e552a216404955a92e8abe220446f91d87de2f887ba4f693f211b93f52f8d53a510952211bc54e26c8cb211ba5e51eee4761da865e27a901256b8b521ee95c2463a1063b291de19f94791eed4ae50a952a1538dd21f8a1ba837465f39f865e4a395c2479942d197d52650a8d3e15390d5148c6821cd86fa1ee8f763d18cc211385224d393164cd84ca199444f1139575148c556148940e54ea0d22f8874277e452319785560f4852134acd2a54e8d4f55392f25274d2b335865f19786662f891b1335d3f64a393f9330cf460d6934a4d393361da95c246990aa92087e12f8c9be11b47bb3dd86821cd80c23d186fa19f8cd61ee8cc22f89315335caea873a6360309c2ea014be32f8940d330caea2dc8bbe260a1ce98d835a4cc93264d3933a20e8e7e1da8d3e3c291b246e90fe439893a2bea0de3738dd24cf82f61af4cbb534a05e53b4c9b2dba1bd31ec35a4c74c7732ca1f201341fb3a1a211075c1fa075a82507ec20607881fa661464741d86452fce0ee9b64b935a4a3a929ed70a8f648bb27d8235137c54214b9445135c4ce4d144c74fd979a4fb40c32b984c685880c108ccd3e4e940c33dd84de4d3898a3dd84de4d382323ac84d61cd84c62dc8ae62e6831a0d8a63603093b9137c2321318ae63d186fa39f84de29e8b922eba63622e8d3e3c291c242a8be248693192f8c5560d68bdb0f493e92ebc76a1d793e92e4ca7a19fa4ed29ec4de08c8eb213587361318b722b98f462e686fa0c6a6361ff80c30af8962889a806393930e1ae80c231949673aca325137c2323ac84d61cd86fa4d1a61a3d184dd135cf76135934e259898b0d6940d259d34e) (ReplayFast.packedGroup 6 0x14a9c2a5838eca46e9162a3c946a272987d267d446267a8ba4e2499f517899e4c7835a4f7499f4c7899e280ca02519499f5839c2aa3c885a267883a81094721d98e7e56c50c355b871652f50af4169419428d0a254b898e55050a326889b6549509b53a86fe52a50930e2a20d41fdabe0fd9dd541ed4be1bf94fd41de0f616f44e31389c9a13b9b9d138c4fa1389ba141cd80a65b84125bf506b96e9ec27dd8d967db505b1bf94213e1dc0a6a9a08a3e150537a59c4e28b9eb9410c476779502f0c8843e5e55017325a4ae95382213ffcac64324fef528926a52f43c327c9bb608ba6de06583c28e04527149992d308c98e2518d3e4558d9d0f0c3c22fb8459301d43e55d956e538827a526495b088823625681bd1e1cbf63018c2230491e914cd4768d494a513fcade406a3de95ba8a507ce35235085325b141771e18175076e60e13f81da07c9ad53f2d97e6528a2e5ec4f93618892d1badfbe82e80521ba85ae7a24f8b51d9cca4e349c7271a4513d7d50253e8f5e53f4aff2bb8afd3d4e60692ba1b53cbcd4a551427b1e18d4209e4e375fb8e353c4d5aa410a841226c89aa1a4ee73a8a0ba1bb4ec73429f96856a6f11c2c5761c29edd38cc5260f28e3128ece821c28a3938dce3650d4e9b52783ca5394e33761914a5659fde38c9df53a3d56653e870a52e4e3755a956653694922f893ad38cdec213b9be938acb462c8892d388d3ea0f293e137bc10a0888236279929d34ac61a9a64cd734a8cd69e4a4a9361d4923509561360d6ea0c04d7351093da50f941a507967a1e24d6f0f8976a9698bea38aa71e39d4d4f7a39a9e07c9b6934accd667c83f26854cd7696a79273c4cc33e7978132fe1968b04cbb370a59931bc3e20f78c0200c85b92fcc7869d74be3a34878641da2fd2f7c2b68fea1992f6e5469d94047011802e007803e2f0478355a94da52487825584bc399ea571166c14a166440ba5d8c490a1cc063048d625d4427b1029fcd033c1128558af20afa10a0a1827a19d866603345b716d860d2e4ce6a44c489b3928899033c05255f80cd2d9e17a2708cb29a14b130d2a8c67d34b03069a91d199cba67f7997296945b70af8ba60c4a26a0cf85b60698c0237086652bfce2a8964ab3286958d28ccb8264d8a9286c47831e18781222cc4e222494f1e6894d287cbf260d498b3a28f6e1db494f00e8b92a154947263a92d242c3fa31b482b2af90ad1b5cf561b541eb07aa3b91f7c1ea45f47c33d4a9251eec1c2828455b016a5f102ec0ba15647b7052a1ad1e3ce121e3477b052a1151dccaa62bf476f052a18d18bc14a18b473f052873d1ccc14a1cc473705287351cece8e577472f030a721092e74e09247271ed90791c8c5c66a6459326385911b5c75281746cf3da991d199ca26694465f424a0490eccf620ec46271c596a916acc1a16a455f3d2890914dc6fe84445131129ae1140e6b285e44273d79905102e1c226440a70299e75058cf46029414b1a080c205293ae2c480c205281621cb94661028e8a1c994fa3dba30a829a3fe5248426536949251994361578511102c68203091f61a08162030814a1cb94661c994fa5248426145956a1d486fa4eb943619e94da1e9a8d20f2906a41c907e40f840a14d8501184c3ca50d45f323889de8e8a1b20c583124548051102c77a10245972aca8223cd458f2ae8aca4ea456f3da8bdd131c42613145071419042251414b1a080c247d836619e81621cb938a4e385161c9939a47586fa4ec8f6a15b8f6e052994515bd3964e6938e1d293ba1e98e1e5b598f214dc3068ac44c73a1874a1458d428d491b246e907e40f92de14183068cb414b3a28ba67fa84c65b7844a0528ee649244630d793dd0f4c35e4fb42eb0d993990b4d6ca11896b9058c0c20b4956605880c20b4956a1a0844e0b4816203086fa42195620ba94fa15b85420f4a0f653642eb03082d2058908603095621d480c21bea12a52442d31a08bce19e816203090860ba82d216394de39fa10247090aa1d786fa53f872251a85361f8458f2d786fa163a7b2463a1064779479163ce7e2d786fa4b8a1010b4c1620b445830d993b90bac2ea135c68210542eb05880c242182d20d982ea1a093950bac7521be836681786824e142d30d9894d058c1620b480c255942d313582e211381620ba856e11780c21be925255894fa16385423a8879a0c694da52482d21d5855e17c456f03094fa1c894650bac2ea135c16203086824eb42eb3a0816203086fa558882a50d867a53682ae811909a42790fe3fb973254b82ea5548b663b142eb030a6c6189825e5458ace0ba41631a0816211344170d993b1058c68203084161ce882a2f3a0a2389a14634e879a1be8b5e0d9a3aa4ec93c605c81a605893a5105c0c2828845e1358bce19e83664e386fa4e593b21d28f662d793860f2921a425909a429906643f912684d97322eca17a4e889a2105939d135c36613544f72868ada82044f32b68e7513ac9a235192d1139cdee)) (q (ReplayFast.packedGroup 6 0x421430b52f848a3d1899e3de8f7655b9572480867e537830a555835a4049345480d57255b94be55183a239f876a0c295560d68d364d189fa27d951a54c91ff8ca9495267d5620d7848b12295725018f463db956e19fa1ca537949658894fe1c1868252f85762679439479e2ce1e782be83da39e0d281a630385be9c645737ab9c4a17b9ce1122cefa3d194060af91e64d191fe3df8af61a0867e50e94be537875e525889219983ca396832646d91c241b90aa18e890615c85ca1be907a17487120c69d8272e846212297950c9ce1e882832653fa13255151ff5258f7a47f956d479d1e655b949647fd43a1a094be18983a147ae81a01451e73de87d539ece7a52e51cb4728482119998d475da8a68d847666851cb664847668651a74ca85764cb509333e8c2500ac02a4244ec700a8ec51bac02a1ba4e0300a8e0132fc02a32f40cf00a80cd16dc02a16d4bc300a8bc117cc02a17c4a7b00a8a79274c02a2744f3b00a8f39195c02a195456300a8561468c02a67a519f00aa375183c02a183519b00a9e19465c02a89c48e700a88e5443c02a443518700aa15945fc02a7f9514b00aa795450c02a8a1513f00aa17144dc02a96b42db00a82d944ac02a82e511300aa229235c02a235510b00aa335441c02a8864e0700a8e05440c02a8694df700a8df50a0c02a0a050f300aa195435c02a85450cb00a9fbd3fbc02a7f04ee700a9f9d3b0c02a7e54c2700a8c25014c02a0144e1700a8ee536ecf268ae4d1f5eb9cd5096c02a0bd82590a5c2960a7808ea534c7b0309771312caae2a3a245307c35e55e4c1b0d99385304c35e4ff4b8f03093c1280e39e83d85ba6ac486f626a23a5e048277909c3e28b9e251bdc0c284842a73898e2e1e9403748588260a980361bd470b14b876680146f71c5838a0e3925e489920e0d791fa6ac926e60ca0f648742a70a9926500dc2a64998c1a1a282a63048c16012802601083860e380361c192161bd8a021cd886e1c2853615d8f267b59d8a2e3920d1bdc82630492161a282a62ea838e3df86f61cd87091bdc8260d991ce0128026010803619f886d0a9cc1a0a9838a0e38c1e497926e489831a3a597961bd86fa1e4921e60c920d307d2160a98c1230797e22094c1f49b86fe1a2867e48792460c1a8ed0a9c2a62098baa0e2838e4899ab293d42a7483a14e1d08f6e304838201280260e3868a485925e1bf852e31282a630787329e34c4b8598c4a19fa69d307cc12209804a009804200d92222ae87e24298d1e449a3e648d4c1b9358825304c8263da925d209c8264944a0338f83860e3879e0b58671209c8263dd8a024854b933478461280e3ee280482749b8c124948b9220991fa30683524734c1b485850e3068c1e3d5925d307d21603083820e38f7a9e3a0da37e96f1306d1fa49987163d38e7e19f921e887a0f9209d21603083820128026010838e00d882621b867e0a59c1e39680c20e0804a009838e19f82969e38f4e8399265209cc1a1438c162fe8a022b48d368fb8f464978c1e48f89e298da95a2094c1f59991c5306e2d248f8a0298ca6628fb922e49792363d1a2dd280c0c20e0804a009838e0a98a027074c1349b92520e2838e03087421b887524894bf74aaa40270c4b9349480c224542031c58201245c38a0e089166b88461280cc1e2fea0e638547f300a8ce2323a21a3098dba3bd417738781751fbcbea8f547eb0d993911e1c02a0e2a3691ddd1fe51d464383994b9159c36655844c352894a652a8e861dd8fed109e42e10942871309d8d00ac5660a19d5e159802a0a187ee64da4fd0a1c56600a87ea3068b924968bf63ac8286498923a1e1a97a26d86423db921214b9ea27ac87fa2799231190ca0215942872fd8b92496850e3ac8b921908c1a498923a1e1a97a26d96da44891620a18e263dba07234e8da50a1c286498850e159802a1fc87ee279821a48c897e34e8b664804bf73048bf63484b93159802a27a97be3dda849280d7ce93f493f2b1a3e1159c5665f947232179a95130c4c29af9b49159d1ca944856600a8af63048bf698d8d21159e0e6946452b1f6816113dce8a3dba915137cb92335446313d84625199c2a3ac852a583946a2b985663dd947251184de87691dd159d92a34b44f751a84f651784625198ae6a3ca63626c945913dc462519a8f22669469118c4f651a846214a89a226d89c2517945a85d945513dc36613d946e159947224f944a4e2835e4f7a1ca51487321bf8721267e7e6241472351182be5838af6a5d8f6e5139412199a22d13dc56651c893e512938a2e8852a48292065838eb21cf835e4f782be87294465148ec251892be1e7944e38984f650483ca1c84567159836624fc6824e245675118566a48944d159d44a3be852a0d793de9848626504452b2809c2a0308c7a4f7852a51c85661c1894e514456714a9472159946a24f80c25838f7679d452b511946a14a94522b9899e4c7960e07ca636516452b31e93de14aa0f6513452b4c79446) (ReplayFast.packedGroup 6 0x184e2d255881a66fb91f297386123d89565184d4da524956653e87061849dad181c8e2277a3a206e8b823a28a320eec3163cb41bb08081ba34e99425a943b7317902d06ed14608083ba2f183b64218606527956a14b8b5e06e88e285095222d9944106ec202527852e07088fe1b9954e7b089a27db89f2086821e5489b927049ac22d9817a016836606e9c05181d14639f82020ee8bc60ed90860e086063128aae0af82d664d86e638d8b5e3e29f361c6878e4e3948a51e8aca26882a93e2c73e12a4e37080908652487821c286fa38d46072f190860c687363e294fa1c186067cd4f8b39f8bc6421831a95f8f0a46f91261cd8b460808b5e85e83663fc8f8a985939d3fcc0621c1a1a203394e9312c2022f190863fc8b5e4be90f6445a17a4b9a2a20cfa10a05c81a61b992aa4bb8c4a5449f6e085919d4bbc9f202592ee7db52e708092fa44583662d7a17a4e789f22c086e64b993a54bece7e8418f0a47787420d38172069981a5224ff30808bc6421949214b91de1d991ba40f8ff24be94ba1c587093fcd49208081c20ca82e20cf8172069850a1b995427b0836e084821a3fc9b926b09f6e3eb805a028899a03a52fb0528bc652487664218b1238d99121b94e377cd870653e879238d4f8b16398463e2836685ea44e4e789a24bae1424e94f8b445911a8418cca3b291de51e867a3e252e72689f6d4aac7c2543a156033825ea4e94b1451c3ba2f183b64219576080949a35083821819b92451873e7cd84766259e3d451d5765268d421e3c52e1289ec1181c6e68ae966a64d884a40b91990edc3ba2f18b9234c83ba0ed856e3178b820528606080854245180621c08dfe3bd92aa53a92e62d594f61e382e94b9e6e250852ab27c92aa9c951470ed8b820ee914605286062e491d334b8061451cd322e446073a5831a5e586063bd456f15b82023d59569110d74a12098b90edcb922e083ba4518dd6007a1e20ed43bb4ba92e602083ba2e4963222e43bb4be92e60ee808a0808382008860e4748366110939d183caf618352ff52a8cb250651d34ba92e6024a462080986e3d1a09e0ee91d23b9968a36952fb3d192ea4b98092827a4620ee82024748ee64be986e08052fb0808f4636b51d33b99156437a1064be956a55095163c1883a9dc91d253e817286d94d94bed16a449915643796da557953e5448d3e85e8afa64f4ee731295422669515312c9c2268950d0eed2ea4b98092020838227ca85a2e48c4a4aa88ca3178cce3b983ba82a84e6a3a52ef268953d4b9d2e64bae29e3df52e72e48c5e9c952e34618c654b7c3169b052d73288c25160c58255a52d30d9939d4afd38e4adc36652452b37979b5211a9e013cbcba68e483823cb80514aacb422c78f2f024892d2fcc05218685f689a46f71c6870254044d705899150e8c35e54b43271c48b91080d572080894a0e884d60c943a31d994950c9c20225295723d693460d9835e4ec94062bd830a0af867e50e94de525889219983260f28bf246e87a6716903e84c81723cb8509080c36a55882022db83a1133cf7a1bd420355884ce080445f117a055253c45e253502f117a0bd118d02e11843c30f08461144c45e144402b00a84614a6d83e11846eb1ba84614a5e382118404701184612f0cbc21185283117a665274c9d2118420f117820d3edc45e3ed527f117a1251e3c45e1e3519b466846149cc45e894510f4438461375c45e37551471179145261c45e2614cc71178cc549ac45ea0f5263117a12d197c45e197525b11792b5492c45ea5452471179c6d48ec45e6095233117a2e948ac45e58b5223117a1c5487c45e85a52171179d01484c45e9d14f831178f81482c45e9d44d031178d01481c45e96d5203117a6810edc45e0ed513744d846147fc45e5924cf31178cf13b1c45e5a44df3117a0c934cc45e8124d0f3438461342cd0a11844ab12a8461128c4a211843af0eb84610f1c45e0f144a712984611cac72a118449b1268461125c49611844931248461123c48e1184d2f1179f99111c44611843bb11783b9112c45e1124d271178d2d346c45e34c44571178455114c45e1144d1734684612b0cd1611844af12b8461292c45e349473f117873d1ccc45e1cc443f10f84610e8c3620e893b1133c4ce2dc83a30d6848a8794203558894a080956e0d692021334203555894a55c95320d893b21a094be37482020e846f74628b6e2b480c28598dfa9188df22b086f60238e92248a3323b18a493b0c2d69824e0f3b084612b0cc5a38398ad252d56213295728398f4e55b44cb5588ac255c93464eca0e655b84ca0d4940683d94de5258be250e44cb2b984ca8589531132d3b253f91fe7f48752839956e39f8ae62e68b162c88352501a2d255188de13294de38b82d62ad833e525883605c8d4a25244cb1c184ca3b251ff546a0e655b875239f8352501a2d247f95452b0d562839956e55c868252f830a8fb867e2b05203501848a87f4a033038a01404c162785499f3d1a386))) (q (q (ReplayFast.packedGroup 6 0x12a82aa13c955609989921409c26192a6fa1dd49930308f951e5cf462bd8e7515cc14a3d180362b08d0a18590f23bb8571145c14a00d8ac2342861643c8eee1658f4612a84a60aa851615cc5720be8e7515ccf4605280362b08d0a18590f23bb84f20a7451714585723639c4e7ae85ee73945173d18d9a3648bc614546df88d89d1165c6de3d18596185c2020309191165cd0a2b08b923b58eee052803603090f23cd85961a1864a1ce89d245fa0ea26445973b5814a00d8ac234290f2443872a3bb85962bd8e7631fa07694986151b7cf46052803603090861cd8ba238982c258686b61e5a70a1a18ce22bd8a0291689262468bf644f8a1a1b7440b0308409307c14e1478c1e5644d132e7a62933cd8ea60285da6604c4b396a3192fdc9267f14bdf2a48a2232891992f1df6617b9c7d095c14a1b0825616c4ab38f19c5528cc2f647d4a033d19872421499335489fd242c2aa18480c293090ea47d46132fd9d061849ef9239d5a21ea9f5274b85da7b948bb03090b51fcd29208591311fadf5274b85ee71e47771dd85ee70e9ada2429c7d140c5027509cfe1779c251dddb827d9890a77145031409eea1759c811d6dd4672185d67bb461317b9c65145dd4674e8d92738450317685ee717442705393f9102c14e56d418305280c289591f5053c35e030814e536835219f93ad053c35e060840a0aa80c21be956a05394fa1ca908655994362f79491106c27e0144183102832a052803603082c20d7a63e94b8e2610987361068502558818255095864d48cd2595910a1ab8e5e37241830d780c21d6840a0ca8426140943634e95661be8f62486909640e94920608991140c41a030835e0ca840a98fa52e109956605282c21d682aa8c195623d1949214ba7de425903a4d495420609436124c3caa10441b030835e0ca840a98f8426559814a0aa875a1be95161248f460c2949214ba7de425909e419902250d8cb20f2841a18e85da9544493030951610995661cd814a0b096568c186ae5248492397a8c250d83ca5588f6232c9dd5124c14a0b0a3065958af638982aa0308e76a30913a55894363d883ca7779cbe1769d91109c6321ca87a2853440b0d7840a1cf82aa18c832a05280c210987b252485163db963238e94360e583ca34c9c9d109c0c28539569102c0c21be949260c95610aac0c205294ba05284920ca840a1cd94c22d78f660aa94be10994aa14094c618494ae4c183660da939252ca1324c946132b68a1a0c68ba605280361bea0ce3738dea83c88e63b094a1140c4921028501109c14a52f84920ca840a5308f660aa8b5e1cd831a2e98ac685e9116437861253182c21e68e268c88d3a1dd94ae109878f14b94751ddca1a2de8ab22d3a65e52c461305294be10294c22d78f6685e911684191de51d460f19fa3c916fcf0634f91ba439993d102c4920ca814a102a1d65318f5a0aa8ee28a4440b052840a53194a652f87ea05286fa19f94a21b59419102c4920ca814a10282aa3da94bd142e6ee52d45031838735124c35e12442ab124850205282aa19f87e90aac14a0aa94c61cd814a51d8f6e1cc94a252f941a1298e310aac14a52894a61d194b62d58aba00d86fa3be8e860d9a20a0aa836a4e491c22609326a3b82be42aa10a0c491029e98235140c492052850216f872a52894c218394c60d9875e3b2939246e82be0da903e648932605c81a651d94b25068776352851e142460f052879a85f87e9181c36a4c945bf05286fa1cf94a287594c638783661d793920da932684c941a51d94b2838a601140e0f6124c14a4f943c34e483624c9434f3178a49008c0220d381ba3db83b50d3c02206e83823178ce20ed90f22e08e8a8b287321178ef5008c4a22e481ba00884aa125a855008c0220f08d3a0ca834e19f984e405913a124943a50f94225098b5e3a0870614044930f086060f0873616f8491181d49612294de22499f916fcb5e1538b6652094ea5338706888449355b951e2f4854e32c9d790d3c0220f0834e30643c31cd8baa0588f5e3da870655b434f008834e0f08b5e2f343c30d993b24e7854e9b8434f1cd838227c83c299d9bb608b81020658bf1008c1ba008814a0d3873e1cd84920c6879a3e985be0698a0116fe1b68ab9fa22ab85ba64d8c0d0d3c1ba008a1d61cc8b91008c1ba0088f6e06e80222e083822f18b9234487f28b291d1008c34e06e80222f194926258ce20eda85635984a20ee8c9602981629c590110eed5661c194f9008c3b606e83821e3808200884a222e402306e8f163c986060d38c0e18483821e3808a00883ae16f956218397ea9c684a20ee478f3c99111184c1ba3c98f160e091120eba0fd181c1ba3c98382181801a235460706e8f263ab94927e8834e3038382181805218483ae940878e0dfa1b616e478f35a8e8e136461333ca8561bda502136460706e8f260c5927a9b043bb524956653ea56214b8706797434f06e89de06988e264da3a22ab86061848f163c9834e2c883b9) (ReplayFast.packedGroup 6 0x11c94c65298e8651d820214c8d4246f9126180860652c86e661989a27db94ae5b6850a3df46070b587421e7879207e94aa16594ba11c94c614c91be449883e18494ae64d8605184e3e62b2860b19f9391180c60252c89e6181460361994ae27c8605165d4c65298e8651d85a616594b291c91ba439820218089fa27b93265a894ad180d4a63a1a47246e90e62b8a1ce892985652b459753185a608094a614c91b243fa1ce56294ae5cc94c107ec79e531879252994761d0859616981fa52ca2d24c9947653182022b9a0e698d94c207c94ad169cf5608041fb5318e8607ea47252b91ba43998da8a79325165c79e53187925298e8651d87420b594ba11c859652c8d4a91c91ba46f90e6449993e2bea455165d4c615c91168418532080457306a80360da893e4c994ae06989de238833e843a3a2454805111ccf463d68146531443311c8431145cf4e1c241f33d281f1140c99a89b407b01ea64d102c38a10244f72df84f5118c72a11844af6b884ad13cc68200d44c73d584c5134c99a31d44b72b089d112cd6a608044ab8399349129cb1e5f0449f0a6862d126c3fa681446f1c5943d10ec0aa1e1416f10e816e527443b1d88766503413b337813a10e442b44a86f1102cc7e42443431c48702529412321681210bece6e0f642ef0bb82fa80d430b0b5879219c41274358f4102fdea22179eb101cc12601c830a02f82573b88c7a872873502fc25601cc12602f840a12684aa12982aa0d087366ac8c7a0808ab21eb861231580721d68d8a11b842a755446f3388d621b9a46e212993510adffa1759ef501cc4aa02f840a0aa8c7a1848c5607084a62ac83421268e5e10a846e01c9c8e35f9c9111be3ce754442b25586e664da46d01cc0721759dfe6d39ef204da51e2ca43430aa8eee3b886110c2c12605282563b887360d085a61a1425b9479f81095c12602f840a12a84a60aa830a096842a0d08a22370814a19286ae09587362cc87a60cf8ef22e4993910ac2aa1f187e90d0c14a607a39e41d85b90c2e26236f86026078341049c12602f840a12a84a60c28b8e0aa842a11b8ab110ac2aa10a846e73c825a7618e5e0fe9ebd11bc0c230795d110ac64e951430b04980be10284aa129814a2e38cd60c283231938c6d0c2c2aa18497b68f48e620f6425b73c9c5617b9ec5049c40a12a84a631e8e6e2e8844e09683da0c88125096c42a113814a0c288ba3b887363968e4e39a8c7a02f849a12a84a600d82aa0308a922cd8b3e5e98b8e3e98f2611ba5460968bde91a89fe3b9850111bccc23e785d6621425b03081129304127396814a31e82c210aa31a113830a2e88ee21cd8e4e39b840a12a84a60f68ab6096846e2bf812603097a911bc14a0b08ba202f84aa00d82aa0308ee614089fe4668bf632486b63d0425b39b8e4e31e8ba22ad814a11383da39682c210aa31a3b8873602f840a12a84a600d80c2a17884a213919a2e384dea268a569308b86041912a23c825910ac44e22e814a31e82c22e88ee21cd8e4e39b840a12a84a61aba6d631b8f4233883222ad8c923598d1225a80c23ea43230bc81271378b8d02fc0c204991f602f83223b8846d0c8c0be0b5814a049829e2e9846e2b68a1a05280363bb8ef28f286dd051c2c2829412719f80bf10284aa12980c218582f602f8ee231e87368728b8e13797a293040bf18582fa0bd82ee102849a12a84a603081263bba3d2182873610a81720518ba66ac80be335820203086fa5058c06507944250d8b5e287414712984aa126840a18582e20bb82f60be81268f48eee1cd80c210a814a93081c23918e5e1459fde50585722ada24e25696c20c88146290849e12d86ba2d3449f7af9cf26d29a5a76192ca01a80a2589442b0889922930412718582fa0bd82ee10284aa12980c2134873613c842a1ab86c21b18cba966a17e8b08b9659a849e2fd8125127c2022e796a665e442b12a840a1cd868a12684a60aa80c21659ab2242a4c2070842902fc0be8ef442b1dd842a1e09dfe7be9b4e69b813630f806a0569b12285442b7349afa67c8136016815a3eea00e127842a75584b28c39cbd1e0c5da7909b965ee813601a815a3f08fba7fba00e87da48913cc2aa05284f29d045970aa87761cd85961eb878284c8b3a2cfa19d1e0c2aa1dd8cf21cd814a00d80c216587ae84c8236088a5d21ec89de068819a1e0a3be467a76e3358d711dddcf27b185da79644d318582fa0bd82ee10284aa129814a00d82aa1ca812a1348cf21dd87a6239834a95885963539ee606991a51ddcd0a2b0910e43c8ab632489d11b7cd0a2b091861b78e75185c14a1a1459708086e65a99d567bd85da7df457358295e9145ccd635b8b262f644d30aa814a13498e613cd806176997d102c0c213c85162678409145c73613ccf4605280363bb8ed63bc872a2e48ac2342861644390f23cd84f231fa526274864a1e882562cc993a0cf44f314585963bb872a05280362b08d0a18590f215c87964ec8f463b58f36)) (q (ReplayFast.packedGroup 4 0x2c0911a448833e84394aa33291622c88b3e2d1910213085f234e94ae25fa1ea213825e46798e252d457305d932611c94c687294a63da8b8a0afa10a51d852e07e94a21d5803635185722bc8112855825e16594ae2d68a6216f96da52d8a1a90fa25e55f8e2619545bf237911644b906643790aa81687e229c8a6a1a64597044803627c809652d85872ae8b565b684ea4468ca63328a3515ccd4652a84c2455916a437912656f8afa85e44c34bf8da911ccf6a05d932651d82be07e94a200d983646e91be439912614294b2a4284c226894ae64896da05c94b6140809652a417711c947614b81fa52887562ba8176531a1ca5af94a6530a1a23d8857252ca63652ba5fe5e645734bca8de52b417751d852e3d59fce46e90e6458857252c8176637852314894ad15cd476350a63652ba7aa14ce0e6530450b0afa2d22c094ba15c94a9130cd3e52994a23d5a20a46f91263a1803626898665b694ae52d809613094aa2be85bd131e1ce52e44730da94b907ec1fa19f83c107ed4be07e82d60aa84725318f5683d94a61d48e860d2947605c81a635084c652c86e68fc9f0652b8b9216144730b091e64e481460d98f7652e41fb0b587421e7879207e94aa16594ba) (ReplayFast.packedGroup 3 0xff87d2369447316994c50f0c1764a241fb05d83524f9417752f81764e481fa45e42c33878d5d07ec17607e83c28b494b2263899a14841fb07e94b28b482c107ec1fa52ba29e0b0c1760f041fb07e8f6214c41fb0b0878e07e42c3351947507ec8de07e94a283994c2369915645690de84190fe2508eca5cc817253198d252941770af947614b81764c982c252e86428b4a47653094b252b8f627928d462638b6a05c8da6a01833e45594a60c18e822c342c305d93260b089b627089a252b94aa85d94b10b0c47253182c23da82be05d9326842947614b803615c94b214281a6))))) (q (ReplayFast.packedGroup 2 0x5d93e60d4860907ec1fa19094c252e847252f94c605d93e63b291b246e90fe45884c252b83fe0d683521f493264e4a2e28df935252c44c313181fb05d93e641294be53181fa350947507ed4aa53186425308e7e52e847252f81764f9876a3c291b246e90fe45881fa4e4a47652b89b2) (ReplayFast.packedGroup 1 0xf0c2da881805107ecf5a8c0417705d93e641283c207e864253041fb3ac83c252e81fa2b98f7664a987111ccf768c141fb05d928a07e94a2)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,18427031855117),(8,16451512909457),(10,8530454175897132),(13,92323),(17,8809175004812844),(19,11548249968366105),(20,11152187264132),(24,34418554940),(25,15695472822345),(28,96812),(29,4121528611399189),(30,20075361884197),(38,54878857),(41,9022617696630832),(43,8670640303837831),(44,4185967232827815977),(46,14181892697743),(47,2364937144573559607856),(48,115389),(51,7084518800175761),(57,46472841),(60,51730085),(70,8671397023403670),(71,66707111),(72,10463783487561),(73,4602343361617165474),(78,20493317461519),(81,17626459629727),(82,96949),(83,96799),(84,29706755211),(85,7331292315678737),(88,30114120252),(89,2142818482716334627848),(90,16383207091854),(91,66665535),(93,92212),(96,49641112),(97,87717),(98,4294053624691587119),(107,7825802240273551),(110,17482305060497),(117,23659614225),(118,9019312977281041),(122,3754289208930147460),(124,2292234432866442769),(125,7825802248416935),(126,8740413413935),(128,130160),(130,14318919776273),(131,8916931445347885),(140,7258443086093848),(142,4848408125258337284),(146,605569995123327961802025604),(149,34543582873),(150,923131247139549877252),(152,4402950633113561660),(156,18427031603725),(158,2310319197164163598),(160,7506731262612614),(161,9020142183317549),(165,4566242677294705298),(169,64847546),(170,96820),(176,26267915427383),(180,9019316742717485),(182,12597447169156),(183,4186672297880359484),(186,25004393018),(187,8142873905934997),(190,34552259751),(194,8668230684593311),(200,47277735),(201,34010855989),(208,25011714605),(211,33884293677),(220,31333140553),(221,1025688344169342310921),(223,17548748612767),(230,30123307152),(232,30118287391),(235,24336730668),(236,2255782805314500144),(237,33885604397),(238,17347421716541),(239,7436364397219848),(240,1163753641467295648255108),(241,15692243208237),(243,14317309157393),(244,25005965882),(245,7436846111991868),(255,13378805574179388),(256,41476121),(258,16662252603563),(261,39903329),(262,3842777284912680068),(265,27698478158),(266,2309236307865983585412),(268,3523665670982157),(270,11770663867012),(271,25143612972),(272,9021722720238125),(273,31586063916),(274,25009394733),(275,49626264),(276,31451845677),(277,16105366950957),(279,64309805),(280,17411173062188),(283,33838885416),(284,34291178721),(290,34534121502),(291,46487084),(292,2787496765995110650382),(293,44911148),(294,1755435869453462817288),(295,2254328210102042043524),(296,46484012),(297,15212286403754),(298,30236801040),(299,25279157412),(300,66690159),(301,4566314976901940268),(302,15421267845193),(306,17471956369424),(307,34016176802),(308,1182631123468561699353),(309,17622306224188),(310,3429362083382720559),(311,6203878968197161),(312,3068299641460907556),(313,33618226869),(314,1182630913600898490415),(316,83609),(317,34291952316),(319,15146920528537),(320,11759356200902158),(321,520199608483264713217038),(324,6627467440755757),(325,8744180414511),(329,3396510735975716249129),(330,58816641),(333,6697973864754741),(342,18422729284105),(343,4060742680068791885),(344,3428446532183594116),(345,58777625),(347,66699393),(352,34150101118),(353,132084817804962055610361775676948),(355,28494053977),(356,1182883432319610556976),(358,17205419666067),(360,8813030826404499),(361,66650751),(362,4512201337591106692),(365,523202146202257457141852305),(383,33871657525),(387,4403268670216562867),(389,49638552),(393,4477012585766441),(395,16791892478100),(397,30113610810),(401,13484350219504662),(405,2272848033490703029380),(407,14521971268104),(409,14867878461078),(411,9914027673673),(424,9024754844257935),(426,2364178425472197347848),(435,6633282058661960239),(437,4476188624711209),(442,557184332414808250356664364),(445,33871657517),(456,2143249838917807275016),(457,2272848033012893961878),(458,34006726188),(459,34291968225),(460,49640493),(461,66157242),(462,66447026),(463,66157101),(475,17626208774837),(476,60378775),(477,2365585029606041217584),(478,13081847360170),(479,17488607773200),(482,2310320026766043679),(491,73777),(493,8597586791188628),(494,58798097),(496,4476193597595150),(498,4185966545633048617),(499,2272956331818946997391),(501,58777617),(503,3754291133480246404),(507,62769870),(508,2142998698583236845609),(511,33871691387),(513,8813030826404517),(521,2365585662510274488874),(522,5912705703410438726),(539,4402950631502948912),(546,4439755275990543492),(548,57393),(550,2374612005645992930441),(554,66713729),(565,13078485605508),(577,11267803498700329),(579,11688988263092748),(581,49373347),(588,3826101889565260360),(591,24206461147721),(593,7444458927821200973),(594,34120712208),(595,17548748602925),(596,2309813579994122501775),(600,15483263068296),(601,20573088784),(609,60659757),(610,34291952309),(619,1893062500639052809),(622,15408216447505),(625,12393711870972433),(644,33863039030),(652,30106266249),(654,4512200985963033),(658,33884325933),(662,4566242474364842123),(665,2310318100881632815),(670,2272793884951036109444),(674,17003562232999),(688,66439724),(703,15904050614934),(704,14251951205521),(705,310076349857993282656439356),(708,1211271984452349668154430),(728,23380213668425),(729,1182631124708068974633),(739,49626152),(740,66427436),(747,24469110335),(752,2309272372462621362220),(755,33862776929),(756,33870641191),(760,2310320021797884441),(761,7436845437712429),(764,3266422705542990980),(765,8811376986659482),(767,15696548432519),(771,63823566),(772,28495626836),(774,39895592),(776,2310319823439044173),(777,16661580728482),(786,34559616690),(793,16934843550870),(796,30648912521),(800,34288288477),(806,30254918297),(813,2198555455567214698543),(815,4620674144319141538),(817,2356182993667687011885),(829,17486886314126),(831,33737496207),(832,53302829),(834,66442796),(835,61708844),(836,4439965969909390998),(837,60135980),(838,17348774959149),(839,2253895687651707871268),(841,66164781),(842,8600133716503205),(843,15418152483373),(844,47270445),(864,3898581555011457159),(865,30098120288),(878,34556725951),(885,44897325),(891,13836278637189),(892,24202514989),(893,17418972417186),(896,2923937477071282820),(897,16867739134626),(899,17418568680492),(901,2355389232650123807876),(904,12528161934878),(906,27971127451),(912,8142461599575702),(926,7893689280014869),(934,17479207768615),(935,9020142181744685),(941,14321488055943),(943,8706512942106782),(945,32122936877),(953,15420864127569),(959,16042298025127),(964,1043666891110416141326),(970,4602095831370792619),(971,1182624516787109126542470),(974,9024754724994210),(980,17548613340831),(992,33737496109),(993,4186670233074835497),(996,2032896069288869328562),(998,2310139564453552154),(1005,17626474042925),(1007,58813086),(1010,4620285531372191829),(1013,34154043047),(1014,58813072),(1015,13078081647246),(1016,58786344),(1018,66707177),(1019,2125489478873190581402),(1023,2255782323874461755),(1027,4042237559140588680),(1031,4294052922707957263),(1034,15418704080014),(1040,1755617206752138779149),(1041,2310156276534587522731),(1043,14864787777672),(1044,2254689025698213964336),(1046,24980515368),(1047,16104964308618),(1048,8882571708574412),(1050,4620075869866623089),(1052,4619864139242733609),(1054,25011740733),(1055,2365368431857845162533),(1057,34157478017),(1062,13768907067453),(1064,15420865176145),(1067,25011714600),(1072,33870110781),(1074,17279518602914),(1077,17557215627426),(1084,17556679805090),(1088,5710401992201353),(1089,17419776673954),(1090,8988677133934242),(1098,12872326122628),(1101,17419227448364),(1104,11153935504516),(1106,7364687702598281),(1107,90789),(1113,18422728758281),(1120,24199113351),(1121,33213237410),(1124,34150089329),(1125,7755223444034694),(1126,16661037270060),(1128,9024754725537954),(1130,58814096),(1138,6204150068304392),(1141,4618312380978321928),(1146,2923937201252797572),(1151,31316054573),(1152,15417347177005),(1153,24202521133),(1154,25009397293),(1156,17273598055469),(1157,4602339919853854253),(1159,31320001069),(1160,26488162861),(1162,30644965933),(1164,32137910317),(1166,33885639213),(1169,31468132397),(1170,44899885),(1174,43330093),(1176,33884328493),(1178,4511425704493667885),(1180,4547665746532578349),(1181,4403268665779235474),(1183,32139221037),(1184,66178605),(1187,4477020377225788),(1189,6627467440758316),(1190,3699579161884562476),(1196,3429362496215480365),(1197,58743833),(1199,58798126),(1202,20080191621641),(1204,26883441224),(1205,1163938506494813476048034),(1206,10492576661261834),(1207,14110351498379),(1208,4223406572419237014),(1210,3645991504541162520),(1241,66437845),(1244,34291952287),(1264,58801192),(1267,62771918),(1268,9021511193108497),(1377,15970754441873),(1387,59095248),(1390,9059318469594262),(1391,6020791612624900655),(1408,8989291306385038),(1410,122591),(1413,30118326348),(1414,34426682548),(1420,90669),(1422,27688754712),(1424,15413585156632),(1434,66709231),(1436,6021285295763002382),(1442,8952251351883360),(1451,30253619865),(1453,12389946041481),(1466,28501420679),(1469,15421658443860),(1476,8918855859934362),(1477,15349722469421),(1487,34423820487),(1491,15420853108751),(1497,4185966812435077645),(1502,3537448887273938989),(1503,4185967233624727597),(1534,2365369207839256508457),(1539,34291178686),(1548,8742555905583),(1549,13449172703538735),(1552,33743280836),(1556,2143215219699798538288),(1562,4295322534408691854),(1564,17626477736140),(1565,62758051),(1588,34274623118),(1589,34016178384),(1613,14252498304657),(1616,16383072353937),(1621,5444222416819344398),(1624,14386168935574),(1625,16454879893135),(1628,28361698446),(1667,4294759441364491396),(1707,8599298715445768),(1738,17555459489422),(1787,17626460667534),(1794,4186670233060135433),(1884,4367909545969255025),(1914,6697905037320841),(1915,2365785827644601825318),(2056,15489718104721),(2063,4547454502325033114),(2080,8670640303853206),(2081,11765957433004558),(2124,14250072158865),(2152,33871718461),(2194,7931355086007438),(2212,17626199062175),(2250,1182883747260702948399),(2256,923708835994542283268),(2259,4439967002313991318),(2278,13836948417669),(2300,605636479793886536424974),(2305,2365368783149788848169),(2329,41476193),(2336,37806641),(2353,2310320025827830297),(2356,17474104122896),(2363,41496720),(2369,8811378329089195),(2392,48852031),(2399,66679871),(2422,46473261),(2449,2365369205355131981349),(2459,923798907987089693188),(2469,46484105),(2505,30644963373)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a429701c8fee1b8831a1ec42571b1933d052daba1d69d4d051c9be26e40c38c5a2f624f407301c844e095814a03081460a5425b01a82590a5c14a01c8685060d10a67840c305280720608ada03087368598dfa0a583968e78b7e0b28ba60a986ad030c39683d82560e581828a4807208080c21be87c62f385820d985164e34183030856e01c80c20aa814a0a782561ac8366185949250d81821479c550aac2aa1acc14a01c86861be839601c9386030a0f695f938e241909684186b208042ab0aa80c209948533d88f5655d47eb27a89e24cc4797799985279b47772fe8c16348473f50a942e50f928e510465338b86511cccc561caccee292472317085ba10f83ae014418301c818201c80c247d850e01c825605280c21be8146080856e95f87e2425a1061acc5821ac83661fa93991acd4fa8d494911abc072095814a0a78a1a2b6a46237e8e7602388890e5c072113414f945903101cc0723bb814e01cc73e01c414f81982561c8872a1cc814e1ac82d358c82d1053c2aa1c8872a1ab83961cc825619f814a5869d2e85f814e2eb940d1abc7321c8872a1e582560aa86ae19096321dd47330308fe21c8825619f8af605280360308732464a876389a30a1ab8e761ce9d711ccc2aa1ca83960958202537a8768c2a8c258ca3f652547231cc8071190c85250e41930649a927cf88667d141930649a8e21a9f41064c8621c8418f063800a06444c313097665df4613190846a35f848278445974ac859618447cf2e787cd239c45a35a9cc122ee54e81882211d6c3f677447132a48a224b542573b887360958181109c366160938e4e98a664e5425703082569308e6a3b8867e05394025028b5e3d194062e3854e05393ea03094021be93e21c487561f890964299066449a13685e8bb21d689a25618425224d4fa1d2949121bcf6e55a485314b94151fae3524e347e70ba94f91f1c0c21be9492536983255a479785f8b8d1e4ce4e71c478f85fa0a11d6c14e4fc45cf07085cd099c2661d647870d99395106c28a106478343c8f410b2c2ca0af92751dfd40226d93f51d6c36655447130538e211c0d49a14b956d1b7ce7e308456715993b11b1c2664c2439b2e6839900accfa00a91868d346c30e38026012849d1a6c00a9da40cb30f8c427d640c703280c6a36a5a511cc47274a85d273e447317985ca7b843d70f599da67b85d267543d70f59a6a1799a5d0f5c5ca1769a850bbc2ee11c43bf0f583bd181c6066ce45cf93085ce82846733a5921119ac67a05d465f6e39afa0fe9b0d182dd461219b85175c68205d45cf0af8af61a0925a37c830112fc406726449b43c8f3111cc85292c44671c4817510bc42e75983f668b442f10483fa67d43d70f59db20fd9a950f5c41212643bf7499caa10199dd0dedd5272f840667c42770d9930909bc68a04a40e3038826e5e285e25f4426f17385ca5dd42639bd8b1e320847108fc60a2f9848212197c9043d43a3d8943d038d8c25f685d65e340db1c1932d035c0d63d69341035cefa839877d026e68a4fc40570158d321284057052861a17d861e12881860e98c5e9c980562cf8a1a003a0162ce837a10886f202698f60989726630978e19787e6544943204d823e03580e209b409b28684765cd97025d1972228b869653d400f003901a1a08a1a003869a8be400f026861a026861e026814a043885a0e08a222898a922a58a9a29f86c223386721b183be0f5875a00397025cd971a0e7a52690c90b25d083a6814a00e12f8cde95d91e2119842e5c397227e2868a170866a5cb400f1d683d61718a1a003805a5e0989a0e790be43186de3f98fce53d9cae09d8702004a73603694311d6d74600398b11b1c6c21b1467302686c219c86c621b467314386711b0c09a9a586c221b867319c800e5d146c39a583d6286875a53d870212583a61a5a6561b0475b2cf814a31780822ce85f69c984961bc46df1a298b25e0989a0e790b2415982e1b0c5f662143d705283d519cc86e003970228b9735026c09a020a591026c78201c8a7e2a488ce3148382288875a19ca4b629f8a9223188ce0268b3e2ce8a1a2c586de1a18e6a3bda1fa9958fca1b09dce421478329f8a9248788cd1d6e71e3338e0d1c2c54e22446df2869782623886e62c85ea52d409b2868a264f2809a1b1cb3e29f8a922318a9a92d99621b0e4ee27e91f5026ca9229fa75602688c11aec3a6119c6ba5c984665c646bb11d846a623410f1ae86721ae8a9a1a6810e96446bb1a086991adcb362c5892d1a6cb3e2ce8b362a68b16873a0a247d89f2842833e0678f2d19cc08a9d3460b1828be5165c59641044c36c884c26d7464319084666d78d7e6d846436c98d7e6c846134ac85966cc460b5c6847a5c14607799848673846030589f3917cc47a6bb423308c93b916fc5fa96c459712084666c645736f29bc635e9bc114ce2ba48c45237e4927a450450b3b39271112cd021b48449131ccee3178d19130c4666cf444b3408f826718449) (ReplayFast.packedGroup 6 0x2c247eb546951e30689323a594ce1d78eca46c91c243f90aa1fa939e23686820ff8176542a7de91d85564cc47eb54789321fa95193a5c932546951e19f87ea4e749333a589324e74e975478b0a0d493f283d94ce5208eca33ed1b6326d06ea34810d24cc9325474c1b3d38f5659d493319f868224c4b0b54794ea5468b0a4e78c1a1c198325204c1b19f94cd1facd360d893321faa662543855e5424b0b1c1836654583620d493324fca29e8b4950a4a3950d0c1c30605d48db48b84ce3268cfa05d47d34b49515189d51e54594820d793f283d94ce189810d1cfc366872939d190c3ca253446f1c1973214ba5fd0c1c6824b4410f04393c25058306510810e50d8ba60da83664c6938619f8682507941a50e983660c91ba11b905a439831a3a5a80684c817250b96721f088da5c494310c1d41604393c204394360c1a1ca30643071cf941e1d5943a14b810e0aa943650886424e187d250f8e820da931a1a0941a9f78f9a42583062c290dea0c8172069967e50b47d319093860438f6e1a090ae018473f043943619f8c19190c10e0d99435181cb7698b410f83982620438262404864251094262b986068589429181d43a26c943e3d390163698d42505410f404810e181a0224e14607404810e8b483524f6410f404a29e50e810e1f4873d043d42e50f944239f810e50e902e181942940be29e404501f2dc95ad404d0124c6867e0d89385405d43e455a1064779415404d442507875e50f931a0d893863b291c242a943a920810e50fa7de1754eef39a80613b9ca9a2878862370440f0fc8aca1038eed180cbe617b86011dbc76e1cc4cfb1c5951d1dbc5e61789c951ccdd5a33e85ea70c449f241a0329ad445f26d89c254244433b9951a5518996558438f0aa845e23c84ae3b68731012c44213540273a2838e009804a0e080361a08dfe1db849d32dd106394407301c8cb51e5c0721e542df01c82dd184c07218446bb01c86b9180c07218044c301c84c1038c07203847cb01c87c90f5c0720f5423f01c823d3fcc0725c544a701c84a510ac07210a44d701c84d53fbc0725de459701c85953f9c0724754e1701c8e15347c07234744f701c84f5245c072245451301c85113f8c0724a640a701c80a51bac0721ba4f9301c8f913f3c0724a5404701c80452f0c0722f0416301c8161055c07205540b301c80b1136c072136418b01c8189082c0720824fcb01ca49d3eac07277b428701c82853e9c0725fe4cc701c8cc514dc07214d4f9f01c901d0dfc0720df4f9701ca8453e2c072a154f8301ca8513ddc0727074f6b01c92153d9c07299e4f5f01c96d13d6c0726994f4301c97f53cbc0728f04f1701ca0d93c2c0725f54f0701ca1a93bdc0726904ef301c8fed3bbc0727294ee301c97dd3b5c0726d74ec301c99013abc0727684e9f01c9d153a3c07276a4e8701c990d394c0723bd4e3701c9f0938cc0726d54e2301c9efd372c0727814dc301c9e6136fc0727c54d9b01c9bf535cc0727c84d6f01c9e6d357c0726a04d5301c9f29353c0726d84d4b01c9f35346c0726ff4d0301c9f0533fc0727b54cfb01c9d2133cc0727434cd701c9d09330c0725e44cbb01c9ed1320c0727104c7b01c9ecd31dc0726234c6f01c9891314c0727974c2301c98f9307c0727c04c0701c99192f9c07271d4bdf01c9ec92f6c07271a4bc701c98ed2e3c07264546ef01c86ed2e2c0727914b8701c9a712cdc0727c74b3301c9e692cac0727cb4b2701c9e712c3c0727474acb01c9d6d2acc0727354a9b01c9e652a5c0727674a6b01c9b59299c0726654a5701c9d11291c07269e4a4301c9d8928dc0726cb4a1f01c9a3d285c0726fe46f301c86f1280c07278449d301c9e0d26ec072778499f01c9a1d264c0726f4496701c9b65256c0727c9495701c9f31253c07276b494701c9f39250c07279d434f01c834e6258ce633a97161ae8b4d242de3211d9b85241c8e29b244af01c84ad018c07201846c31b080351dccf7a930411b3228772394811923cc0723a7488b6dd847678947c701ca64674843f301ca41679a83f2745475b3a88cfd074c45a43ca145000d08e40ca00204c8936074815a0009ed91cde4ee132a4c11c4c85a29146fb314a5bd1b8c5f60c846c709888a91acc26225246af558835e0d9848a4ec461701c894d15bc7564c844cb839934a098934e2ea80d6132852a4c5856e4cd86822da80d605d878a259460725191d915be0e64d2876a2ba80d698d933a34fa6ce47090aa1a08176920a7dd14ad34e0358baa132a4d24c8860646e90e614a933615b817219fa70d14ae0e64d380d62ea84ca4c8860646c90fe4d2852a5cc831a4cb460747784a914ae2261d0934e4d293463d5a4d21eba6ce46e9162369898256b852a4c6456f2ba8b7298da1ce98b933a821933114ad34e3d58b222dca8324cd817293493229b3827a46c932a43fa0f65cc932d11ec2624d3444f01ca40a01c860611e84826bc439773885ca79342cb2a587110aac072)) (q (ReplayFast.packedGroup 6 0x4ca932215a9d7d135c402920932215a874a35184d67a144cf1c58175132c6ae4cb84ce4d280da19084ca4c244cf47184cd1abd1c613386ae0c68ad22db8ba680f46af09893224d3840293487ae47184ce4d291de46e91621ab898240746af0358da610046431ab81761ac934e0d99342190867a1b5c6d64ca46b309893bd1abd3be1bf91c619084ce098934a4d385164c8448b2b88099105c3ca2b244034d1830f08086b2853830e5588202100879a91944030c39562100907a0d993b20d7830e12244030c395624978202100940600880ce10544031ab830f08086b23dc8b7687993b20c384011acc202098956210586b25018202008925e03390c212246b308082621ab448b12280611abc35e55846a75588202008a465190cbaa1ac45b744c810d167c59e10a457b33b8452492801e00f9a0d15bcaeea074567286800e8054507044809911bc8ca0264443638959e2d84433265a3710dbcf2633f432787380990c3dfd200842b323882778c78099090e406043420b1e194d9062c95e0d2417f1bf817505ec0de04340e73da98d101cc79a1e3402301c820a098832602682aa110802255894fe2b18b5e91387063a0a6b1008c26201c84420aa820a0c9809a008947e1c182625248b5e3a08ac69aca44d008c26201c84420aa820a0c9809a14b8022039870653c815f1cf810d039c2620aa8ac6913912e42a852e1598d4653c874a09d402314b807208280e609883263ac83ba53e88925508e82351815e1fb802223fa46d008c20a09883263ac83ba0aa852e22480e601c94fa3a09542351815e135809a20e844254b802205e81720868fa21418a5629a8cb232a843105ec0721fb820a09883263ac83ba55080e64b092520aa809a05e93ae2bd82be842810e199a07684391021f2417b134810d057d542495924e11081c20ca8d6e3408d721e789fe086821e53688fe3468d4e357817a05f805a0578fc23f18f8e3fd830e0ac857a0db86a60b98242420407308280e6098832602681a60aa807206286ae15b99424b1a56216d864211b94f9190c50e2d7a6e204345b751f949252187063ff456f098850e06286ae0aa8d3a15b8566524456f069818a3c9826234e856e3558e2614386ae0aa8ba216d8bc6159925253e864230787de26c801e54b845a64d84da2a18aae8204643277846f11b952d16dc1a64aba561062c2620628d3a018856f14382aa3ac87060ee94fe159cb5e236418b069a2e68c18b4a9c4960101cc0e60698e2608282620c98eb216d99424b1877615b818a29092be159852e9588072314418b069914a08840734af818a967856625f852e2a18aae2a4872601c45b7190820a039893295885b62c28f260c19e7d2c2c262283c2aa0c19eb116dc20a0c98eb2039893295882620aa89de1dd8a0e35a801e00f831638085b6290ceb21c182ea0ee4a0f35589de1fc493306992c11fcc4ae1c8cc5e3484643260856e03945b70c184d515bc1a608b44d73148f26250420b1e6a3aa83d879a389a3223d9837e3e28ea203982620c98f6a069819e8c38dc67f2844231f820a1c58176166810e1c887f28d19dea3e1420b1e68e268c88f8a0699fca31f837e371a30e0678f6a3d9a39e1c8810e1f282121fc40e7039826246a40e7098a0a20c980e6058c71617540e7098809a03993424ca820a4d189c2058932e1e6856e16d416309881620c993422d7809a4d1a17a44b90aa1d18277486810d082c26209d9341039c262026836a53680e61e6956227294921d5836216d93ad039c2620da94da0588e2602694fa0d887464eb8af60af956286189ca52485b603984d628240e72568c222a68f261c98d722a584fa36680e608244d7098a1860af8af63898a0e13586421f387d315a8c75135ce260988f261358d11190c8e20989492861a56a973856a01c45b70af8af638982622f18c1e2828d121f3980e2d28fdd0c9c32609895660aa826287594faa5d94da52485b64dc95523db8e8a026864237f8e520438e3a2e083ca54ba5c21fe9db9190d55205d829e39e86fe2f945b7a5d8f6e0988af60af86820aa817604386661bf86410c9c3660da832649993b64d2a1ca2bd82be1a0867e54085b62f4866605da1a21f494e10c9cbaa0aa83668c28d3a4dc809a0c9938e4ea8b564ec852e236cb6604343278c28d3a4dc8f6e8758baa026868205d810e1c2806241e83269db8b651cfcd4626585262d991562be90de56f43071c2810d026c3064cc809a548836a09895150c1c09a548826254583060d7873e4fc43070c1951e53a87060269522098951648b83660d7939e4fc86820af867e2bd810e199817652094ce16d83ca1f4c57604a8a410c1c09a54882620aa95163db83064fca1d6a5d948253383664e78682426810e0f28fa90c1c09a54882629a2409b0c1809a8399515026c366546809a53a939e1a0909a19f94ce1b5c6d6043409b0c1a0e602687d254682aa83d831aa0c94ce52087eb05c862709e810d0c1c7ea54583061fa8626) (ReplayFast.packedGroup 6 0x3b788f1079c0ce2608b760aa8b822c68ede079830e42882b68c7a44648c927e0848c5a23241e701c82d292481e607f9ad50adc09a11789b254b40cf0ad8b763b7836e033844611dcc5e48a44470aa88f2087a5d90dbcede2dd82aa2df8b828be8c5a23c95ee0b440cf033813e1218eea3b78b760aa8b822c8836e23c82d267c9d3633ba4924919d52219809a8e9833e3af84d639d436f033813e11d8eea3b78b760aa8b823ac84460dba4322619e4288c921e216925a1718de270f444790c88890dbcede2dd82aa2e0836e10ce4320a1436f31780ce04f84763ba8ede0ad8b760aa8b7e2e08b2257b8fe678e8866026a3a634ca5da496a72608688268e6833e5bd42b72dd82aa2e08ede256860a90c8909033cb760aa80ce01c853e0ad8ede6d242b7033a5d9044db6e6669b7a2328445033cb760aa8b820c3854203381123b79b4a6e189660868d2ea019bee16085323619b91044c0ce2dd82aa47d8ede259868248040cf0c38b7e03382b630440cf0c38b760aa8b7e2e08b522c8836ea0c8172069857654a9236521952635187c210c953a0268616033811214d45770c3854215d948e4bd953d15dc30e5b6911a44890da458890e244a5ea02688de12c811248f861603385370d0813d0dbcb760aa8b7e2e08b522c6858e2ec911a436836658593aa243891202688de4ba42b72dd91f62dd82aa5b69122458911a43685422e08b520d783a2243891236b809a2378ca656193f9057c67e1ec40975268096559815e4ed836201c8352502853655d85a655b8ae60ad94e283d82d60db42b733e9fcd057c096559815e0989575057c682057949a868956e60c8a11057d49a05780720d6940a872a0f6a0195765388172169862655b415f526815e502853655d956e169867e1da94e22f482b61919fcd057c0965598aea0af815e14d836e52645370258262559436f540874a02595668b4954a858953655d87fe169a32a55b809a8fc89fa05ca249057c096559a2d25528aea8589536872a0f6834a80655d94e21d081721698e1e91e956d025c3660d7836a4ed940a01c809654d949a057a1ca84c957607e9549057d49a55b836a01c835e50283664ed8baa49995021d2815e008867e03387320448af25388176868a77655285760188536351836d057d56e0af8baa0aa95763df8d428808b11025c35e502836a01c8096552873206989de12740971c0949a55b8baa0aa80960578099025d56e2688702526836a01c835e50283664ed8baa0aa9266044a15602589f20978586556476f09882a91ccc0222c082be2f345ab278809911cc47238d8cd61768bdd0b3c08200c803e23e8c7296f85aa2d282cd120c4821219cdd180c2aa1cc876e18047af070a4c11e3caf2026478712b85f61bc459f30990ca16746eb3d986e91ddcf7605d472f3218c7e25e43a30e893f513ecd9a35c84fa2a546130d79541064c19211b45bf9c287a23cf453b3ef817513bc93613b9489142c4265854467119813d11ade922199ea5115c68a16f41df29181de36643773df806104fd63204f41df07781c629a42072ce8b2e2d2850907bc8ce02641bb00881b904fc20612b853a07b92a207b809a081813e130840e115886611a41ef081853a07b84ae31789f22619232216813e13081c20c3861228788ba0dd46a71858336a2281bf958859504fc13e8398eed04fc53a08186ba3fc81ee349923a498892627d89de339a03a0188f7e3928e66603822204f833640981bd14ec23607b446b299846a267445738c846a372420707b82064928229081c20607b872e1dd878624889f2026840e1a9853a04343c73178cee115926a007826a0f147871cb8d2690c8ede095477727d8f7a349472f0818cee07b81c20188baa27e89f6026a06e349a4323168c5623c8f5a103872e3648949081c1ee08d81ee3118cee81b89f63bb41ef01c877608181ee01c477714f8a1d1cfc26208047371f2810d103ca1e1038b3107bc1ee28d43772cc8aca26e8d6e0dd8a351c9c61e34a46d71128cc51accc5605f46af3938e6e19546437f884ad15ad2da807916514ad80e3df422308881d601c45170af84a9101c4062b244d72b88af247d440f2198dc10fcc3f21038ead132ca9a2cc885e37042df23282de02644ab84391e911ec5e62f544472198099095c4ae3d7823e083417f96384ad036c83e02640d748288e6111a76101cc402036932e05f934e12a86d61cd84aa05f934e03580da4cb8072132852a4cf930a19e81760a78a3a095847912ac0da4cb87064d2a0e601c40db4c8817e4d380da01c840214584a911ecbe63de934905fc26201c40db01c847a4c880721cda0f64ca87da1008efa7f3852a46d8c9a4c24073100a4c282880da0c680724d380d683da8324ca87ea4c840db4cb8fda10081764c4930a01c86fe4d3867e1b5407393080da01c932d036e0a20368f6e1a0817e01840db8288402920810e0af868a4d280da01880222bb8e260aa8ba21f48afea17933a135879e3c992ce))) (q (q (ReplayFast.packedGroup 6 0x89e8f462d48b22098867e54194caa3b93ee1e28809092c41653b82ea098867e092a62e89e8b22100a8ee26c95a21ea8e6a7d144171f796ad092c7d210094f2098a0e60929505097c25e0cdc67e532430306584a90baccb2100428b20d8872036425f53e836a201939a0a2825e09fc682868425f53e82ea097827e53d828a53e82aa0d793ee0af81be53b82ee8a391ee17a88090bbc78e1418301097d4fa0d9939a06f827e53d94ee0a287fe1a0825e0aa94fa2ae94a6100810e8f991164469066332a15e174863a0f2947d09fc28a489863253e84160d9835e1ef939a4fb8e12529812b2df82be5968ba63848a1a13da16637ea8ee09f812a13f83161ce8472014830e0cd82ed105d4fa0a2a1a20d986824e643d318c810e199851e105428b1f9863653e83d20da87fe10092262b782be2e98a1a0aa810e4869096429a106449880e0258b5e3b2a17a541850638983022ad828a0e385160658419203c68252986322df84f68598dfa13f812a1e98471201c36653e43d353e83d253d863253e82aa20183664e682be2bd947e199810e0f2894e3db868239680965298dd23a3480b1a094a5201d506100983251f47ff18ca5611f5c0da182473f0de8609100c4021cf87d51fbc342036809919bc0da25c41c3070866d12ec1c212e464707086451fac1c228141b307081b106dc1c206d4237070a5d901cc23601c4227089807108bc22e01c453314c8071146c51a01c410b0428071040c10201c450714180711f7c9f601c47db27780711f4c9ea01c421b0868071085c21601c421f0878071067c19e01c41a30688071069c1a601c4197065807103fc0fe01c41070418071066c19a01c42130848071074c38a074434f003834d0bbc2f60bb47c366d846d1b5cba21b543970e58a9915ec38a15e44b700384b51dcceaa23d42072c78205060c38a06045230e285211cccf66385472b3d98cbd131c4c612547030038729032cc3603243b700383b51bdc00e49846df0038a491aec00e1bd46ab0038d251a9c00e4a046730038ac1191c85a28246272168821185c85a20b409b2348099182c8c202645f32318099169c81a02645972758099161c8a20264577229809914fc80a0264537204809914cc9f2026451b2798099042c10a02645132258099135c88e02644c32218099121c81602644772038099118ccce026445f3348099111c8b2026443322f8099109c89e02643c722b8099040c102026439b2b580990e3c846026437b21080990d0caee026430f0038e0d0b6c5123f842833c18f91095c71a04f424b21486de02542470de907e10486a908ac09a7f48071080c09a27e8071031c0c60f941db8398095075ce6a3cc41bf0038b91039c9ee02640cf0248c6a8bea42a1c99019012c22a01c402302180227ed8c62859a07d008c0225d582f62944023008a436021800e2b09756a26a42a2b588a6223804a0338bbe82840cf19ea0920038d0a0c3810e2629cb60aa80e6302838648d9252033a80a3589fa610940e7262810282485fa09a800e2b08d0a0a092e2118824606587a623540cf4a489b67f49251012e89a22380860038ac290a975637e80362b58a1a003a13a1a191360128a7a0338a5a19591f5012c036003804a1a140cf0038d0a2e6a7ae3b38249012d1360e6995e29682d9008c08631aa42a8be872631c400f0038476111400f58c8256003804a01c963208085460f3848607696320088ece04f86ba3fc81be2fd82220cd87be1654023012807258c924a075400f06f81da01296320338e8a3dc838e341a4c20e08c5e43c8022003834203983c50d0c022003838231790f22e8813e3e2834282882be2bc8ab6210880630941bf04f804a01c963290c91ca49081da10c8f7258ca4323fc86ba0338c5e81ba03a33a8ece48c804a281986a121831a8b3895206f443310c963290c8ff21ae80ce317a06e80e8cea0768ece48c804a121831a1308a0661a895211744c33de81d9121c1da012877110cd63290c813e472804a4908071076c432839804a01c963203382aa0e381da394814219c443358c84320a1448344aa03a167447f787885e21a9a2511ade2a788886268b41bb232809a06e847e11a9a4911fc85e21a9a4506ec8ca06e8099083c20e12085f26cd420f38c8cf211f8dc106edea669388627a5404b1119632135804a27c89de06e8c5e48a82224a7a725012c44631796320339232012800e81ba4323a48cea3fc8b4e083922a0c682220cd86a6117e57e165420f3178dee9c9404b135a0e61118c5e58c809a806820e121804a0c3a4321a7922a146813e3fb91ca2198e6a130420f1118c5e58c89fe069845d012c2aa58c80ce012820e0a144d71118c5e58c922a08d44872a08aa609a8df2481a3b5117d22a088444758c8257033825510ce0e60aa436f1a78d464fe42d339a9dc90adc7be0ef41e732c810d033cb820798b763b780ce97682aa10c40cf0798c5e2e080ce2dd8b1a26092320c390a28c782b5079c1e62dd82aa) (ReplayFast.packedGroup 6 0xaa8246396840219f86820ae82be05d869e3dd85ba30397c60db8d4618440eb074804215d858603c810e0aa824639680f2010842615d84c2161810e07485b608680ea0528152209825230f816503ad7f203a41670fd81662a8999d094dcb26ee9b0630f8aa1054c0420178532957405f074804215d858603c810e16d821a1f282aa091840214c84c21098a2a28685a605480ea396814a30f85e605d82520a385fa47d99fe36d84863ac8dde81a900611e805e01a999d121d9fe1f282aa09185b63df837e078a5ca1a5842d094c0f2010858615d810e07487ca10984c216d821a2868402169815203a85320aa8246396814a1798176121883284e862e90a86523df8e4e319868209491f62e5a46e00e85c103ac8326eb9af672c99e6027805a1568fc23eb80ea0b891f60f78e2e890415328a810e20c87ca0aa824632b8e5a3938c6605491f60b58686171839a0f799ca72e9ade6e7805a156809e3f08fae45c80ea37682e636c8db6705a59a72843df21f82090e6c4120fe81662a89989054ca1a92ca25e1a084f2a2f805205da13a29485fe10f8151074c0420748a1a14684c210983d62e98ba258284b205ba4e264c41d3010853207488b62fa83e60f896ea19da419074c1d20108532161857610980f2129810e0c1839a05d87b60f744a7010853208684ba0f7c3de20183e1074c042146853215d80f23189fb6129a07e00681d208683de12ec66219682ee40a44a70108586130857610980f2286810e0aa8e5a41c83d5074cc620aa801e8a584ae08886b2678863e9718cee396987a3b48eea074831a12c99762d343d707da5a50e6c57e17183220f683d617484125f24043129856601086be0e680f202184ae316892212ea50a189821a2b6a16684ea46e9658b2225f8aae40346bf0e682aa03c8c6224884a6189801a021a166043a58a0f983723968245010c92203c85661238c5a05fa166189402f010801e00b87ba14587ad15bc67e1cf456702384a5134e4e641c44a731687a90e6e0e610084a60e6a0b61f7439b13184a6143809626087f680a808602384d21f4810e32c839a36b915a43690fe8b58dce1af8c5a18944d382d84a5131c26221444a703c8922316817d0e6ccb2549948699a8d464fd84d225893a10ddd12a3bc429721687963658d8a35440f3406868222087ba22091f615b80ce025838231a80928be806622084a6130867a03c83761c184c696285f60a581e103cc56e8be8c6a02480660e685660e08e26195872606580f2054454f1e681e1129d616100810e15384a210082aa0e084a63be8f7e19e9eb202984c696285f626d82960ee44a7025840212989b60d98a9a4ee85f61c1837e07844a709a838255a8e2612990a203681a607a8c65129ca9a17d87260ee84c6129488315ba2fa2db872521fc3ca1cf83664e3456f0248c6a15b884621f456f128856d0c0c02e0c0456f1a091f6220826a0248c6a159838215b888e22581964508891225c22e088855e14c4893159826a0248c6a15b88920e083022fc489302b819e088488f3439185220c6821ee487721d8a5e220487f21f8325222c9ca32c9ea521fc87e185488702a812121fe73296fa13d02dc7da86c88e202d912921cc9ce26a954121acfc23ee9fee803a1f60ea447f00d830d11ac46e11f84691b7cc5a1b7485b1e58b3635f8d71211c48a2b48615210c342182483f05da74e03845d32cc9eba1749e5120bc1e610048273bd8b2a72285e275348233dea1e5206c8e2345892e0218615205c97225d883634e887e4338d9d204cbbe2c681a625c8aae892480f87281e1202e0f607848072fa8bfd077c1e20779a625b886962d3a59e68a47ff32488551f9c37a02647ab24880651e7ca8e2ab86091e2cc7e0dc473f52483ca53646bb0dc8c8631fa27518ed5ae3df463710d871e3368eb234846330e380ae02643cf0f38071157c0ae048451f09382f617e96b511cc70607843ff036851a17c43c3118873d0cdc60a008809909fc536014425f38f8ba20f0418b0b5879e062a889092c8e219b41e309294fa0d981e1092c24a2b984020989506839809609794f62db84722ef425f043a0e6025827e0988402214825e09895060788be251f427f100826254181e25298096214a1a2931424b0d881e314794fa078826254141e310081e246c86360258eca15794c9078d39a14794fa18d80962ba81e253ca63653b90fe09f83fd078d39a0788e1e0cd41e334f939a092863227286360258f4a39fa7d23c091ba07891620798da918cd39a14794fa18d8096092863253c89a653b80e65ab46334e6851e53e86360258f4a2ba824a16aa636036a62e53b8b162c6863225b8d3a18ea7d246e91623698552043463b4e6851e53e8aea2e68e1a3878ab60b194c918dc51e83994f918cd39a09285eb26f8401157c67e4e6451f4e6836a09244ff036851a25e44731f487de53c855e53b425f19e94c9092c24a097441721981ed04fc6ba04f424b043824a080a62e2dd8096)) (q (ReplayFast.packedGroup 6 0x1ca8ea28c881820a0824a38a84961bb424b12b8e6a16d99e23ad864e89941833a889163458d0e43ca3221ca8ba224a891e03c84ae09285b66788eb6060a2663968ea5092e52610286da395a319090c40206f868a3f380f2083852e3b9420f1c18095081c9160668d1634380ba06f809600f820612b80f238a98421bb8782078878a03c87060c184c9081c9160668d1634390f202e820608b8b7200f814234d881a93c420708b80d602a81428c8a4f235686ea04191f5066c0ba10081be00f820606684c60688285081c1a212b8c5e0ed820660341a333b81861bd86de08340bb00f840202e81a209882aa0928306090424b47d89163458d0e43c803e1e2867e16f41d73458d0e245803e12b80f2610849a1e281d303c82aa02fc30602f41a31008ba206f819a2dca94a1318a7e1128285066c2aa1138fb60a140bb100803e3c9826202e811606f80961c682560a591fe15e84ad045c586270899a55040bb06f8f263c88f1a1008ba2025811602e84ae03c8e2a39a82961c1871615d81e102ece6a02e8186245803e066919a0688c9e16da4fa08b41a3328863e08b419b288819a56e40bb02e822d066ca223008a8612e8855045cf263c689169ada276212919a0459fe21b28c49045c91689d884a466a6b606681a234584ae01c808201482ce1e885ae10a403f0c9803e11481d203c84ae0458d1634389160758ba243c824a2ce875a435804a0de850611183c62ad91f632882d6951424b0758ba2114803e074891e24a80f212b81161008d1634389161e0849a0c1824a39a8485092c6d294141d70c18249074c03e0c984520c1824a24581d23438d16461811661081d5092c2aa04582b200f84b21709ec1074d84211b85060c9811600f84020a581be02582aa47d8252170852a1e68471045c326114803e3458916045824a23880da06881a606691f61e38506159809a03c84ae14d892a31fa5263fa8fce3ca86e9045c452043811603c83c28d6411711493ce1b9831e00f891612b81be678809616d83f204085061c1871647d81e205d8ea210f879a130403f114810e128827e08485060428326092803e4ae98761b993ce074811606f809647d87066fb81e1045d87604285060848115074c2aa016811799488d647d405b1f1894d00fc27e0c982aa084824a04285060408452100850e00f81be61083c20258d0e345848e953805a389980e1d081160748c26097a552373a31a1928685097cc261678e0613985a21e892de01441d3483925248f89a213e41171c1871607881763e2859e47e92520d591cd016c03e06f809609f83260aa8212092845212888fe12c85c27558d4a7d78c421c5a33d00fc34209f83260aa8212092810a141810211484a2111847614f84d600f84b21709d566e48d4a70481be7dd8c360a38aa100fc2aa12881be3898096343848e0168ca200f91a216c8f96483405b2e881160f5403f2e88e5a01686c2981825e19e82ca00fa41e074405b3898ca22e88e5a1a186c20b2805a435859e2ada08e0cc87a109fc32609f438702687e65f1838e0f9427f09f82b2114810e0aa85a611b80f211d84a606f806241c8246025838612c9d566b084127dd43870e19c363ce85b21968a89129c5a611b853e11d845203c84a604385c22e881be123892a0258342389809a1f98aae2a4838e82087ca1c1871639685d607881761b08481170c1be3df45a7114827e0ac85a603c847639a82aa04381be018809617085d312c855b65e99763bf8559170ce2616ce70a11c45a761086b612882aa0ac810e0d085f22ab8aaa2a7a08239a8f3212c855b7559dda0fd9ac109fc326114810e0aa827e4f3846e03c822692b82461f287be99483bd0c7d3ce129427f09280da06881a606681be025827e39a87ed09fc0621c1871647da4f60788176159831e09f445358c800e02584021568452166c71a0a544531a9a35a0ed8ce209284ae0668451156c00e0258c461c0855a12b4587150800e025871a2a6457f003825602545771e18175159c78e14185f1156d1fe09544f3311870212b44c3166805112fc99a270852e58a40bf02f9ebd113c3b623c420f113820e2178f5912ec0ae40980490f0c3420f044a7042853611b448762798a235e98a910bc84e0688971109c04234d42bb7519dca0fe9f690a3c716025425341a840108ecae639aa949074c1763dd865216c405b43c8ca201641277d39e8e3629f49017c3261eb405b43c812500ec03a0784043010805a10082022e68586130857610980f2043855282d805e44c405b016810d059c742958a17e054d1ae4fa87564f840eb10b99ce12f9ccd016c042161857603c80ea44ca0b601640eb016a0b603c804210984c215d858615f805a1008552017c3d662897ca10496cd016c04216184c215d842603c853214681d216d821a01780ea95782aa04382461008e4e32b805a05482ed016c10e20c91f601682d665c8ab5016c10e1a183de171839a6729ade6e79c16016855a02782e608e4153) (ReplayFast.packedGroup 6 0x65cf8a078418ba0181e1060d922078413f3cb81e1049e1b6078412385f81e1047e14607841171a29fe1039c31a07840e31a28459037c6f207840bf1b281e102ec68a1e9403f2e898c9003c00e345803d015e0b600a403f043802a01587ba06f809602e803e165878e82d830602f867e1eb87ba0afa18a078866603587062b240d70da873d02fcf7e02f403f00a80561ee87ae0af8ba606f80ba100a0b60c18cb20358f7e62e9ebe2bd803d035c0d61008cb20c1802a82d80561ee87ae0af81aa03781be02580ba260a18a06282da0e48dae45a915e4499022271873e10740d700a805619140bf12ca91102ec1be00b405700a80e60158b722b9a1fa39a84020438cb282da6a9015c05662940b72888a260bd8682175867e16e80e1015c9da00a805602da0b6100802a15580e607998a102dc40215593ce82d98aa09884b1015c02a2e680e6276800e3438bb610085560438e6a82d8cb22459b3e46181ca02b9be2070804700781b100fe2360dc402f1b182a9003c02a08d802a00f84ae08f892633b8dd649286d600b89da003403f00f85ce00a403f00a89da098800f1008546003809612c86e61c68d6d00ac1be00f802a10087de0aa87da14c80461b984b23df81e67dd40470118ba200f802a10087de0aa85320c1810e32c80563b08b32255821e0be87c9015c02a02587161c181e2015821a634817600a87de3ef405700a87de14c87da100810e02587060788ea22608cb20c180462e8803e62884ae1ef89262469e8241180b5011c09600f802a10087de1f6853226083060438cb201180ba05d80561c181e212887be7a0879a3ef40bb1c580571288b3100fc02a1f6840232987de260853206f80964f3803e015830602dc0960aa8dae455916a437a106449a452524954299a91de3518502500956a35b81726ca83b9015d3ce3118ca610082aa260850e08784a236b810e45a912691494925508d4639a8559011c00e0aa80961508dae455916a43791269149492550871a20e8d4624e8afa2c1403f00f91fe15f403f13c802a087857d00ac03e1008046015802a10081be0258f6202d8c464538ca6011850e00f8dae455916a437912691480ba4f3848e0dc8c8a40794925508d46703850102ec7023d040b7011840200f805600a803e06f809610088fe58c810e128848e32c9d3a78a9b7a2cd806a09c81361c5870621a4057270899a4079541011c04600f8c461ae404706f809600a804609584a234580b9011c8e2011892e2c8901e00a821225c8aae0cf91f6238804624b802a084a6b64ae8d3a2d4901e0aa81be0258402143803e58c810e1238cb22d994920588f81011c03e00a840201180560438cb2238842e021812208489069ada03225c8a9220d92ba34e80d21fd901e0aa81be1438c5a24a848e368916a434887a2b19252524868243580b68688f81015d63200a4047238842e2e7802a316892a02e838203c80561a9804502ec226069901e0aa88e206f842e100803e02e810e9408f861f2824627085c23c98e5a47d92520ee910a0ef8ea605940bb08981a640781be2e7a2762a18aae2a4809604381ae1f2816247d40931de81e1020c0862118bbd00ad01e00a404731680f20618092488848204f402b011802a06f88aa00f85c20208c5a02e408300a85c201181be22a891600f844e1b9966a58280f2127896a466892a0478fea04585b6323881a47d82fe28682f22ad404700a81be22a803e40785c20118fea02f404700a901e170804606f88aa10080d605b8125011d01e020804634586b600a81be22a803e17081161ec91f606080bb09480ba89d884a0dc41830b186e680c811e3fa8e420bf85b5045c02a03586e680c81a624140d700a85c206f88aa00f80ba069a6b502ec40212c9ec212f9f6d020c04634581be00a88aa00f901e17081d23fa83060dc9ec2321a27612c404700a81be22a803e06884ae0a18e2a0d38b72170402b02e901e245802a08b8072067819602180524508312862864224a834e03c402b245803e02084ae0688d166108cee045878243c840202e802a00788e60c6804606081a604193ce6789dce0c1810e32c83de75e404712b891633b90f23cd87820688402012807e0c1810e1e28cb239688267a59ce66cf9be27ae8c3a2a8402b245803e02084ae0688d1633b811643c80ba01180d60b683163f78029011c11602084ae14880b900ad842245808212b8cee00f81a234590f20458f361e086b602e8ba239b84ba066837e0118bc216b914200a419b610891602084ae33b803e0688d1643c81163cd8e6e1ad8ba2035855e012411700f808212b81a202e879a3f3822d020c4021ad80ba00f8c5e061819a08b81a6407811606f80ba01c901e0ce80823e284022e8803e0758f2608182963998899081e1a21a08885066ce2a06180ba2458072020819a9b08561066c0aa065a39e01440bb06f809600f80ba066820601281820788fce09080f24f887061d38b86307886238841832458d1634390f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2608ca60a18eb20788eda6cc9b46179807a8cf8ffa40185ea0bc90023f4871e068874a1d3818e6b243d307f890201ba3410efdb4a73c806a07fa66d0a1cca61fd898221783c609ee35a036884107cc26213941e33c981e20d08335078c37a0369fd9062cf260f182867f6817b036825d058c0223168309048c12217885e67158eda714412373c8eda34740d7523831655740bb05884f204381e203582620f485221b181f202e880a062850a05c827902ec17a078a0b60f4809605884f20358262148876607c80ba314870604841f3058835a12e416382d80d6078817a0f4809609881f2057816e0588c5107cc0d60f486c6025810e078817a0ef83d607c880a062817213394d609e9489133c0d607883be07c818a0af83d21b1809617aa0b62ba817a1a081761c58a9a2508c7639387cd07cc17a0f480960f585ea82d810e03581f21c183b214b94890efc0d609883d21b1809617aa0b604381e205e949e0ef954e13387060ec852f2a682ea16a44cf0af82620438aea2028e9a19986821338ac911fc47e06fc1be117846232d447f0e381ed078c1e202583d383980d5078c1e220b80d607883620f493ba3ac82fa05e83d64e98ca616a80da0978423316a5960df82750f4c26203541cf1db81ce4ee438f5cf837a37f8de611f41e30f4838e035817a0d8835a4e0880a4e5a0e602586c6072915640ea1063b293ba065803a078938e1088d3a05c99550f4c5ea0d882f90e3c0d605e83620be83b2076436b2eb94e5035c36a0354147043846e02680f22a4838e702867e8ef40d71eba0b60438ba61ee82be14d8af6524849e051817a175867e39394da19980d60f49d7660486fe14b87ce06045371ee8af60aa817a043a0b662e867e96980d6761440343e8401121c486100400f0039061019c00e0194533003a5090a5c296100452f00387e914ac00e18d45272058401148c00e54e43370038335033c00e03340230038021142c00e534450300386b10dbc36e10044fb003850905fc00e05f44f3003948513ac00e1fc43a300383a1139c40200390a1132c00e1c844c7100800e1df423308c8401130c57210042c30b0840112fd68a10044bb00393f5124c49210044a71498401127c00e54b41f307c840109ec27a100449b3c48401125c00e9db44832d9840111de6e2100447313a840111ac00e48d445b0039871114c82a100444f1648401112c6ce100404f0138401111e79e100443f003975510bc00e585442b00390350ecc3b2100441f4778401102c00e8be43eb003a84d0f5dfb210043c7003a5890f0c00e2e543bf4bc84010eed8be10043b7003a4350e4dfce100437f003a46d0dddfba100435700388b50d3e352100433b85e84010ccc00e7ed432f35f84010c9c552100431f35d84010c6cd8e100431735084010c4cd3e100430b0038d210bfc00e54a42fb00393a10bcc98e10042db26c84010b3cd9610042cb35e84010acc9b610042a700395250a0cd9e100423b368840108dcda610041fb266840107ac9c210041df14b8401073cf5610041cb36b8401071c00e1aa41bf37984620c341b7003a35d06bce4e18c41932a496fa652841665a417b152810d037c0de47d415707a81560cf8b4610b415707a84a9044c16202540df141807102dc50647d405f003a029015d38e07e93b9011c1ae012402b0fa868e07b400f100800e00a804601589ca0ac901e21c4057003802a155a0b66ce80560729bdd015c02a82d800e155804601782b2015810d017c1be055800e00aa0b63438916345823a15580467aa91860a581b602584b21c1811d011c02a82d802a155810e011805708e800e2228029011c02a08d87ba0558d0e06f80563df8f1e011960a0178c920368d65017caf6055828201780f202d405708d82aa003802a03780560a940df08d82aa08e802a0379b8e365a0b66d240df07f8029011c04608d802a1ee87ae2bd904d011c23a00380460d087ee1f9a359011c02a27282360aa800e4f4804608d81be3df8286044802a15580dd044c08e3168615037c1921eb404700a89ca08d960a055800e2868b7a2078ada05e80360448dea1c4892e0378d0e46688ea23881b60119186324865505ecb7a00aa1be1ee411300a89ca003817605e9aad037c15608e800e00a984224b87c20448b4607381c607781ba0cb848e0374193055823a00381ba064848e0b2404700680450b2c00e08e82de065869211a40bb19f80b90a9c5567ac42873c98f7d08dcb7200395ad055c02a08d8156100428308e800e210415706f8096003802a0a083b612b8ec61c681550a0c1be025823a003859908ec28200a87ba00382390a0c00e5ab81be0258e6a175827f1c58061017c02a2ad82be017427304d8869097c48a18242570e381ed078d8d2078424b0dd81e1077c68a077412b1a28129090c786078423f1dc81e1081c68a97141e71a28641075c30a07841d31a282a5070c73207841b33d481e106bc68a3f341ab1a2a1a1068c68a92f419b87581e1) (ReplayFast.packedGroup 6 0x12e400f129810d002c3ea33a8ce233b8c1631180060f181c600b837239a91a200284a202e800e00c84b278f9b923529d567d7813631085e629d40331468275003c10e01083b609d85d1002c3c60fa8cee3118e6a0dc810e00181c600b817e1be80f202e870a6d29df67159ea204d839e7ffa735001c10e0f181c600b809600e800a02e870a0038032939805e128848e0148b2a7539b8a0128005014c2ea0d08051017c1c62c99b467ae87061c580060048fba3f184ea77ca00e4008bee04d8529014c70a02e81c6128848e13c80521c5817619e850a0f883ca6c280060129cb9014ce860318051012cfc27fb806a1c18716996827278d40330719b967de89467b180061c584a23f09d5a7fb806a996400f002802e00e83ea39c8ce239a845a7df85220c584f1002c3c6071802e00e800a0fa8c460dc8cee3388e6a6609b9665f9f7e790811a04d9dde4b69032800800e75686fa1289c967b183269cd400f01a83f60569ac617a84327dc400b1c281c600b803a00c800e0028f7e7de9ec677784a20fe9d59002c03a0038032014804a044805e1ee8009012c03a003803201481c67ae84a2123805e01285d5017c09647d8706065400f098803a00c80520a3817600b80962b9867a02e8706019926e003955e01787d2080954e0ba80f9017c07e0b682f201787d6553407f3a69dc5017c40a316843e108837e12c8385003cae62e681c600e8a1aa4098ae2db8292010800e2ee823e465805e06b40672da8e7e3ae918e8418eca1079479014c1c62c98b2a3a384a20fe8b0d012c8260bd814900cc3c600e80322e68ae61c3801a62c80c5006c1c612883e20f980c619e801a20f40330f083c600b803a0128af619f868217583ee006803296485ba3c28f1620f8791012c3c6071803a01284a20f883e619e864e4608775012c02e00e9ec62c998b662c91f63df8e4e39b9c7206c867a06a4047109862100ec02e00e861e19e8e5a397826a3988046012810e9698245012c04600e861e19e8e5a3978e620438e0a06d868209a850202e821e2f2a5a610b83de19782ba2409db9011c03a187867a3968e5e6018046043996a60183fa9519849011d96a5be8412043403b011928600e4047014804a396817611980960118042462827d011c0460254053396802e012805223e8e5e398810e05d80961c58c060f68059014c8fa6018b8e5ec85e205d404b00b8e5e3968e620cc80520128a26286a7fa06440532e98b9a28c996e6538a9e10596fd012ce623968e4618a802e397810e0f6804a9088245012c10e091805a0bd851e06a8686075a3ee47d4047293827d00ecc560c2401704c8259004c306002c1c6061848e0638ca60029ce20109cde00499d2219851a08885b6923863e045807e73a4013071848e00281860639ce20109cde30c882e0719ae60109cde01b82166e981320568fc242e810a141820220082aa47d8a2a73ca10e0a680527068a2e73b400b071848e063838a0029b3a0049992085810e0ba83fa04285060809afe47da43a2354013071848e002818e6ce80426cd8cee21992ca1048202146900a9da82aa3ec80a202780f66bf9aca0b8a48e050863e0389b4200e880a13e84bd002c1c60618cee123818e329806a00480162a681ba692804a02a8c5a4b28412002830a401900a3ac82864008fb27aa80ee011831e019871e0238121005c01230d8186071848e329804200580aa04b80a502acc3632989ae0968a7644c85e217285e66709a3a695824e1939605029c01204c810e0618cee071848e32984120ba913266b851a7f7905e18f407f00e84b1005c0b2287840e370869a0964013071818612380121408052005a0e6029401706181c612380121408eb20148cee058818e005812e04c81a201f807a4019002081871d01fc186071848e17185e217280aa02f9bde712807e10e40bf0859bea6e682aa0bd807e8fb82a102ac0aa0859bce0939b9902ac3960939c49005c1c6123818600480521408c36063825a29d82ea0fe85c617285060059d7676182020aa4017329868638b864e19883420e398866228ab5004cc3606181c6123818e329801204c8aa209685c60ba83fa14186860d0801617985ca760864e795401731b8c762a683f214481f5004c1c6123818e00489920858a99004c18e071848e33b8162068806a30d80166f985e611e8a763fe812e004905608187be6f580be5d69bcd005c06a0718186123838a08581427ab85e611e8a763fe800a004905600540533b68501005c0aa0059c4a01f80520939e4e36d81e616241a37a482166f6418f32989820b282ce0c6818e071848e33b81860ef81623709ea27a69b3673781fe30d806a0f38aa20ea9bda401900a0689002800871e0018eb21ef82da0629e790f3cdc21798e5a7a743bf071848e0b389820f3428706181c6123838a16d8fd632586a28c38f1e3b6864e12d41e319b84e5063c85e30c82ce0b281c612383d26d081c60b381861238c3221783d26b98a360c683be)) (q (ReplayFast.packedGroup 6 0x139801e0be80060598172142849e0aa82fe5b6911640e8492043402b0058006142801e0be82be006846a071800a02582aaa0c81822c88b3e2d18b4a00b802a445a106882852200e851604182260108af63898f6e8c1803e34487fe11f403b03f8af61a08d8100bc016001850a00782fa0af81821d1846a0028096384812a05d4007007800500ac49e0aa82fe12596da0ce8982078401f00683661274017005849e006c00a07640172ea83a1004c01e0af8301002ceb2000400719f82f9000c02e025803a07183c6001800a0008c5e06184a21328ce60048982005a5be03ca012043a65600685f61b8817631c871628784062cc401b995801a05d871632085de2e2401b995810e0bf85c61a093aa00687060ec8dc23208b8a0ba8075006c24203983524ff401702e80f20e08dd205d861a0eb85f6043870a41492a63f282ea39b8706092810209540130008c5e0df81c603c84a2061838200283c600b80960a58252939828e05d83ae17d810e39b8e4e0a5870a1c181ba12180ae092400300280060f083c6071801634e801200680429658c5a0c28cee0008e9e0a58b3600a804d000c01a316817e0068c5a0c28cee07180169658042004800a00183c682d804600085e601340037339af600081366eb821281899e615a9cb1013e0b60438d3a30f804e6c880526b4897613b4053084a06266783f66c1404f2a88a7604d84c2084a06203a4047071801a82d8c5a0c28cee0108012002800674e9e2a6de8046012cc3e014402b3bd85da0168cb9006c01a043802a004801634e800a001802e01283067af8b327398f7e39385e60478539012c01200280060f080960128ef61c584560198e9d012c01a043800a0f1817608383f202c867a1a3401b02e801200280060718096123801a0128706013401b14380ba004800a00183c20f1802e025803a01a828e006404f071848e0438006002801201780ba00583c600b804e05d405f30f8c3a74c404f0139d326dc8052788404f0179af6733813601b814e013405f09a807a3fea00e01383a678e9b2239b8aa219ea5a66f1821203a404f337936a04e843604d9ad28189b05012cdbe3a789d20278ed500ac01200280060f1802e025803a2e698ae1c2802a1c585c63bd8b3290880a100ac00a00580ba00a898217582622b9804a09780da12c404b26082da07e82fa01282a500ac01600480ba00e98ae1c2802e00a82021f4804e175826208c404f072916a434805e013953d017c1ca45a90d24568cca2af84020a987fa63882e621d402b02e80120028006071809600e9ea6123807d004c05e05d826a00582ca0018c2e00283c6071802e1a0867a04382ea0d08012010a596316842a108830a03184b23058cee4a482ba3e1826202e808608484d647d9fae1ab401304382ea0d083c600a80ba0ba8342071801212b808211b879e1828212040810a036963a12c83660d4826249484aa0db408312b82ea080851a087821a0e6821a58e84e24ad405f00582ca0cb800a00183c20f1802e025803a0a3805e02e8019017ca5617b85da2f6805a31e401b00685c62ac8ee2017401b02e85c617985ee176801a0168c82330805f08780a1006cf0a3c58b8a39b821e00699fe043405b147a59a1938735011c09600183c2071802e00e80420118716295404717185e617b85da2568bda31e8e6e0d58a3e183a599005c00a00181c60168042316837e0058046020805e35c40830718c5a0df804204382ea0d084220e184e610f8b6e020404735485e675240170168c5a0dfa596005800a0f1817607180421a0867a0f8810e82d97c6084843e25d804613983de770405b02e805901fc06a74e80ca01f405b00581c6043848e143800a0f1802e02580a602380aa01687161c18176038846e1e7810204280be084834a070809204f815280c863a7d340e30b681ea0ba849e08e9156841841e098852102fc46e040810a084879e11ba4a619e860a71680da07c405b071848e0f182de084a54e01684da3e082ea0628a023e78d1902ac4f20b682f20ac948a05e9491029c016043800a0f1802e025821e13480a2029867a0f840a75f182461f2837e36e82b5028c10e05d87163e987ca39b8322006408f043800a00183c6025808e05d871601a8d720ba8279023c016143802e08d916e42a81c61238006171808e0df9f5674f9e2e6df809f30e8051023c5c6071810e123850e002802e0258bfa30a807e0ba846e1e785d60848102042867a12a815247d87e209895ae1c187b204f407f78a9b7a74e805304d8a75005c00a00183c6071809612b817e30a8c5a005807e02e801201483067a940530238052043870a6cf83d27a5408f043870a6cf89027a5407f02583c6001800a12b817e30a8c5a02e801607180120c19b3e7ad9ce66598aa26f84017071807e02e80121c58ed62cc8e9e354870a6598016285407f01a80ba004406b1c58ef60b78e9e14780671768cb9017c5e674f405307a81fa12782a61758ae60be804b2048352) (ReplayFast.packedGroup 5 0x71800202e8052002851a2608042015805e918961e1d882aa0d7956a5548d8601ac10e0ba84a6455916a84190d23c38a6e01a405f2bd800202e800a14686828c28f6e38980363558d5a37d8e7619c8789015c05298f401f000800a260a30a3db8e2634e8d56356801d014c0ba0178aea0158051017c00202e8b7601e87d22088053000805209893ba07393a61da805e00c939643890ee19e936633290aa05d93aa043870a01d407b6358001014c00202e8051015c7d20024007015800501dc442001407324f800501bc49a001406b1148005019c44e001405f1118005016d642001404f2988005011c0c2001403f8bc800500ee3ea00140330dd800500bc8de00140272d68005008c2da001400b02e800a008822d002c02200e81a600980de002803a00881a601680274f880260028006329809672d82aa500804e24f8f6e448940e45883161124027011810d008c00a001809600e850e043802206993e200682aa5008b5a009848234e83168c2940d009c022069801a00e84c647d82aa07193e247e82120438b9e03685661e380124228c4e009802e00c88ee4618ab60b193ea0f282d1009cc4e31f8025008c006043850e08980d2008801a0aa805e2d691f60d991ce055810a0ba84822b18d3a05a803d017c0060088226034810e00e82aa4eb9402494815604282da0ba8ace00f8aae0b5897a25ca5460f78b4623b9dbe772a07a0d1403f00182da0cf8b4614940230028226025803a04180fe18182aa00894024948515008c00a00185060b6809600880d2043850e2d6848224f8ac634e911e918a30a25ea2160a280d500ec0060ca810e00e82da0ba803e002809672d82aa7da8f6e47d816e0579f4500fc03a0178c4600f405f001800a025803a72d82aa0b6810e0ca908a0d791f619f873e0b4403b002835a00e80960ca80da01783420cd845e118806608483fe00980322c68b4239a8e5e39440270028096033a03213d8f6e0098d560d591f637d86021754067002809603683420cd84fe19b8cf62c68f6e00981bd017c00a0d6805b02580532dd8229013c0060b68a0d00ec35a0ca804e0aa830600e800604382da0118e6a7ac404f0029cb6025403b002809600e8071011c0060b6870a0ba9ea500fc72e0dc403b02d848a635402f2a4a2b500ac08a964401f37d8e763298281005c0062d688de0ee4013026804207b400702e8016002809611a801e0be801200a819e001841a8594007005802a13c81a60a9801a))) (q (q (ReplayFast.packedGroup 4 0x4e3800a014938202e81ce00693ae01c9116437800e4ee80324e981a6841834e0e481264e5400f000800a073801a4eb80724489162016a30a4e38d3a003400b014801a00082aa0058022500801201c912245891fa2bd800a007a30a4fe8d3a011400b00081c60aa80160089402004807244590de131940e00c93fa002804291893fe4f8816e0c58069004c016008940200984c60aa80ba1e3850601593fa00b80125038312910804e3c382c219f8369004c00207180ba01593fa8c284f634e93fe4f896da077911611c90de00f8ca620d8011008c2aa02e82be060880e20281a612c86e613980220af80ba0bb85062e986820439fde00d821a00a84dd00dc1c602e85061e39f6e6aa8e6a051402313986e612c82aa14c9f6e39a810e0ba9f61005c01601780360188532550800200882aa1a0810e05d870a0ba86fe019886e256406300080ba0af800a069a8320d28b3e2bd81d219f8d128c2a27d017c01650080370aa8026043870a11d40171a0800202e81761bf80620158f6e00d80165004037071800200d85061e382be19f8e6a0bb826e004873a0de830d005d40e00593f9015c51a0024053014961e015805298e810e1d8832a0d7974e550856e01b4057) (ReplayFast.packedGroup 3 0x1c28d86a1f91c242a87e21bf8669000c0060d880023db8012a5d800e00080060aa810e0c18e3a0079d85003c1c600080063db800e004a97637f85c60aa84a2123810e38e8016007c3661cf40170719d6a6c39dde0129cbd004c00a47d400f000800a00184f60a781763db82aa00382662f9400f000800a05da14e1bf854e47d400b0b88007000800a01480ba4e0801a4eb800e01593a6001a9760029396000800a073801a4eb80ba00380564e9963a013938e077800601680524e083420668f6e13d8e2616393aa00e84724458ca641990de39d803e37f8a727e38175003c00a)) (q (ReplayFast.packedGroup 1 0x1a00280060d9800e00082aa160820a36182ae387875e5248f0e46d906e45d810d003c0060d9801220280020aa956a0438752) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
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
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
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
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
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
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2641:=zu 51 0 [49,55,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  intro h14 h16 h32 h70 h78 h84 h87 h92 h96 h118 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34483 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z996,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78),Z996,Z996⟩,⟨Z1755,(zp false [17,57] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z174,(zb 41 4 (by decide)),Z174,Z174⟩,⟨Z1169,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78),Z1169,Z1169⟩,⟨Z1956,(zp false [29,51] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z369,(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84),Z369,Z369⟩,⟨Z1340,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120),Z1340,Z1340⟩,⟨(R Z2098 u120 120),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2986 124),(zp false [20,29,30] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1521 32),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3232,(zp false [29,30,39] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 22 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1077,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1077,Z1077⟩,⟨bk107.1.1.2.2.1.2,(zp false [18,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u32 Z1216 32),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,(zp false [33,39] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2796,(zp false [17,39,57] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z429,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z429,Z429⟩,⟨(R Z1383 u28 28),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2200,(zp false [3,23,30] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1572,(R (zp false [5,54] [40] 1 0 (by decide)) u70 70),Z1572,Z1572⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3263,(zp false [30,33,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1109,(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1109,Z1109⟩,⟨Z1863,(zp false [20,63] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z320,(m.conC 8 (by decide)),Z320,Z320⟩,⟨Z1276,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1276,Z1276⟩,⟨Z2049,(zp false [57,63] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2848,(zp false [18,23,57] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨Z495,(R (R (zp true [19,55] [32] 0 1 (by decide)) u84 84) u120 120),Z495,Z495⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (zp true [37,47,55] [] 0 0 (by decide)) u120 120),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [23,30,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1589,(zp false [9,23] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.1.2,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1153,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1153,Z1153⟩,⟨Z1884,(zp false [24,29] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2652 u60 60),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z353,(zb 62 5 (by decide)),Z353,Z353⟩,⟨Z1306,(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),Z1306,Z1306⟩,⟨Z2066,(zp false [3,9,23] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1498,(zp false [3,18] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨bk43.2.1.2.1.1,(zp false [3,54,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3181,(zp false [23,54,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 Z1629 32),(zp false [17,20] [40] 1 0 (by decide)),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2484 u80 80),(zp false [6,20,39] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1005,(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1770,(zp false [18,23] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,54,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z185,(m.conC 4 (by decide)),Z185,Z185⟩,⟨Z1202,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1202,Z1202⟩,⟨(R Z1967 u54 54),(zp false [29,57] [46] 0 1 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 Z2777 118),(zp false [17,29,39] [] 0 0 (by decide)),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z385,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78) u87 87),Z385,Z385⟩,⟨(R u92 Z1345 92),(zp true [21,61,62] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,18,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2991,(zp false [20,29,54] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,11,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u32 Z1530 32),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3237,(zp false [29,33,39] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 23 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk107.1.2.1.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 54 5 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1220,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78),Z1220,Z1220⟩,⟨Z2026,(zp false [39,51] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2810,(zp false [17,51,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1389 92),(zp true [25,37,41] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,(zp false [3,23,54] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [23,24,51] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [7,14,47] [] 0 0 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1576 32),(zp false [6,17] [40] 1 0 (by decide)),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2329,Z2329⟩,⟨Z3272,(zp false [30,57,63] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1126,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1126,Z1126⟩,⟨Z1869,(zp false [23,29] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.1.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z325,(zb 61 1 (by decide)),Z325,Z325⟩,⟨Z1283,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u87 87) u120 120),Z1283,Z1283⟩,⟨Z2053,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨Z2858,(zp false [18,24,63] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z505,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z505,Z505⟩,⟨Z1468,(R (zp true [38,55,61] [] 0 0 (by decide)) u120 120),Z1468,Z1468⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [23,33,39] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z883,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨Z1610,(zp false [9,29] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 35 4 (by decide)),Z141,Z141⟩,⟨Z1157,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1157,Z1157⟩,⟨Z1888,(zp false [24,39] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u124 Z2668 124),(zp false [17,20,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z357,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z357,Z357⟩,⟨Z1314,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1314,Z1314⟩,⟨Z2072,(zp false [3,17,23] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2965,(zp false [18,51,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [37,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1506,(zp false [3,23] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u118 Z3189 118),(zp false [24,29,51] [] 0 0 (by decide)),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z958,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u87 87) u120 120),Z958,Z958⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp false [17,24] [40] 1 0 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk49.1.1.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 19 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1042,(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1778,(zp false [18,29] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.1.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 47 3 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1207,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1207,Z1207⟩,⟨(R u118 Z1981 118),(zp false [30,33] [46] 0 1 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R (R u118 Z2781 118) u120 120),(zp false [17,29,63] [] 0 0 (by decide)),(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u92 Z1349 92),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u87 87) u120 120),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,20,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [20,33,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1550,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1550,Z1550⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3244,(zp false [29,39,54] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 24 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1096,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),Z1096,Z1096⟩,⟨Z1850,(zp false [20,30] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z270,(zb 55 3 (by decide)),Z270,Z270⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2035,(zp false [51,54] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [18,20,29] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z469,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78) u120 120),Z469,Z469⟩,⟨(R u92 Z1394 92),(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [23,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1580 32),(zp false [6,29] [46] 0 1 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u32 Z3279 32),(zp false [39,51,54] [] 0 0 (by decide)),(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 31 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u118 Z1134 118),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1875,(zp false [23,51] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2626,(zp false [17,18,24] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z333,(zb 61 4 (by decide)),Z333,Z333⟩,⟨Z1290,(zp true [14,26,62] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2057,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z2057,Z2057⟩,⟨(R Z2862 u54 54),(zp false [18,29,51] [] 0 0 (by decide)),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z509,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),Z509,Z509⟩,⟨Z1477,(R (zp true [47,55,61] [] 0 0 (by decide)) u120 120),Z1477,Z1477⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [23,33,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z906,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z906,Z906⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [9,39] [40] 1 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 38 1 (by decide)),Z161,Z161⟩,⟨Z1161,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨bk109.1.1.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [17,23,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,37] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1324,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u84 84) u120 120),Z1324,Z1324⟩,⟨Z2080,(zp false [3,17,39] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R Z2972 u60 60),(zp false [20,23,29] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z565,(zp true [41,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1513,(zp false [3,39] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u118 Z3199 118),(zp false [24,30,57] [] 0 0 (by decide)),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u32 (R Z1647 u28 28) 32),(zp false [17,30] [40] 1 0 (by decide)),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,23,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1065,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1065,Z1065⟩,⟨Z1782,(zp false [18,33] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1211,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1211,Z1211⟩,⟨Z1996,(zp false [30,54] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u118 Z2785 118),(zp false [17,33,51] [] 0 0 (by decide)),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1360,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨Z2176,(zp false [3,20,54] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.1.1,(zp false [20,39,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z762,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z762,Z762⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3258,(zp false [29,51,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1101,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),Z1101,Z1101⟩,⟨Z1859,(zp false [20,51] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 57 2 (by decide)),Z300,Z300⟩,⟨Z1254,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2044,(zp false [54,57] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R Z2839 u87 87),(zp false [18,23,30] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1412,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),Z1412,Z1412⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [23,29,57] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,47,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1584,(zp false [6,63] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3293,(zp false [39,57,63] [] 0 0 (by decide)),Z3293,Z3293⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1149,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1149,Z1149⟩,⟨Z1879,(zp false [23,57] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2647,(zp false [17,18,51] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R Z349 u87 87),(zb 62 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1301,(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),Z1301,Z1301⟩,⟨Z2061,(zp false [3,6,29] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2893,(zp false [18,30,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1494,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1494,Z1494⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3158,(zp false [23,39,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z927,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z927,Z927⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [9,63] [40] 1 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2456,(zp false [6,18,29] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 39 5 (by decide)),Z165,Z165⟩,⟨Z1165,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨bk109.1.1.2.2.2.1,(zp false [29,30] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z365,(zp true [11,61] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u92 Z1334 92),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u84 84) u120 120),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2088,(zp false [3,17,63] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2978,(zp false [20,23,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u92 Z599 92),(zp true [47,61] [32] 0 1 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1517,(zp false [3,54] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u118 Z3204 118),(zp false [24,51,63] [] 0 0 (by decide)),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z990,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z999,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z999,Z999⟩,⟨Z1756,(zp false [17,63] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z178,(zb 42 2 (by decide)),Z178,Z178⟩,⟨Z1172,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78),Z1172,Z1172⟩,⟨Z1961,(zp false [29,54] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨(R u118 Z2768 118),(zp false [17,24,63] [] 0 0 (by decide)),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1342,(R (zp true [21,22,25] [] 0 0 (by decide)) u87 87),Z1342,Z1342⟩,⟨(R Z2099 u120 120),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z2987 124),(zp false [20,29,33] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z618,(zp true [61,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u32 Z1523 32),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3234,(zp false [29,30,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1078,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1078,Z1078⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [9,23,30] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 51 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1217,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1217,Z1217⟩,⟨Z2021,(zp false [33,51] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2797,(zp false [17,39,63] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1385 u28 28),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u87 87) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(zp false [3,23,33] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [23,24,29] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1573 32),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3264,(zp false [30,39,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1112,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1112,Z1112⟩,⟨Z1864,(zp false [23,24] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,39,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z321,(m.conC 0 (by decide)),Z321,Z321⟩,⟨Z1278,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1278,Z1278⟩,⟨Z2050,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z2849,(zp false [18,23,63] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z499,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z499,Z499⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (zp true [37,55,62] [] 0 0 (by decide)) u120 120),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,29,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,30,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1590,(zp false [9,23] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨(R Z2381 u78 78),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1154,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1154,Z1154⟩,⟨Z1885,(zp false [24,29] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R Z2653 u60 60),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z354,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),Z354,Z354⟩,⟨Z1307,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u87 87),Z1307,Z1307⟩,⟨Z2067,(zp false [3,9,39] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,39,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,61] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1499,(zp false [3,18] [46] 0 1 (by decide)),Z1499,Z1499⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3182 u54 54),(zp false [23,57,63] [] 0 0 (by decide)),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z934,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z934,Z934⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp false [17,20] [46] 0 1 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R Z2485 u80 80),(zp false [6,20,51] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R (R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u87 87),Z1008,Z1008⟩,⟨Z1771,(zp false [18,23] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 47 0 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u32 Z1203 32),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1969 u54 54),(zp false [29,63] [40] 1 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2778 118),(zp false [17,29,51] [] 0 0 (by decide)),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z386,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),Z386,Z386⟩,⟨(R u92 Z1346 92),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,18,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2997,(zp false [20,29,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1532 32),(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3239,(zp false [29,33,51] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,(zb 24 0 (by decide)),Z35,Z35⟩,⟨Z1093,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u78 78),Z1093,Z1093⟩,⟨Z1833,(zp false [20,24] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [9,23,63] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z257,(zb 55 0 (by decide)),Z257,Z257⟩,⟨(R u32 Z1221 32),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,(zp false [39,54] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2827,(zp false [17,54,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1390 92),(R (zp true [25,47,55] [] 0 0 (by decide)) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,(zp false [3,23,57] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u124 Z3089 124),(zp false [23,24,57] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u84 84) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 Z1577 32),(zp false [6,20] [40] 1 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u32 Z3273 32),(zp false [33,39,54] [] 0 0 (by decide)),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 31 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u118 Z1128 118),(R (R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78) u87 87) u120 120),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1870,(zp false [23,30] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z328,(m.conC 7 (by decide)),Z328,Z328⟩,⟨Z1284,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1284,Z1284⟩,⟨Z2054,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨Z2859,(zp false [18,29,30] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [22,55] [16] 1 0 (by decide)) u87 87) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1471,(R (zp true [38,55,62] [] 0 0 (by decide)) u120 120),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [23,33,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z894,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z894,Z894⟩,⟨Z1611,(zp false [9,30] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 37 0 (by decide)),Z151,Z151⟩,⟨Z1158,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1158,Z1158⟩,⟨Z1889,(zp false [24,51] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [17,23,29] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1315,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87) u120 120),Z1315,Z1315⟩,⟨Z2076,(zp false [3,17,24] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R Z2968 u60 60),(zp false [18,51,63] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1507,(zp false [3,29] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u118 Z3193 118),(zp false [24,29,54] [] 0 0 (by decide)),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z959,(zp true [11,35,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u32 Z1640 32),(zp false [17,24] [46] 0 1 (by decide)),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1044,(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1044,Z1044⟩,⟨Z1779,(zp false [18,29] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(zp false [9,17,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),(zb 47 4 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1208,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1208,Z1208⟩,⟨(R u118 Z1983 118),(zp false [30,39] [40] 1 0 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R (R u118 Z2782 118) u120 120),(zp false [17,30,51] [] 0 0 (by decide)),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1352,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1352,Z1352⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,20,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [20,33,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1552,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1552,Z1552⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3246,(zp false [29,39,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1097,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u78 78),Z1097,Z1097⟩,⟨Z1853,(zp false [20,30] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z271 u14 14),(m.conC 9 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2038,(zp false [51,57] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [18,20,51] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z475,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),Z475,Z475⟩,⟨(R u92 Z1395 92),(zp true [35,37,38] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 Z3095 124),(zp false [23,29,39] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u87 87) u120 120),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1581 32),(zp false [6,30] [40] 1 0 (by decide)),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u32 Z3280 32),(zp false [39,51,57] [] 0 0 (by decide)),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 31 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u118 Z1136 118),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1876,(zp false [23,51] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2628,(zp false [17,18,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z335,(zb 61 5 (by decide)),Z335,Z335⟩,⟨Z1293,(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),Z1293,Z1293⟩,⟨Z2058,(zp false [3,6,17] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R Z2864 u54 54),(zp false [18,29,54] [] 0 0 (by decide)),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1489,(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),Z1489,Z1489⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z907,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z907,Z907⟩,⟨(R (R Z1620 u87 87) u96 96),(zp false [9,51] [40] 1 0 (by decide)),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 38 3 (by decide)),Z162,Z162⟩,⟨Z1162,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨bk109.1.1.2.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [17,23,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨(R u16 Z362 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1325,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u120 120),Z1325,Z1325⟩,⟨Z2082,(zp false [3,17,51] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u124 Z2973 124),(zp false [20,23,30] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1514,(zp false [3,39] [46] 0 1 (by decide)),Z1514,Z1514⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3200,(zp false [24,30,63] [] 0 0 (by decide)),Z3200,Z3200⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,30] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u49 Z2505 49),(zp false [6,23,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1067,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1067,Z1067⟩,⟨Z1784,(zp false [18,39] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 48 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u32 Z1212 32),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2006,(zp false [30,57] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R (R u118 Z2786 118) u120 120),(zp false [17,33,63] [] 0 0 (by decide)),(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1371,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u120 120),Z1371,Z1371⟩,⟨Z2177,(zp false [3,20,63] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,51,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z764,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z764,Z764⟩,⟨(R (R Z1568 u78 78) u96 96),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3260,(zp false [29,54,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1103,(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1103,Z1103⟩,⟨Z1860,(zp false [20,54] [40] 1 0 (by decide)),Z1860,Z1860⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,29,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z310,(zb 57 3 (by decide)),Z310,Z310⟩,⟨Z1255,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1255,Z1255⟩,⟨Z2046,(zp false [54,63] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2845,(zp false [18,23,39] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [19,22] [32] 0 0 (by decide)) u84 84) u87 87),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 Z1442 92),(R (zp true [35,55,61] [] 0 0 (by decide)) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z3099 124),(zp false [23,29,63] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,47,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1585,(zp false [9,17] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.2.1.1.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨(R u124 Z3296 124),(zp false [51,54,63] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1150,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1150,Z1150⟩,⟨Z1880,(zp false [23,57] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨(R Z2649 u60 60),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z350 u87 87),(zb 62 2 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1302,(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),Z1302,Z1302⟩,⟨Z2063,(zp false [3,6,39] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨bk49.2.2.2.1.1,(zp false [18,30,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1495,(zp false [3,9] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨(R u107 Z2241 107),(zp false [3,51,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3171,(zp false [23,51,54] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R Z930 u84 84),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1624 u87 87),(zp false [9,63] [46] 0 1 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2478,(zp false [6,18,30] [] 0 0 (by decide)),Z2478,Z2478⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 41 0 (by decide)),Z166,Z166⟩,⟨Z1166,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78),Z1166,Z1166⟩,⟨bk109.1.2.1.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z366,(zp true [11,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u92 Z1335 92),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2090,(zp false [3,18,20] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨(R u124 Z2983 124),(zp false [20,23,63] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [47,62] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1518,(zp false [3,57] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3207,(zp false [24,54,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z992,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z992,Z992⟩,⟨Z1731,(zp false [17,51] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1001,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z1001,Z1001⟩,⟨Z1768,(zp false [17,63] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.1,(zp false [6,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z180,(zb 42 4 (by decide)),Z180,Z180⟩,⟨Z1173,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z1964 u54 54),(zp false [29,54] [46] 0 1 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2769 118),(zp false [17,29,30] [] 0 0 (by decide)),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1343,(R (zp true [21,37,55] [] 0 0 (by decide)) u120 120),Z1343,Z1343⟩,⟨(R Z2100 u120 120),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z2988 124),(zp false [20,29,39] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1526,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1526,Z1526⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3235,(zp false [29,30,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 23 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1089 u87 87),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,63] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u32 Z1218 32),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,(zp false [33,63] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2807,(zp false [17,51,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u92 Z1387 92),(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(zp false [3,23,39] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 Z3083 124),(zp false [23,24,30] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1574 32),(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3266,(zp false [30,39,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 29 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1122,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1122,Z1122⟩,⟨Z1866,(zp false [23,24] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.1.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z323,(m.conC 1 (by decide)),Z323,Z323⟩,⟨Z1279,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1279,Z1279⟩,⟨Z2051,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨Z2850,(zp false [18,24,29] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z500,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),Z500,Z500⟩,⟨Z1466,(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),Z1466,Z1466⟩,⟨bk107.2.1.1.1.1,(zp false [3,29,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1591,(zp false [9,24] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1155,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78),Z1155,Z1155⟩,⟨Z1886,(zp false [24,30] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R Z2654 u60 60),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1312,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1312,Z1312⟩,⟨Z2068,(zp false [3,17,18] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2942,(zp false [18,39,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [37,47] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1503,(zp false [3,20] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3184 u54 54),(zp false [24,29,30] [] 0 0 (by decide)),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z941,(R (zp true [11,21,55] [] 0 0 (by decide)) u120 120),Z941,Z941⟩,⟨(R u32 Z1634 32),(zp false [17,23] [40] 1 0 (by decide)),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2486 u80 80),(zp false [6,20,54] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1011 u28 28),(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1772,(zp false [18,24] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z189,(zb 47 1 (by decide)),Z189,Z189⟩,⟨Z1205,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1205,Z1205⟩,⟨(R u118 Z1972 118),(zp false [29,63] [46] 0 1 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2779 118),(zp false [17,29,54] [] 0 0 (by decide)),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z389,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z389,Z389⟩,⟨(R u92 Z1347 92),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,20,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(zp false [20,30,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u32 Z1534 32),(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3241,(zp false [29,33,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1094 u87 87),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1837,(zp false [20,29] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [9,24,29] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨(R Z268 u14 14),(zb 55 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1224,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1224,Z1224⟩,⟨Z2029,(zp false [39,63] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2830,(zp false [17,57,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z455,(R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨(R u92 Z1391 92),(zp true [26,28,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2206,(zp false [3,23,63] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [23,24,63] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(zp true [7,21,38] [] 0 0 (by decide)),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1578 32),(zp false [6,23] [46] 0 1 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u32 Z3274 32),(zp false [33,51,57] [] 0 0 (by decide)),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨Z88,(zb 31 1 (by decide)),Z88,Z88⟩,⟨(R u118 Z1130 118),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78) u87 87),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1873,(zp false [23,33] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z330,(zb 61 2 (by decide)),Z330,Z330⟩,⟨Z1286,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1286,Z1286⟩,⟨Z2055,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2055,Z2055⟩,⟨Z2860,(zp false [18,29,33] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [22,55] [32] 0 1 (by decide)) u87 87) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1472,(zp true [41,47,62] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.1.2.2.1.1,(zp false [3,30,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,33,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z904,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78),Z904,Z904⟩,⟨Z1614,(zp false [9,30] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,9,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 37 1 (by decide)),Z158,Z158⟩,⟨Z1159,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z1890,(zp false [24,54] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2681,(zp false [17,23,30] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z359,(zp true [11,26] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1316,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1316,Z1316⟩,⟨Z2077,(zp false [3,17,29] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2970 u60 60),(zp false [18,54,63] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [41,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1509,(zp false [3,30] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u118 Z3195 118),(zp false [24,29,57] [] 0 0 (by decide)),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z960,(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z960,Z960⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp false [17,29] [40] 1 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk49.1.1.1.1.2.1,(zp false [6,23,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1063,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1063,Z1063⟩,⟨Z1780,(zp false [18,30] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2522,(zp false [9,17,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),(m.conC 10 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u32 Z1209 32),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1986 118),(zp false [30,51] [40] 1 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [17,30,57] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R Z402 u70 70),(R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1353,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1353,Z1353⟩,⟨Z2155,(zp false [3,20,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [20,39,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z724,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨Z1554,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z1554,Z1554⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3252,(zp false [29,51,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1098,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1098,Z1098⟩,⟨Z1856,(zp false [20,33] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.1.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 55 4 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2041,(zp false [51,63] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [18,20,63] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1397,(zp true [35,37,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [23,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1582 32),(zp false [6,30] [46] 0 1 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u32 Z3284 32),(zp false [39,51,63] [] 0 0 (by decide)),(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u118 Z1139 118),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1877,(zp false [23,54] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨Z2640,(zp false [17,18,30] [] 0 0 (by decide)),Z2640,Z2640⟩⟩,⟨⟨Z341,(zb 62 0 (by decide)),Z341,Z341⟩,⟨Z1296,(zp true [14,28,62] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2059,(zp false [3,6,18] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2865,(zp false [18,29,57] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R Z511 u78 78),(zp true [26,37] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1490,(zp true [47,61,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [23,39,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z908,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z908,Z908⟩,⟨(R Z1621 u96 96),(zp false [9,54] [40] 1 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2435,(zp false [6,17,29] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 38 4 (by decide)),Z163,Z163⟩,⟨Z1163,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨bk109.1.1.2.1.2,(zp false [24,63] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [17,23,54] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z363,(zp true [11,47] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1326,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u84 84) u120 120),Z1326,Z1326⟩,⟨Z2084,(zp false [3,17,54] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u124 Z2975 124),(zp false [20,23,33] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1515,(zp false [3,51] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u118 Z3201 118),(zp false [24,39,57] [] 0 0 (by decide)),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [6,23,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 22 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1068,(R (R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u120 120),Z1068,Z1068⟩,⟨bk43.1.1.2.1.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,18,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1214,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1214,Z1214⟩,⟨Z2017,(zp false [30,57] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2787,(zp false [17,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z406,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z406,Z406⟩,⟨(R Z1381 u28 28),(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,(zp false [3,23,24] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,51,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z767,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z767,Z767⟩,⟨(R (R Z1569 u78 78) u96 96),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3261,(zp false [29,57,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1106,(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1106,Z1106⟩,⟨Z1861,(zp false [20,54] [46] 0 1 (by decide)),Z1861,Z1861⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z316,(zb 57 4 (by decide)),Z316,Z316⟩,⟨Z1266,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1266,Z1266⟩,⟨Z2047,(zp false [54,63] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2846,(zp false [18,23,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z488,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),Z488,Z488⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp true [37,38,47] [] 0 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2225 43),(zp false [3,29,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,(zp false [23,30,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,55,61] [] 0 0 (by decide)) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1587,(zp false [9,18] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u124 Z3302 124),(zp false [51,57,63] [] 0 0 (by decide)),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1151,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78),Z1151,Z1151⟩,⟨Z1881,(zp false [23,63] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2650 u60 60),(zp false [17,18,57] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z351 u87 87),(zb 62 3 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1304,(zp true [14,47,61] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2064,(zp false [3,6,51] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,33,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1496,(zp false [3,17] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3179 u54 54),(zp false [23,51,57] [] 0 0 (by decide)),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z931 u84 84),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u32 Z1627 32),(zp false [17,18] [40] 1 0 (by decide)),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2482,(zp false [6,18,51] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 41 1 (by decide)),Z167,Z167⟩,⟨Z1167,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨Z1939,(zp false [29,39] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1336 92),(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2093,(zp false [3,18,23] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨(R u124 Z2984 124),(zp false [20,24,29] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [55,61] [16] 1 0 (by decide)) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1519,(zp false [3,63] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3211,(zp false [24,57,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z993,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z993,Z993⟩,⟨Z1742,(zp false [17,54] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1002,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z1002,Z1002⟩,⟨Z1769,(zp false [18,20] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.1.1,(zp false [6,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z182,(zb 44 0 (by decide)),Z182,Z182⟩,⟨Z1201,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1201,Z1201⟩,⟨(R Z1966 u54 54),(zp false [29,57] [40] 1 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2770 118),(zp false [17,29,33] [] 0 0 (by decide)),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z372,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78) u87 87),Z372,Z372⟩,⟨(R u92 Z1344 92),(R (zp true [21,55,62] [] 0 0 (by decide)) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2101 u120 120),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2989,(zp false [20,29,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [7,11,14] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1528,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3236,(zp false [29,30,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1090 u87 87),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u32 Z1219 32),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,(zp false [33,63] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2809,(zp false [17,51,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1388 92),(zp true [25,26,28] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,(zp false [3,23,51] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [23,24,39] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z776,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z776,Z776⟩,⟨(R u32 Z1575 32),(zp false [6,9] [40] 1 0 (by decide)),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2328 109),(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u32 Z3268 32),(zp false [30,54,63] [] 0 0 (by decide)),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 29 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u118 Z1125 118),(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78) u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1867,(zp false [23,29] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z324,(zb 61 0 (by decide)),Z324,Z324⟩,⟨Z1281,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1281,Z1281⟩,⟨Z2052,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2052,Z2052⟩,⟨Z2857,(zp false [18,24,51] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z501,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z501,Z501⟩,⟨Z1467,(zp true [38,47,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [23,30,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78) u87 87),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1592,(zp false [9,29] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 35 2 (by decide)),Z139,Z139⟩,⟨Z1156,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1156,Z1156⟩,⟨Z1887,(zp false [24,33] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u124 Z2662 124),(zp false [17,20,51] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z356,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z356,Z356⟩,⟨Z1313,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1313,Z1313⟩,⟨Z2069,(zp false [3,17,20] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2946,(zp false [18,51,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1504,(zp false [3,23] [40] 1 0 (by decide)),Z1504,Z1504⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u118 Z3186 118),(zp false [24,29,39] [] 0 0 (by decide)),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z957,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z957,Z957⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp false [17,23] [46] 0 1 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,23,24] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1012,(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1012,Z1012⟩,⟨Z1774,(zp false [18,24] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 47 2 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u32 Z1206 32),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1975 118),(zp false [30,33] [40] 1 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2780 118),(zp false [17,29,57] [] 0 0 (by decide)),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z398,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z398,Z398⟩,⟨(R u92 Z1348 92),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,20,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1544 u14 14),(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3242,(zp false [29,39,51] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1095,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),Z1095,Z1095⟩,⟨Z1849,(zp false [20,29] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [9,24,39] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨(R Z269 u14 14),(zb 55 2 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2032,(zp false [39,63] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R Z2834 u120 120),(zp false [18,20,23] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z459,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78) u120 120),Z459,Z459⟩,⟨(R u92 Z1392 92),(zp true [28,47,62] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,24,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [23,29,30] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(zp true [7,21,47] [] 0 0 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1579 32),(zp false [6,29] [40] 1 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3278,(zp false [33,54,63] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1132,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1132,Z1132⟩,⟨Z1874,(zp false [23,39] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z331,(zb 61 3 (by decide)),Z331,Z331⟩,⟨Z1287,(zp true [14,26,28] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2056,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z2056,Z2056⟩,⟨(R Z2861 u54 54),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1473,(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),Z1473,Z1473⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,30,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,33,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z905,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z905,Z905⟩,⟨Z1617,(zp false [9,33] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 38 0 (by decide)),Z160,Z160⟩,⟨Z1160,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1160,Z1160⟩,⟨bk45.1.1.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z360,(zp true [11,28] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1317,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1317,Z1317⟩,⟨Z2079,(zp false [3,17,30] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2971,(zp false [18,57,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z559,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),Z559,Z559⟩,⟨Z1510,(zp false [3,33] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u118 Z3198 118),(zp false [24,29,63] [] 0 0 (by decide)),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u32 (R u16 Z1645 16) 32),(zp false [17,29] [46] 0 1 (by decide)),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1064,(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1064,Z1064⟩,⟨Z1781,(zp false [18,30] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z194,(zb 47 5 (by decide)),Z194,Z194⟩,⟨(R u32 Z1210 32),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1991 u70 70),(zp false [30,51] [46] 0 1 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R u118 Z2784 118) u120 120),(zp false [17,30,63] [] 0 0 (by decide)),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1358,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1358,Z1358⟩,⟨Z2175,(zp false [3,20,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [20,39,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1563,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1563,Z1563⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3255,(zp false [29,51,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1100,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),Z1100,Z1100⟩,⟨Z1858,(zp false [20,39] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2575,(zp false [9,29,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z273 u14 14),(zb 55 5 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2043,(zp false [51,63] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [18,23,29] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z481 u14 14),(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1403,(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,24,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (zp true [7,47,55] [] 0 0 (by decide)) u120 120),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1583,(zp false [6,54] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u124 Z3291 124),(zp false [39,54,63] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 11 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1142 u70 70),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1878,(zp false [23,54] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨Z2641,(zp false [17,18,39] [] 0 0 (by decide)),Z2641,Z2641⟩⟩,⟨⟨(R Z347 u87 87),(m.conC 6 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1299,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1299,Z1299⟩,⟨Z2060,(zp false [3,6,23] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2866 u54 54),(zp false [18,29,63] [] 0 0 (by decide)),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1493,(R (zp true [55,61,62] [] 0 0 (by decide)) u120 120),Z1493,Z1493⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3153,(zp false [23,39,57] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨Z926,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1622 u87 87) u96 96),(zp false [9,57] [40] 1 0 (by decide)),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u16 Z2455 16),(zp false [6,17,51] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 38 5 (by decide)),Z164,Z164⟩,⟨Z1164,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.2,(zp false [29,30] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [17,23,57] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1327,Z1327⟩,⟨Z2086,(zp false [3,17,57] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u124 Z2976 124),(zp false [20,23,51] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [47,61] [16] 1 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1516,(zp false [3,51] [46] 0 1 (by decide)),Z1516,Z1516⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u118 Z3202 118),(zp false [24,39,63] [] 0 0 (by decide)),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 22 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1076,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1076,Z1076⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 51 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u32 Z1215 32),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,(zp false [30,63] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2795,(zp false [17,39,54] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1382 u28 28),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2199,(zp false [3,23,29] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,54,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3262,(zp false [30,33,39] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1107,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u87 87),Z1107,Z1107⟩,⟨Z1862,(zp false [20,57] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z319,(m.conC 2 (by decide)),Z319,Z319⟩,⟨Z1275,(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),Z1275,Z1275⟩,⟨Z2048,(zp false [57,63] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2847,(zp false [18,23,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z489,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z489,Z489⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,30,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,55,62] [] 0 0 (by decide)) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1588,(zp false [9,20] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R (R Z3314 u96 96) u120 120),(zp false [54,57,63] [] 0 0 (by decide)),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1152,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1152,Z1152⟩,⟨Z1882,(zp false [23,63] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2651,(zp false [17,18,63] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R Z352 u87 87),(zb 62 4 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1305,(R (zp true [14,55,61] [] 0 0 (by decide)) u120 120),Z1305,Z1305⟩,⟨Z2065,(zp false [3,6,63] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1497,(zp false [3,17] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3180 u54 54),(zp false [23,51,63] [] 0 0 (by decide)),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z932 u84 84),(zp true [11,14,47] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp false [17,18] [46] 0 1 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R Z2483 u80 80),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 41 2 (by decide)),Z172,Z172⟩,⟨Z1168,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1168,Z1168⟩,⟨Z1943,(zp false [29,39] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1337 92),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2096 u120 120),(zp false [3,18,24] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2985 124),(zp false [20,24,63] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u32 Z1520 32),(zp false [3,63] [46] 0 1 (by decide)),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3220,(zp false [29,30,33] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z995,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z995,Z995⟩,⟨Z1754,(zp false [17,57] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 17 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
