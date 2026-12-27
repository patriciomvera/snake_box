import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s30268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (node (lf 102816351084699) (lf 1004407182856798264) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627771322520) (lf 8560036937906308562980) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 900803497552822404) (lf 3318163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772115115) (lf 1004403881100640264) (lf 15772115115) (lf 15772115115)) (node (lf 141300197630113) (lf 8707601867903835865096) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925351) (lf 1153018273038991402) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 112159850332176) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477613) (lf 1004403881905946644) (lf 4362477613) (lf 4362477613)) (node (lf 15772262603) (lf 7231889365801174908940) (lf 15772262603) (lf 15772262603)) (lf 13429720636300764741676)) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (node (lf 1098977826827436180) (lf 950360687585460262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 747687708834709540) (lf 114912724066449) (lf 114912724066449)) (lf 2056379))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 105565599039546) (lf 99517413499013) (lf 99517413499013)) (node (lf 173726729928748) (lf 1044951124778221630) (lf 173726729928748) (lf 173726729928748)) (node (lf 1826971) (lf 8707655926492527198244) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 7315267629) (lf 116009215295500) (lf 7315267629) (lf 7315267629)) (node (lf 125908377247941) (lf 7674647250169005228040) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1153055656434892842) (lf 15638241445) (lf 15638241445))) (node (node (lf 114909770817677) (lf 7084360455804573614104) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289920815357093109778) (lf 122606956314666) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130305886871749) (lf 8707718963693170966540) (lf 130305886871749) (lf 130305886871749)) (lf 140203773452495)) (node (node (lf 88520954929301) (lf 139651802185806) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091751) (lf 950356289807319082) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 855775199403425830) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 137455329968348))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 3825524773) (lf 9371873836529263165504) (lf 3825524773) (lf 3825524773)) (node (lf 140200686117051) (lf 140753864646772) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 8560172045895129923620) (lf 1810645) (lf 1810645))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1044957718492545036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1035941177416278150) (lf 7674485122781442850828) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257831) (lf 8707691962986127622194) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 139648580960286) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322962) (lf 17181696160) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8707854109071898083468) (lf 1153018271159943182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852433461)) (node (node (lf 7969822190145161576596) (lf 102265185058846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362543159) (lf 140752455024682) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038938879508502) (lf 882802294725836848) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249067233))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 950336496316022792) (lf 7046897713) (lf 7046897713)) (node (lf 17114325151) (lf 1153002877594271752) (lf 17114325151) (lf 17114325151)) (node (lf 141302345441441) (lf 8560118003799113007142) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10671480971) (lf 123154966773776) (lf 10671480971) (lf 10671480971)) (node (lf 11476983951) (lf 1044951121556996110) (lf 11476983951) (lf 11476983951)) (node (lf 114912455598217) (lf 6272631652368769122316) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (node (lf 7852171301) (lf 1004417077119418404) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412365) (lf 1153011674492731412) (lf 53331750412365) (lf 53331750412365)) (lf 17114783975)) (node (node (lf 10551960982613777367054) (lf 7084369473998944649260) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288703129) (lf 1098994319367241776) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 1044939577892864062) (lf 1777753) (lf 1777753)) (lf 3260685)))) (node (node (node (node (lf 155655) (lf 3473695) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 102266795671606) (lf 123708011454609) (lf 123708011454609)) (node (lf 1126004372998078618) (lf 1004417078461595704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 680011) (lf 6789167521225479897124) (lf 680011) (lf 680011))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 3288703019) (lf 936823494854443016) (lf 3288703019) (lf 3288703019)) (node (lf 1153027620231053472) (lf 7674593206973476683784) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 8707691958588081111082) (lf 1876069) (lf 1876069))) (node (node (lf 88520417992845) (lf 86871619387416) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369129474381414416) (lf 1044951121959649300) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15772246155) (lf 9002776796880513089548) (lf 15772246155) (lf 15772246155)) (lf 15906676941)) (node (node (lf 10671546503) (lf 112163071557696) (lf 10671546503) (lf 10671546503)) (node (lf 31339772796967) (lf 950367284655325222) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 828752502127525924) (lf 941365585509941392) (lf 941365585509941392)) (lf 16846315707))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 125356406571173) (lf 112162668904506) (lf 125356406571173) (lf 125356406571173)) (node (lf 35738356244511) (lf 140752455188542) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 7674647265562168016932) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 950350790235832332) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878649892996) (lf 8560117987306438590472) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547845) (lf 8707691961886615994416) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 109961363914776) (lf 114910844559497) (lf 114910844559497)) (node (lf 133602945179827) (lf 122607493185586) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724033677) (lf 1153035863212032012) (lf 114912724033677) (lf 114912724033677)) (lf 1144045712696983758)) (node (node (lf 101715094462601) (lf 1835104) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 950360687853895722) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 792727003643379754) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902398014))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (node (lf 3288653833) (lf 139650862661696) (lf 3288653833) (lf 3288653833)) (node (lf 12953575583) (lf 6124949611188743929864) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 1153035864822644772) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1062946280693858444) (lf 140752454778892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9003074055346641010738) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 1004396186398179364) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 765699907515662356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443547861)) (node (node (lf 1269787) (lf 9371810767442782191646) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 1004403883784994864) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023641) (lf 1098975076840013872) (lf 2023641) (lf 2023641)) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 122606285029384) (lf 1400875) (lf 1400875)) (node (lf 4362592305) (lf 828750301493657608) (lf 4362592305) (lf 4362592305)) (node (lf 9445746397716005191840) (lf 8560226090190170095654) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13892837519) (lf 94567664025616) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 140752454795278) (lf 16040419471) (lf 16040419471)) (node (lf 128107132035209) (lf 7010501415318493364236) (lf 128107132035209) (lf 128107132035209)) (lf 16846266603)) (node (node (lf 810731505810817156) (lf 102266795671606) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 1062972118612672548) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412305) (lf 8707628896098669903892) (lf 53331750412305) (lf 53331750412305)) (lf 7852597305)) (node (node (lf 88521357582479) (lf 109962706092076) (lf 88521357582479) (lf 88521357582479)) (node (lf 105565532897432) (lf 950360688390766642) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288969) (lf 1044949473497514064) (lf 6510288969) (lf 6510288969)) (lf 3375377)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 9371810780636921724982) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362559541) (lf 1062972119954849848) (lf 4362559541) (lf 4362559541)) (node (lf 104576584825608356753915930) (lf 8707628904894762926116) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 1044951121154342920) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940561512800755716) (lf 7674611221371986198536) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693637) (lf 8707718980185845383210) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015049) (lf 102264782405656) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 1098994317488193556) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162629) (lf 7231916387398939181068) (lf 59928820162629) (lf 59928820162629)) (lf 1957999)) (node (node (lf 1253401) (lf 1638472) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1044957720237375526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 1044925284241702948) (lf 696403) (lf 696403)) (lf 16846332141))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 1071972723750453328) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 8560118002699601379364) (lf 1810525) (lf 1810525))) (node (node (lf 112709673787531) (lf 3342709) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577771) (lf 950356287794053132) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302198343) (lf 8560226073697495678984) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 8560172052492199690288) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 98966650126366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 116011631378500) (lf 102816619585683) (lf 102816619585683)) (node (lf 121509793800333) (lf 792721504877281294) (lf 121509793800333) (lf 121509793800333)) (lf 16577896691)) (node (node (lf 101715094446217) (lf 98966650126366) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 950367284923760682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 882798996190953514) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304358985967))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 7046750217) (lf 113263388508236) (lf 7046750217) (lf 7046750217)) (node (lf 105015911309471) (lf 8559919828922833928200) (lf 105015911309471) (lf 105015911309471)) (node (lf 2089183) (lf 6494019617145101828134) (lf 2089183) (lf 2089183))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040468651) (lf 950349690858405902) (lf 16040468651) (lf 16040468651)) (node (lf 99135754527523827993837576) (lf 765699906978791436) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 860233) (lf 9003074058645175894072) (lf 860233) (lf 860233))) (node (node (lf 46732801155093) (lf 123156845821996) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171315) (lf 1004400584444756004) (lf 7852171315) (lf 7852171315)) (node (lf 131405532717199) (lf 1044923084413141012) (lf 131405532717199) (lf 131405532717199)) (lf 2023543)) (node (node (lf 12550660251) (lf 8265096195010743402526) (lf 12550660251) (lf 12550660251)) (node (lf 3825639449) (lf 1004410480854859824) (lf 3825639449) (lf 3825639449)) (node (lf 1728663) (lf 1062947379332612146) (lf 1728663) (lf 1728663)) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 3457359) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380184383498) (lf 1004393985495842824) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 106115691389089) (lf 1062937482117349384) (lf 106115691389089) (lf 106115691389089)) (node (lf 942181) (lf 1153049059096592422) (lf 942181) (lf 942181))) (node (node (lf 26939175854093) (lf 9371765723749927010320) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583311) (lf 1004392886789505044) (lf 16040583311) (lf 16040583311)) (node (lf 8560262138234951729288) (lf 1153011673955860492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819)) (node (node (lf 954862087049461892) (lf 123157516910646) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573461) (lf 140751649669156) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750363153) (lf 6789203541226405904404) (lf 53331750363153) (lf 53331750363153)) (lf 13872483031964266987576)) (node (node (lf 8191210140627843104910) (lf 6863008549512073887796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341803) (lf 950367285460631602) (lf 4228341803) (lf 4228341803)) (node (lf 5973286937) (lf 1099005863165591656) (lf 5973286937) (lf 5973286937)) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 123157516910646) (lf 3557138469) (lf 3557138469)) (node (lf 1423172670513905708) (lf 1099000916973879352) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 2056413) (lf 7010555471708161441828) (lf 2056413) (lf 2056413))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 140751649439752) (lf 59926403964941) (lf 59926403964941)) (node (lf 125907840344261) (lf 7674638242969750470664) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 8707908131370195288106) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 116558433779736) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878470707) (lf 122606553661476) (lf 63225878470707) (lf 63225878470707)) (node (lf 100344827939109294114947140) (lf 9002803818478277361676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1648378493627318350)) (node (node (lf 10330573011789929414664) (lf 1671244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091763) (lf 1098994318696153126) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 140748495519780) (lf 1728659) (lf 1728659)) (lf 1153058959936815324))) (node (node (node (lf 10000375941) (lf 3195187) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 7600977398250670227520) (lf 15503515783) (lf 15503515783)) (node (lf 69823216672799) (lf 140753059340392) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 8560145024297365651492) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1004403881369075724) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 1153035862943596552) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 8707908134668730171440) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 112160789856286) (lf 1204243) (lf 1204243)) (node (lf 837769598330101906) (lf 129756533358700) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8117504253868195217548) (lf 8560036925811680657422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224480056519836713138)) (node (node (lf 119309428072601) (lf 8264961087021922041886) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515577) (lf 1062965521945559082) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 1098971778305130538) (lf 729111) (lf 729111)) (lf 9445881521099733975230))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 3825508361) (lf 8265096221399022469198) (lf 3825508361) (lf 3825508361)) (node (lf 140200551866527) (lf 6493893499862860808200) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 8560081975002093977638) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 113809185431687) (lf 98965710602256) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819243151) (lf 1004399483456716814) (lf 12819243151) (lf 12819243151)) (node (lf 128106595147973) (lf 936836692819181580) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1153049061915164752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182981059645083369476) (lf 102266661453876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639445) (lf 1004407181514620964) (lf 3825639445) (lf 3825639445)) (node (lf 8781650092566125265038) (lf 6493992585651732906004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 974903)) (node (node (lf 1302559) (lf 6862999537914772619308) (lf 1302559) (lf 1302559)) (node (lf 466969) (lf 1062965522348212272) (lf 466969) (lf 466969)) (node (lf 2023623) (lf 1062950677867495480) (lf 2023623) (lf 2023623)) (lf 3227913))) (node (node (node (lf 110510650499205) (lf 3473751) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 1004399483054063624) (lf 15772000427) (lf 15772000427)) (node (lf 141300197744801) (lf 6789140484234552836104) (lf 141300197744801) (lf 141300197744801)) (node (lf 1594336947366314084) (lf 7674638261661448142890) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 44533509398543) (lf 7527136352371890192400) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731369614) (lf 950356288330924052) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5302231115) (lf 6494019602851450667020) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610)) (node (node (lf 3691192343) (lf 109963645616186) (lf 3691192343) (lf 3691192343)) (node (lf 134702322458773) (lf 950356289538883622) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085573321) (lf 8707691946493453205524) (lf 123709085573321) (lf 123709085573321)) (lf 8523833403)) (node (node (lf 106113677910169) (lf 9371810779537410097204) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276715) (lf 1062965522482430002) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 6272640672762163413028) (lf 14564368537) (lf 14564368537)) (lf 3408153))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 7084387493895012302902) (lf 106113677861009) (lf 106113677861009)) (node (lf 138001260109995) (lf 950367285863284792) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 1153012775078117412) (lf 761931) (lf 761931))) (node (node (lf 900803498022609030) (lf 3375457) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1053944578930204810) (lf 950363984107126792) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 869299194036617376) (lf 1153011673687425032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990887) (lf 6789203553321033809962) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750796) (lf 113259361976336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288702993) (lf 950363984912433172) (lf 3288702993) (lf 3288702993)) (node (lf 13758980235) (lf 7674611223571009454092) (lf 13758980235) (lf 13758980235)) (lf 1639370194458083372)) (node (node (lf 12282175639) (lf 1523770) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296204436) (lf 1004403883113906214) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085556881) (lf 765702107344224292) (lf 123709085556881) (lf 123709085556881)) (lf 17114816755))) (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 9371810782835944980538) (lf 125906229502117) (lf 125906229502117)) (node (lf 173727132581932) (lf 1044957721847988286) (lf 173727132581932) (lf 173727132581932)) (node (lf 1728715) (lf 9002803831672416895012) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3285391) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 122606285062156) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 1153019370268934152) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 8707664940288851722288) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 6863008534118911098904) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289920815357227327506) (lf 116010289201200) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 112713566560397) (lf 8707745985290935238668) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439)) (node (node (lf 101715094462613) (lf 123159530176596) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 1004399485335765034) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 882796797167697958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140753864851676))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 2617548809) (lf 8265096213702441074752) (lf 2617548809) (lf 2617548809)) (node (lf 12953575607) (lf 140753864745076) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 8707745998485074772004) (lf 1810637) (lf 1810637))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693907620) (lf 1062965519932293132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646665) (lf 1152999579327774732) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 9002839868166017318962) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 950350791846445092) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 1153022669206519822) (lf 1695823) (lf 1695823)) (lf 13724904574675183108148)) (node (node (lf 7969822186296669536392) (lf 9371783745845017919518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 950357389721616432) (lf 3825655833) (lf 3825655833)) (node (lf 1777875) (lf 936845490254381104) (lf 1777875) (lf 1777875)) (lf 17249067201))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 7046832137) (lf 1004379691844468744) (lf 7046832137) (lf 7046832137)) (node (lf 9371810785588751548574) (lf 738678308946083848) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345375905) (lf 8707691956389057855526) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13892706443) (lf 1179664) (lf 13892706443) (lf 13892706443)) (node (lf 16040419495) (lf 1044957718626762766) (lf 16040419495) (lf 16040419495)) (node (lf 128107668906181) (lf 6493992581253686394892) (lf 128107668906181) (lf 128107668906181)) (lf 7315742763)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171285) (lf 1044951123033391140) (lf 7852171285) (lf 7852171285)) (node (lf 44535523155985) (lf 6494019607249497178132) (lf 44535523155985) (lf 44535523155985)) (lf 17114783927)) (node (node (lf 86441664369572064459407374) (lf 7084387488397454164012) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565532897460) (lf 1099000916437008432) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 1062953976402378814) (lf 6510288981) (lf 6510288981)) (lf 3293453)))) (node (node (node (node (lf 155659) (lf 3490079) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 9371783759039157452854) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1126004372998013082) (lf 1044951124375568440) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007699) (lf 7010528450110397169700) (lf 1007699) (lf 1007699))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131661) (lf 950373879711924232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1153027619828400288) (lf 8560036922513145774088) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047258181) (lf 9002839863767970807850) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015053) (lf 94568200896536) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460909) (lf 1044957719029415956) (lf 12953460909) (lf 12953460909)) (node (lf 1053955576194228362) (lf 1153014972490792972) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 15906676909)) (node (node (lf 12282224791) (lf 113262583201856) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930791) (lf 1004410480183771174) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322190992) (lf 855774099891798052) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846250171))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642884) (lf 113262180548666) (lf 125355869642884) (lf 125355869642884)) (node (lf 69823350956091) (lf 1044951125180874820) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 9002812838871671652388) (lf 1663131) (lf 1663131))) (node (node (lf 9887797121270128132100) (lf 3228021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7315234829) (lf 1004393985764278284) (lf 7315234829) (lf 7315234829)) (node (lf 1026937276696404100) (lf 1153022668803866632) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547813) (lf 8560145030894435418160) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844690577) (lf 8265096191712208519192) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816485367955) (lf 116010826072120) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510062301325) (lf 1153049057351761932) (lf 121510062301325) (lf 121510062301325)) (lf 1990771)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 1004403883382341674) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 801734202898137130) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544365527102))) (node (node (node (lf 2617368583) (lf 3244349) (lf 2617368583) (lf 2617368583)) (node (lf 7046832167) (lf 112163608428616) (lf 7046832167) (lf 7046832167)) (node (lf 17114341567) (lf 6272523563778688778248) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 8707908128071660404772) (lf 778271) (lf 778271))) (node (node (lf 43432789811215) (lf 3408255) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669927) (lf 950340894765252622) (lf 11879669927) (lf 11879669927)) (node (lf 57729796874249) (lf 8707529812508821061644) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 8560226100085774745656) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 950356289404665892) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465358) (lf 792721505279934484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443547829)) (node (node (lf 3959676955) (lf 109961766567966) (lf 3959676955) (lf 3959676955)) (node (lf 4362543157) (lf 950363986791481392) (lf 4362543157) (lf 4362543157)) (node (lf 1777815) (lf 828760198708920370) (lf 1777815) (lf 1777815)) (lf 3187075))) (node (node (node (lf 4899086345) (lf 3457353) (lf 4899086345) (lf 4899086345)) (node (lf 1342104577746755594) (lf 950349690455752712) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 4362543153) (lf 855771899257929736) (lf 4362543153) (lf 4362543153)) (node (lf 9445746397716005126304) (lf 1153035864956862502) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7600770206283894702214) (lf 7527082309176361648144) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161231) (lf 116009215361044) (lf 12819161231) (lf 12819161231)) (node (lf 8560262142083443769540) (lf 7674584201973245181964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091)) (node (node (lf 954846693886673028) (lf 109963377180726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025331) (lf 1071972720797663268) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 9002776801278559600660) (lf 53331750395977) (lf 53331750395977)) (lf 1693418338862825560)) (node (node (lf 105014166282383) (lf 7822338316140471222316) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565532881048) (lf 1004403883919212594) (lf 105565532881048) (lf 105565532881048)) (node (lf 794713) (lf 1062963872007028816) (lf 794713) (lf 794713)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 8265060179407863906358) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362559533) (lf 1071972722139840568) (lf 4362559533) (lf 4362559533)) (node (lf 1827037) (lf 1153014974101405732) (lf 1827037) (lf 1827037))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 1044957718224109576) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940565910847266820) (lf 1153014972222357512) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693605) (lf 1153025969620500522) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 105563317338136) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944592) (lf 140751649538068) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388872717) (lf 7674638245168773726220) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324303)) (node (node (lf 31337759301641) (lf 139651399532616) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 1062965521677123622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1062939682751217700) (lf 942163) (lf 942163)) (lf 17248985325))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 1324114369164140550) (lf 123157785346106) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 34638576148511) (lf 140752455336016) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 8707691955289546227748) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552835723) (lf 3252619) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 1004399483322499084) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736546106405347334) (lf 8707800026287440527368) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449944167) (lf 8707746005082144538672) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252850316) (lf 100066161770526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 127554087092307) (lf 133603213631667) (lf 133603213631667)) (node (lf 130305886822541) (lf 140748226936846) (lf 130305886822541) (lf 130305886822541)) (lf 16443662515)) (node (node (lf 119309428007061) (lf 6863008537417445982238) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 950373881993625642) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 936842191719497770) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358953199))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (node (lf 3825606693) (lf 8265096220299510841420) (lf 3825606693) (lf 3825606693)) (node (lf 140200551866551) (lf 8707493781512778776584) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826975) (lf 7010528451209908797478) (lf 1826975) (lf 1826975))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 12819243175) (lf 1004392886386851854) (lf 12819243175) (lf 12819243175)) (node (lf 99135754527527676485877768) (lf 792721504743063564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541542600) (lf 1153029269497610302) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182836929063844724740) (lf 1409068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 950360687451242532) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 1062937482922655764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974963)) (node (node (lf 12550627475) (lf 123155906297886) (lf 12550627475) (lf 12550627475)) (node (lf 4362543129) (lf 950373882396278832) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 1098976176351641650) (lf 1827015) (lf 1827015)) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 3539279) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342130966965346314) (lf 950352988990685192) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 141300197744825) (lf 6125057697579801018376) (lf 141300197744825) (lf 141300197744825)) (node (lf 876647) (lf 6567833617236861780010) (lf 876647) (lf 876647))) (node (node (lf 44531361898509) (lf 7527109330774125920272) (lf 44531361898509) (lf 44531361898509)) (node (lf 855780697633505422) (lf 950350790772703252) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8560262142083443769480) (lf 6494001588452941152268) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943787)) (node (node (lf 954862087250813060) (lf 1490998) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 140752454975524) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858317001) (lf 8707664924895688933396) (lf 114912858317001) (lf 114912858317001)) (lf 1693418338057388088)) (node (node (lf 8191210140627843072142) (lf 100067638165556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959840811) (lf 950373882530496562) (lf 3959840811) (lf 3959840811)) (node (lf 729113) (lf 140753058922600) (lf 729113) (lf 729113)) (lf 3293461)))) (node (node (node (node (lf 80273610948740) (lf 3211559) (lf 80273610948740) (lf 80273610948740)) (node (lf 6778429477) (lf 9371954895824997842998) (lf 6778429477) (lf 6778429477)) (node (lf 1423172670513905708) (lf 140751649833016) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1810587) (lf 7231916400593078714404) (lf 1810587) (lf 1810587))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 3288703013) (lf 140752454746120) (lf 3288703013) (lf 3288703013)) (node (lf 112713432342661) (lf 8560081958509419560968) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1153049059365027882) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316510998665) (lf 123155503644696) (lf 97316510998665) (lf 97316510998665)) (node (lf 11289668611578937106450) (lf 116009618112550) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 114912724082885) (lf 1153018271025725452) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485263)) (node (node (lf 10330573028832560988180) (lf 139651667968076) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107957927) (lf 1099000915765919782) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 765703206855852070) (lf 1744981) (lf 1744981)) (lf 140754267570412))) (node (node (node (lf 11074117765) (lf 3227955) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 112163071557696) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691405495) (lf 140753059438696) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 8707718976887310499876) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 950367282910494732) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503843527) (lf 1153049057083326472) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1153049059767681072) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 113260301500446) (lf 1543675923) (lf 1543675923)) (node (lf 1089973376620331187) (lf 129757338665068) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8707800064226900869260) (lf 1153012773601722382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157)) (node (node (lf 119309428007049) (lf 100066161770526) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813337) (lf 1071972721200316458) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 140748898172970) (lf 974919) (lf 974919)) (lf 9445881521099197104318))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 7046897701) (lf 123159127523406) (lf 7046897701) (lf 7046897701)) (node (lf 12819292319) (lf 7674485120582419595272) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 8707655927592038826022) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10671497359) (lf 100065222246416) (lf 10671497359) (lf 10671497359)) (node (lf 16040583345) (lf 950357387439915022) (lf 16040583345) (lf 16040583345)) (node (lf 110514274869385) (lf 1062937482385784844) (lf 110514274869385) (lf 110514274869385)) (lf 15638249672)) (node (node (lf 10182981059645284720644) (lf 105565196386356) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7852204085) (lf 950367284521107492) (lf 7852204085) (lf 7852204085)) (node (lf 8781650092016033906830) (lf 6567779561946705330196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800631)) (node (node (lf 10551960965571011592206) (lf 7084360466799689891884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719541) (lf 1062972119417978928) (lf 106115288719541) (lf 106115288719541)) (node (lf 1630359) (lf 1098979474886524984) (lf 1630359) (lf 1630359)) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 3490135) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 950357387037261832) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115288670369) (lf 7231862342004387381256) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 8560081977201117233194) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 105562780467216) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176731336846) (lf 1004399483859370004) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7181279307) (lf 6567806579146423091212) (lf 7181279307) (lf 7181279307)) (lf 1941613)) (node (node (lf 3691241495) (lf 112162668904506) (lf 3691241495) (lf 3691241495)) (node (lf 828761849185206420) (lf 1004399485067329574) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858284177) (lf 9002839851673342902292) (lf 114912858284177) (lf 114912858284177)) (lf 2089211)) (node (node (lf 123705863954585) (lf 109963242962996) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276699) (lf 1071972721737187378) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 6494001601647080685604) (lf 15101272265) (lf 15101272265)) (lf 3424537))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 7600896327959819272246) (lf 123705863905425) (lf 123705863905425)) (node (lf 855786745484361882) (lf 1004410481391730744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007709) (lf 6494019616045590200356) (lf 1007709) (lf 1007709))) (node (node (lf 900803498022609028) (lf 3408225) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 1004407179635572744) (lf 1417261) (lf 1417261)) (node (lf 1153027620231119024) (lf 6494001586253917896712) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 9002812842170206535722) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 116557896908816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 950367283447365652) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772278987) (lf 8560054939110678544396) (lf 15772278987) (lf 15772278987)) (lf 15906726093)) (node (node (lf 10671546515) (lf 139650460008506) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 950363986120392742) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 792723705108496420) (lf 123709085524113) (lf 123709085524113)) (lf 17114816747))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 109963645616186) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 1071972722542493758) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1153018272636338212) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 950349690724188172) (lf 3020201997) (lf 3020201997)) (node (lf 125908377182341) (lf 7010591485112017682440) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 7010591507102250238000) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773257) (lf 7084369463003828371480) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816619602099) (lf 122607358967856) (lf 102816619602099) (lf 102816619602099)) (node (lf 130305886871693) (lf 8560226075896518934540) (lf 130305886871693) (lf 130305886871693)) (lf 16040911055)) (node (node (lf 88520954929289) (lf 1736788) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505339063) (lf 950357389318963242) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 936839992696242214) (lf 134704738771093) (lf 134704738771093)) (lf 2089087))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046750245) (lf 9371900858127027437632) (lf 7046750245) (lf 7046750245)) (node (lf 106115691372703) (lf 5239505895649074839560) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 8560226089090658467876) (lf 794719) (lf 794719))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907596) (lf 1071972719187050508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 57729796874309) (lf 720657313635139596) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 8560226096787239862322) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 3825639475) (lf 1004393987374891044) (lf 3825639475) (lf 3825639475)) (node (lf 61028331806735) (lf 1153049057485979662) (lf 61028331806735) (lf 61028331806735)) (lf 16443662549)) (node (node (lf 7969822190145161576584) (lf 7822284265248361283614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466999) (lf 1004400585250062384) (lf 466999) (lf 466999)) (node (lf 1827033) (lf 1044931881311469616) (lf 1827033) (lf 1827033)) (lf 17248821441))) (node (node (node (lf 4899020805) (lf 3342661) (lf 4899020805) (lf 4899020805)) (node (lf 7046897673) (lf 950340894362599432) (lf 7046897673) (lf 7046897673)) (node (lf 1581121) (lf 765699906710355976) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 1153022670817132582) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10671480967) (lf 139647641436176) (lf 10671480967) (lf 10671480967)) (node (lf 12819193999) (lf 1062972117136277518) (lf 12819193999) (lf 12819193999)) (node (lf 128106595131529) (lf 6567779557548658819084) (lf 128106595131529) (lf 128106595131529)) (lf 7449960491)) (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 1044957720103157796) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 6567806583544469602324) (lf 53331750412361) (lf 53331750412361)) (lf 16577781943)) (node (node (lf 88521357615247) (lf 7527109346167288709164) (lf 88521357615247) (lf 88521357615247)) (node (lf 864792845495992472) (lf 140751649767472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 729173) (lf 140750240350270) (lf 729173) (lf 729173)) (lf 3326221)))) (node (node (node (node (lf 1161938600137375748) (lf 3522847) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1008894837821472912) (lf 7822284278442500816950) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1126002723126591642) (lf 1044957721445335096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 7674611236765148987428) (lf 614427) (lf 614427))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 936823495659749384) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 1153012773199069192) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1153022671085568042) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059469) (lf 98966247473176) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686289) (lf 1062965520469164052) (lf 11879686289) (lf 11879686289)) (node (lf 1679437) (lf 6789194529629104635916) (lf 1679437) (lf 1679437)) (lf 15906480301)) (node (node (lf 12282159239) (lf 1572928) (lf 12282159239) (lf 12282159239)) (node (lf 34638307680295) (lf 950373881725190182) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322158224) (lf 882795697656070180) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249034485))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 125356406513796) (lf 9371873833230728282170) (lf 125356406513796) (lf 125356406513796)) (node (lf 35738356211743) (lf 1062965523690389572) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 1153019372147982372) (lf 2056347) (lf 2056347))) (node (node (lf 9887797121270329483268) (lf 3277173) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 950352989259120652) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026937276964839556) (lf 7674701293364533772296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 8707718983484380266544) (lf 15369543845) (lf 15369543845))) (node (node (lf 6493974569610265067656) (lf 116558433779736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 122607895838776) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306155323533) (lf 9003074034455920082956) (lf 130306155323533) (lf 130306155323533)) (lf 8255348851)) (node (node (lf 101715631349909) (lf 2080894) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010591510958326464662) (lf 950363986388828202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 828755800662409258) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093884494345342271550))) (node (node (node (lf 4765048839) (lf 3277117) (lf 4765048839) (lf 4765048839)) (node (lf 3825524745) (lf 113263120072776) (lf 3825524745) (lf 3825524745)) (node (lf 140200686117023) (lf 6493884492663606050824) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843423) (lf 1153049058962374692) (lf 1843423) (lf 1843423))) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819243179) (lf 116009215311886) (lf 12819243179) (lf 12819243179)) (node (lf 99135754527527676485877828) (lf 738678309214519308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 8707908139066776682552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 3557187621) (lf 1004399484933111844) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644900102929432590) (lf 801728704534691860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443416757)) (node (node (lf 10671579283) (lf 8265060166213724373022) (lf 10671579283) (lf 10671579283)) (node (lf 3825639449) (lf 1004407182319927344) (lf 3825639449) (lf 3825639449)) (node (lf 1728711) (lf 855781796473192498) (lf 1728711) (lf 1728711)) (lf 3227907))) (node (node (node (lf 4899151881) (lf 3391821) (lf 4899151881) (lf 4899151881)) (node (lf 1342130966965354539) (lf 1004392885984198664) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1441187619047669808) (lf 936836692550746120) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397715736690848) (lf 8707908129171172032550) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1187857) (lf 98965710602256) (lf 1187857) (lf 1187857)) (node (lf 16040583335) (lf 122606285127700) (lf 16040583335) (lf 16040583335)) (node (lf 7969930299079227113608) (lf 8560027917512914272268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059)) (node (node (lf 954862087250813074) (lf 112162400469046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99517816152213) (lf 1098994318561935396) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 1153014973027663892) (lf 44535388905489) (lf 44535388905489)) (lf 1693418338862825528)) (node (node (lf 8191075032088930599054) (lf 112161729380396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 950363986925699122) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 140751448309840) (lf 6510288921) (lf 6510288921)) (lf 3178773)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 9371873831031705026614) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 3959857197) (lf 1071979319209607224) (lf 3959857197) (lf 3959857197)) (node (lf 1810643) (lf 6567833613938326896676) (lf 1810643) (lf 1810643))) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 3020251149) (lf 1062965519663857672) (lf 3020251149) (lf 3020251149)) (node (lf 11953940565911115702276) (lf 6789194527430081380360) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564549) (lf 1153029268155433002) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773263) (lf 109961363914776) (lf 97317584773263) (lf 97317584773263)) (node (lf 1466419) (lf 140752454844436) (lf 1466419) (lf 1466419)) (node (lf 51132458639373) (lf 8560081960708442816524) (lf 51132458639373) (lf 51132458639373)) (lf 69826438291535)) (node (node (lf 31337759285257) (lf 116561923440716) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104703966975552176150) (lf 1062972118746890278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 1071946882005975076) (lf 1745107) (lf 1745107)) (lf 17248985309))) (node (node (node (lf 11074084997) (lf 3244337) (lf 11074084997) (lf 11074084997)) (node (lf 12282290311) (lf 139650460008506) (lf 12282290311) (lf 12282290311)) (node (lf 69823216705591) (lf 1071984269629177960) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 9002839860469435924516) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 950357387305697292) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893181639) (lf 8781587002582412951560) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 8560226095687728234544) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674638256168252850312) (lf 102265185058846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133602945163411) (lf 127557510103144) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960629901) (lf 6493992582353198022670) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 101715631349897) (lf 7084369466302363254814) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 1044951123436044330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 1044928582776586282) (lf 729159) (lf 729159)) (lf 141304358887615))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 3288637449) (lf 116561923440716) (lf 3288637449) (lf 3288637449)) (node (lf 12819325087) (lf 1152998479547695112) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 8560054953404329705510) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879637135) (lf 950350790370050062) (lf 11879637135) (lf 11879637135)) (node (lf 99135754527527676485861384) (lf 828750301762093068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638249700) (lf 1153049061109858372) (lf 15638249700) (lf 15638249700))) (node (node (lf 10182981044251920580612) (lf 139649520484396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64324987412501) (lf 1004403882979688484) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 1098966279941685268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1040503)) (node (node (lf 12550627467) (lf 9371954882630858309662) (lf 12550627467) (lf 12550627467)) (node (lf 532537) (lf 1004417077924724784) (lf 532537) (lf 532537)) (node (lf 2023647) (lf 140749435043890) (lf 2023647) (lf 2023647)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774955) (lf 1004396184519131144) (lf 12550774955) (lf 12550774955)) (node (lf 106115691323553) (lf 6272631650169745866760) (lf 106115691323553) (lf 106115691323553)) (node (lf 942183) (lf 6789194546121779052586) (lf 942183) (lf 942183))) (node (node (lf 26939175854089) (lf 102264245534736) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731369638) (lf 1004393986301149204) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8560262142083443753096) (lf 8560036924712169029644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846250155)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 950352991003951142) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573325) (lf 9002812830075578630164) (lf 123709085573325) (lf 123709085573325)) (lf 1693417238545760312)) (node (node (lf 8191210140077751713934) (lf 7527109350565335220276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8254873651) (lf 1044951123972915250) (lf 8254873651) (lf 8254873651)) (node (lf 15101272277) (lf 1099008062188847212) (lf 15101272277) (lf 15101272277)) (lf 3326229)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 6778298373) (lf 7527136375461634375738) (lf 6778298373) (lf 6778298373)) (node (lf 173727132631092) (lf 140752455139384) (lf 173727132631092) (lf 173727132631092)) (node (lf 1827019) (lf 7674638258362913259556) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 1004380791624548364) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 8707655911099364409352) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 9003074050948594499626) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697043081) (lf 1245208) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920815357227335731) (lf 122606687879206) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 130306155323595) (lf 8707691942095406694412) (lf 130306155323595) (lf 130306155323595)) (lf 17114718443)) (node (node (lf 10330573028832560988168) (lf 123159127523406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957911) (lf 140751649685542) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 792724804620124198) (lf 64327135043605) (lf 64327135043605)) (lf 140754267570396))) (node (node (node (lf 13221601413) (lf 3277107) (lf 13221601413) (lf 13221601413)) (node (lf 126456052375686) (lf 8265069192104676802624) (lf 126456052375686) (lf 126456052375686)) (node (lf 12953575611) (lf 1099009165123027054) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 1153025969217847332) (lf 1843421) (lf 1843421))) (node (node (lf 774698310208405636) (lf 3473785) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577741) (lf 950373879980359692) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165191) (lf 720654015100207116) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 9003074054247129382960) (lf 16577798375) (lf 16577798375))) (node (node (lf 1812111379) (lf 123155906297886) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177462849682) (lf 130856044986478) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898132620) (lf 7674638246268285353998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852564565)) (node (node (lf 6789122479188201341064) (lf 9371765731446508404766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825655861) (lf 1098994318964588586) (lf 3825655861) (lf 3825655861)) (node (lf 581655) (lf 801737501433020464) (lf 581655) (lf 581655)) (lf 9445881518900173848766))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 7046733833) (lf 9371954912317672259668) (lf 7046733833) (lf 7046733833)) (node (lf 17114325175) (lf 1152999579059339272) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 1153018272770555942) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 113810124972175) (lf 102264245534736) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040468623) (lf 950360685974847502) (lf 16040468623) (lf 16040468623)) (node (lf 128107132035271) (lf 1098966279404814348) (lf 128107132035271) (lf 128107132035271)) (lf 15638233288)) (node (node (lf 99516071190675) (lf 109963242962996) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 1004410480049553444) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 6789140490831622602772) (lf 1712209) (lf 1712209)) (lf 17114783987)) (node (node (lf 10551960982613777399830) (lf 7527082324569524437036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107974297) (lf 1071972721602969648) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023575) (lf 140749837697080) (lf 2023575) (lf 2023575)) (lf 3195149))) (node (node (node (lf 684626317392527492) (lf 3391835) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167038635) (lf 1004400582565707784) (lf 129205167038635) (lf 129205167038635)) (node (lf 141300197695665) (lf 7674584199774221926408) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 8707655929791062081578) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 9371810759746200797200) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176328683662) (lf 950357387842568212) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7181295691) (lf 6789167508031340363788) (lf 7181295691) (lf 7181295691)) (lf 1639370194860933164)) (node (node (lf 10268893331) (lf 113262180548666) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 950357389050527782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085573265) (lf 8560145015501272629268) (lf 123709085573265) (lf 123709085573265)) (lf 2056435)) (node (node (lf 106113677910161) (lf 112162266251316) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911211163) (lf 140752455090226) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 6789149506826970382372) (lf 15101272217) (lf 15101272217)) (lf 3473689))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 8264979114614571089974) (lf 123708011454617) (lf 123708011454617)) (node (lf 1126004372998078634) (lf 950373882933149752) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 6567806592340562624548) (lf 761883) (lf 761883))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 950367282642059272) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620231119008) (lf 6789149491433807593480) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 133056612319460) (lf 1153019372550635562) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477585) (lf 950373880517230612) (lf 4362477585) (lf 4362477585)) (node (lf 13893197963) (lf 8707628891700623392780) (lf 13893197963) (lf 13893197963)) (lf 15906726061)) (node (node (lf 12282159251) (lf 109964048269376) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930803) (lf 1004407181648838694) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 801730904363253796) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816699))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 98967590576260) (lf 8265060181606887161914) (lf 98967590576260) (lf 98967590576260)) (node (lf 35738356244535) (lf 1098994320306765886) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 6789203550022498926628) (lf 1728667) (lf 1728667))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7315234853) (lf 1004392886252634124) (lf 7315234853) (lf 7315234853)) (node (lf 1026937276964864197) (lf 7674674271766769500168) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676901) (lf 8560118009296671146032) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 7084387477402337886232) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617462112403) (lf 116010423418930) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306155323589) (lf 8707800028486463782924) (lf 130306155323589) (lf 130306155323589)) (lf 17114718415)) (node (node (lf 101715631349911) (lf 139652204838996) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 1004400584847409194) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1044926383753330726) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902529118))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 3825606695) (lf 123158187999296) (lf 3825606695) (lf 3825606695)) (node (lf 140200686117047) (lf 720652915320127496) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 8707800041680603316260) (lf 778319) (lf 778319))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 1098994316951322636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120437257) (lf 6272559594774731063308) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1153049059901898802) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 950352990869733412) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 738678309751390228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662517)) (node (node (lf 7969822190145161560200) (lf 105563719991326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825655833) (lf 950360688256548912) (lf 3825655833) (lf 3825655833)) (node (lf 1777863) (lf 1062946279820984368) (lf 1777863) (lf 1777863)) (lf 141304291655872))) (node (node (node (lf 1677860873) (lf 3293511) (lf 1677860873) (lf 1677860873)) (node (lf 10920940896786848202760) (lf 116009215262728) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 4362592313) (lf 792721504474628104) (lf 4362592313) (lf 4362592313)) (node (lf 8302034753247350751392) (lf 8560172046994641551398) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13892706439) (lf 7527046280379342618640) (lf 13892706439) (lf 13892706439)) (node (lf 16040583339) (lf 1071972719321268238) (lf 16040583339) (lf 16040583339)) (node (lf 128107668971721) (lf 6789140486433576091660) (lf 128107668971721) (lf 128107668971721)) (lf 16040960235)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 1062965521542905892) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523123217) (lf 6789167512429386874900) (lf 44535523123217) (lf 44535523123217)) (lf 1144050111280365750)) (node (node (lf 105014166282395) (lf 102266124582956) (lf 105014166282395) (lf 105014166282395)) (node (lf 101717040857240) (lf 140752455073840) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 1062957274937262148) (lf 5973385241) (lf 5973385241)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 105565330604086) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9224227823600260169882) (lf 1062965522885083192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 8560054952304818077732) (lf 1007643) (lf 1007643))) (node (node (lf 10403029131) (lf 3539297) (lf 10403029131) (lf 10403029131)) (node (lf 3020251173) (lf 1004417075240370184) (lf 3020251173) (lf 3020251173)) (node (lf 46734412161093) (lf 6494019600652427411464) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 8560145027595900534826) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520417992841) (lf 100065759117336) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953460881) (lf 1071972719723921428) (lf 12953460881) (lf 12953460881)) (node (lf 42336231399437) (lf 7010555458514021908492) (lf 42336231399437) (lf 42336231399437)) (lf 1067481769849749676)) (node (node (lf 6715326495144419672198) (lf 116561655005256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 1044951123167608870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 936838893184614436) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249034477))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 8265096210403906191418) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 69823350956087) (lf 140752455237700) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956932425629850) (lf 7010591500505180471332) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743115) (lf 3309941) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 1004396184787566604) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 7674728314962298044424) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 7674728336952530599984) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7674566190327676371080) (lf 94568603549726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133602810945683) (lf 122608298491966) (lf 133602810945683) (lf 133602810945683)) (node (lf 130306960629957) (lf 1153051256375050252) (lf 130306960629957) (lf 130306960629957)) (lf 7852679219)) (node (node (lf 119307817394325) (lf 7527046288075924013086) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925158) (lf 1004407181917274154) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 855777398426681386) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304358985975))) (node (node (node (lf 9597689991) (lf 3309885) (lf 9597689991) (lf 9597689991)) (node (lf 7046897703) (lf 123158724870216) (lf 7046897703) (lf 7046897703)) (node (lf 12819325111) (lf 7674476113383164837896) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 1153051257985663012) (lf 1827023) (lf 1827023))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 122606285078542) (lf 11879669903) (lf 11879669903)) (node (lf 99135164195684672269221896) (lf 747685508469276684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1153049060304551992) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074131) (lf 116559775957036) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187605) (lf 950357388916310052) (lf 3557187605) (lf 3557187605)) (node (lf 131405666967695) (lf 828750302298963988) (lf 131405666967695) (lf 131405666967695)) (lf 1103514964915290292)) (node (node (lf 10671579275) (lf 9371873817837565493278) (lf 10671579275) (lf 10671579275)) (node (lf 466997) (lf 950367285326413872) (lf 466997) (lf 466997)) (node (lf 2023635) (lf 1044932980823097394) (lf 2023635) (lf 2023635)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 3359055) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342130966025822218) (lf 950350789967396872) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 106115691389105) (lf 1044923083607834632) (lf 106115691389105) (lf 106115691389105)) (node (lf 876645) (lf 8781695105466144456742) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 6863008529720864587792) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040386703) (lf 950349691261059092) (lf 16040386703) (lf 16040386703)) (node (lf 8560226109437932765320) (lf 8707601870102859120652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846282987)) (node (node (lf 7822230218758660702340) (lf 116560447045686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 1099000915631702052) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 8707655917696434176020) (lf 53331750395921) (lf 53331750395921)) (lf 1693418338862694456)) (node (node (lf 8191210140627843104918) (lf 9371864818334892130348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341811) (lf 1004407182454145074) (lf 4228341811) (lf 4228341811)) (node (lf 729161) (lf 1062977066146562152) (lf 729161) (lf 729161)) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8265096208204882935862) (lf 1351717) (lf 1351717)) (node (lf 4362510381) (lf 1098994319904112696) (lf 4362510381) (lf 4362510381)) (node (lf 1810635) (lf 6789194542823244169252) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 1098994316682887176) (lf 7315234859) (lf 7315234859)) (node (lf 117111747322053) (lf 7231916385199915925512) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1153035865225297962) (lf 7852564517) (lf 7852564517))) (node (node (lf 114909770817679) (lf 112160387203096) (lf 114909770817679) (lf 114909770817679)) (node (lf 32439284441139) (lf 116009483894820) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928551661581) (lf 8707655913298387664908) (lf 59928551661581) (lf 59928551661581)) (lf 1648386740300103782)) (node (node (lf 10330428896601853558792) (lf 123158993305676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 1071972720931880998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 1098968479770247204) (lf 1990867) (lf 1990867)) (lf 17248919773))) (node (node (node (lf 13221568645) (lf 3162419) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 109964048269376) (lf 15503646887) (lf 15503646887)) (node (lf 69823216705567) (lf 1099005866588143720) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1153022670682914852) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 950360685840629772) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503794375) (lf 9002947931467330224136) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 8707800048277673082928) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213598867) (lf 127558315409512) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854109071898132676) (lf 1153011674090078222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846315699)) (node (node (lf 119307817394313) (lf 7600878300367170224158) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 1044957720505810986) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 1062942981286101034) (lf 974937) (lf 974937)) (lf 9445881521099734106334))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 7046832165) (lf 123158993305676) (lf 7046832165) (lf 7046832165)) (node (lf 17114325179) (lf 720654014831771656) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 6789194543922755797030) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731956871) (lf 94567664025616) (lf 9731956871) (lf 9731956871)) (node (lf 16040468647) (lf 950352989393338382) (lf 16040468647) (lf 16040468647)) (node (lf 114912455614661) (lf 882793497290637324) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 8707908152260916215888) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840614172431630340) (lf 100067638165556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639461) (lf 950363985986175012) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092566125297806) (lf 140748226986004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974951)) (node (node (lf 837756402512576650) (lf 139648580960286) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543129) (lf 1044957720908464176) (lf 4362543129) (lf 4362543129)) (node (lf 1826967) (lf 1044936279357980728) (lf 1826967) (lf 1826967)) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 950356287525617672) (lf 11611234443) (lf 11611234443)) (node (lf 141300197744817) (lf 6493992579054663139336) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 7231916403891613597738) (lf 942187) (lf 942187))) (node (node (lf 44531361898505) (lf 9371783738148436525072) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071953479747289230) (lf 950352989795991572) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1663051) (lf 1153012773467504652) (lf 1663051) (lf 1663051)) (lf 15772246187)) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025301) (lf 1004396186532397094) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912858316945) (lf 1153019371074240532) (lf 114912858316945) (lf 114912858316945)) (lf 2056315)) (node (node (lf 88521357598865) (lf 102266661453876) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576115755) (lf 1044957721042681906) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 140753327358060) (lf 14564368585) (lf 14564368585)) (lf 3375385)))) (node (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 10773348927599370608644) (lf 7600923351756606799930) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 173727132631084) (lf 950367286265937982) (lf 173727132631084) (lf 173727132631084)) (node (lf 2056415) (lf 8560081973902582349860) (lf 2056415) (lf 2056415))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702989) (lf 950340894631034892) (lf 3288702989) (lf 3288702989)) (node (lf 117111478853765) (lf 1153018270757289992) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1153051258388316202) (lf 15638241477) (lf 15638241477))) (node (node (lf 97317584773261) (lf 139648178307096) (lf 97317584773261) (lf 97317584773261)) (node (lf 11289920813158069854226) (lf 116009886548010) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 114912724082829) (lf 1153022669072302092) (lf 114912724082829) (lf 114912724082829)) (lf 16040943823)) (node (node (lf 10330573028832560971784) (lf 1687630) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669491) (lf 140752454991910) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 828753601639153702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754267504860))) (node (node (node (lf 11074183301) (lf 3326259) (lf 11074183301) (lf 11074183301)) (node (lf 3288653861) (lf 113262583201856) (lf 3288653861) (lf 3288653861)) (node (lf 106115691405471) (lf 140753462091886) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 7674728330355460833316) (lf 14832804045) (lf 14832804045))) (node (node (lf 918813498284261508) (lf 3506553) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 1044951121422778380) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503777927) (lf 6493893502061884063756) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 1153051258790969392) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 1294366) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376486105234) (lf 130856850292846) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8707854107422429315212) (lf 8707655914397899292686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852564533)) (node (node (lf 7969714099905612644488) (lf 7084387480700872769566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543159) (lf 140751649718314) (lf 4362543159) (lf 4362543159)) (node (lf 974871) (lf 828759099197292592) (lf 974871) (lf 974871)) (lf 9408965512754617893054))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 3825606665) (lf 139653010145376) (lf 3825606665) (lf 3825606665)) (node (lf 140200551833759) (lf 7674512142180183867400) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441489) (lf 7674647266661679644710) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13892722831) (lf 105562780467216) (lf 13892722831) (lf 13892722831)) (node (lf 12819194023) (lf 1004403881503293454) (lf 12819194023) (lf 12819194023)) (node (lf 128107132035269) (lf 140748226920460) (lf 128107132035269) (lf 128107132035269)) (lf 1925227)) (node (node (lf 117108257235091) (lf 112162266251316) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 950373881590972452) (lf 3557072917) (lf 3557072917)) (node (lf 44535523156041) (lf 9002749779680795328532) (lf 44535523156041) (lf 44535523156041)) (lf 16577880247)) (node (node (lf 10551960982613777399822) (lf 98967589650476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719513) (lf 1071979318672736304) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002143725928598) (lf 936853186835775550) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244301))) (node (node (node (lf 900799099506311300) (lf 3539291) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550758539) (lf 950360685572194312) (lf 12550758539) (lf 12550758539)) (node (lf 141300197695649) (lf 8560027915313891016712) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990885) (lf 9002803834970951778346) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398541) (lf 109960827043856) (lf 44533509398541) (lf 44533509398541)) (node (lf 1450033) (lf 950360686377500692) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 7010528436916257636364) (lf 13893214411) (lf 13893214411)) (lf 13429720636300764741676)) (node (node (lf 10671562903) (lf 116560715481146) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 1004400584578973734) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085556937) (lf 9003074038853966594068) (lf 123709085556937) (lf 123709085556937)) (lf 2056427)) (node (node (lf 123705863954577) (lf 116560312827956) (lf 123705863954577) (lf 123705863954577)) (node (lf 138001528610987) (lf 950363987328352312) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 7674593222366639472676) (lf 14564270233) (lf 14564270233)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p30268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c6508c5f007e0514116867f04ea0cfa7c9ccb306861aac114822d0026007401d8043007e313c6578c5f1f261b8c648834f194209d47a94f958d761b527c9ccb30d22145c35586ff113a1f3c42f84950b360d3c79c8ca09f231f3c40e4f8f905e3e3633c87d5112d3e2e35382a119653e1601d829f189d3dae0d68c6c9ecf1b8c13646e98dd21bac3174f55850a1fcc7aa8c989ebf1a1c00d823b0d0e006c3b2818d07693d567a8826d189e1b8c15f8cb29ea30224145826a8fe73d547a88ca71ebe317c1ac87f31ece1fcc7b583f11e893dae7aa8f85196e3d446538f8b00763daa7c5cf550fe63d446538c4f08ce0b2c7c48c909f0b1fcc7af8c5f1eaa3d4465386ab045608a401d836f189e328409f83ef070e119c18d88370f96212420c82951e8b0b2c64849dd827e0c6a3f9c9dd195a1fcc65b86ab1eaa3e141f683ef19420dbc7a24f859eaa32244ee8cad1f0a32447a88ca708ce0e2c16882cf196a316c35b804b046620643e5884908391f463e8883c9f0b3d547a88ca713ba32b423387f3196e1aac1f88f851f13022414a8f8788323e061358f5d9eee21224eecc891ebe317c7aa8f51194e3e0465982cd19220a5c7c3801d0076010c6278caf0a760224348851713ba3d740558ca10fb604fc1c483f30f9620dc18d4f878fe632dc3558f5504553e166278f83807608aa7c0c7f31eff32dc7bac79319711fce6448f551ea2329c3f9838b195a3dd465886a10456007401d8c4f197211dc18980ed059a0b6c6488cb50dca0a5404480a504de3df67bb87da9eeb3d547a88769194d3dc602186ad09513dbe3da87c69ed3010c35684aa8fe732247aa8f51194e3dbc7b447d38fa61fca7b7cf551e9e1a84115803b1ede313c7b88cae9edf3d547a78caf1ebe317c2ce86a11ede3284114822b0076313c65c80110d2a1cec5458f751922022414a8f5d0a1a3dee3878f798d021b527bbc8c110493dd637682830f2e0c942d9896e9ee71bb43874f71996614ec28b82ab12993dbe7af8c5f1eaa3d44653813f0e5e0e2418f88370f9621747a78caf0d2a00b42ce84930ed2130c36d8cb09edb206c46188389ebf00fc7aa8f51194e3d7c1bc8cb71ed708ac3508f698ed232c27b3c2d319593d7e01f8f55044d3d5e08f8c6c8a83172c1da453b8a82185c29d4f5585760ae41568cb3189e32447aa8f57195e1ab47af822c9ec717fc2794f6183d6082a7afcf57195e1ab415d8cb30572313c1568c911eaa0224371828506863d7c62f8f6119420dbc65b868f18be009404486e3050a2a2c7b187010156227c7b2c8810fc53d8e28684a9095a17dc32085ae9ec3009404483f3027e09c441287cb0fb61fb405581590a1a166c2564f5f86861b8c1b9836d06f2329c6508cb707e61cbc138882510521f2c3e788491076106c1e0831c9eaf0ae462782ad1922022415d8cb30dc60a1434885171eae3d7465083f304e220943e588990e013d76014836d06de317c65b859d015612547adc7df1eb322cc42f4f578572313c01482bb1966145c34882ad19223d5404486e3050a08b433f86ab196e1c0444c889d0f961f3c412885f04e212541f683f30b3a32847a18c5e9eab02243718285002600740218221007e32bc62f86910a2e02ac3ed87df0f961f3c412885f04e212541f683f30b3a328465b8f538e660cfa7a8cf4f195e3d4c00e803f18be3d54114834306ce0dd46508cb7027e1cbc2ce81591ea21fb27aac03f18be00ec627801d002619fc34486a10d4e1aac1128cb1196632dc28b859d092a217442f87cb0f9e206444887df1eaa3244044829901553d5616882cf059632d462d8c890dc21acc025867904661cbc1c2833d19413d4e7a78caf044e08ac1a1837306ce0dd43448c5f194232dc09f859d0e5e1d0c4548f518f9620dc19083f307de32441668cac9e9f010c356822a9e9b22747a5c8b310253d26349802b043d3d1e37b809d05053d16399833f002608ba7a1c145067d3d063e788930cf1239e62782ff18b604c407888e69e7f18e42fa86669e7b23244014f3b8d4a1e6279cc73306de1d3a79bcc7d06be317a79acf371e6a24042af89029e6f23fc5258563149924961e283d912493cd62b6856714a13cce04e862e9e6311b445c88bb10a9272e36889ca9e5f22f4796c8a710d51b7632685fb0b0a199a36dc6dd0cf61b6a795c64d0b2a17d42ef4f29849608fc63f4f0f8c9e3c3a793c091055e02f2792c4e309b2177a5e8cbd1179e177a791c78b0f121a1a790cefb03ea13d60e7801a89df13d42e384ee8de316a435484ac8ddf1bc4377862e9e3f17fc0e14f1d8bfe071278dc8851e33231443a4f178a0e156a78ac64f096a13fc2b985549e271e04788c27508153c3e25a85589e1b1e1c3dd4f0b8c9a15fc31d86649e131e043d04f078ca21d8c3c387bf1e0b0ba42054f03990a32541278c9a9e03200c46487f69dff192c0e5877903be101e3d4880b111a23420e3c6f70c5d06f60e385cb03791016203862d08093bf637186fc8e331acc37287189df706140e681f49df31a743694ef78e0a3bd638486869de7260420989509de31c1c38586869ddf07440f74eed862e0e4a775c5f3078e1dba774c42d1dc13b9e1f181c09dcb19142f186330cb13b8e0f781cd02d13b860bd81dc8127023c049862e9dbf0fc41364edd828a0cf276dc039017d) (ReplayFast.packedGroup 6 0x204c34388c111661a6c412884b1f6a32ca143c287011609ac41488b31026087a7e0c67f0e6a0cb42ef83e70bfe1b627dfccb11f7b1a6c4754edf8dca3b7a7ddc14502e13ee6351813b18fa0074017802b004e32bc62f8c4f0b5214ba347c03d0d1d1bf66598cb50dc21bf27dbc08701e202927dac3ed1ece32441fc8cad08d2106a77eccaf1513143c25647cf827631f4142828705063242271c8131166212c20d44d9811232b426c83f104d51366407813b18fa009c6568a8b151e20a43e7883b1512322477e821f0ce21a2434b868d0d32090465b8cb1195e329c36d86d509b2138c34186bd07e2177c7da8ca1071a0c727dac36b1f670e740a3833c9dfb2a2464482690276028477e82c69f571a7c1f183eb073a0e7c0d98f859e4a177c35f86d89dfb3bf465b86a3068604ec63e8a8b151e09041228ca719623cdc36a86db069a1a0c35f86bd19423b743a7839d1eab17dc2ef4efd82760d8463e4a89901e09a409d8c7d004e02845448cb11eaa32847c28efc9f171a6c36a4f8582760b1c360813b18fa3e141b08cb69f0b1ccc7784efd8d8204ec77e8c7c9eab2a2465886c1101e04ec63e8027151a3bf610f86890da92a3609d834d18f92a26407813b18fa009c346821f04b622c465349ed80be08f2473c0410de122c61a1813b18fa3cdc1a68361194232dc1cd87331db91f563ea88b0915f07540e9801a91570fc42348f8890ff011c00d47dd91861f7241bc6430f3920063808cb28fe71b9465a47c98f9200323ebc1d308111f2e1c4831c8e5b1ccc65b470382a610640c8846507c91bfe459889c8d1f166c2ce8caf0a5f14cc25645218d2a167424a45158bee16ba287c52f0a4218ba09dc7f3193204ec142850f1f0a08aa287c13b0fe63e2c64c413b8dfe32dc473868f0026007401d8043007e313c657813b18bd04f646088368277167434a8ca713da1fcc64c8a8d151204ec211842108d20fb4656813d0fa604fc650836707320ce209ec72b0e5e32841b38399067904ee2ce869510961f3c3f7885f115605640ad8493092a1d0c09d813d0be21454287872d0c2221fc0ce87d710011a3e37f8cb71eaa32cc3478fab18be239c65387030cee1cbc65083671f3608b465786a10b3a00b465886fd113a1f3c42f86d109251c0e37f8cb71eaa32cc3478fab18be239c65389ed0e0632841b38f9b044e32bc2ce802d1f421d0c28b88ab189e1f3c159889d1dfa3242381cf550dfe32dc659868f1f56317c4f6813f0e061f2c41b832107e60fbc6488cad115e1a846588faf05ce32d2457c9ed1f56317c09f87030f9620dc19083f319221bfc65b8f5519661a3c11582b3189e00943e9859b0b3a32bc25686430f4218a429e47d38e8605643e988ae8e071bfc65b8f5519661a3c7d58c5f13da226445487430b36167465786ad095a14343814f559f56317c4738ca70dfe32dc4f686a7045608b415a8367192232841f9872f027e0c847aa8fb1907622cc4144faf8dc21acc37e8679113223044484f7f88363dfc41b4fab91ce329c1b98f9b045a1a8465884ef1f553eb67b583ea9f57239c653837313da1e8e36889fa8f371e6c30c87a29f530bac62d4fa780b6177a7d2c05f0bbd3e8e321853c8e071bfc65b8cb30d1e1c0a7d0c4950e8621847cfc8a311593e5e7ae841a9eff230442448e78fe632644738261048e32c44facc8911d71b0436a489b9f2e226a473c7f319321a841308cb08dff1bfc47382b50566313c4758f7f04ea27d27bfc9ed0fe632641bc837506de317c6538ca1004a11ac7bf49f5989e32cc4f68f9b195e14ec28b89f491d71bfc47382b3189e0ad465986ab13da1fcc64c83ed1f3e3e6c1168caf0a76004c28b8f5319420fbc65682e518b604c407888ea9f3f1fcc64c837506de329c65083ef195a0b7c1238c889f3b0c243ee8f97918620ca473c6ff0d5627b43f98c991e9e08a4115837906ea0dbc008801d0076317c6538ca108d63dfc6278caf0fe632641f683ef050632b437682e5196614ec4734f7f827e1064424884b0f961f3c41b87ef13ba0f0c0a946ff8d5627b43f98c9919221bfc114822b06ea0dbc01d8ca71942313c23583f31f111bfe64886ab13da1fcc64c8f7f19661b8c1628f9700763d54116882510520de41ba836f0f961f3c62f8ca7194220c444c883b027e11ac18489dd064203b41c283890ce2098464486ff1962143436080bf002a08f27cbcc910d561fcc1f982c5194200ec1b7822c9eff32443558f7f07da0fcc650836f1ea6004c1164f7f857e313c64889ed0fe632647bf8375194e3e4e2358f889eff3244355822d057e313c00e808913da1fcc64c8f551f12209418387cb0fb602924f6c3431efe0fb44f682851f2e08b40098f9d196e3e4c7a982b519420fcc6484f9d86863e5c116803f1f3d3e5e4f682851efe1a9c3558f97196e32441f9835b1f4232824f6c3430fe6326411482270d4e00ec6598f9d13d93e8665383ed06860fc4656839906760ce43998145196e3e7e1b18c5e9f2f3e4c4f68f97196d3dfe1a187f319323dfc1428229044e1a9c01d8cb31f3b0a8c6274f7f86863e74353822d007e317c1b18f7e9f3b3e4c65b89ed1f2e3244659868f1dfa22643e588251ea93e6e02186ad04593e6628b870093db32cc1a18f4f044e32bc01d8c4f0a76145c4f648e78a2e239a7cbc34306a2)) (q (ReplayFast.packedGroup 6 0x169e1c285a704fe20022d3c5a90b4e1e827b5c67304652006020801b008e2004119869f0d6a32c277ec13b18fa05640a38331064a3bf4013841b189d3bf609d8c7d054e1a4c0ac814706660c945458a8f043e14241b08cb1196e1a747d5872d8e9e1b5436d85a50d7e13b220dc0391ed605a21b2c0391fa50abe34e8f8482b304ec63e836519660a9c09d8c7d055e313c01381591fb232dc34b814707da1cb47e742af86ca32cc09d8c7d02b23f6465b8697028e0fb436c8fdb055e32443968efd06ca32cc36c8fdb055e324437181590e5a04ec63e814707da000c015827118be20941b488c11092106c23283e29fb70d940ac8fd9027631f47ed801d005e00ac6578c5f06d23b7433f87370f42190c32084ac9fbb18bc0498fdc9fb705643968fda9fbb148c0624fdb827631f40ac8fd9196e1a5c0a383ed0db2087c40988b31096106c2328c6d1fa3047c1894efd8dc63bf410f4365827631f40ac8fd9196e1a5c0a383ed0db23f441b281d508020fec6488cad0e5a0a3c7ed821f101e23044128a899dbe2a241354fdb827631f400e802f004e32bc6278533057a03127ecc36b1fab1ccc19e4fd18f02051a1b2c1590db204ec63e8a8b151e0d94286850f0e0632bc6278699005e3f447eb8fd490c722044314fd782760a9463e4fd5827631f405587df1166204c396821e9fa302240438c91059e316a1b2c14707da1b641b2828505620af42058c91189e3f447eb472d827631f41a183610e5a0cf27e8c13b18fa009c41488b3102614246588fd506860dac7e84fd582b21f3c19e436586ca1bb436c813b18fa0b2c644868f8e1e1a6c3474365827631f4648828f06ca0074648814707da1b642058fd5101e23044128fd785b61fcc1364fd58a1232c47bdc69b1ef53f4665b8697043d3bf640788c1104a09b2284c13b18fa1a3477e4365827631f47e88c91051e1b640a3840b08de3f540ac8a8b18da0c4c08a809f0c2e1424387867f0d461a9419e8cb706d2317c2d983649fab1b647e9cf57018d3f4664886d91fa2313c7ab80c09fa304ec63e8027051e05645458a8f1fa21c3c34286eb067a18bc1b4836b0c82317c65b836586ca253a7e8c159028e0fb409d8c7d0cfe1a2419e83431f9f3f0410f4efd843e22c47da41598032004c0a48159050a051c09d8c7d15162a3c152828f054e313c6488cb30806205606287038a4a14d43174159827631f40a28c5f0056051c19581490272004c1f68a8b151e3cdc7e78cb30e0632dc35187810842212c45988130fde087c0ac86990b363bf2381c13b18fa00ac34b821f1026205445988a310961fc43814fcf828a04ec79b8c5f028e0fb463e8fcb9e923f0640988b310961082544c08b196a0b7462d436595162a3c2cd859d195e1a9454441478db23f1c1b2839b19120e7c1ce81470db22a2c5478fcb196e1ccc7a981451f823f3c6588fc71f093f3e09d824518f93e161f5874f0c823e127e5c399195a0e7c0a386d9027631f454783611f9625644ad83f1085632444b3877b05a21efa7e6c1ad07d53f2e7e386d89f9300e40b44fc788fa32e27c2c5f91f0a16b27e0c13b18fa1a743474801827631f45458a8f09563c94347c24519610d963478147027631f419d83390e6604e40a28cb718be1a5c0158365043e205445187f102a606441f2468f827631f419786d8828f1b6409d8c7d028e0cbe152828f054e313c6488cb301221bb43474147827631f41b58cb70d2e0da462f802b06861b6410f880f11822064412832f028e20041a0838507320e6c6568c89115a3244048868f0de63ebe1678cb518b61adc793c04b046522b61f8826d04d619cc0038232900304ec63e8697068600ac10f88131166227400c801318da047c79380bd017e324415e850d19661b7e3718700828f0cbc09d8c7d06d632dc34b834306d2317c015821f102e2204431881511461fc440988b30fbe227440788c1104a2a2c5478c4f100232241228cb1115a0d040098139028e05642cd859d195e1b7c34f84ab1e4a1af434346df8cfa1b7c28684ac915b04ec63e836b196e1a5c1b48c5f00562a2c547839d073e1b6c2618f251f81200636c82d705a60b2c65a8cad1dbe324236fc6df027631f434b80ab0112324437688008d1f0abc141432f8db20d0c1b48c5f06d632dc194813b18fa1a5c015821f102622cc40a88a3115a1f3c6588cb908fa0fa40c8832f0e6e1cac33f87f10fbe2a2c54787430b361674657868f19663f1c6278153001602940768313058e0b447d78cb49f8f00f425584ad0bfe14c47e2c4f301263f0e25c801a8d1f0da462f836b196e04ec63e8697068600ac10f8815114622b4395867f0e8616746578fc30d1e313a7e1c36918be0dac65b813b18fa1a5c1a1802b043e205445188ad0e561b643f8867f0652204c45987cf196232e423e83e903221d0c2ce8caf0b361a0c3ef8153001602ac28684ad001e08f47dac24519111f3e341867f0da91b6609d8c7d15162a3c64c823f04ae3224658839b0d8208f400a801700ba3ed419c834106860da41b5867f0d0a1cd462f8cb70f9e00ac34b821f102e1b6444084c31e4a218c7e0ccaf092716742494fb5993204ec63e823f19120e6c12b8cb10d8208f402c8c5b00ba017c00b8a8b151e0fb47e0833d06860da41b58c5f196e00ac34b82870536324410f8281101e) (ReplayFast.packedGroup 6 0x1bf6445888d117d1bc640186cb9192214a364c1830ec60ec235ac17f1ddd1a3e3268f3e8ce718fc24b85ac8ce30f5c2f9819c8cdf1b2c36485de86a71e1c0acc7630f71051e36589ec800f1a140a4833e800304ec63e800119320a6c00340c780720312003c001193204ec63e800704ae32c2003c0c7027631f400381470d121a7c10f802f195d051e0ac89f4800f031c0a38cad00023264234800709c50d1e13c8686865f22fc44687fe8647024405e41598002326409d823f18f9031e0638a8d1941001e0a38cad018e0fbc65040058d361c3a000c147195a031c65083ef018e32840008cb70e5e04ec63e869706a60c8c648800719120b5c16a8159196a316c0458273105222cc409883b11260c84002821f0cf20a4c3598fbf1965001e1918c91018e32840008cb70e5e04ec63e8353028e32b41c6831d107a228c40f882b065e316c16e8cb50dca1adc003432f8116012c7b582728647031c6508001196e1cbc09d8c7d06a6051c65682cf05960b4462d8c89196a0e3402586b7063a08767b68232800304ec63e821d00021a4c7ba8cb2843b051c65680c7194219cc0ac8c89071a087465a82d105ba324462d83f7009608cc40d88c3104e2a2210ec0c71942051c65683ef027631f40ac8c890ce6031c6508147195a0e343728c91059e316c02582331036230c41c8677069a0c720acc2cb05ae1fcc6484001828e32b40638ca100021ac40ac838d19120b5c65a86b3043905663588159196a0b5c64486b5043b32c410dc69d0da9056633a8147195a031c650813b18fa1adc64482cb05aa324462d83f7011609cc41488b310760c8c18e872d027e0d0c1a38c5f1f5a329a000c147195a031c650813b18fa086c6598001112e2144410882f02b2324416782cb18b63224025838d0465000610d8cb3028e32b40638ca1027631f400088c31022209c41c815919220fbc09d8c7d054e031c6508147195a0b2c644838d027631f41a6831b000a087a0acc3f705263d9a000c81b043a32c434e821b1966051c65680c7194204ec63e86d50d8232241c682330002012c62d82cf19220a4c0ac421d827631f41978ca7043a00bc0158679195e317c39586a906ee16a43a7432f8276096c63e421d827631f40ac828f19220b2c7da421b9f7204ec63e8159054a313c1428f570e5a0c4a0acc0c7194204ec63e834d028e32b41f7821f101e230440c882504da0cbc6488c89059e0e347938c5a800f08cc0038272828f04ec63e815919220a3c0a34159827631f416682df193208fc6444147827631f40a388b31052056464c823f19120bb4175868e828f031c650813b18fa204c40e8893028e086c16982d905b6322462d8cb50482012c37286b7194e08cc23783850cde32dc10e83e319660d0c7dc821e8cdf1cbc33c421d8276087463e421b828e20ec409813b18fa3264129823f194e322417682eb196a316c2d3882f10a2228410d86fc843b0f8c1a183771e92317a10dc0c7194204ec63e821b196e0d4c397821f000a087210dc13b18fa3ee4458821e828f20ec3e680c7194204ec63e86710436051c62f813f043b0fcc1904147827631f434b8cb70d2632cc34c8caf043a19bc02085a90de214342998c4f011209bc41688810fc602a40a38c9905a60b646448c5b0482012c653800d06ee04e40b84147827631f411f80f11f523222063c13b18fa051c65380c704a6326236cc6ed01220adc14142af813618ba0acc2db0fe60b6436c40c7818e051c653813b18fa09041698c88818f056409d8c7d051e32440a382af194d030e0618011018d0cbe1658a89192105663968cad02b2051c653832f08ce0f144f0432f865e32b40ac8147194e0c94426846713b521360a38ca702760d5c63e432f865e1cb6636848119710cbe6568147194e0564396813b065e31f2396c467027631f44f1824107e23d1464446d98836316a0acc147194e05641578c9082b3051c653813b18fa05640a38ca7027631f41ab828505aa0b4c62d8cad0116119c1f88f868d1f32d462d85a78dca106a284c8a3109913660a283711ea5106e045826e86cb18e42d742af827631f41658159848232220a3c6d91f8e05641cd8c89073232b40a38333073e0e7419283850db204ec63e8a8b151e0d9420d8c910802100c15782851fae0a9c6278cb30e061bb434742af88363244157880f118220641688fae855f04ec63e8c5f00563cdc5458a8f055d106e09d8c7d18be00ac79b8a8b151e0a3c45688c1101e0abe10f85090d2e32c41578cb686cb05641cd8c89073232b41c286d908360d9414282b1057a324462788ad118213621b2c41b028e04ec63e8a8b151e169c657872d19220a3c5478a8b0db2051c20d85a7195e1cb46488159073632241cc8cad064a0e1445688c1101e0d942848fab19610d9609d8c7d004e313c29983648e5b1a9420084030dda143c38745a7883605641cd8c89073232b40a38333064a0e1409d8c7d091a1a6401785a719220a3c396880f118222b640c882511591cb609d8c7d043e14241b08cb1196e1a6c3964a89827631f41478a888b4f05640a383250db20b3c1898f571f9a04ba20dc159073632241cc8cad028e0cc41cf839d064a0e1436c813b18fa32cc34982a71dfa203c40988c111662064412889d083622b46278c910806169c657851705a232d4400c6e10e01))) (q (q (ReplayFast.packedGroup 6 0x3bae3ac8eea9dd3192c77448bd8c8222f2653c64d194d3d163288f448a4300b42904f398d563ce2786c6511e193c5e3278f168e73165c39c414b8b32052a335c64d0cd519a632686688ccf193433346658c9a19922d9c5950b6516b62ca85ac8b6316542d845558c9e1552336c64d0cd9155e32785568aa7193c2a945598c9e15622adc64f0ab51efe32887be8f6f19443db47bb8ca21eea0f9c65303e507b632981ec83df194c0f741f18ca607c23dcc6510f711ef632887bc8fff17ec3ff4fe388a23f8a547c75d151d3c2e2fd8f0a9df7194c77d504782fa06fa0fac65303e9411625b85dea087076c3068548a08312d42bd84f2a07f13fc29e49e182ee278281ecfa90edd40ee11b86cca07300c403e5037824e020a81ac7930a7540ce2c084ec9fe705e41cb48bd8b2a1d247f9488b8ef60562405c1511015035636880d490d7193c25a85de90bf07040e2815f1f5d1fe632987f8903716745f047ff8c9a18ec2bf86668dff1bfc42f47fb8d421b5a3f1c6510f0e1f8a2d5c6451036222c443888d117622fc3fd901481ab165403685f307b222f42df85bb033a1ff43ff88a7111a21ac45f84d10eea123439d85aa81a3034406a801aa0630c947df50158be60f6403686d1202940be27784ed0d3a1afc36a502d80f613b2815c17f1ddd19663228658917b16542f983d90da240a43b985bd117a22fc453888d10d61ffc2688197091a05342d650298be60f6403686d1033a0cbc3b950278c9605dc0ee46cb8d9611b2812c14d1511408e3bf877d0d0d21a645d88689943186c6505015a02a0672464c773116a231e4648649118e1ea241dc8b3107540863bc8649086a1d6c3d4501f8ec61944388845d0f7d1fce2f58779086e1fca545c653096a15ec545501d878a406e3ac87729e6f17e479b41598ca6117c0ac5019816e006a2d0c5910b41405e329863d0bfa07ec334449d8b5627d424e870e90171d0440546f18c961bc280ac5bf0ee5404e3738f86a0230f5423649e98da227a2807c4b109a5403610286dc9ffb00fc0b54feb86fa3ff41bf480388621d541ea864b02ee17cc7f588028d93114c3644cad8c9632b27e7c325089e3fe40e981d51f9d3cde3a68f36a0171a6c343500982ee066a2d7c5950c8216ba803c067033940162298ff89dc3192c21c8ee09f7319447dc500384ca320a7f2cfe50edd400639d87a09fff16440a685a29ffb00fc1154ffb837a06fc0c183e290b7176c0df47eb90b61faa437c8c910dd3fe63c0889291d30c1c474419f806202f20cbc19f0b72065a35ac64d03f61ad24fac59513e919ce2ca86729fef1b442f7806b0962159c2694ff5807a02f2364c3250d913fce24e85aa8a2b1654320874d0a293fc6429846c9e6f16543208f369fdf00d41c14f039cb209947814fed8c861e7a7f5c8c910a622d43fb846d0ee6098c0ce4fe98c861e82364c3dd0d910d4e32684530f820d4a783c45303a23c1c7f14fe7886e101e32484069f9b17cc7e648b7916e1dba7f2c73b0f393f8e329818b03a207d27f0c6410f413f7e27f862e9fb7057c00d4fd787060e6c1c04fd38bd63b943a0872a9f9f060c1ee83ad076217247d782350386058400d48039006231c0ee860f0f513f360cd832f0edd0ebe20282cb075b0eb42ee83ae880f101c0ee44478ec6111c7b54fc7830617e40e04f6b8ca21f0c7b54fbf8c32186c2044fb988a60d4a378c1dd0de211b2426c61b0c2621327dac07b1e3922de78c88b69f5f01dc038801a9f5b1d043b74841919221027d5c71d1f0d20662c886331dca1d0440c4fa9907a22d27c3c75d0ec21a1a7c2c79d0f3e1b9c351870e9eeb183c41345af8bf216ba7b6c34d1b11216642d8858919f233c438c8a710e13dae3bd87b89ecf1d347abc6410f393cfe3268f3e9e0b0f840de4eed8eb20ef47764a8d9e0a2a3279fc7c51e7d3bbe32984591ddd3d163e08f3f8c7a19a279bc1650b5d3c6e7918f1a9e4f165c3174f1b889e1024205833310413bf6049801a99731df43ce4cb78d4208a265ac653087e3bba659c0db042922c6429885711922234401888b11620772657c61b0c5a1e821b2c59506c932b640d8177111e0774406c85b1019329e31d85830ccd3286316879c908722ec4214c99910e324645d87fa991318f463ec7810f3931b6429885711922234401888b03ba181c32c46cb8d96231a62fc65308aa3bba62dc6530d6b115435a487590ea200a4f0c5ed0c8a072c4f081dc989f1e143c18686951f165c3c18738951b19443c384590f7d2a2e06e8554951316542d749f5892e16aa4f6c5950b55278e446888a800b1b9c0024339828a0ce24f0cf01033502160bb88128107020c007808493b718f43ce48c38d361b5a458c5b90cb122b638e87230d0d22861718404912f0c942024893864a10221ddc3bb07251fce32487f290eb2324441484d831607ba3f9c6591106232440188c70fe51fe60e780d103d90f261e487f89017179c2c8880a908f216c42347f98b22179c0bb815103361fdc3fc88c9118a200c43a81dd0c0e168a41ec8c9118d20e619283b0904f19243ad84390f51209611b882185021a1a40ec237076d206e2f6865890333c6c2d148138c9610a40e581dc902316442f185a3101f3c6c772480b8b46066c43a88c50ff11fce0ee85bf0f511f8e22b87b88e5b2234405472b8ede) (ReplayFast.packedGroup 6 0x13c243ac875209545a625e80d90aa944be8b4834f225d45a66a6835f1b0d459e0bd910ba042211c885516585d207d28b1c1cd030a07ba0f1c43302f63bb40e588450e5a078a8b0c27505893bd63738ef4a2bf190c8aec70d0f3d456e2a7858aa2b300c405f51578ac2455627c854aa2a70b8c16151319dda44c4854515184ea10128a7c7810811453631487baa29718f4870514983a60cf2870cf6b0ef61d743ce90e10f3d417e0c4905ea28f036c0f851358c7644d28a2c57d0cd5450e21e8488a2831d643aa8974a27f112489ec0db03e51f363e68772a27717ec2c284f2a27311240f951378bf6161433645c18c8e12c42e051358b0619aa776c17b1dd944ce342870ea2631cb4422512f869a351a776c4331dd944b67a587dea25744ac14d828f054a33e2895d12b19c60a54702512b85120a7c67051299a320a5473f5127807e1aac117492b8bd624aa892c6050cb124ae2f285f31255137627384dd0bbd448e35f86bd0bbd4486355874ea2071a748815115851e0a6c7405113a2264452884d1090cad444e1a89112a23f1a9c15f822ea22b44546e9511d8bca22de3a08637116d446e2f286370e821d6445b51198ede1bf637e865694371d543ac8a1aa22f022c1355115869a365a889c3611b0d44463038605080d443e21e8f10a21b09d41604847908e234a7e6c1791f99442e21a8eeca07b3bac7d4cfa9204132f63ac85e50e8232f2698c759197b40f48104c57997a315c07d8d30a06310ec8185109918e220a0b9c3d900ce065a0b6c173002605b2883c0e91e29438e3bd844121c631f27c2c77b08e23e147b5879d0f3e1c143518f86875f10ec1ed83ae904b1d2c4125105807602f2881c69b0f35440622283db1fc60c941d682e1080943fe1e88fd2a00f0f6480350fd9dca43ee8418882a1f3014c81c50f78876121287ac43d090921d643a8ee49f0b1dec2388f850f7542de31990b7215143ce79e90a8a1e317740fa50ef846a006a876c6bb0d3a1a1a875cee50866072c4418f3d209520e62e585c9087620e2770c6a509e1209e7758827116a183c79e8ee0a1d32114421872d1eeb23347ba50e783a23fe27fec3251ff20dfc1be81431ff943963aa876ea1c71e7c3518f6b20261eea870c6a30e9d437e35190dd8dce1a1a1d7c325075e121286dc7870811429e06590a70a954366140840aa1af110c24250d5801e08f2390c7210e361a1a869c6a50951434626085dea0a705ec82947cd8f9a22fa867c75b10ce2332856d0ad03b543360c0807ea197023405e50c9877a1dba863c8790edd43163c387bea187060c0e250c18ef61e822a9c4b50aa51e6677b90230f3142fe2e485dd037d42f601e90bb8d5212aa070c0e101ca006a85cc7691bb1229e25888a6a16f21d432b50b586661ce2859c5c70bb6070a858c4ff0ab542be35684ac911337a46d282451b1d21c64388888a15b16f42a450ab8ac23bfa854c4330396412a853c60d03b5429625a858a8b4313b424685a0a1471b9c38750a18bb2156a84fc45f03dd427631487a0916f22dc2d15075807a12a2467c547119e1e9a26acf190b45133e2f8873b0b66123426a9075099d426e314853ea1331d8c22f87bea0a7072c82948a78196229a84bc461212b1e1c3dc480990e22022849d0230c5d3ffe39d8ffea1230f440cd908f8b7e1dba7fac537011a3fd27f7c0331fdd423601c80bca117421c844cef70f41421e3af83290e71421613f840aa1073cf441e8f759eea3b822e0c5c11e5a134a840c7c10ef641fe3b1845d0f7122ce2fa88b2a0fb100c3174827904e3ea4775507ba0d60cbc80d507983a207d283bc01902d1415e0c39056a0eb16f43b4819ca0e71d543d450718e7640922a8c6ef0aa2142a80dc3c7203541be3bd87c6a0db140c29c506b82f241a61e3819ca0cf12c42a450658a0218ba458c18d116140d64fa84972069418e06f8134a0c3220c79e81daa0bf061400d505d8c56156a82dc5ed0cb9416604f801aa0af0c9c0a550558d5212a2829c7790866101a828c60d0a9112ce2598876a09f1f243f650438de60a0a794c19d19223ca27d0c77b0f713ca6443865c9e43220c32e47b78ef61eda77fc4f90a8d3b8e19283ac98db0104254492581b63f8a474c4ff0aa9231600687de918300cc01b85ac9177063445cc0550bbd22ce31c86649163061c00d48a78c8e410a42fc5f910bd12762ca849c8c8b191463648a58c8a22c2451c6951f4122563298f209123194c77147f383961fca408c63310210f2632583c8911b10dc77f4881860223a243ec3d5124921ee1248f2883bf192c0ef465d8c8a19722a4c6470a91168e2c885a28b3f16442cf465b8c8a196a3d4c6490f51078e32581e283b7192c0ed41e18c9607823d5c6490f551e9e32487a68a9b191c2a645478c8e151a2a5c6470a951f3644687cc801b22cc00647ef91661fba3ecc8b30fb1208e453882290cf22ec4334879917622e2308c8c50c2121b6462886c90a32144452486590a22192259c88109651f9e44087e68fe3228c3f84679918219e23e4c8c10f9119e6448867890ef225433c461190fa18422e0c8790b81219e43b85c08f9b21ec2e044b390ce12ca006c7cd001941363aa8fe78ef2072c7f3504b82f6077632581dc8caf191432b4fb386d61ccc7d949f58bee18fc4fa504982fe07ba3d6c6490f59)) (q (ReplayFast.packedGroup 6 0x1aa477a85871f563a44652879b1de2404c79a8eb51cd208fc72250138912254c7148119202642de72c8e1f0486326a809c29b18fe09247004ef58bb2172477a46a98d4a1aa43cd4fab8f86222424284891f0a18f43bd87bb0e4e386467d8f6b0ec2469c2ec85c91d8a3bd627884eb024e162a762c6d11321321664282570496098c6394c859dea09741228c849d573aac7624ef5a33e31da762ce25054a346a755c29b053e33c2748c75d1cbe46943cd4e5f8d560dd43a74e2f9c5e0a2414d8e0e9c5f387c1478e7a9c5338a468a829b19d938a6152829f1c3d381e3bd87c30c823d9c80948898f861dec70c8cfb061e222267dc6430e121e7a476c033010122266528e190f861dec7b585c9220623b42ec87bb111233ec3a5879d0f3618f47034cfb8f861dec7b585c91e76440c47685d90f76452c71486a90d5633ea714c7c30ef63dac2e48f3b2296440c47685d90f761e6c703c6a70d4a33ee393858b09d63cd472f8ec5048a38a2444d1af194a38647b5875d088e22248098507067522263e1877b1ed61724881875d0bb21eec223874b0f3a1e6c31e85070d4e0d04717801700260e0c23d83e10e4e01f42c584f31e6a2222672cce5051e0a9467d4ce59c0e0a546724e559caa384c1528d0a9cab0a541478cf09ca70a541478cea9a07340c1528e0c9c7b0e0c717c145068138667b587c30ef645d2690cd21052a0a947084d219a0e0a3c6774ca58f861dec3dd871d1ed61d843ae87c30ef61eec7c38ca51de21e6c355830b22a532963e1877b0f760b5c3e1877b1ed61d843dd844709121214171823d001e00547c28643018a26c4113837513e71a9c3cd49b1a256254a476cf6b0ec21f0c3bd87bb088e27cc71786e71c32468c47682e3047a3eac00780150e120b5c062912a91db3dac4f987c30ef61eec71786e7234623b47b38315194a0b4424283e11a420a0c4d8801100321d2c0b58380994b1f0c3bd87bb1ed61d847178f8b0dce468c71e8e19194a23b418a84051ca61c9c37387610eba17642e4877b0f861b445128f871dea1d2c352879d09e213ac31e858b023a0c3c8954e539c020a3c72a4e3d8f861dec3dd8e2f0dce3dac7c383ed0f861dec3dd8e2f0dce32944768f6713e60c547b58761088e1d2c353838106fa0f84729823d1c7a0a0c747c011003205aa729c00f002e05aa717c7c30ef63dac3dd8e2f11d938f61f983ef1ca538be3cd874b1f553296652838d088e348450483ef194934863e1831521c532967b587610f861dec3dd8ca51a421b9c70c8e2f23463e2c755829b1c7138be6528d211c321f0c3bd87bb0dce3dac1688f8722061a9c7174d21994a27cc4a98f6b0f861dec3dd89f311da1e6c3a589b10ec234848d3822b1c5d34866908f6b0ec21f0c01d91a71c5f3a3c1478e389c3327cc4a94d219c323a4414a8d209c330a5c1558cfe994b1f0c4f98e1911da1e6c3a5824f04a2091471e8375045600d46524e198ef61f0c3dd8e190dce3dac8d1824f048a38bc23d8d8a9c7706ac03e4e199ed627cc47687c3090a1dec70c87bb0dce468c4fd4e198f360dd44a98e1905360a8471d4e199c320a9c75649fd8d4e08aa4fdc245049638624f9c8ed1ed61f0c3bd87bb13e6088c7d549f38f861dec3dd8f6b13e61b9c3858f8693e723b43e1879b0e963dac3bd87bb06160b0c4d8c6f31f0d23b64fe8f6b0ec21f0c22391a7216e27cc4d888ec93e70fbc1f98e8e93bf1fac44748ed888e27cc85b87c31ed61d848d389fd2026190c31e86410c3646743ae85d90bba17243bd87bb13be3bc4368879b13f61d3c35486ab09e213ac161812922b607d447650b7862a404c7df898293ff07e40f749fd862a404c7df86430c7a19043e18447235e122424290e107ce07e48d8898313630c5c4b948ed91da28044fe89ff216e26c28d8c9f711da28044fe89ff136227cc85bc56f0bd642da8d7c7c30ef60b443dd519da33a404a103c2071e7d46b63558228a34f440c36a519da33a0c548d38982a35733441478ccca33b190c14287c3088e46ac870919d082a0fbc46c895f01460c0c68751ab8c860a143e1877b0f760b44187919d082a0fbc1f988d912be028c67f51a98076089a870c489090a080c1f350139ed617243e1877b0f7643843cf8f3b2025469e3e190e39f7e438a8cecf6b0b9e17243bd87c30ca2030c321919d21c1469637391a38d4e3e1a8d0c09321193cee32087491e7627b237ec6fd0ee5467e1288dfaa33b024c8bd80bca3371a9c1145199807205c28cbc6390bea19a28cac0410035464e2f58658a3231134068518f8e7627d264cc5ed0ae201a432e8c9920d5463601f85b2a22300fc02185aca1f705ec3ac85eb08724444838d0fb0cb13f3643c8c9120e119ce2fb89f50ce61cec0a68fcca31717cc0cd50718be63bac838819a9f9b1d647e6518393da460c5444f8588fe3dac3bd8f850eba1d848c4cef10f3d461e0e8820ca30b2a244f68145230701040b445078c32186c20541899df606240fa88950c5612f42aa41898bb606242aa85070035460631581f4a2ff17dc339517d8d021b4a8bdc039007a16b2068d16301a213d68b181f303e2062427a51799f0e1ef28bbc0d301ae006a88fc03b223d1ee63dc91759f561eea8b9c5ed0cb144fe0fe913ea2e31de4884516f887e0744204516d83a207c28b5c5cb0bb6) (ReplayFast.packedGroup 6 0x1714110864f0ba619344cd8053023208f403f86c1047213ac059858a9337088c4cd893895db175c2e2848303820b7c1629201133723ac8ed4939868e088c5948939167e481c1598a151f2a0bda49ccb0115da1874328864d0ca6184c8e7853f0a2e265c49c899b21f625b2594cb3f1652481a5aec8d511b6239487d88e0967f2cfc123824915012cfe5c1825f14e12ca627286da95db30441238b94868f09b422183469423187c30987a09407187c30991bc84db19443298b5d1812280c5088aed179a118c1c28acf165230141b7837905be0bb41364b29959e194c3288463072247ec34e82370da92bb682b8b5d181228445c58aed072247ec11b82df1f160b0a576d05716ba30245088b8b070a280c60282df05da0eac1368379159d09b6142834315da2ca45908b3f027e0fcc3728fb104d9415e5ae8a03165d2e2e328865308c62e2c8d24c05940628448774ad99802094c5ac4a11959e0dd45018a1118122d74328865315b20f742318b2e95b30fa456c83a1165d2b6658e823f163128465928a0398122d7432886531406284456c8bcc9423280c6048b5d0ca2194c50891d907ba06d423191e5150a1b0412a8b5904461b525f5c1ad041d2f7e896821e9423280c6048b5d0ca2194c5088ad988c60f748ec4a11970e092454281b523b1280e8ec8b5d18120d0c1428ad91716174c2eb85c51406070c8ce815d142208d406b8060940718840d5905714052e2e328865308c62f34600824704be47e2580cc05048e2e2a56cc6510ca62c045e68bc917ae118c1278265070a2dec53c82eb05be0bb41d581ab15b22e8c5ef8bc524122bea580c6510ca6476c0d591a508c60e1490382eb05be0bb41d58c15160209845fb8bb7161648245714b0196022b7c5d58beb241304fc2d383f31f633ec418d5207a40e2e0c1258c0ca40f091c1308b90a34b30041308c229813188430f8275081a30241b78ace9407280c8ce50efa34a2c92604cc0921dd48165348255163108e611c801aa4072d3453c825d17ad4806018805300fa02bc00d51ffa36246ec17b91fd8d8208f28ddc053009e0bda877c27507220b0c7de91fa9813188430f8275081a0dac5674b5d8c42187c2128f11136a10945ae4bd584ee43ba5aec5d50bae0d1c567837506d61d2c3a383b7046e1a1c778827905852b3e30f86510c9a184c511c7c70f390d1e30f85d50bae184c1da83b1046e0ca477887a106de1d2c1a382c29423188430e864d0bae194c2e2820f0422280c0e18161003609dc06980af013d280e310861d023246ea4e4c9c91406094c5ea85131565280e55c851318112726553851316c126fe2e985d50bae17145ae8bd104a630124dec0cb159d26d63288653137a26d44df8a23139126d64de86510ca626d45088437140547ee8fd8bc9169a09045bd51fba3f62d141298b82a3f7091c11f8b54a3f32e1c54291f78d8247d6029823ca3e71b8c1374c359602091c57a4c15986a098460a51f18232084a8f7c26314d947b6013821ea3d72c7458c824314d147a6592847f17cd479e5e684711649213e7b2884ea3c711d423b8b40a34b2c741238b2c983317542eb91a4973730641238b9aa3b7478c8ed8a92a3cb2a141318c22a3c7098c12f8c0ca3c3477c5bd8a7904862d328efd1df047e092453651df94e209545a251dd9852120459747198a8a1c628edc26104c62a028ecc64d0ca6083a449c6210c3e224a8ebc03300fd475654d825916e546fe01291bea3a711e459651d1a3a2474c5a282571721474e125823f16c947465a68bd7048a2dea8e7cab9048e2aaa8e6c47108e62d02829c75b20a5472e30985c506da0dbc54451c9a36a30a28e3c46908ce2f224e1d19d165d26f632989bd086210bc21589b2937b194432989c3141610a44de49c38ca2194c213842d138544b689680a4a38b30742358be6a3872c942358b2ca383083c5a051bf9eca02928dec2b50f4146ee0878faf04ee027a4dfc439086a26fa8dcc64d0ca60c341084a238866288a8dbc46305a60eca1fbc3f7070e0c728dac6510c9a1f1a50ac64f0ca6023450a51b38d8e1ca28adc6e504dd2856083915a939f014c00d49b78c9e19443298a15139e10d44db4a158c9e194421b8433142928163278651145a10e450251b18d76193c32886e70e5146be1ee81c4a34b0f6c1da51a38386083a8cfc5eb0cb946763268653042145d62348c28a2b7013c075515386f21e828a5c3750f410e461c88c0d1792095c5aa46698bfa19a21c8c39117ae096c5a6439184a609845b2438f872216fc1c740a7805212447ad80a69ae3452c6b8835f1c4d452e1a7834d1ab9451e2249146994f17f41028ca6a28f07f48a350e381d23f8a870c30f0406120a526ca4d149615945284a4d8ac215ac52650938c86424a255c4e50d3e00dc25550138286025400d4fab8bd219727c2c5f900ee058c0df47cb8e5e1f2a7b5c0370d3e13942544ef58dda1a9c15a870e9d230acc01d80c49c330d041c04e079c0e38c4700824d18fd381e703824104b2322a703cca904863982652c10905e5222632180c48f773dac3b087c30ef61eec2238ca5111212242428e071d22469c70c8cfb0e4e3e1431e86a91f563bd42c390130e9643841f38f35036a3ad443d8e68a0271f0c3bd8e1919f61eec444848509123e1431e87271ed61d743b08e07234e)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c538802b0c3e184c58591c315560b4c4e18a03007608ac1b78b7693870c7c2328b0b23862aac2128a7100562a9c4e14a118d4e1aac5084a0394062a145b2824117212a16127825b1689280e5c18c0d048a2d5218fca7108ca00ac5018a93063e119c7e88b2c863f2a4c18f8a70940729c4232802b16a22cbc8ec81b5150a2dfc5ac8255179a047c5014b7f8056187c309803b06ea2dee1158b778d4e1e824fec03b13f92d4623286510c9a2d443e38b4096a311944da83dd08d229c4328864d0ca6084c08f87c717cd2ba608f82109527471c5494ad995b22f32553c6a11f05270e3288653165e2c64596846304820eac58e431f863e047c597431f88ca270a10ecb1517fa310c5cf8ae9187e04fc397804b0d6e087418f429197820a445644a7d94fa2acc14d8aa694fb0a9414f8b4c94e329c453e4b3f804e2f7a53ecb3f14ea11945a88be714fa2ddc54d8ac90056187430985c5233a04ac6198b7b16e60dcc1ba8f4f162a310c5448c2f0a721674289899496f7090c1698b9e94fb11943268653041e11946148ac90056188430f865307ba26d4204836714fa0a945b94b778c9a194c0da812504252d4659f9175159200ac30985c5053e2d445b9837306ea3d3c58a8a891886282c6174b51847e095412b8b9f153630ec1d091f6967f29d4585ca7116152b06310861f233a0494576836d15812c2e232802b238a46740928aed16160de41b68feb0d42307454d826518752c2e8ea8c1c9603072c8134af58d422b8a576c64d0bae194c2e291a295c700d41154ac195562ae6166840c9557175432885d70ca646da549cbcd08d63002540c6810e1d29f6497842d128929e6497880312a929d65a08a7188ca46d2536c02b0625282e2ce894e9407119418949238d2e47b23eec54512050d1e58c8b1d04822cb2136c6210c3e3c42015c02b04da2d02015c02b061646d2136c02b061646e2015c26d068e00ac49183750fba481423f8a9b04aa2dca4cdc27904ee08e4343493992722a4c12a8b649273095c8f74923868e09b4309861f0f3a11fc23987a100562c944918fbd1272098c53449398056266c12a8a9292470d1c13686130c3e1e7423987a10056477c10b89391336092c1318a70906746cc179402b80561f7613691e9068d1dc613b801a805709b41a383db0fba47dc3b8802b0c3e184c419847308fe1e8449c8b18906700ac30f86130f391f763ee8347239a09b23eec771005609b41a383e107b618842eb899b04961f745ac8b8704420d9c1b98053029608f4505827704711f76015826d068e0f6c3ee8a1510660bcc17c8053106b1b1c11e48338c3e184c15b87a08fbb00ac3b8899b049609b41a383db08ca0a14536827714064744553805305c22b4c0788309106a20cc41d87dd14ea0da449180251f6d29d65b7834307022d44019872f07de006c09c8320940700ac5014a6d84da0d1c1f083db068618842eb82c104420d9c1b9814b14162aac4558b769417014c11e807d0d8e08e406982f893370d0c5b28c2314220ad415f899a8ee309b41a383db042e26cc23f84e280571dc41a3837504da0f6c271802a93672c6411f8257163a47dc59b492395e208fc12b8af523ee2c2a3b8c34704da11cc1bb85d70c420dac0a5837507c21d2c3c982c9142a48048e88f9505f5138e5b9823f04ae2e7c8fb8c3a80570d1c1bb862106d60dd439d826d07c20f6c1dc861f221e11941a18bc515f6479c03186510ca60fbc01586cf23ee2dec1c68923141626cc3aa85f302ee0674197877080572d34015828517ae1a34271821e93372dfc5db4939856a46c417a434784da17542eb8347072247ec36084ad00a608f422183b1064e3e2c16182c904ee00c400d45a78a6e02fa256c4ad0b4e2d3412c8a788b4f097c1298a6c895b2f245aa825515010d1e1368465050a0d0c1a384ad056a0afc49c85a717562ae4044899b240e476c029823d0d8e3054372826f1eee20c418480f115be0bac45591a493372bb48e98c1c8b4f24e425682bf056a0d1c11182850686098412f824714fa29d45c585a711d629f449c84ad057e30d48e78939167e0a141a384ad057e098453e82b504be091c53a834304da2e2c2d384651f120fcc4cd91cb06de2e6c2558b010b3a0f144b745a7a40e2b046118b0b05d60bb40128ae3182a3edc7be85a6971710945768b7f91562b02576d1b11f7a0bd253aca7516ee47dc5db4a7d9272091c12f8261095a0ad41a3861f0c4209b4887836d078a29f450483f107de2e9a53ec61f0c4209b48878aed13360fcc4b4499b97de29f45fb899b16fd2bb65d78a7516ee2edc4cdc2eb23fd24e625682bf056a0a141a18bc917462acc044893906da0de45e28be30e5e0fcc135882910760f1418e4939895a0afc55982b517460d1c136846506863e241f88bcd1792175c2e283d9078a2f9c4878479038112b61a3861f0c4209b488785d70b8a28441b78379095a2f245e283d9078a243c4b483ef17ce070423c8bcc895b28441b785d70c420de40a58223044224e44cd8b8b058a2bb4059874d09592bb611c8aed00352e2e49c8a1106de175c31083790296088c110827904ee08e4594c7470d0d266e49c8a1106de175c310837902960d1c111822113360b1413b8239047a2bb602986d523b5266e1368223068e28441bc836f0bae18840a5893915da) (ReplayFast.packedGroup 6 0x3c5a592c18100ea06fa590c45522d92c763b1875d067922de2f98151116d2c660c5845b03e52c2e06f87270ab12bee2be86670b8e172c2aa862b03d92bb62f9900695cb17cc83d48f58dda23d256cc69d1f292b4e0198e3a959f17cc80d4ac18be641aa55cc6bb1f1527fe0bf89fe954702447484a9d806a089a41cc3db10712a6e0c5909e952711448734a4382fe290a103c5fd040d2a161bc9126917b17dc45e4a6d8ef210ac8394a698f023d9a522c32d151d290e0fc8cb48aa316547aa44db8aca12c42a340998c5e02642a8405580aa136c2604a1583a2194c3c086430c5d28463e29196941b112c3dd4a05861e120a4f3c43d090527262fa863913d927163aa9170936718b43cf487b990a26cc43d8e0104aa322a4e1ce531a0526fe18590d68f5310dc3d481dd8b7e07724dec311091526ee10b82a71a410ff61fe862e936f1e043cf49398ec624e24dac07b0bfe13b24d9cc85216d24e60c185de91ef062c1da48f585621c3a477c3d7231518763aa90fe8c0b17f47a245d5806a2dea271c6050c1e32b2256c5f31f52406a194c32905120a6c5a44329969a0a3c5d1402b863e087419491fb23c20f6c015847f136500ae015821d15260ca62ea821d06520c7c256847f09c5175610e83290721138e58c8b4516490e465b98a9b04aa2f9a194c31f06520f6c10e89b308fe138c5f3432980a623bc18f821d0056175432885d70ca60e448fb86c10886224c1d88483065223dc7de861d1ed626fc47a84e9139227944f789af086e2b6247acef9070606ac476461d8c3a184c29f853d11ea00dc093807e91ef00ac30e86130062046403f84e909ca030c77b853691df0c7c10e8a7d071623bc1ed84ad0722110c50a91b111261b6417c48ef843a0e2c53e88f711de0c7c10e803100a647dc03e83e1072123de10e838b14fa0c7c01585d30b8a23dc018811d00a647dc11e83910cf61a041f0808109d614cc38748f7843a23be7de893887170e2c14d82a717b50e2e5a682a116d10d1e34f86d4863f087418f802b12920d1c53e89c311ee0e2c4db8a710232478449c8b2f0d820a2414d82a1065a2d245b4828120150e2e10e802b063e25241a38b4d051e2e8c47782df23c20874015831f12920d1c53e8b4d051e2e8c47782df23f60e2c53848ef843a00ac18f8949068e29f45a6828f174602441538bdb138623dc310861f08120cac4da89bb1f5e12b41b488ee936b0874015831f12920d1c4e188f70c3e18842048a7d169a0a3c5d18091233a26d2477cafb063e174c2ea85d70c2617141b58a8917c623bc2ce8bd10a5f00f4352852e936b0c7c10e802b12920d1c4da8a7d0bae17144de8369033e06fa4dec02b033e26f24e1c21d00560c7c4a4834714fa27145a6828f054e2e8c4e18bda938b0874015831f12920d1c53e89c505120a845a489c316d12716015831f053625224e1c6d9089e224a4dec5d70b8a46740e249b58c9a194c1098a7091ef19443298463136a23da4ddc64d0ca6083c53849b7868e00ac18f8949043a467453848f796b20a6c5e6438b8c9a194c0da91f0868f0d1c1c548f1a36a1e72477c6510c9a194c5228a43138a43ec506438b80560c7c4a4821d142208ac01d803f006a2bb4592829f15450d1e1ba8ace843b0d0c328864d0ca60e2c16982d905b60d1c478830f11de2ae41b3837306ea118c1c287c7043923be015831f11e20c3c4a4834707160b3456088ee91e30e2c8f18a6c91df2c8414a88ee868f0e2c478846f08ea0b4c1a348f58c3a184c27484e50a7123c61c582cd00560c7c4a491b515090e2e478838b239123c61c591dc91df2c8414b828f16150e2e18f838b11de194452448ef87160c7c32989c70716109418f843711de224c51048ef8872283a1c5c8f5084a00ac18789c311e223dc60c838b086e10e450288ef137a11ec24089ba8717109447b8c19071523c64e188f511e223de1658b2109022f02478c30f084a194460c8a69136e23c44de847b0902279a478c8f7086623c24dec9bd059e2c824dbc64f0ca226dc5164a698ca2194c4eb49e7805626ea4e1c6210c3e109420582cb0056279c4dd8481165a2c741268241049e29a458c8af5166d26ee5cf8c1d049a090412789c28717194c4dd89e7153a1204596838b16392a7660e838b173d279e23e847b168123d6310861f084a09a420583f10ca228d401586210c3e1094134840b15a60c3c1f88ae513ce2cec54e88f50c9e032c5154b3b8872109416a8c1914112c2e58c8aa313fa2cea572c65313812b4e18f86210c3e1094134840b07e2288254ec28f052e0a545698ae513fa2a7253ac36d08110c7e53a831f16152aae37c868694e32c9414d8b18863f2aac53884650c9a194c5748aab14e21194015831f02360c4a18fc31f14e200ac5b24ab98c42187c1b38ab896cb2c7453491eb04a22a9c59b4ab99572102218fcaab063e188430f82d30596102a5aac11b21f12d46029807c968b09545344aab95562d1418f8465165e0dac19283e916a206d44d9c9b316492d4649c86c10c3e184c7c587a0927324e49014b2f8c42187c5974b45863e188430f8367165f102416f840c95571194328864d0f8e00ac549cb9f17ce08fc124824b13872dcc54d8af518750c7e329865108ca0c7c23189c307ba19343e391c0950b2f041478b72940746d43cf49c388ca)) (q (ReplayFast.packedGroup 6 0x2d16039873d831a2d1228ac9910a2a1cf480483d70f8e3772804c781201245cc5eb8ee50c0e489c4d288bd133225cc4f089f4a01317ac1eb888710f23244804814d239226940a88964a393115c3c088bd0c8217dc544873b0e8a1dbc3a88bc1915a1efa39ec9910a2a1cf45e089ac9ff33b944d3473d8e7a2f5c7728999244a269239ec5eb07ae221c8e4897302ee221c648819d00c640240a688831e7a115c3c083250ec63fe43389205080a07240ea88a105a20ba42e585db0e7a04b42c080c5154600f49108ad909e114561eb81770a2a260c2088baf0826204c5e4806312863cf417f91e511062f5c4af4ddd87d63772913cee92392201a4f0c74523d914561eb8177130610a45d7841310262f244f080631e7a0bfc0a688830a2a2f5c772899523ca253a912c74d13e947962c091e49fc31d347f0522385a2371239ec1770e7948861928380a43f45a445752158a06485290ec76308a643141db82e3081d0d1e1a384eca4370be490cc0590479485e13f82fc90e71a9435189ec901b00e40b541db90e620340ed48e98aee23a2515c6db0da237ca512ca250aca28aa8f3c3cf23cd48562c084970a71484e027801aa42317fc2c084f2a24b44948394b7b83a62dea378c42d02f61bc2907c5830d1d48361408404a417115c8e551c982ee472239ec1db033a032439e520989fe15dc29e468d8d1a087a903c3e91bb9481622b9150865f0f5c03686d1065d480e0f0846d01920bfc09a52018d32087a450c453064a431445083b6a3ff113c8a851f987d247c67628dd6a3df45ec05f4045893e23048bd9111008947b64568670a3d704f44ee4bc18bd610c43aa81771782138c8f4c88323b2101a8f3c6d10ed9479605c8136a3c717f433351db8eb205ec8ed51df8a020a0437c51db872621144f1872d23b5477689688b5117e3cf44f191db9dd247663038658a23317ac88c47cd8eb205ec3e651d58e821db2847c5b9211d474e3938670a39f1d641e0842d02f60e5c3b9824b08d937c636d8ec51be1473624684eea39709d428351c98eb210b489351c787aa0c1c23651c5885a28228e1c48f238146be21891ae941f0f1450747cd89621f328e0c5e50c6e167a8dcc1811f5946de5f7862ea367301c5e380f915b9350668d8c9f01de35028d7c755118e16e479850458eca41128d2c64f096a165c3af85dea3470acc06051979182070a8c5c76308a64312253c6a5094d431e42090c696531d2c59450c7916a2cea3b5c755086e1de482b9073119a21e41ad876a9fcf1d545368fe7119a16e4863516d9ee245b42544f319e621dba5f7c78717de102c8bac6f70a150d962fa8364a2e3113c205516d8d4a0b0a899c78108163c4c140870ea1af1fa40814775a046435a338c76308ba1efa197c775065e19c2071c4b501c544b63ac83c10edd2cde27c8b36a24f0f5c43c8c9110862b3c3388251072d43fe124846ca1f31d2c3a388aca1df1d2454450e78e921c2c3d04bb79e7a20f45db50d78f3e1e743a28ef0a19304dc2a7812ca16f00ec66450af86be38d2852c66f0479427e31385de8da7448c3695091876a0eb43af833ea0f7010c857506b8da2415a354c6a9094d415e3aa8779086e23227bcc67d1ef1411e01f822ca03743a421c8392a00f13a436d5001807e340a71ece3d06f93f463b2875f1de13ec639a87669f5b12e42a84fa98cfe44ca7d0c6ed05053d7e1988f5e9eeb05142044f6b8562141a7aac6a7045930561858c149e6717242e583b08a93032c2a44f2b809e01f2775ceeb1bb13c5e2f285f312593c063558ef985723e0a775cd53032a31c276ac44306813a461d583409ca717143174e3b8d461a942d94d198616120a39ec063026912ce39e84b29a071a9c11740d981b204d2060c091018109ee13d840a99931aac1164cad900e3dd2642c3c70eb221e44218eeb07261cec18a837e98873a0414d8e12987f12f42ad4c358ef61e7a617c27505f130a63aa88b69847193c25a8550983b09d417a40e381c61564073801a98330d7c6cc45418b9215025c8cb911d313056221848297ab0bec5ea82f89823158451f4c0d8bd61964443887919224242604c4f1214a13ba602c7592191300655c887a97fb10141cd82f497ef155c2ad84b50b1d2f6e31786ef17b52fbe32887871e66102a5f1c30b09092f6e393850a90170f4440548ff8ad623fa2d1c7410b4512763d085f709392f5e31a917297a31bec8004bcd918206fa45bc1771fcd202e45b85bf10151fde0bb87550fee2f0679e883d17812f260e584290de1202e31b880a978b1d9425d8f2a8fef0f5c2f988b50fee1dbc1b188ee918f1d54218846d0de2214c30788c6978310c45dbd0730c1e409a365c42b0d9629b25d7c42902ee2c04780867097573cf441e81df0c1e41ca5d3c44f1dc50ef61de8a0e97371f047d04b959c420a3c73e4b919d121da474e4b8b8ca21654320877b01252e1e05780b500352e0e2fc815f208d26762af856b13392dfe16b82d30f7d2d1606b823516892dee195814a96ef170c2e881be96d334642ce8cc8829705f40a54b659c360a9c7594b598b8617440e04b4d830201825a4c48f0da23b5242dc5c710b52d1625c80609683013c018807e967717947d64adf95be2b742ef4b378b2218dc3084b2f830646ba3b6c76d0b6e1dd2596c38306f61ccc1a040e381c6) (ReplayFast.packedGroup 6 0x1c8c3df4547878e3f3465645158f8e1e7a27ec63302a21d0460644d58aca28fa268c3d9079e2482026c04d1319133601f817087eb12fc03043c99032260a197c74107910c0645a83f5117d05d687d890e81ab16b482a8a8880cb113c617404d8602013426186db00ca0f5436880d50bde37cc59987c70c7a17f4333857d065e1cf4266875502ea25ca266c5ef0c9625d43e689a0865f130c36d86d1135a10c42278de0860301941ea804d0da217bc4d690571305099e3aa88c8833b00fc113406581aa18143bd83d5009a1b44261819d0db6375c13383e308a61d8c3df87110da217bc26189a912ca1c9c28a8961133e3eac28684b11106221c437887910d2151c3b9876d099a403c27e87570ea61cfc3a0806510ee218c24a42678da2130c36d86c912e610b422b8de0833b03541ea804d0da2130c36d8dd7033a0f8c4508982833b0f5436884c30db6375c3028f3707ba260c4d489a521d625ca06ac91d07ae05dc02684c30db603542f786d1100601b4814832f1bae2ebc0ce8ae50b761d5c3a983eb07d21ff44118f2d09a21a541a18c6f098626141928dcf063a20fc09e87d10faa212440f8743084216741808d5104ce23b4023823281ab013406a87c1098628aa06ac0d507aa0fac300804c81ab03541ea804d09861b6c3bd8ec523f2114c3b183250f7e378420284692445035602684d51236219c32180d4914310a422e8de081ab247406a88a092c3161c5268de8914316ac0368633175e28c226ac04d09aa0fac1ea860189861b6c8f844d5809a130c2e585c907aa135436d88a123f1135602684c30c020f543a683430b36171c36d8ec51be2246c26a88670aee2c2a433c91d0b5601b431a8baf12f5135626a850d10cd246e48d898100da2eba433c5ef0a2a3eac443887910d21dcc2dd8753099a134c01188a28a2b15944cf44d58986161c6f4899d149a265a026c04d0c7a1b744c8417582f632b487488c710f221aa026c9a91322013428a817510ce13544b090fb12e525864b38ddd12e91cf6216843112e9135643385ff00f6060c0df814d0e7a13542189172896717ac25944d58bd63fe44b389a7110a18cc3a084d48e7b060c433807b117a3e14116873d089e1f1c6f28d990862259c45782191e262552433c07b0bfe2cbc79b89730bd605ec21690fb0c8a3fe42d0c883110e210443c91ce89f70c3413a82f282eb1454026899109f605d44338515009a264427d85a102ea17ac2ff807b12c23ed40de85db02fa05c4020803f22d613b46c486cf0aba197444388790eda1dcc1b0875912ad25860268515132213ec0ba83e2925305ec21681e082eb0f5403d878102ea06f40b08fb502fa060422b88a482eb17fc03d845712c2003c0b090bf037e43140ba8723047a17ac494897292c319442ff878108ae25840ae81a306d20ddc2048fbf080a189c0ea8f0905023f0c2ef87611f0e3e2c770496188ae17fc5bd8b25114924a62168c6b0c8a43fc6d048a5803622bc842486787820f2c4ab45a18a2a264402684fb0f023cdc45e85a08de317fc0b180448b4301ec1ea83e318d23ed40de85dd02c608b46c4824304aa367c5bf8dbe89f717fc03d878103062cbc0df84fb0b4205c401c803f0de2259242bcee513491bc630886b9861a4432308c41712a516860a18145243913ee0c184530ec6431432887810b2a22f432085511f5a3e1425b88af0dde487419986868967214c42b83f5907a278c89243938eaa3f4a18cc759218e3bb2026c515132216844c088a50852072c03d864b12e205ec3ac83c1215244c43788805100e258c17f8ef310f2210c79b91e507260e5c4d1899707ea0c642c885e50c6e1844433912d09f613e435c804d096522964c085ff00f62cbc80445a18a2a26442d08983125217ac03d89790c6618d44528f3712fa0f2c4b048a5914a0f044b749798cb21fcc44190f312e924a62ff807b03062cbc7da83b9125218cc31a89618822259c4b0895f231e3f9a494c7f30822259a2d0c5150b4224a44bc841112fb17ac4be86330c6a25844ab895f231e47724bec65911063cf4854895692f301ec79b8979114a0ee41e08fb502ea204c79e88831dca25ba452c1cb12fa229485486f108263cf417f888323ca3b944a748a58852072c4b78633114a11b420982ff23ca25124bec96d21d626524bcc5eb0c6a19644418f3d215225ca494c5a10a2a17fc03d8b2f103310444b245a18a2a20642d08ddd12d1168628a88190bd617fc03d89591e6e24a44bd858112f2220c442888f1e7a3c6442c897f0c6625f41dc8fb5037a176c0a685a092fb25ec2c091c512d205ec90149799dca25fa494c515103224a41e08968925317ac31a8659111e216444388791106210440c91c508da28240bd875910d70e5c1258772903317ac2ff807b030606fc0a6892910d620644bf486b8bfe1d8c0c1877b0ca201ec2ca864117063e142a88fad10d612bc00d8b8b12f248544bd497992fa18d432c888310de407c855492980f617fc59789f68a2b14544bc863d0dba24a24bcc5150c7a1b744bc8b9b132541363a683649e8b0c948ff49939006264a5cdc4571e8a17245cd497982ee145431e86dd23b625e48268992a3b714541eb87c12102481a8e4c745216945ce22787c71bc9145628a89a8a01310444b145158a2a24726eec3cb0bd610b48ee835123b5))) (q (q (ReplayFast.packedGroup 6 0xd8c6ed441b8dc6106a336c5fd0cd928be36d869d1f660dac39986d5224617dc3a74a27850a1c3a26ec4dd0db5286e2e583a700b928661f783f31b5d01760a3823d00ba177a50bc43d22a1284e1538f48940f0054008807e940328041af8361069a35d2500ca01069e0d8c7154a019ab60d446af49d5802a004403e49d19a420aac14b8ce08e6b1cc439a838089cf139c36d40cf819e1f9c41649cd802209dc11545858b0a17ec3324669840a19a24dcc5ff1f86006c03a84ec934707340f646038196180c86b497d8afa25f2476c07b0bfe18fc24b917f0b021bc4276815f1f8602c483646fd838243340de46458eb6406a24ac2930dbd055e0ab88ed0929054e09f81528633090c12a8e5c83c730242c740d981b235841a78e2c81b30d7c1a68d7681a30dc476e40af84060c440689143015e034437e847322a102be06886fd07be0f84057820300f617fc0f18319037e05f419e867f0d0603647cd86b88633080c05786fd07c2078c068814502e200fc35c41e3816a3eec4e840d18dfa034432283e1040e2802068c2030dfa078c4e8814d062201ec8f280af0c8a02d41ef83b9134611cc4dc80d1040e284c4e68a270632294a4d1c203226e191403d831123ca265c10181e30dfa02bc4e8814d0c8a0f7c4d149d180f617fc3d581bf02fa2e1a4d1d1370772274450d911d1345274689b80b523222744503911b145d27464b8893d0632268a4dcc20307be0ee423980d1040e1eec4dc8a1b223a285c517916714b9078e37e83e11bc201ec1018311026e161409683df0c8a078a4dcc9b9139a27444ea875b2239078e06489d303c628625c1c14303ad1bf6101807b06223c740de817d03022e1c096917702c233bc87046458bd6080c03d831123ca02bc37e818102fa2e1c47381370aba04b40c18657110e21e44d285eb12e619144b2917702c23c12473c6330c6a265237ec20300f617fc05781bf029a3ed41ef83e1062247941dc896512e6266488d89a481b301ec36a916a815f080c03d8b830622479479480b5015e2e1c7e187ab117a190479388e700f6080c1888b8701b206047da80b5015e3f0c8bb8b4d0472408c3d0879d0e0e0adc3e184730e520be22bdc5eb0df903662bd80d883c728040f18a329e5301ec1018311025a2e0c32086f122ed3c9e03d85ff09da13c408686d50d822d32782c20300f63c12790c1ff0db9277e2b780a3175e040e4ef81029dfb11640e890951e1a17748b24ef39eaa0b14113444d889a1eea776c1c50382013c01990129dc300d4761c6a1045939a62cc859502e138d60bf81f922712f362fc8163179937c6399833a9bc305fc89f4ddd86f2411a6e7c1b500f933be67782e5058133be01f8f5505ca0b12671ccef19c536fe22c81d1151b1e1c32891b689a707443c38a8c832717c42de819309a501162fb80448deb1bd41414da19b4238ac1ab8ec29b430d141a68e349b1b17cc1eb876e9abb11141ed8486814b00940524d5186ea332269ece171c62092c6fe4cef85360a9c1528d1699c733bc15082ab19c533be710829f19dd33066cb8d470b3a3632658c66f21a1313e3bd863d0f821e721cbc75b072d05568278154975f18d42b7865a9683050c0b44b258ec61efa4bec0dd12fa07fc30b861b0aaa176c0f6454b910e1d540bc842f224d076e2b486031106152c0ed4afb82fe07ec0f94a418026003c19e8683047928b66bd83611ab9269e21481cb0bd62ebc81389a71e7a04047904a1f989e47b2433c867086e10a45204867943e10c4516460390de3cf443341db8cb6197430181da83bf15a40f0888303bd25f60ff8afa914f074c4be459f8bc6167a404c75f21691ef60838b408f5717fc59247a9878e3f32339c3c70ce5181e2b388a68b7342843de45b58a021be22a4c1cb107a3cf43bc87a883bf032c2b487ab0cba181c30185b503be20242a441db8b72076a2a5c6070cb5076e06581db0a9532b6393860e8a9b032c2b487ab0cb6109444187bf1e7a21bc388854c98d715c47d547ab8ad2196c0f088828c1f115c86241dd9e7a20f43d587ad0c1e077261fc2c51eaa0b02617cc2f08f611fc7124c2f9c6e120470b4c0d84ea0c341624bd186663d7a5e4ccc101f634f25dbc5cd0aa92e6e393892096f70efc2364b3384fe027a597cf1505ba208a572c4ff187d135626a8a3689c7019c83444078bda05dc21c875b20e2138c303840683c321bc79e80cb03c2077c2de90508b4717ac2d143018bd60c02518c4e302ee17ac3aa8bb723d114668e08bd10a3128ae01d91a2941306040e149f7a1161d1c343874b2115269e0bb83d71791267618281029327165c3a7497d8662052a4bcc235174d258603a8f1e9243037c48dc5770aaf13fc2ab486b8e1a1e82322c741180916862f583c1085a05ec322846d0eb2168432c86071dd2201c43c884310d5168e31985a28a7714ec29e85a9213923b63f888608b3f18cc2cf48c98b32165c1a048bf8c9e3f7a251c4a30b5922862b880691e5121de04186db10f515362a68569214d219e06590a70a9b16f42a6483f8e4e208e27f85730aa5207e22b87b88fab15a431a865711063cf443787d48ffb1a1c7918f268fab13e406590ac8fa3126429b47cd8e221cfa3abccb11c8a090c734475388ba2dfc1da473f8ef619c239ec5d103023bf2325c4bb0bbd1816227881c8c03) (ReplayFast.packedGroup 6 0x38c622191f69c033bc47e88dfd846e0ed2404c03121951c063c4880882af1b8c431889f0e01029e34a859d014e002c0ab4899807e0dcc1134003913222747bb8f4b23e6000c10f4ca99c6209446fe44a38c7e128a645cca91c023c0c130825f191538066548c871cae098c7304ca99c023964124824b195139667008c9504a23a9a700c247049e093464d4d3d9c023f9c69e8247049e387a700ce012172094c12d8e589c0337f46fd82611c013f9e11f824521d1240e2b089029aab08a4113867d00220a0a3d7c7271fcd16e6230872701d216e47f387af1aa941762ec905c90bf05c400d818110bd44fe31e91378cd644342fe820aa19f1e4c1c1506993da0de42d64eff86da0dbc2d94e7982fe433a5d3c3dd174d195e10491368b77008c6e345b78ac218d42db85bb0cae21c477f4b21a0d22c82606c0b90e1a3032082c0670209383673c829b1c1944f60fb817f2279072e21381caa27b118489e50cf83ee44f2713c74d02d137962308de4963307dc58c4dcd83fe483a4e8ca191b9926ee4dd89d09b433684713835b1b4142d60bc90cf2041072e0e588748b6317e42d850ada15a42d289cc1fd1631449e312861f0bbd44963098615224526ce30d89b2946b1e048924429885228d2892cfbf0f3d199631d8664a23b0484061511b8d461a1a886c63d0cc943fe3b187c6a1e70284162504386e63b6c1604f8d81e2311a18bc3171ba927ce1ba89f304551ade35b8f8c839f07f432980db203e451c89f830f2086189c0e785cb0bba017434086c705060be2821c1fd01b6407c8a3830f05e60bec0e790429d8f3b1c76783891ce11d6e32188be877710d43ad83bb204143c60ff901ea10b421442a50eb8f8230d26f9c6db13d237ca874c2411d4d419e3a39066908f18ac29b43bb908e0eea86bc25115810eee0bc8317077543363af8333076116c60b285b0a18f0f7c86147538ec61d4a2a3c1770a8d317e0bf81f718bd3e960bf80db03d93c160e88eef08b2177426981f099630f6c782440f9f4a32c20e3c1c7081d034639980d09b4f369c12d8d80906f1df441b8fa89edb3db46e550c58d061d9419f83b0a17f01ec7da8d77037a05f48ca50b99cc2095c72b45ed8bda138e0bc84e29123466c8d6879a893f17dc4f68a89093e22427eec20922893bf677e8dfe84e700f47ee40cf811615140678272a14306440374f9f8bf227b237dc2511b3d008e14b90b90df60a146c18023098642fc6d890a11b5a422c01d82a11b523e7c11383731a91428637d90b91b0643146dc828521162a9c8504f9f954e36d40168f9ea18b0a14355822b0076422a249c02d092542fe85c8d83140f0a147a74023a172360c37d8285004636d4553908a804742e46c18285004600fc54282271b720dcc3b48dac8047281c63290b91b060a147a78db10992008c85f86fb1a92422c7cfcf4f1b621a4401d8f01044e36e41a1859d092621847cf87430ed21cbc6d683671b55281e50390bf854236a2503d0b91b060a1401a86fb2116046c50380bca1731bec856508ba116334414b8cdaa16b360c14b8d929bcf16746f350af85b61eda856c2a7051e36da853c1b107d5427614a82a51b05265684e8994a1431da46da509d8146241284ac2951b7537be6fa90b91bdd422e15582951b6d421e6de9087053e0a2466850879b7a36a414a8cd29b7b0a1406147d38b3a00b409f872f06aa1f4a451cdbd0b3a00b4397835511452dee1838b7aa10b1d64893507d83fe2c62838c0e111291ea60bc87a883bb10c40ee4ff1886207747f8506d8086463258cc0db163141a610a821102fe41e25bccbc717860e245bc442d885a10cc51050678efa421a832c6430e1a26da82bc20f00994156188905183fa120a65ac40120f916e68a685b88333080465a85cb033102fe00a80bea09f1f143354105860e0412267c56720cd06661008f3e8327133c0a6819703321da40c950478c8218ba0f7c1d102fe07dc0f7502b82fe115483c5029880a102c0e98fd48207040c32d50278df22ca2463c17707ae231a80fc0db1641406e1878488a01f176427650098c56186c2c0849b016e14e26eec6ab1bb937fe0e8878708b2102a3abd0091bfe09443ab5009842e09743ab4ff987aa1b443aa857a9fef18fc24b85369fcf118407487bf0c5218b42ad85db03e93f7e89582c112913c16192843b1dc63c1420242af9e8e1bb415782829f9b1d3432087c5116627243cd879d0d4a149c3bf870e9f77023c05f4fb38b2e0cfa7d6c05323ad3cbe7978ff691f722044a4830311f53d6e66980ef18cd2f7e7ad80aa9273194449c4bdb85521a4c5ef473d82fa1cf23d8c6510f622f6a59dc75516753eae79286da9f0b004c1a04a2d945a0d8c8574e2786c2389a7afc3511b413b760a28edd08760cfa7a4c01b04f722bc13d4f2d83ee40aa794c6430e1a3c22336c1fb0cd93c9e0dc81a70bbd110622087ba9e0b0b2c2414eed9812103272ec18b088607e44ff848303e63bb416a85c9076938b6185848a9b5f07446d74d619ac206ac6414e2ba0ca1a1a6d7c4551e2535de0c080751e39066e0bc83c7033530be6178d989aeb3e1c3db4d55a1e21efa690c8c101a933be05980bb003533860c58cb383de32cc0fa4c09887a0a0a555ce3b0b662a2429985f720e929762cb86230c4a2aaa529ca531a9e0d6c6aa4a5386b2)) (q (ReplayFast.packedGroup 6 0x165c3128627057a103419e840b073210ec1098ba1175211ac57b835912b50af62cc8079168e165426685970b320cfc5d282bd175a0fbc57b834f12b10af62cb8599067e084c5d08079168e0af42ea82d517520e845ba85a7006a092453945a7842601e47798b4685ab2e941098079168e0ee41a285a705a90af615e8aad0bab17545398079168e00ec1098ba11d86098c5da45d580f22d1c88f803b1dc217545d48079168e332480a45d580f22d1c31286151cb21e8215ec21300f22d1c05082bd05ab29cc01a8ef2857b165c2cc833f174a0af45ba82d504262e8414f80a1128630fc131800f23fa2ed22d3c06300f22d1c2e885c31752125457b81c3032a243224ac5950b32133215ec21304922e82109c079168e189c31285970b32084c15e8367067e0cf41cc840a857b084c03c8b47057a0aec3128615229601e45a382bd174a0b5415d8bb905722ab47cd8bb10a2e18543118f9b0a7e257a16ac079168e0d3c1a88af71bba2ef2109c079168e0af415d86250c2a1e845d4821314e601e45a382bd05722ab400f82850ba2170c6ee8af703860d640ca890d06de09345d28b7502a60b543f88ad70fc203bc86d42bd842629cc03c8b470c4e18942e885c3057a2a143558af7045646b4007836f06ea2e942068ba9038606544858911049a099420983ef16ea2ed44898bad088647f215ecbbd057a0d1e03c8b47007e2ef444c822b17521a842ea42bd80f22d1c57b82bd17523d3c5d88347176a32dc1b387d317490d1e57b8079168e3d3c5d8859d042629cc2e685c30d9e13242788595131d0af61098af70ba2170c1dc81c3042629cc0ca8079168e16547a78bb10b3a24b2109c079168e0af45d48347092a0af403c8b47006a0b645d68ba90c4e18942e785d10816084c664836f174a0ec41c383ef12d1084e03c8213168d125615e8ba900f22d1c24a8ddd177a169c57a85d58ed22ed22d3c079168e12546ee8212892b2b5c15e8ba900f22d1c01a86270c4616542cc8af7092a0a1415c82bb155a027c5dc8087004a006c023805316ea2cfc664836f174a04fc006824f0fbe2ed405584ab0a2e2ec224ac2bd1752119e03c8b47068f2b8c57a86ab20290af603c8b47006a189430a8d510baa01e45a380351aa2084e312861505761e820b7c0350b2a16641b981b102dd01e658f8079057a2ed42d387dd068e04942338ba9036a020c23d82bd0b9a170c5aa803709d6189c2e882d303ea23f41094079857a0d1c03c84671752085c0278495163e06d45dd914305812eee15e8bb505aa1f761228b74892b119c5d48347009e00dc24a85a7857a2ed412b8ba0857b169c15e8af68b4f0d1c0198e7c857b39841a3846717520af45d984e913b2020a15ece6100f2085c31185cd0aba0af45d082c10586169c56b855501f22ae43ee8bba8b4f0d1c0188e6108ce2ea44ec8f2a857b157403c8285068e16542558bb1005e1a641af821f102e218c7b28e610c46185478182bd155a14e42898998857b188c30a8031057a02342d34f038aba2ec414286230b9a185456b8555228a2ab415e8bb90a6e144424884c31e05451607990db810e0292730ce61163e085c03c8347024a0b02730d0db068d2cfe31286150f410d1e59f8ba100f20c2c539824316ea2cfc5d083470c4a173c5bf87c7177d2cfe12a8a7291fb198c5df4347977e23f41a348678d76219a47ec663163d0d1e53985cd0b8609741218bb516ea1b6c360834680f301e48a288fd12a60a9455683130c2a170c091811f0ccd01e68a28e610d2e23f403c8bb5048a09745ba8a7306c20c4c16a80ed02362b5c5568087054a2cfa03ccbbf228a23f431386250c4616642e786db0f8e0c4c5bf8b75048629cc0398111023601e482c514d8b3a145c4f54b558b32014c00d86270c462d5403e8111013d125624a8b1ea28b23f42339145175139865de8e610f262efa8a2c47b163d398673089529fcf165c2ca8a2c93b306d458f48fd974223f412b8bb491fb23f411f8b7491fb0a6c2338ba90c4e189412a8a7323ee0e841cd8bad08162e94234834d07de25241ed89d888cf119c1298ba090cf165c34d90dc8a8b0b044a9446788ce3f9c58f446784822dd41698bad08ce189c312840b0ba20b540fa8ad70b9a188c16b855b1776173c5bf8a21138e219c21b8b1f0a8a032c5d9812b11f9450e01885cd0b86020403e811d09d543a6331858ea02b40545da50db82322c7a85cc1ab163d40563b48bbc9cfb39f458f4fe789022efa7afc0310b3202349094f038b123cd45d94e7d8b2a16640d5816a9cc30a9c1478bb89ca72c0c0ca8a829a2f2be40ca8a769a0f170c7294cf999f2345c15082891a0d345e14f8cf99a2e0aac14b8cf89a2f345c14a8e7c949715c45254e5790f2324480a4da19ada324c0ca8e8c9abf3d7c6d04a2d8d3a1d3a1ffca2d06b20d5c1ad8d5e87fb0ffc1fe4b6996d234425edc1d121b5286e2ee8a1a903f1e1c40f48a1804e2f6a269c45909a517c62f888a0833717cc0cd47d38d2a1f4a24ac1251b9d106e3498494851b0a3420d4a1386be284a249c69509251e263c48e569cb300d46a84c8585722a9a4fec2bf13f918de04e91748a3318dc28c49f78c8627da5fec17919091276320849c97df185c5f7453b8c8214ea322c44f17f905ee0bd86449caf1d7c8e446058eca1812268c3d509a1) (ReplayFast.packedGroup 6 0x261f980a104d211c414582ff0b2e0024579801f0d8e254c160822321ba0b1200fc3f30c4e02843128269062a10342388675159603c4311809f051602240048af304d62bac7bb8831105e214441687e71eca20a43ec85cd161e156c372830908ca11a45818b1307421acc0238053019a033c53281d9160e007c23186630f4a083c1908191161201bc35bc4c30db51ace2348b0307422c4c078828b0112166400d91fd003a2c24054850d0e32098c5838a65024e198c2c5467587e611c4145808900122bcc1358aeb1eee20c402c867508d20bac5814675851609a417f80a1061203b407d8a65014e1512238c34308e11756427841888e30a2c044826b1f1208ce4168307237d00261f9828b01120d0c135882d1eca00247c48307014900261a1828b07e60224135882910763e44004838d046209a417f8b0304660924532847115d606d417b85a783d6169a119c23308e311c4575423386860fcc145808904d620a441d8f9100120e142ea80ed01f603c45328acb15d606d47b0400986360c740048675046517561f9826b105a1f9c312862704d20c5420682f11596012c06681d908c61ed458945a7821e082a249c59721bd12363f78152878723f45c443218dca456c359882f10a21c5a137c66316bd084e1258b6282df020c24680a10d4201e431185950c2a0bfc145816f0a7e084c54a851721e608ac4f5803f0b3a2992109c0a100f20a2c17f82c50142185424686230a7e1654115803f04be2bfc8a68c0e82df219c03c828b01061a54014808906861a842ca859902de084c53f8aff182603ec01f836d0dca456c5f4882907e61cbc41d87d91e820c8435880090dae130c850816a8427020c350825f048e23ac537416f8e7616742e185d1029a070c1458089068616541bf88ab123205bc53f8c1301f6456c7be80a482df165412f8e53048e0f0c53783ab12dd020e03c8089068600d457a828502de0aec4338083042609bc289815b8b3a00a403c80890b4e219424984c30baa02943ef87db0fde3ddc0ad915b032230c481b8b3c8bab03b48dd807e8b4f02243f287f5105e3edc0ad915b167a2b9c266c1910f9109be014808904dd084e014821304df2f7c29042138a26401c5e9408382de219c57a82bb050a1a5403c80890106144c1098bdd15f22f4c372836d09d22f0c46183f30e5e1ac47c782708427084c57a8285006a09bc1b69007160d09be03c80890142189c31185990b9e1744137805323ee006c1d8834785d6027a137d15b105220bc372826f0e5e2fa41238b7c84df3d0435b86b1171a13a4461421390ce401c618408382de219c57a82bb050a00d434a8029091a01e404480a10686188c30a826f06da084c29c84e911861b0404187df0fb620ec7bb915b18262fec5cb83f30f95020e05480ed010601fc0d5804f16460af60788acc84df00a40448b0f15f21b941378829105a3d647b284910152130c07680f100fe013c565421382de219c57a82850d2a00a403c80890c4e18941b6840d14520fcc5fd86e504de20a44168f591eca124405484c301da020c0d58b2682df1cec59f40a7806a373a03cc079168e189430a82bd014e05bc1bc8213057e1e82109c079168e0af40b78379068d05be26682bd04262e8403c8b470c4a18542ea8bb9054205bc5d4846b1292088c3d087dd0b4e2b643608a5c9227189430a914a91fb143483d45d5814e01e44fe8b46899b01e45a380a713fa01e45a382bd099a0dbc59f44cd963e01e45a38af702de0af41bf86ab174a2ea423280a700760d0c312861513fa08ac142879f08f22eb4233c38707de0b567bf89dc82df029c15e8079168e189430a837513fa1e82053c2bd00f22d1c31386250c46165430a82d5099a029c0b7836706ea2bdc5d2840d177a119c5d8907b0baa3da2233c5950b3a25fc1f78bbf08e62eb2053c079168e133401a82d504262e8455682bd068616542cc85cf0ba22ea423382c5044623f42558867176200a41238b750d8247dc71886d707622f5424184c309d20dbc1b687c917662ef457b819101fe144c05348fd84262e845d485a784c22ed2266ca7300f22d1c15e821317420b54266822311fa2ed447585a691fb084c1318ba0899b084c5d08079168e098c124825f176a2dd45d486a10d820f6c86a822a85ab084c5d08aad053e0af403c8b4705aa003c1108035129229cc131824908d611a45da8b7517522eb41d091fc85ab16542cc82d502d613323eecba904262e841238b748f93043c79544cd85aa084c5d086270c46166457b84cd175211ac489819514e62c7c1238b7500a6006c03e810f013d133657b8615057a01e45a386230b2a0d9c1ba8ba5177a1f4c5d8907b1ed213342eac4e10a7a1c347a744cd8b2a01e45a38af7155a0af41b38ba506ea2ef43e98bb120f61434397813f004a0b541098ba1053e0d0c53980fb015a1f7c3ed883b06420fbc5d685d5099a2c7a2eacaad14e62b5c02480870f9113362cc81eb22ee082a16ac21317422ab414f82bd068601e45a3819105aa2bdc01284cd06ce0dd45d28bbd027e054c39787ed0fe204f43f083211f6e0fbc56b8bad13b229cc17585a784922dd2266caad04262e8414f82bd00f22d1c5d4846b1292088c1308247176a23ac5ba42d5a17201e45a382bd04262e841b98ba904be29ca15ec079168e16542cc84cd0b32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18943df80a100920bfc7eb809f010e0dec192829f128e2554497843716ae094c5ff408781420bfc04f83dd07b60a7c043409f8b2e09e488d82c8810f242c53c89488093002403c809f004e0d0c14f8049019e0dbc1ba86ab139a021c53d8a7f08d6119c16f8a82819f029c59f40878b3200d44e74049814e189430a825f0f420a7c012836f06ea2fa409f82e115ba021c02488c51f6d02a631185950c2a41ec7b484df0a79029e2cb86ed0d4e1a1a04fc027001201e42ca86c1013e097c1318c0b06ea30dc14f8b3f056a3d3c4a7859d1855027e3608027001201e43128615013e2a441308a7f053e0dd454b91bd014b16547a7894f0b3a2a1a04fc67b001201e42cc80a4804f002403c83430b32009c04f867b0d822c241318a65014b00d402987710455027e1a1800900f2009c00686250b2e185404f8a6504be098c57f8b0906ea1a8434386ed0f41027e05086270c4a188c2cc85cf0ba2185401a805300360b8416f827f04ee27343df81f516063d3c3538b0d014a14fc15189e5135e10dc4f740278b2e16540138aef053a095c12a8b0914ca0b8436084ab15962c1404380f10d32087c40b8f6501520294376900a801b002403c82e90019011e11f8212801b002403c829f001a027c0238027001201e41a1808701e23edc3ef8f4b014e0b8c5a188a11725029e43380a709261b1c5a18257171d029e1a1815b05c62d0a04fc2e315a90036023800900f21bcc11f82130c4a1854433800d0f41011e004807905ce011c1b3800900f21bcc04f83430b9e174417482e3076e0a7c0538b8515e62df456a8469004a0fbc2ea8fb6814f18943138409029e029c067414f84963082053c0a715b60fbc1c68968814f11a4012829f1f6e1f84284841907de092c5fa4047808e002403c829f12a61bcc04f8c0b0b2e088c0b78686813f165c35d86a10d0d011e004807905c6011c00480790de6165c05386870d42027a067c24b1611029e35d809e814b2c3428b8b04808f0ee400480790de60bfc1c182e31a7a00362cb90ec8013033c0048047001a02941b78b11167e219c3b48b08814b033c1298aee801b033c1a1800d04a6085a006c0a1019e011c13482ff0b2e003411182c50dce219c34386c7013f0984053400d80120dbc067804706860a2c30a83b9011209a43128595115611ac4a78949013e00343ce409f984e16747a78c1e801b16544a7802505fe028431386230b3211e417882bd16b2027c05288d712161f7c096814f006a21fc0064217814209a417f88ab08d62d5c7ef8b7108f22c5a067c009008e0a2c13480cf05fe028410b83670a89085e0508b5312a60bfc2cb8223058a1b9c4338687181605be363824b1701056e346821f0d2e30da067c21704d20bfc05082c10516254a013c027004a2bba066c26115fd02ae3b48c40814f091c5c74083849609845c0406f814e2fd2004c00906862bf402388ab17da00941458089010602943ef87db1eee02ac5fc828d00dd02ae055886717e902ae7a5834301561a345a740ab8dce165c35386870d8e029e1258b7c810703c4037c2f115b5011e041804700120a2c044834300de2fec57e8b7d22b60094416882b1eca142412480a51f6e29ec59380ed15b6013c0538be908d6108a037c083008e0a2c044826905fe0d0c2ca836706de033411080cf00de304c5c08c17004a456c4168f65049202940558a7f01fe14340ad907b1805033e02380cf048e2e5a067c04701060dbc1b3828b011209a42ca915b105a3d94130824715e62e645c7802502de0f0c05540cd81060dbc1b3804706860334037824715e5033614585970b3222ac0668c13019e3092066c5950516253c012808904d20bfc2cb859922b620b417a8f650156143483d80cd019f11ac7c4894907da3b52066cc170b3a300a041c0470516022413482ff0686020c5778b6b16e222ac8ad8b57105a0bdc7b280a5162e03b407f847903d609bc108408385fe0284134804700120334160828b0b2a020c1dc836b00de08fc12b825517322e3c53784ab129e16745c440cd96fa08fc5a7408384a608fc5c0404780120a2c044804708ca11ac234806f004a020c5fd8bed17d22c9c8ad882d1eca02947db80fb15b629ec0da85a681070094234846b04620a2c13482ff01420d0c0418c25019a304c59e83ab07da0d9c1b582c116d630f44a28697071e0a1c4228ae70e5a07ac494892e81070a2c044823322b501be004828b01120d0c57e8b0f15fe456c1b3836b10522bbc5888f4b1245011e00480470d8201bc57e8b0904c22bfc12b836715dd01be145808906860094455808307da01ba066c5970b320332041c3431f11011e0048343008e020c1f68f88819b2fec7488c2481070d0c455802505160224037c06f17f62fb48ad882d1eca3edc1758ada80df0d0c45580250516022413485970b2a16641a0839b07562ffc612915b105a3d9412980a5015609845ab80fb0a1a30841b78a8320f6309c0418c1e808f00242cb859915fa01bc1a0804707560fc4581406f84d2189c312840b087a002457e832504d20bfc0508fdf06ce08f457f805304be2992023c00915fa0d0c2cb859906820e6c7c98afe80130a2c044834307e611c40048aff08d6011c5878f9722b5011e1f980a104d20c54238800915fe0dfc14582ff008e1aec1308b08808f124c00fc2c512a5) (ReplayFast.packedGroup 6 0x2a2209fc13f0f71071e79181c70d0d251613a89448947058c25149eb880a452420549e5915a183a003c0070ddd276654788ac93a33c8c715465b8ac2196c8ab487183ee3e9232dc8710cb5266e4cd837c939b035c8bb8b8704421ae24dfc62703e91e6632187988763116c1d883b5064e08d483849af830201c40e2499b9ffe0dea4c7c1d108aa3c424bfc45b19c125be0e8845519652586321877b19f61e7c3ce870521f235d24a7c7471489251e87c9026928b486c60e492f85a2102a496c0dd23022a2a47bc76308be23da494c46108e3458c23849238ef61efa48dc7b70e0e3e1a48ccd9d1b8a094463349138a3e14ac317417d802e05f486842c5858642dc162490b9e9a106a47ec1590c5a2a6a475ca25146523a606e891a912b037447448238b0619923e8c4570f823c3487c8c888e4b13fc411871f0e4a46943438ef70fa1036e22c8b208093062c02480db168a402444a48d78a0a1be213bc6cf04ed20c64188f08918b058414e40bf801e02fa461cd2f052e342a455cbf70b15138e64884e29143185c44ec6290f3918160c1860490ff110c502486b88923462432c7c5137d214613c85b4909f458c07081f28a0701ec36b40d38162140c0ea80d3166518163c0844f064a1814202828113ed21163868f2922a20c2c13a88319e720b0a417c0b1203120b61ef8e5c90573bbc2ee909684ef01ec13b48178c7a413a40ac245190d1fd6207866f0ecd1fbe1048a108fcf0cf450047e58f0231f430d840c8fc335641b18e228fbf17e40d88d208f07383414787828e631cc43b347dd906a0bca3edc23d0fb3003c00a80c48f97171c2e486cc8f931e0420647859a220a5473b45a78f0a169c740478585120a7c68547839c1a0a2470e47718ee20a3c14d8da88ee336141448d828ebf310c88a82891c491cd639a875f05120a84708475f9c420a5c702473585360a9c5ca472d8e5a34341508d1c8e5b0aac14f8ea88e330cac3eb471781221b64373c6f50f3d11a604884688dc302441414133812e04ca35bc781065a1d1c39a87388d670244604469f8c821df43a2879c8d3337e41448dfa8d2f0a6c1478e508c8f191c59b468da2520a7c1448d088ceb19d4125824918a119d6624826319e917566268cf304a234522d3c2951a3514862908ab3052a2e8a290c289053e2aba284c01900260312266c595208d124e3af801b066a1ce2238c0e109e909ae2fc826a88d300c40624467804636da231c7c5226909ae320826a884719042d944198832359c74583551d05106620c8d6b06923a1220cc35d069635920a4c14903ad0f0e009814910290eae00c801301790e862e885cf07610e3e17f810101ea2f221c6c37523590e1639187610c1d0d961b28da71b3d0d961b28dd7048236421b2c245049e36221b0c19b119908b61a8822d05ea136417b422d845a0d461a8834506c20d5c1ad8d871bba374a1a8cdcb1eda0d3c1a88d4f1bba376a1b0cdcb06b23532190c62d0c36457217bc2f71b120d7c6a742f786ae0d646a342f585ea0d841ad8d8885eb376c1ab8d9685e3190c43542d58bd63012116c22d14a63d4c009821e845b00fc7a1867f04590af64e88a1907e236aa14ec20300ee06f2145c18112c10a1e3c088a484ef17fc820426f838606f40bf821084d74444113419b99222ff40a6819a84a71c2429f42338c8243ba118c9c918da0d92111c45917b5087e1b78cc8842f1a44014849084271a3c23f88b283d70aec7a7416f8cf62a020adc6a10da9053e3218538827f1e0c3c288ad22f1033e0089076815b060c20783b6814b0f440a887411af5027e34f869d13d9021e7d781be8093062c06d81f4808f16647d9402786b60d64408400d83d6045c1084009801a002403c85cd0b9e009c0248249053e021c02380a7056a1b3457a8a9914ca1e4c0528a96808f021c0248047047e09245358aef0b2a12ac5ad8b710f262db42ce89a4810f0a7c0248249047e0bfc05086230b2a1854043804714d62d9c255853f16b6145c164894c810f0a7c024824b0492091c006800900f202842cc891315fe304c6078a7f1816009401a8af50152300c3488037113e09dc7b2801b1f6e013c56e4049853e012401380a10c46165430a8087013e41ec7b480a90a7a2e3c270826314dd027e0138087172601245798025001a2e5c05083430c4618545c4853f0d22145c01b889d113e3d643f78f650a422e641b78fb7015a25345be8ad501f608840a98a6f099a2c6a043c049004e2bcc00480790b2a0ad47a78b89173a1e4c5058b988093009c2ca8b43053a095c12a8b8f14de12ac5c480490a26401c5c6404986862d0c57980250d32087c40b88630d6e124201bc6e11f31009e0248027001a002403c8343053e021c33d86c1013e009431285cf019e0b8416f87bf006e2b445ab80f11f6e11a47ce40378ba20b8431382df03ea165c2cc825715c230847db813f0fbe266c7a58037043e1a6461540cf870a053c5b1826116a60e6c1d08b4f019e2d5a0a7c38504a6095c605839b07422fd461080cf87de11a416a409f813e095c12a8a90813f29ac1318b62810f012414f862701420034004807905fe18942e785d105c20b7c3df81f5010e08f402980cf027e165c2cc8275013e386209fc94512aa10e449740cf96ae095454140878ba2002403c82e10c4e0b7c0fa800d0b9e)) (q (ReplayFast.packedGroup 6 0x45645d98fbd1572307205fc30b017e10ec13a915107360bcc1cf86451e2636bc3c0827b07be0c643e2821301ce328218cc2751e26074c6d7820d09120c643fc879305891fe630d8caf230617dc43b906d1ea9153e38687f8863321144054107976a2c1c18c8afc81cf1ccc79c874f22061c2c43d8107059102fe3c08441087a3c4c13a830b22a22ec41f3827b03a627ac1788ca1040e1a0c34287cf08fe251439480bf05e6153c07388a5106a0b047cd8a1b0baa13bc5d6891901fe238647f88e0906b00ec8ac887a817f20d452080bf187d2ee663e8f6b0f350bbe1778c00842719342ca85f50426153c02b4bb5960e320c11f8c8c960f327c18c8e24806700cc583427b802a004413d457b9d8a15ea5d9ccc104ab293412b825518dd076e4cf893f03b6238a1b4c30b06d12ec613a910f080a074c7ec47d7a30a1f5c8c145b39832355a1b4c43d04ea285c8e5836b06d20d9c54485b305860b042fb8674975b37a46d2824b1b852ea63c3871911492e963c0910e93e315244f84845887a21124f8d08313e12e8e21e8be29743190c8444b9d841a32c25ccc1611fde06f25cbc20319612e5618790f494f3080c4de445b8c86116a524c37106d60a2a4f7c22507050c9e39d8326912b27bc0de48519ede22523d9c6d1146d1d763b0875d1de21dec8af82f10f66214251ec44908e1286e01a801a93df07042ff807f002600d459649c798aa347c1328d2a92371d7c38b8eaa90bf1cec7ab47259ee229e234ccf4f1dfd0c9e1c1837f04420c9c0708bd48197158c0654693811e246a1e3c3c71479000e3498002894b1d242524107820e271a135cf3704d5175e2eb8a1a8ceb14cc524445b8ae61c921e1c85f02d10a660b289ee82fb00641e141578b3205f2024c45b0091011e14c8156800f011c003465b8c6a196a2eac6750ba91a5e34b8698845b0d0c116478b8f1643625c9d12b1f42338a2bbc4ff0ae63c547fa903e894b1294211453189fe15dc9049169105d09ce2988272947315a451c4b858e4e267a5c1cd6f1d66167475e4a4583b2415a0c9c99111c601a42b88192912b037444a85db03e5267649f8a4513051fa618288e283c3081c48b419580420652065c0cb03c21fa4051899c9417282c62a4b75879646ba4e7c45d027d192632489729067273c58f42f990660be2324c64921692db649f8983185224725b5c67d22f92d8e170887a949b319c6e2825d1b0910e621b843912d128f63ac8ff2814b05b44b2891d014a2692405c9651332247440589a48fcf03e407f8c4481fb03f465f46fb98d21bec6eb42a998e2318c1548c468753004c01c87e6874f0e9c1d449079202241a4d1c5630ade28f22afca4d149e295c2af8a5a92370eac0eb489da0461ce47784185830a268a44dc643113a053a184cef701850a8e283879c81e31c2c48d40378d220a8c078803711360c220d4c05303520f7c0dd90a4817b003c00a80bc96b72e0c2d64b5981220acc88248b98ef6457a028c05111712b9614280bc8297052c7d748478c36211a3fdc0350ff613a42c6807f009e2b925abc79f0c32426a5aac6291f452d4e0bf81f483e308540f84b518b1a2b942c7415b8d82056a599c08916652d3e2e4900e968f145c5994081802a00440404b438d423e525a0d05f03e92cf601a8b50963f22c41d9405781d63e9c02b80ea94973c8c37a4195832a054a027c04f163d1fee27487fa87530ea42ef48ff91fe240e2b78a4a9203240c4804b378d4e0aec5714b3380522f7c2484b1f822601fa3fdc6bb0ff523fe47f890094931a9483a49d781462662034c8e3132201a448e49c780623caa4e0c285062510a64e08b1f085229224e0c9c713ae10ac4e04b1f886210dc5104b13998a335c2ce8cdc961f0a1478487a10dea1cd2583c16916823dd2581c11f0d1d2bf61248e0295ef2a74113803f03792bce222905095af0a1456b4aef84320c0c6c24ae78eca37f245fc57709fe487c45f4add828a466256bcce3225621cc7b944fb861a113c27d8237152d2b561018c14942316545084497892e057c8bf4ad189fe3fda565c44920a92ace21f9054955f3cbc8f34aad8b963f548c24a9b8402122213cc279058d15e622d817f109a2f342bc4a99807a14da4f0c74913c11dce3ac83c10ee5251e1c2878104ea3bc44a34a97889e09d48a88f1306663bc41628cae952b04c41084a33929e0e143218ef71e1243e45198b2895230dac9068b289517047c08d81be950f0f543b94947928e3c22541c7c7136521464288b289503135c2ef4a7b8da2293a53cd0d305911b5604f86d494e71dec8e94a6b98d2367c1218d8894cb0f044b9457982fe15e2522d13112e5213e3e0913e8af3116c42740e38af21a1c38f80e2852705e484240038526000a4f9c9f3044d28a63158a2894671e2c8ef42538c86094a0e7c449039d286e2e88a1a918b0f8446242178a2e085a404c1071011118e1048462894717e425141938bde064a39ec5d70e7928a63118bee839f44e40e74837906e1e6a512cc571eb603d47c64a199f8613ca508c09323dd282e0788c5c940b118409f47578eae000224bc6390b2a193478584970de215fc81a80931371229e0af88a693df058c0c1845b109e05fc0b1815f035a41c411a90908c97193c3b2864a8ff30b14794408782fe07dc3fc80868f731dec320823313c2) (ReplayFast.packedGroup 6 0x25d44c2827b072d0d5e224826707a202bc3bd87c31ece26943dd8425089a3b9444188871e7a0d5c0cd8933160225a21e8c3d11e8a099e133896487a310cc1e885d4886711044d643d1832602bc55943578882111c1ab890e84cf064c18880af04ce2bcc21983d116da064c18880af04ce2bcc1e88343123a24fc0bb8c0d174a13ec4cc81c9019241845eb4267832617cc0fe8266877725cc1dd89828be710cc2eac97321f624fa2b9c6410f021e7423c87d682eb05d448444338ada26b4226844113390f460c9820304ce064c10180af182a10cc1e8893f1306459c4b94433832602bc53c87c3135909ee13d897508662502237c63f1f3d0d5e1ab891087a3064c05782030622279a1cbc5eb0336201c44391d920950d5e8548908868b11bc470433f9ae20d5c1ac83451ab50cee3488b46864f19043ba43198c4a187c8919022832702bc19d8865032626a2185d0232311064e057833b067e11141cb81f906160c64471891d0ae61d544c187790b82220c443883d10f232443d38711032605cc203814d064d064e1cb85c1110e3244434887903f217ac4b283d109fa269432090e50e76064c2fb902502e517066358baf233e26444cc8569220e267a2b9c33b0adb111c4d6452f8bf23e6c8888cc91f3d0cfe2978397041a26a419d84470bd615b44d28f3711c626b43aa893f1306259419f876b086e223431a8ec503be03244cc8f15133d15b619d84470a9f18cc19f452f815e0e5c19d820d03060c2c2218ba50c36433413687810a5e17e42a78a111c0245822a7c2751e8a0c2c2a7452f974a186c057833b0306110c866915104ea0c2c700883086770cec4b944e7997238f219dc39709ce0c64057852f0ada260c21a833a8adb28344d6452f89ce247218ccba506321f148c344e78892081c4d44449872e07e449f8a0d06d10e5e1cb80af0616120c224893e86771de41dd833b12c9138e2b98ad0872f02bc60a84e30f8a0e5a271ca0d094f25cc24fc9ad21f626a2237c903149e107e2b68a56880f0f648478aec872f02bc71640fb9a82282c07a80fb19850ce66af833907fd0d861c1814506f90cfe4d6893f0fe6260a19dc36120e50c660578ba280cb03240324317992a120465542599c9a3b3c12c8cba858b0f141ec890e83b7076c4d44267815e21aa08bc6352231035e5b1812c816b1f1432b40af816a0f6c1f080d7015e1fbc4d285910412179431e87c508c63cfc40b86dd1fba1aa42ae84e71d8a045c506914103c225ac5a4896c83c305e44c8806d032f17044cf411783c22d2448a40b581ae02bc18880b5040e02ba05ac3e70886037a057c0d7015e44e405a8a0d015e0f7c0cb40af935225cc06b8a0d015e0f8418880b50772045c0fe8983123a05e44d68435204223344218397089211c4256822113f5045e48e810f935a101c49f40af815e26a2072cec504cd02be06b80af1bc20f9a057c3e701ae283416283b9015e17ac76280e5135a1dac49f40e592ce24c4835895c81af035c05a83db07c228344c189ad123a238c2f9810f12e5035e18580e501ae283405a83e70f8a045c0cbc2ef1305035e50680e5062e035c1f389a9088a283405a83b90bd6238c4d68755123a2594033861d134a190434f831901d2267c2b4919f110e21e44348c910ede064c0cb873b0bee409218cc18b1df607d419f89b31fa2207477840d788fe26a41f3818b088a07cc42683b90bd626b43aa88e3123a259430e89a501d2267c2b4919f110e21e44348c910ede035c0c94317858a039450682ef935a1d5449f88b712390b1605a898281cb283405a83b907be081c072847f037206b40fc82ef0c821a7c2d6833b1f3603644b189310632255a072c20707be283405a83b901ca122422482c505de1a7c19d8965062e25ca072c20707be0ee4239841f02fe458c4ff8e350c3603940749071179a26944c1846f12e2258c65e89aa88df45044b985e30c6611bc4d68779086a44242b4899e88df236447287411a61107e162893f06d225c4898896286d325cc18cd0fb13590bbe16289a505de24f44b8905313550bbe7729141110626b47e989f1127d0b164c2898112d243ec49a410f821e408213dc437086a24ca08bc4451535043e27188cc81af1cec24f40bf8ade266205ac0bf0622035c21d80b501bf1f141048488816b035c1ed843b016a02fc1888f1304da09d48a88c0d0c4e0b143228a2f07361e4c1798489021e045c17780df1f3613bc2af8255800239ac1288ed884271f3c51640d781ae02d410983e681cf293412a8c6304c6364206bc43d07be02d43c08bb0816b10f43c080bf06220fb41428f1304ea45440e98ca1195e11fc05a839b0c8a0bcc55c80d7170e229435c803508ca175448c841f10923ddc7a88d9b18ca09446da40b59e2632bc0e9915104ea1e0413d80bf0622039c1f3832d06ce1ae405a8319139a0bca18cc2391de1039e7898caf0e0e328423f81d304ea1e0413d82f1017e0c4422083e1015e27ac07384a70d0625143948faf2192466415f89a50db62eca073c78105e219047cf85af1e1219d4020c0410e4902fe3c080bf07b6039c237847d0e3241945dc8fd90e96101447a8a3481cf02fc073863d0f8a084c63e40e7817e039c109c36b142d039e21e8daf017e0da405f83e1041a1e0413d82f1134a3c4c13a9151195e410c1b382c10a5e))) (q (q (ReplayFast.packedGroup 6 0x44340b185d317ce30cc5b98ac90abe03fc0b68b1506be25920b6c5f90b5240b447141638bf216540c1864b0c6e1d9482285df0c5e035425f809b1fb5043e2ca85f9030619048bd911102c612942d78745038e05cc0b686f10da623045e684a3021e21ec3ab812b03ee0c2c325858883ef04ac874416d8cde1a1c7788278821f060c25186410de22f3408781fb03ee0d12087c10f0aba16542fc81830022128c320917b2222058c25285af0e8a05cc0b681c70de2004c1a28f3511662f143c687930d0e18bc163827d03ad043e2ca85f903060044251864122f644440b184a50b5e1d140b9816d038e043c1ef8bcd0de2004c10282670c8216542af87c70c960c2a133c6410b2a1dec317855f03ae1c848c5416d82da1a1c77886f7058d05ce0b18641030617e408785af07be2f34888917b094605cc133878d13c21f1a133c5f90c82099a0b9c6410306043c1ef85f9222245ec5e684a302e6099e4a9820506262b5a0b9c4a302c616bc14386410de2060c2fc810f07be44440098f3702e63d4c13342878ef62782133c0d9050d05ce3208183021e0f7c37884a31f7205cc4a48951129a2554133894a82e73cdc0b186410306043c1ef8fb90f021e7c25286f10bf2071c888917b179a128c75590a3050e03641cc839b02e607442008211022a0bf2143c96312ce257c4ad895d04cf18d42b58ff8838f19040c1810f07be058c2d786410de2128c327864d04ce1e4c0e342678c3e194432686410a29071e2c3855f186505ce32086f10946004400785f904661e243c081830b2a13340b68687038e14141cf90d082db1a04325850a829b053415382a519b5053666682ab1b2502961448cc70b3a3402033c29f052a358c2ce8e76804f02bc4a9802700660f6c022c29d130500ce0b69139004e238c2e08887006620b448e4033992221e489c88e303161114573819107b2019c72b840702e6264439d814d006621342388c69008a3fbc0524033815e254c471830313060c5c01989d5033e120468f88370f36028c77b899882db0e4c223802704ce0a1c0b6829d882a2592143c267088e0bba133c027130505b679b854f134905467a380910db2075c37a838b0999041e2dd828908cd00ce64a8ea513aa0fc40cf8e751f421cb2013c43b006602bc083802707b62e5c41c88971dc640c48338267104a3ff2013c1070f0202bc8d6822704520674380867b094a2e8401383df1015009e0198107015e466c187819d044e08a425289a500760a744a9872d07b2009c4864107820e0f6c192837b06fa053439d874d10222692083c0af12a62594143815107be00cc21d901b08f63aac08c82a902da03641cd8106855310ec3c086410f1226dc3ce86a307a2041a143c39302a20a1c4d283df02da11f423f83230f262594538912f073a0e7c1cd821906a22c5c7d58cc0850f05444b2843b07be11f4154878108fa11fc05783230f26444c1cd82870db60d4610c8d851b22092c6c0432388fa11fc17ac2f505360a9c6e342f59b0a0a846c942878dda12720a8c033172a0a1c17a89a502da25941ff873b1022054448e42f5850e00cc057895310fe0c3c3c4864108761e0405782a904fe0a0417a849d0f4215cc36d85cb1e6615045738331080208d478d88a51c7600e47628e2885eb19043c9874919c61a1c57385cb22f622c2154c641080a44ac39a83310f263f2455542878876438401940cf85563afa019c4410caa00cc8808b9d08761e0438c906707b60c941d088931dc6225c41c8f370306269433785e30c663b944428f19133625e41408287044a1a1a019c0af12a60c8c32a8033041a3f8c4b280af0f0210ec8c3840b059e0b840678891153a32dc23f8c8a819f02bc3c0843b0caa0c8c0199187081608347f182e1019e11fc75580bd2072041a067c8e3060608641e78e16806702bc4a98965015e10cc0198891235a067423e8a52806710cc1918965015e00cc23e8d990b660a94067908d19bd00ce057832312ca1e0421d848705ee0bd41a880cf00661e4c11b908d05520e5c10c824d1b0110ce19189650f0202bc21991ad044e08a40ce87010cf612945d0880a88672bbc4714323815e0f7c2198393064609ac448822723362694240803b12ca009c3964393815e254a191c433064612044b2818307be10ec57391a7043238dc726835904ca3582191c43308760f7c0c190cd21ee0c8c4b289a507263b944428f19015e168c0a683ff0f26338c13d80311e3e3b1418183cf04263a9a1c9c8e511b20f3c1c9443383060f7c21d80af15ce2bdc4b2895306a310ec24382f706a20bd40a6873b0f26204485689a508021d2478d4317862e11fc23d8c9e87a30e6c11b882108090e5e6c482f705ea00cc634825d0486375c6cf86c104350d5e669829b1999043e2fc810e864702bc13583df0bf2060c24283230386058c13d8ae70c820c2477b8ad68647190413585f9035623042d7879304f50c4613386991e6509ee67183230e69099e7a79068832742748d541759f5a0eca087c163232d02be057810f135102be0c980af04121f144de410f83260c44057810f15e624fc13d826702ea28c448e427b84ce064c18880af021e2bcc1e8893f086e260a133c56d021d05d60c980af15aa043e1ab844904ce0f440c980af159609ec0878439146205d2087c933021e242213dc91f1282) (ReplayFast.packedGroup 6 0x17e449c86411f3e135c02a87390f720a6404f84472026026c003c0070ea62a548614007873606b4179812f000e0c4a02dca7300823cdc2ca85f912721d8c328818302ae1304207805b01a63f8c22f88f703e602b40d68f530b5d034e2ca85f91272010426087630ca200540ab80d30c821dec3dc89e10ce23e7c08881d7099a1ec4291851b0a1e14ea088c77b0c821e248f688730f41034e3bd85f91e76273a04fc77b0c821f043cf869f1e7643743db405f8c821d2404f84a10d5d001e79b86410a5e0f7c020810f030617e42ca80d5064e001c61f82c31fa21c34778879302da22747c591b50bbe284419a8f9f00f6135c7e24007800e15e402080d5064e0c3406a800700be3cdc320852f07be01040888745236a058c069868e82c7287c3e3411181aa001c02f8f370c8214bc1ef8041021e060c3d08fd102da227461191b50732034c34787c71246036638881da81ab190487340d38082043c0c185f90c8216540698f9f0f423f44540816c81a719042ca87450f261a1c1638093142216d42948b5b0ddd001e02f8f370c8214bc1ef83b90082060c2fc81ad036a16bc2d682330e761d14343830b1de20b0c163811f233a28442da852922fe1c4456c82db000e287c16b871f05ba1f1c1db8afb0ea20354069875681ab10a43d9876d116a20f43d68d7d1c720d7c4fc405f9e6e190429780410f12017c13a8ef10585017e13a805e81a7157406c405f821e1e040ba88af030616542fc86210246177c25e805f0f120104778862b0c821e843a486870df21c4479b852f058e26dc0e881d50daa229c1dc80d301aa04443ab8a1901b303644cf4123874a0e7c202405f80be0e9a088c3df0bf2165445d81b50d1e43fa06cc54305fe036405c8a1f0222159c4c8411191aa3fc447240d994222c0c2af40d587be035406c868f21fe27943e340d987be047c0d681b51f7645fc11a875711c6159c51b40d587be1c7c51f40d38f120104778878102ea18ac32087a10e921a1c37c87111e6e14bc16380a10e7626dc08781d105fe0f7c1dc855d02463eec50f871f0f8e125c06980d911c603544b240d993423fc449d40d5955e180c49b40d39316261c4ad8aaf11bd010608781830bf219042ca804101a6411432686510c3e188406a811101b2058c0ba82b10f8e26da0bac40b07321f220b1c8a7046e113c0b186bb06262d148bb92170035058e25b844f046e16542fc8183208a188430f8765125e1b3206cc0d5089e0362088c0d503060f7c21d8ae681ab01040c18f3701aa0f7c088815f08864312088c3df03063f1c23a8ae681ab3cdc07f40d39e6e035407f80d3021e060c2fc8595114e113c3c087651e9212fc13685de81a703540698313008103fe1e4898c81ab034c02087650d06043c0c185f91e6e0f7c07f847501aa431c0ba86fc81ff0f7c06cc18315cd035623a8edd0df9034e020830f0c8217e408780d301aa329c06c87b90f8d036679b85f90082034c0b1810f0c82035429787650306165407f86db0e1a08dc06c85df0d9a2dcc61d82d1052227a206cc10f0c8217e406985ad03061d9402080d51e6e058c07f870d046e165465385270b5e1e4436d852f0c96174c36284bf0a1e22bc15781c7024a044406c8fc6838f42cc42d811501b30bf41cc80d912861e8c4e18ce51d360fcc47540ff8f3e449c07f8b5482c7047c08d8ffa81a73cdc320852f030601043b286830bf216540b180d30f3e187c3c0866f061a08fa069c64102c6057c79b852f03061d94341810f038e1c3411b9177047e1e0422780d3114a3ebc1fa423f8db6060c7a183b3214e06b411f87a31ce239341218cba847f37cc0fbc415082e25da0e3c041061a05ba0b1c041061a058a0b6c6410f261c342548f9e82c71a0c33d81630f1e05bc8f68ca70f8d058e0208f370c8214bc33d810f02da19344a98205241e1a3c11881230f1a058c4dd416d8d0619ec320816d0f1a47b43e3416da0de1e8207fc1290256216a020c1830bf21654020826b01fe08dc0b691231a7905b611b91fa81ff08dc020826b0bf2190407f816d23c247440d884e50b5905b613586db23a103fe020826b01fe05b4671895282db03fc02085950bf2060c822912302da09ac32081c70f021e3438b873513d2393475d823f1ce1071e07f810f008216542fc81830eca177c25f826b0d021904049801b114e0a0c0b9c73512a503fe08780410b2a17e40c1904522461d942ef84bf02da19043c880ff0cea024c7ed85ac81ff043c02085950bf2060c82291230eca177c25f816d0f2209ac32080ff0fbe21ea07fc26b0bf219042ca80ff0b5a143c45782af136105b613585af01ff06c443d4041808202bc32080ff0c3e280a07fc10f0b2a17e40c190450eca177c25f866f2246010432080ff05920b0c048801b02be035405c807f10f503fe79b86410a5d010679b86410a5e1c34057810f030617e4320859500820adc07f8f9f02da45b207fc0410e1a1d9408781830bf219042ca87930f2203fc04990450bbe035425f815f170e3b6a07fcb7317ce03fc0b986c1047e2e7a0b9c5d30eca40ea07fd1b10d8e4742020c641021e1c3416080410f22058c32687930bf216540c1864b01fe162c2c3807b0721010638680af030617e432085950b5e3e7c020816da08a187c47840ff8bf216540c1864b021e3cdc32087930f22)) (q (ReplayFast.packedGroup 6 0x16746dc40a5814a1a32033c0af11323d3c1c6842312a611f423f868d134a019c5894139884602bc4a9879b08fa11fc09c4147815e22647a7838d0846254c11589f30cfa1a9c23e847f020e1b8409cc9a516260a7c09bcb8305562da2052c067014a2da2072c0e5052e39fc73a87691cf504b600c8037025a05ac45e8080826702bc1a188910452089c3e2867f002604cc19e8027135104ce0578343044e0044114867d235a06748d4919b112204cc6aa8c0900ed04ce0578953003e11f416082970831037e3798686816b14c400f810905f101b6187806d026602d41ed897522821fbc4d28037123e179c2c882091e7e205c2fd855d0afa3b140f040b580da259c099803707ce02bc4a98415130a10ec06f406d816a3b143f789a50b22082401b80af123a3c5c4c881cf0eaa01b449f8177102e15742be8196826b02bc0e7413384121f1424540e785122e42072ceb9046a3aa201bc30f006d035e2e185d10389022e0458e4b051e3a62045c2a7052e383a038c2ab1a49013e2af89c280970964025825b04ba32aa025d0031c6d00de10180af00e21b6c03d8037009e3dec2c08136806f02bc025803707c201c465b895319c602447bc82831486080c09984890f9e0f7c506896502a2084c58783a9111101c6025803707be0f840578071235a3554113919b0452004c33f843d067a01de7df8f0880e302bc4a9807700e2022c03d8ec501a7034c14d82a71d71034e72582a11c3d022e10180e680ef012c10180af12a638a406b807b1d8901c6025803707be080c05786d90122022c03880771f5e22bc2cc814b08060cdc06991d102f9034e03d8675037606c41ef83e1015e254c06991f50c2619ec2d6874f12ca08645b7836315e1022e057887b05c204d4296816f0fb5012e01b83df07c202bc4a98279065244ac0b9804f0096051c069808b01ca3ea40b789650bae08f410c8a0d002e2d2c3b3833d0bbe38540d9834f1ab1039601b83e1015e09e44a9912b02e6013c194804b01a638bc1ef8203194e14cc296813520c61e0c277921905d61e8c3418489082a1e3c4f588ea81a70f7c0578071035247d42cc882f02dd022e717826304ae0a2463a404b815e254c01b83e104f244ac0b9804f1c5e1a5c125804a809f3e2c7bd86db096e14cc29689b4809700dc1f080af04f2254c34b817322560f7c0c88e2f10f6091403d81b102ae1ef470286751ab21f8469a8e1b069e00b4351804b011638547ea873302721d3c2cd8154806f080c05789530906057c7a78af7118a08ac33e86a70d42034c645807b006e013c099832101ca0c8c19ac2971cf50c8e0578953052e39d41278e5081cb3aa40728eb886430c84123824b05423b32190c2a11cda09847314133815e1aca027c0af0266007a01bcc8b015e254c232811d009e007c39682e7064209841238cf51cce34e473680371cdd0c8618b824f1cb60aac67943179d720aac68a430d852e39da072c24f1cb5034e0af80af04062bdc462822b0d4e120c16f801f0cf60bac7a786ab0b62109421e8443039e112c11e91f5002a005c6bb89af026a03140eb85c30b8a17842fe855d0a56147c317877701a60c344d583c501c90c364d2863322820f142bd40d3934a25c4319897501a625a20afc203090602bc4a9815f02e6338c0488c090cfa1a0404882df1a7a1b5c2818fb5217e06f418680c682bf080c241848b0f2610f4221815f067225920afc2030906110c21e848b0f2e1e4c3c780af12a62314015836106fa38f48bb88c90d063ea43e782af1a7a44ac8fa815e829706c40a5413382663022186c5db0b9640ca13ac27512a50c2e26a8a4685e72f3c40d8af885df3a846b6859d1d290b1e1638cf10556393a163c2a7058d0b766cc828f1b750b1e1528d2e85870aac66c42c185820b0c76083551da10b0e160835d06923b22160cd7f1ae60d2c6bc42b796be2d8431742b193ae238a0f4c1e9120e158c2b48a5683d3296c480856f14a103ae5a18fbd1f161b6c17e86bd165e03ac0f484dc855339ec14f8d04853b48144a942918642254a0b9c2c302e509f6794895284f3466c113803b003d057e296813482af01ec54e87a30db638ba0a8c38b0bf219042ca809122f62c3c06287450f1a1d24476873d04f21fd40a882810d0e055c7d7917707ea006a0abc5f90b2a057c0e982730b59054604885f905060544340873102ad09e645f89210e3e0a0a136c4d91e861cdc3d04267854a383a11fce3d1fd63e141154237886a40844668843078e324486b84ac83f3290c0fc8983047e25920fcc1f9004e08dc51e423f815e10544a94237801e05fc52183e102c2231444a41c7965a08ac33f874b038d08d63b48ebc80ab015439a8481215908ce186895283ab0a9c712401f99f2007a02dc05b1d020a5c75f41c786820dfa0dac52d0cc905b6315861b0afe14e20b1c2c71376254a088c44f112d034e2f589c4815b1d44656409f890e2e54106409981d2438c77d8aad20f1016e14482a11d3d015602a8e4f052e384a02ac28f054e3a7a003c45d00b622f43bd80070f1247b2003c77b164a1d8c328805b2372060c61188bd0bf2010404f8447021e19042ca89390f72278445682991f3e27d439c849300aa135c5c580ad099a026404e8006815b043c3b1865100b646e43bd80410306308c4f088bd164a22b42498b8b0b2a) (ReplayFast.packedGroup 6 0x29b44698859238d01de3d28465127e07ec3e340678826260a019c07905120a3c5a540138c7a1e82007c0af12a6019c0078a850d5646b43a68f3915c63e0c1a180130f2600cc3968077015e254c14f82ab1b8e3a8c64e8d6f08f23ab404f819480ef019c00780130f2602bc3558f8300662b8c05789530e5a01dc6268265049a0c5c0ad8cf280ef02bc4a982a104be314a038ccd30542336a019c00f00261e4c05786ab1f062b8c8d6874d1e722a140338953090211dc84582cb075a00cc66a8c47049a333a019c033037a0aac6ec8eeb1bc60e1c48740338556374200ec033053e0a24625401380e2004c057800f0d5608ac00e91ad06863e0c571874d1e722a14033895300ee020414a8dbb1d1a35b46d08e8708ea3a4c0a9809f870e0fbc8f587ec810302bc4a98d0b1a3e0a5c69789c7049a3ef467b407799260a5462a4071802602bc00786ab045600447c18ae3235a1d3479c80671e9e0b2c040863d00e211041d789b700da1bb4167870f00ee01fc0b6809f014a3b1465d40a5814a3b1c6a280ef11b5029612882651cc9027e62a8cf704a234aa040c0af001e46b43a68f3901021e048b78a85075e11041f686ab15c6004c165822b003a0d0c7c18067059e10f45ca809f0322029462a8d1f049a33da052c46516ba1074052884b1946123463040a581de350c1268d3a8103004c00786ab05a20b2c057822b00222b8c7d08f4705060b3c37a830f1ef21e7c3218bf7115607a412a40719f421b9a019c0711899004e00980af001e1aac11580111f06254c0198fa10b4d01fe36d8f0b1ef501c614a8c8e8067004c0338485015e003c355822b00223e0c571801f05060b7c7bc8c8a8027019c87a400f80ce02bc7a78953002600cc35389fd04563fac008803f0846003c0388485134a02941fc8fa080e3003c03380af00661a9c115801112a63d3c01f89fd084626940528fa100263fac1fc8483064a1f143e1831500e207f403f85d5135901fe4b989d3078a05ec52f407191c600cc05789531e9e1a9c115803f13fa003c21189a5014a004403380131fd63e8419283f908021f1403889ff13523b944438c9112e617b448e407180ce02bc00980330d4e3fac115801112a63d3c01f89fd001e108c4d280a51f420c943e287c3094e24fa007c0af12a63d3c01989fd0d4e08ac01f801100e23e8421189a5029602d423a87bb00da004c033808120461894240821d001e2b8c0b7889b01d601fc4e340b5802601c403380af00661a9c040877d047e408c4a98f4f13fa08ac01f80111f42108c4d2814b08ea12040b7889b02562b9c0c1818b0419020603380330d4e02bc03889531e9e27f4115803f00223e8421189a5029612043ce8643010202bc3538ae313fa3dec4e340818902108c4d280af12a601fe14a82ee80e302bc7a780330d4e08ac01f842313fa254c3c089a500e2052c2408475054501c60578f4f00661a9c115803f0846269403380131fd60c9457182cb08020b34899864318fa1f142408b99125601c436789a91dca221c43c901d12e501c616286fa8067019c057879b195e01c47c18aa70cf619f433f8033090211dc03f878117422a8c205407f815e254c37080231bdd00ce01986190f3602bc4a980711f0619f433d867f01021b840838479154e00ec3e1801300ce01fc013812d191608f400b80bd016a1f62096c119017a0eac56981c680ff00cc30c879b015e254c0388f830cfa19ec33f80810dc2041c23c8aa700761f143e18f4f025a046440480c3017a04cc03f412d815e254c0968a7b09de048488e90cb026715dc17c412d825a0cd475c4033815e254c0388f830cfa19ec33f80810dc2041c553803b0f361f1400980671e9e3f845d089a50a120314061911d006e04642778e8f038e00cc53d812d066a2e0a096c28905423a62040c79b015e254c3c08f0917422a8c08384790a0d01c6657879b002602bc7a78953028e04b423c80710f023f8453a808080e3051c0578f4f12a601c401f813280e3051c0578f4f12a601c4099c423010304dc4d24071815e051c00f822b0cfa0a0c00a86a10cf61e6c09684790026019c03880371d1e190445e8311010208f46454071815e051c00f822b0cfa0a0c00a812d15a602bc115879b0f8a051c03389530e5a007c7a38f4f04a601c435082e3191501c600f80af045619f414180970d423d1c4a98bf7115607a4000813304ca01c2099ceb704c63b5a096c147003e1e6c3e28067015e3d3c4a98483026600fc115867d1812025c04e812d04a60b9c09c41478f361f146578013015e3d3c2408477026600fc1b6822b229e02bc4a9908b1e9e0b441678f47061e094c09ccbf7115607a41618dea826702bc4a98423134a2c4c1558df51bce354a009c0af12a622448cd91a9002635548458481003d004e057822700260044114867f0cfa466c65788910f8a019c03b833d006604cc4b14137826e0a7c1508d231a5a167466540778f0202bc776914e80cf02bc7a78899071a019c8cd91a90271019e057838d06ce051c033822b13e61a9c239807680cf02bc44c8f4f071a108c0a389a506ce254c01d813900ce10f47df8c7d08fa11fc77a8b130a1a0a7c6e48dc11146352a033c14706ce02bc1c680670fc9051e05788991e9e0e342118953028e004401d81391f422694052847b02972c4c14a8db11a92)))) (q (q (q (ReplayFast.packedGroup 6 0x30c29f40a58d221b7a04fc1d10f92102c2288fd4813b1a9c0a840998d021404849406d901e167a013c06500da009c4b989ad0132269404e81f921fa24fa04ec06500da02644d28633135a464c4438c91004e175448e8973026a029204cc9ad00ca01b40138973013e2594057893f0ca607e448e81792216260c21f81d10f0219048a784cd0816027414091470132238c2858c990ce62642057c06500da009c1b4409f80ca01b401389730caa027c24f893e814b17b4471409f80ca01b40fc891d004e25cc4d6809f046e260a04fc74d0c8207e448e86530b2a009c4b9839303a21e0478486e9041204d44c88c9911c501964c689ad00ca02d447180a5013e02bc4c186550f8e032c48e8a6d11a2278c79b8856819729b446889e3119a21e43aa8d8d0826464c39d86350f36030c4cc40af935a019447180a5013e02d432a87c7015e29a44d240af80ca02bc4b980b50b4224fc4d688e30196317c48e40cb8a963b92057c9ad00ca238c052809f016a2a4c49f86551f9e2912052c42b085e10c44c18973124a24fa04fc065016a259432a89ad0f8e0f2c2f5875508220c047e989830ede26943c0885e80cb0f5403289ad0caa02bc4b980a5013e10942158431130624fc44b818b20f20b845d3896e814b01944d6865512ca1f1c3aa85eb08223f4c4c189a50f02190405283011fc9029620889830862029449f40af935a10bc032809f8966471a032c9ad1352019431c85f5025a260c3c0809f12e610bc1e080af123a151c3d4893f10aa11b41828258815f027c4b9842f01d602ba04fc12d13061e0431c85f50f12027c0578f370082043c453843112ca0f2c0998f09151227b45d086a50332266463680cb01c6267a099c0411e6e1cec8d782ff060a098a04fc12d13061e243c087550c7217d42ca864d123a04cc4b287f7127e11440e8818b1fc61f5c266840b01921cec3a484f70dee363434388b5178a4114437809e82672a4c18382c8825b10444b28f37025901964d489ad00ca095c0998972825b04b448e4257935a095c175891d015e0c1c14242eb825a260a142c98308561524429901084af26944d68257050a02bc4d6860512ca1d045ba428584ae24741428a930593231c49f4285923a1e044b287f7127e105c12c42578c760bfc182844f018609d412b820280ff0a1403f42c5850a0e32161c2850dc10b0614291a881ab03544a942bf850a2e4a15dc32712a509ee142827a857333bc4a942b58eba254a139c28504e50ace142891a833f0a140cf42b1850a11a205ec28501790abe1428308855b0a147c142a3850a1a4a149c8b912a50016142800484d70a141354283850a292a13cc94712a5098e54b895284b3263c4a940f181e2254a12bc83112a50956142850884a70a143ec424d850a1c5a125c285234109161429104847f0a141d5417d850a05f211ac285055d08c614288fa845f0a147d0422b850a2262114c2852145089e1428ae284430a147e6421da0ca254a10cc285196d084e14286f484130a1424e4203a2a2254a0ffd20b12a507861428d0283bb0a1480040c1850a03020e7cb8712a507361428af4838f0a1455341bb850a432a0d9c285153906c61428fea818f0a1406341a9850a3d1a0cecf1312a506667788952832f1c1c4a9417b857e254a0b7c2bb12a505b6110895282cf0a1411741658566254a0b0c2b912a502ee05d895282bf0ad44a94157855a254a059c0b312a50556142822882a30a1411540c5850a03120a5c2850505051e164895282731c2c4a94133885e0f04183846d10a6420c05782931239041e178895281871c344a9406580da26a405a898d134a26b40838431018625943aa84110bca0f2c59d8741130622d4798841703ba420c5d582ff12a61c440328972818726b408384310186260c2a48132818726b4083843101da04e44b983071e8a113c189895301860ac46874139886203aa099c853238d041e07680af127e247408383d7025a260c3c08a9312e610bc149898f110211b2096c3d7060e1b2a083c93f12ca105c04380fe81d7420c4298b7a816b238c03689a9016a08140ff891d131a26b4401893e816b26a4036804d01d602d205cc0b912a503ae1a1863d0dba26b449f8991015e1d544be891d133e12c407585910c1618242c989a51b9a1a3c3a6904d0aba27241188167119e434c34487150e263c2483e8679130625cc4548743207903ae4c8897d133e12c42f790f120fa19244c140b580da26a40268965135a24fc057891d21e241f41dd40af927e01dc80b406d935201b447189ad040e1f1448e80b512ca02bc4a9800f060608641e68c2e816b081c48e87c50eaa02d44c188b7127e08046ae823712e502d6103891d0c7a1f140cc83af18fa24fc4b9873b104d021e6d7895280ef01dc4c6893f03f21f144d4407780ee26b449f87c1010e25940758973016a3cdc4d289a908ca03b4772888f10b2041c4c180db019203b46d78a3312a626643f489de820f109c8e340eb8f82021c4b2877b02fe119487f83dd20ce42641d891ed21f205844f740b5a27a238a043c087014b36bc308409f933e133c4c8408786860f22040c5ff00f63fea03bc0770f4a119449f87c70102238c23285fd194e25f44cc899f0d6a2c64438898312e607240e687792042021c4658647134a059407f40818102316c4c140818856) (ReplayFast.packedGroup 6 0xa6313862504d210341c983430052011c5868c0f17f20fcc037c97707a60efc0a9806180161fb2023c6910a2e011c10b4009815608641ba836f0686166417f8061001201e40468f5f01ea0b24146806f09d202ac03c82ff05920e4c1ba836f004203341f98bf117f22b6c5f98be90a2203e423588f8819b02ac03c82ff05920e4c312862706de10341ba8021144211ac6018c072366303c28888f280df0bfc07a82c900de0334584406f9ebe056c03780838b9a173c2e885c301062b841308ade81070fcc88b8829107627740418c0b07122e3a0adcf5f167a06440b68c2b17ea2b8401683f302b505b60b6826117d105b62e685cf0ba2170c1f9826118062b7c016815ba22e123441440f5851205ea046c627015608641b7800900c200d41ba86230b32173c2e882cb10660e841a383b280130184055800904320dd43558321156e2a7c0468ac3044e057a046cabb005a130c2cb85cd0b860a84348808d09d62af406f8511158a124437f8800811b13a41308abe80c302ac004821906ea189c31286230c2a0184190808c80c3189431380ab04320dd400486230c2a0184046cab704be07e2030c0ab00f20a240b6839304320dbc1ba85d11e3e16642e78061011a016458f80f510fa04361248b8081eb29fc1238a6e80c302ac10c85c30b9a13c427683750ba23c7c1b78079051205ec03080f505120e4c0f040f580f21894313840d159a299c59380f507e62372030c5990b9a17440e7810d02b6018210cc2f3043200842e685c3190a0584278811b1b790bce10c832105e627f417343358b3217342e184ed09d60734146432180422a8a179c6250c2a05ec3d0428d80e6073a10cc3210b86173419a84f10d4202ac010835b0432008405585c30b9a0cd427886a1051a0d64179435b851a0bcc5638359967e0cee47a816f052a01e2146c2ff05190cd60558b3f166e0c84179828d851a002456343218b2a2692165c009156e09841238abf23ee2aa2146c2f30012086654f859d1575044e31386230b3201cc08990588157165c2ca9121015600d47aa8b3e815702ac1c985c30b9a13c435085970b2a1d3c24a821916ee0fac146421981560e4c10c40ab8b86173405542198b86173427886a10b2e16543a7849504320a364b2828d16220d6460b428d86b60d8c57f42198b86173427684f10c4a18547f3821910ce1e74331822f87c619c43e342198b8617342788fe7167d07863128615015f0854331879e814f130c5508b391662022419d40218042029c16080a70042188c2e686150b8614fc0f080350157086427840a780420b2c2bf85810c461854055853f014e003c4e040a78d4e008c03c80a7001e05441188011045e0e143e38be4815700840e382cb0a5a00842c085cd0b8613c40558b5905cd02ae78089c1069202ac1f080bd228502ae60d80ab1871029603c8023852a0a2455840218c46185405786250b32174430a803b02f60ae4010807500463c7c6a887a0804705ec31285950b3218548a991988043059403c817b07260b2c2bf85810a1a130c2ca8599042a20340118b3916622bac533869100421244431889f0149008e10a8b310a1a16542cc80350ff605ac59a8aeb0d1600b4248885d1eee008c190817b16b205847af8b3900f22c8c1468acc86432cc428686230c2a14fc550815f166601e2011c02304850b2e31185cd0c2a170c29b853909da13ac0e6817a84872a8414f89c11645008e1218b59004601e435382891df22c8a121cb17066a01e414d82431645008e5ac80231671090e04882cb033e299c58b824316350c3e187829506410e1e1478aa486bf0e1c70582a506bd0aa614a82a8870f0a541af437f853e1e121b4c78505123402188c3111a090d7e67f828f19d10d76558829b15490d5e1528e1c86ab2834013435180f20a245e9434f80f20a3c5b8434b85461c0a19bc7970dd20cdc51343498f86009a19ecdb3051e363a122c5d10b9a166412243398b8e172c03043378f1e1c0a19ac28f162d0c9e6de8ae50a6a1e3c04943238d4e0c7601f815084cf099c14a831c864338241528cfc863b0a3c676431b8dd622843518a26862f230c155829517210c4e3688c9a86230a2468a430f99fa0a3c673426784ce3412184c091033d033e0678d1a860f1a8c50240998cfa02620bac78102e90c0622b8ba885f301ec908405f8e12017a0cac349032900be0179200844308841c942f1a2561512177c7330d0d05f62cc817c828f338c0a342e780f20b26144829717b10a9e17381f484c7098c64b424580c2006a0eec36d03b908260498244827704ec70482a71d1104ee14782971c6503de07b8b4b05422d9a07bc29b054e2f62071c0e30276082407b8c5883ef038c00080f703ee316207ec2c91d6d038e07180fc85d70bac15082a718ed0bae64e829b19010b261538e1c850b0a6c7204263853631ea12cc29b1c7d095e12b829f06ad095e1ab82a51b0904f669382a11a25002e7bb813d06360c74005867704e101660468059003508de457840c841307dc1c7813a83f32984531862e83ef0e3c3f340df8d76037a09ac1f712b2104c4ad413383560852080ca55120a15bc2b18a5881ef03e40798c4c81c703dc07140fd9792040407e412d8ec60eda087cf870c1d03ae4d48c111475038e1c78bc901de344a065c6f30295019e033898c815f)) (q (ReplayFast.packedGroup 6 0x27040b941cf84220bd20e3ce4f05363afa0dcc3410d0a052a0d6c1ad042906de38d88d683633e1c0284025804a381c0d8881518f106c612e8ca8835715bc4d441a78ac216dc88c416982d211bc0b841a58d863ec20b0c17f054d0306294803d0181047650a820a815318f405440cf823a033a01bc12b034206940d385db0b9608cc01b84ed140e058201bc6db046600dc0d3812b034a176c7b18115023e060c10281b103562994762810d1d9d06ae3d9830b035506c62aa84ff1616156416887c706360c5a0d5ca0f1d95068e15082ab1899066615082971ac506560cc819481cf35a41448d6e81cb039415080e6832b065475e419985420a2474e4195852e39fa0c8c2a9062105ee01d832682df05bc14f82951b5101c60388dc7053e336a038c2ab00e105be668828919a505b6021802682cb18b431086270c36100411a416187fe0e0c4b240259c0e096c012415f8bd631ac1e5872a82b7160c45941578072417c2d291230435054e4ec8042826316343ad858e823b0a7c1508d2e822701344e54111867e259207ec4f10b1903ce3518793027e3e1c85740cd81e60ddc3bd8ddd019a0fac1f1879303461d8c143867108ba2dfc168812d15ba058a079c3770ef637741f583e3034641fc143867108ba1e4c0b9814705c62b7409640eb85ca0ba449140cda0fe0f8a020c7490e8a0104343404f809e253c4f2405d828e09ec54c8dbc809f1f443078cad019a115c51990f9009e03ac02e85cb01e632b406684570f0e1c642ff81af037206dc2c38383044a0c048bb8253026103ae108821509a640aa02ec4570c1e43e43c387190ca2017411286a7060245dc7848caf002a2d0430a8fbf14ea083c02883671411017622b80cd195a183c51990f9009e1f8c1c2865100ba09fc07e8caf028e401409080c701f20e0c1f480eb021b26a44b985a100ed03f63cb80050d4a03f40078dbf151a10041be8beb070103f651487870242031c158838109de10042af8a8d056e0a6c5e9405d822200cc178805d1949013e4e082d1024a04ac08f85071e12001435386a509de013a07cc0fd05420a6c72340f586ae344a079c96f041d033622b878703fe09d4101840b065a18ac13c40af8f26051a055c37f06d102a63cf80a78f02084a046c3e910fa0c3a044cd3301e6337a041c9a3132d01d6316823480df237c051898880c339241528d28808f05fc0f682d92091010e140810e807f08440a6402d842a0532014c3cb07790096127826518e5008615f80330695003e1ae829f054a2d2a005cf5d08410026005802d001e002426f8595095600a483d86ad0b2e173c2e883930042030c012874f1e720de478f8ad914ba1b041d9887d14fe04345e3402d801600a400480430b2a41ec31185990b9a173c2e1802d09e6003c1c980c3004a3e8c7af8165057202cc03c805300ea42dc6ee821f068620cc43e8aff17d2020c5e3402d80161654004907b0afe16042708527005218942e88fed005a0de478f803f072608545958a6704ca2cd201fc0090b2a41ec294857f0b020d2410a8242805b165400486ad132500a62ca85971cbd00962ca907b0c4618540f581610a7900860b2815f0151003e503800880170024503859520f618940834009801e02ac004836d06f20dcc1a186250c2a1e840af817b00f2002c5f48ab707e602247c084208017003c055800906f2189430a87a102be01e42cb81990d6200941b68373068600845f08bcf17861cbc34a83f30842212c424883b1e82002c1fb86e516f22f2c1768bdc8043189431380ab00120db400783790c2a1e840af840d00f205ec1c98021005a098412f824714de2aa45be8b89171e13a42358028805b18940558009001e0de430a87a102be05ec2cb8199007e17342e186c109e213ac0898b3d0356098459a4029971a0fcc2898a1c804b02ac007800906f2189430a816f0f41003e055800906da0de41b985cd0b86003c01484f1166e0092014c6a103610096055800906f22cfa007c00f00120c8c011c02315860a845584023853e0aac5ec400f804217342e1800f00460b9c5158335023a071c2784023804217342e18c8509e213ac08e8dbc801f0c8c004c2190d5600a41568029001200840078ab100460aac03c8ef517b1003e0148219004a170c2e684ed0d56008400789c102562a84155833b167100a6055839304320dd42e880251e3e00241b783430c4e189401483211e0201e42068bc715f22f0c53b8d1707e6249c1df8061032900a6055821906ea17440128f1f00120084014815702be2f1c5e78bd91562345c28b89168053185431380ab072608641ba85d1004a3c7c2e185cd09da00241b7862500f21034014816f014e04ac0574029978e2f0c68b83f31221009600480ab04320dd41b783430c4e18940128b37178e2be45e78bc3005a00a40af8079081a011a014c2190d56089a012c2190d56089c00480ab04320dd41b783430042130c1c9802900f2055c1908bc715f22f3c5e18bd91562009428b8217131221841e987f102a500a6055821900120dd41b783430c4e1894134840d00523c045e38af9179e01bc5e1404787e6011a014c6250c4e09a42068343098600a455a8ab7153e2aec037c3f3005a011e1c9806e8053189c3128269081a0e4c1a1808900522c146168c0317e2009437183f304e225dc41483d30919) (ReplayFast.packedGroup 6 0x5f40a18a00805f0164014817305e214b4001884f03f1008602c8029005e0bc400181730ef6084c328802106a607e2017c02905e2000c0b9877b042602dc02c87050e123e1c29980330ca21c0c296802f08a6462c20281d306662f4477b86c50d7638bc1f589b91e4e044a017c1730ef605243af8793151e47b2014c04107c6259400186510ef6014c032802f00d201040144069861e04ec08d80b7016206f406b83c302861c0a032c0530082000c26883e51b5a0a3c6c4405380a601660018dff0269014e02980590421017e16c892280b3000c08f804112ca0f8c014830e80a708cc627870501e501463e08822809704940c94041805e1d8c3bd800308ba2dfc0208e790ef6000c338872320fe012c0b187931dee1c0409a404b88ba1d8c3bd8b7f000600bc0208183025a194408f800715ba2a2c04081ff0db6044c417817d011501061f584d1076a0c3c0c68187105d00be4e080038726030c0b181730172010401387c100062ba410a801783b201da005c77b020e1d1c3a582b51781000e06181630006002c00b80270ef6041c017874b0e8e02ec028859900961944059805906f6052404c8f870c022ca2028d1ed0682014a025d16300a2012c02cc36b00a70af44c14051a2c6016427a404b91ee2cb2017c0270ef6041c00b800b0006012c8b1802f12c9012e013877b00821f0400180c302c602e41c9805f045e1c4439381da802f005c020c293004d005e00b802588c2009a00bc3930186005c0b9802500821dec3da81b7020e0b6485884bb165101063e3857505b20b6c2ab40258186058c05c893f084a009c471899f0f82077c4d440178016000c061817302c60e4c00b804100ca0e4c3e3877b020e259417b912f073237c200bc00b0006005c0128026805f3d4c89740258ef6117c4b281071be244ba00bc1d90186058c05c8393004e1f040d6400b8096005c10e827d0726002c1b58065053a1f1a005c27d002e1d341f680030186058c05d850d06f60cac19282b900fa00941bd834300d200bc6c18d951b16002c76f402f86860e4c7e0802f048221f40de8a4900a642ec6d140258726030c10e8017000609f43a6807d0f02102c0b1837b06560ae4192802b017602e4028802480d3353c6ec8d891b5a242c50940518c4e030c1c982330ffe069485d88470cbe070c028806880fb030c001801706860fb403e8aeb162e3f2c59c407d8186087432181630006005c015837b07f61e041c9891300fa199c012406980d221f4634407d8186005c015864300060dec1fd86b704fa1d2c4e8817300fa0b4c16d87ca80fb005c10e83930db61ffc012ca330f8d005e3c080030186058c05d8025002e08dc198804b019a017a025c0c302c60e4c0b9808700832ba41198026804b09f400180c302c602e41c980250082082c025805f85ee2592025c39307d50106020827d004a030c0b182b9043a000c05d80b3017205cc1c9804b00be42ec03e85c90bfa027c423858d195a1f1a04fc7810816114c3e3407d8f0245c40c086270c42211c03e81c1037e048c028407d8cc62ba202fc18105161eac2ff8fc302ea048c8ce909e8097010413e80c302c60ae43c0800302e60e4c7ea90290f92012c1f1828a8097087413e80bb0172030c1c990bb108e060416d82d916a217f43318ee6808309f4001839300823f541f181108083030c0b1827d000600940208007004d010605c8393041625941f582f6804b1e0404f40038186058c05d807d0006194c02581711f9239a4012827d03a202643e4804101a1009602589650096030c0b180b3017601f40b88fc90006194c7348393017205cc14c83e30c8609b46af81570e8a03840a081330bf2017c012414192522a0c02340e1817639a47e481710c8625940fd91e30a3e285411680bb1cd2190c0fd91e30a3e285414c80cd87260f8a025c0650006076403e80c302e6058c05d814102d6012c03b82928097190c06183930f8e1e7c3bf8291017605ac05980b905722ca425f80e10472011c0998b4c8007030c1c980650096030c0b1807d05720e4c05c8065042202ec0b58181028a05c473485f900be1d1400186510ef622b406685b503620712001c3930186058c05c8065028a190c28680030f8e087413641458186058c05d807d02d60ae41c980b900ca08441bb83711aee030c0b183930172019410881730a1a1b6c001877b056a2dfc1b2414181860e4c025c79b20de041a012c0c302c602ec0598173009600943c682d7047216d4343407d80fa01961c980c30466019203ec143028a1f240618163017602e40b98393030a0a4c3bd810703da084403e8141002e0e4c0668753048608f43b08b7e8487009436d8f1d10fa29aa03ec3930422005c066807d045a05744b241ed8726076449481ad80ee08520c2c0c302c602e41c9850d02e605040a280170f8e000c0d6818480071f1c1088dbb1b3237dc6ea841b069a000a0c2c18505b2458a0d6cad3035a08540d781ed009505ae713816a846718f487540938f1a024c0cf42259b7a08fc06d822309a6087e5198b1c84371e1c31e87c113b643ac351881e81eb03d414d829f19d508661088256842f0ca4019824a84270244047832900661c0a102c81f004d07fe085811b067107e6108877083db1e6c10d9103224a0c643cf41eb8d3a0a0c17784088387060402881c283c3))) (q (q (ReplayFast.packedGroup 6 0x2594029819a81a323b448e8673009225ca03dc06d127e042c0138f2d044601ec4d289f522fe3c1c068407b9352247401384fd14662592036c10b00da04544d2406d8222260c4d4810b0b02009c772888710f216844b980b700f61b244b283cb23aa1d0436791cd00d904464d4811b134a072c08889728237042c08ac8ed016d0446013877b0ce21c7439189f71031042e013804f127e042c4b980b70222042c4b98027009e00cc49f89a9132217a47728883110e3cf443c81131306204c2df8ec5150d044e4d48027009e24fc772888710f202dc364896507963b148ea410b8066009c0858b9b1352009c027893f132217a44cf80410cba220c79e886f1dd2183426d4111800e2692085c0331352009c027893f021604362d0897282171f3401340ff9e42013a079c5fb09d5039e1aa81ce81c30d5410c40db86aa09ba06bc355023903361aa8a2280df0d54037402d86aa00b201fc355007d02f61aa913681770d5409940b986aa08c205bc355148902d61aa80da801b0d5400640b386aa2c82058c35521fd02be1aa842c81570d5418f409f86aa46d2046c3550421022e1aa89c0810f0d54105408386aa1f1a00ec01d099202aa040c6a7044d01f684a8cde80f305cc04880a680e7313c11987c10d4604fa034c78708ae09d420581d30406087c3df406786aa2d4c0f8404f8066017c4d4804f00ce26440ec89a500ee18cc2d5891c809f019c02f877b009e07644c889a900ee24740348fe10826030c4cc86350b5501a61aa804f07da03fa033c77b009e019c7b38965082200ca033c77b02b2013c4c8803312e6269421380650d52266424784611da501963bd8fed0826030a027c983043626a44c18065203e0d544c180651e5a00cc32a808712de1774027841712c9019647189830caa26442b8835508b22c846ff81d1010e01543c582e9059e163411280f5021e1a9c00d405581d2015202fcc4f0c7a1f0418390ea80ab1ebc2dc872720b900d61aa8214806300c401a814680a70d541f4404d828e0b0c0b9404b86aa020c2b78a38808326444cf8565135100e601c85a70f26007a01cc0390d5605540208961004d01061aa8039140e1aac0aa86430f2614fc3e38a33035100e60578eaa806f0d54108816e80670d544c6402f940e08ac16281368043162c010402b8332039a014c1a3193900860f4801b80360aac09e401b9d6e0a7c6934019838e0a840ea40159d2e0a546944003802a00641a482dd0005006600a800300320d2472a4019802a0d2400c8441004d00660018021002a00640158643003600bc11f802908f62cb42738791069e092a017c02f0005006e001801b005f047c3af401b8006005400c802107b6419c017801b00560d3c1a5402f888a07f40c58ae7055d006e0109067002a0f6c0018019003614cc384802b0c861894316879106c20e0c3cc8039005e20344f680330b9606ec106844503e900ce4178109023208ec19c402f8eca06840d7866f0ebe11d41da401b8a4a190c103846304421f1410081b5047e0a8c683880d0f2201a41ed83828033010400ac02f0e120084001806500ce1e4c3c78015003214b429980b70162014c01984ef00e6006a019c003004200bc38480670f261e3c00c803700ca190c019804b0099014e015859900f20cda025c7c70a5a37fc19e805510a223a2019c7c7016202dc296802b023e04240198783066e01e40258dff03ce014c02ac8eb08260c2a029c52d0311012e3e3820f03ae1b2445f810d0615006600c801500063b14133403780ca00bc033879301da195462780b480330bc400a802f00ce1e3c03287050042000c2c08019194e1ffc2fd808d024a13cc25b89f6803301940018037011a012400c403780ce1f1c03282f100061604017879313ea0054029878f0e12008401582f900f6176425c84ef0a1e126c0e48301006e0b6c1af804b20ce47b2025c077085a25ca01bc7c7124619c42128973134a26a443a80768033083c0c94015805e2ae40178f8b00aa019c032802f0042000c36d807d0096000c010802f00ca019c02a86db00fa014c3c989f50b021af435f8fbd0f1e00ac02f81150102022c17e862b03ce005400c814f1e4a00dc0c78e8f0746433a02fc5810ffe04bc02f87c68117000c010802f00ca019c02a86db00fa014c2c0878f0f2600ac040862b029e3c9401b808d201222c2040c0530a1e13b42ff85fb011a25fc107407d8b023ef4384802b016e02c408d810b00fa091419b4055805e019c3c78065004200ac00182f10066015410987030db601f63c980b70f1e01e4417853313ea01f47e1880d00e613b486785fb0f8e2ae439f83e880f300ac0a1807880fb00ac4dc815d00f305f41c0406780061d7c032802f0006019c72a834f0a4a047c50a804d809a24fa033c06700050196001806500fa01e4017878f0e121c1401080030c8627043e3802b0066085c38190cf1f0e07e405e877103ce079410a892307ba1f7203ec05900f3000c4e0875e80d31df43c88e1880cb270417840598f82009a017c17302c600bc08f81e100050156178852d02e5014e03c8295070d0086010802680830154001402fa15a000a010c0210f7600bc00187c308ea0b72017c0210f8600a63af800280431dec001802905e205cc0198021005e1d7c3c98965016e14cc3288703008205a41f183fe8083) (ReplayFast.packedGroup 6 0x1c046401f802e00bc024805d001a038c5128663003e1aac057401f802e001c02e802f0092038c51286630042007c31588ab0e4e00ea00fc017000e012402e80e3005e289433180210c9e008c00f800d00761dec39380430c5d00ee00b804900ba038c01780dd1449005e0038dbd007600bc003805d007e0b04055804b0f1e14b457281bb02f6023c00b800906a20164020404b858202ac01f802f000e017400682e700961e34104404b801a006a01fc00716b100be003802f16b200bc024805d001a00fc77a879f0096029a01fc02f009a3c2c4c8802f009a012402e800d140e2d5c03f803e809b012402e800d007203ec3ce8097014d00be02e804d0b4d007600e802e809b27f402e805a8097025c07d403f860601ac189400189de2644000803f0096131c64d829b18fd012e1428eb0800313bc4c8800104c6132c12c80fe800313142648000803b26447b88ef50039010e02181a88037006c3d0404793fa000a01fce4505363ad2017c6a71dea289c5b58190805b01cc43d40298ca602cc03380750ba226fa00dc77b004d005e3ad84ff176d001625a800d1e1e155411480050e4e18a435286a301e6033200ac04903562662006c00700361904321801520f600342ae863d009236f400b89910116033c04287950bfe00a40e686a109da12d4080831d026d00a60248017132236f42ae907b011602142ff84eb096a012c080802f07aa1cb200dc643002a1e5c0038dbd0116018200bc571083d005631e86430c36005400b8797000e36f40468e551d560b3c1668066802f190c00b80c1058d005e31e8643000e36f401f80170059005600a82f5002a190c3cb80c11d5500560068643002a1e5c00380491b7a39541678088802b18f4321861b000e36f401f80470059003631e86430c2e018c0508015003600340a38163016e0132006c05d0c82190c83d806300360054050863d019e00343ca8065024e0284038400d8c32186c32186410c7a018c00a801b0142033c3ca800701420a7c01482ab20f601240378995014603bc20b8413026e257c4bd8dc71a7e003453a40658142265409b80bb00e1006e00a8063014218f432186170f2e006c0408eab1caa04a4026401b80c60a943cb80a100363aac72a8c83059e34dc07780488037018c3cb80a10c86006c030cef50b4d006e35380630f2e0054050864311ea022c095807c802b018c050864300361e5c0308ef50029006e03180a100ba006a031c0330c86001c6de863d00ba01241828d1b0f2e021400f86310c36185c01089a90206334c064808d02c22fda02ec007011501362c582cf05a22fda009c14702e6004c1758091021a067a01ec1d101cd004e0b981470122029c7f0804d007a2644031810b0992131c06980f900261d2c3a380df00860174054866305e9004e0b981470122029c07b8caf0026001c098406380ca42f47f4403d809a05cc0a38091014e018c07b80ab013200f406286430932148c13983fd196a074c5198173028e02447e180a7018a3fa43a3827b0c86017436e900d227604240b580df06f60bec3608a908133018c0268099028e03060038dbc813305cc0a38091014e03dc0558fe90e961d1c04c851f0afe160450a80e6813305cc0a38091014e3fa47f68643021603dc42384ef0132274435d810f022217ec041404d80c60134013405d81060062026c04d0d0a1a0433e814702e602440538a1f00ba3fa4063825503720e0202ec233003201340a381730122029c3ca8f79028e05cc0d48091019621ec17082df0f7e17242ec855b05ea0304003805c8183048406080fc822303e417584c7205e2642086c11905e9042e5b282a116ca0a6c72140ff9d5e132475a40dd8cc6020a068c727189e162a05bc12b0299019601e8f7100c902d635386ed029608d400880ab02cd02be8608082810b00d4038407b94fa18ba039c2e100db2894024406582e602440624053861a3aca028c4d30169012647180078066001c4c180511352009c03285eb0092266431a877b0cb2220c79e886f00da2c943888073127e204c2de805280e7009c3bd806500da2c94388876300a201244cc89a90c6a17ac32c88871922221478c886d110621bc0198651009e062c58c891d07ae24b44cf84f90ac242ac8aa84af0b7a03242a881f5134a186c28c88ef0b3a069a036c051009226644d48635004e17ac32c8887192221e444188410066001c4c189730b42109c3b9893f227a24745608251078d001e02889a9004e01942f580330092266431a8007127e07bc111891d062a0f5c32c8883110e210443c8c9100da25cc3ac8acf02f22b04128839480db01444d48007127e009c02489990e7e3f8c38880c901ba196c4cf400780a226a401380650bd600cc02489990c6a1dec2d080b70cb225cc4438b25000e1b2443c8711134a259408987410796069c3b68277133d019601980511352009c230845d021a24fa029d0ab17090146013807308ba009c3e0863d0b0a2644334891d01fe24fc627873b0ef601244cc89730066086c4c18085226220144b28f191ece470c4d24049804e012431d80ff127e014c0328973015e329c48e87c1189e01440ad85c9134a00cc3db832f21f22592032c02721020122029c02704360126019807b130601b449f810b1352009c06889a5009225cc213806500ee3b94208891d110e)) (q (ReplayFast.packedGroup 5 0x21e416a89730306116c06c918a800b10444c1804918d6057c44187510b7e3cf44378607000732b44cf4001800201740018005028e00c40a8800300ba001400681470d56006a002c00501220004003819e800b000c02e81730002001c0028e5903660d9c50380b904560654029802b0fa6003a002c005013e0022007cea3052e39ca004c001000601740b981cd05ce0014003800d01260392002c05d000600343cf8781000a093402d400580060174067400380020174001800501023aaa002c009000a1bb40a5809b002206a402e8003001a1e3c04e800f00f50026001805d00120bc2002c00500131a9c1138000800b002402e8003002603d417886ed000e006475580050e12020c7c38050800b001c1a281e901d20012009c00300ba0bc400680070026005c2c5801908aa03a401440198006017400380e0802f1e04006800300ba0bc43768013144e1a8c00f879c8027000c02e800f000e147450a80e10013086c01340038002001c18480470181000600180590002002402e800d002601e43cf40138012017400682b300060004003800d1b7a14b429281b50cd602f433685c301ad000e000800900ba0034001875f049a00643c0879d0d460812001c0010012001c0068013002e1e4c00e8dbd00061c2429280830ca20e140a981650ff9007600080070e0a36f200bc0130f020024003805d001a03dc0b9838b002e1bdc01e862e802f0004004805d02e60244009800d1e12001c00b817301ce21ec0e8845505c2019a00bc17301060e1422b803d03d5004e0008009000e017400986d9000636f2009c01300890006004800700ba00340a3800f14fa0bc43768017144e1a6c3528001003a078c2c58eab0b92020c3c78cad0469007602e8009028e0bc43768017144e1a6c3528001003a198c016401780ba00240a382f114fa003c0068017046a1e3c159401780ba00240a380170a3a003c0038a1501c2007400fc66304ad0076004805d1d55005e02e8009028e1c24178804903ee025c15f82e902d90026013801d002e00bc003805d001a1dec3e080390f421a9c3828f87001200dc04680eb00d900263538f87009e002400f80510169007e02780090d4e3e1c3288dff008a007c0bf85ff0bbe12dc343873903ba0d9c06d401f806a05ba00ec01d003e1a9c51386eb0452001c01180210b1603a44554021803e005c02e8ef5003a00840174023803e005c02e8ef5005e001c01b80218cc605ba00ec01f002e017477a8521014a00343538a270dd21bac114802f000e01240718095210e079401b80870cc209ac00e907b169e154c02b401f804e005c02e801f000e08cc01080e900e2) (q (ReplayFast.packedGroup 4 0x2441588fd130625cc2138de4800b009c0018efd0006009c4c1888b001a26a401380330092000c4b9841107821d644b28f37000e239c05f91190e761e6c0028a04801b000c02f8026801703b42c5400981da00d2000c0010015001e0008292800b000409c40038066001c49f80010092009c3bd87c11352000c2f5891d02ee0f5c4d385f11306264413a845708160724002873b001201a441f8711001d00264d485eb004e01244cc80150faa045c056899e800b000413a80270ef6115c20581c90a0e01243d080050272065c4cc810f0faa2e12003c00100121e6c06180070092009c4cc8c4f01e206ac04680d11bd90026013873b001a259400889a90c7a43e400440118ef63d9c00082930025003600082930ef61cec0068011002717ac4738659110e21e4896907f12e5004600089a9046604e4208881f1305003e00381da801b00043bd864101aa0aec3918009800203c461a40058002190c06190c0800700cc0018f37004e1dec4d480770092269431985a112e602c48e9854d133d000e00089a900ee009c4b280490bd600144cc84111306115c14e819d0392074c3ea8b1d000500164d485eb00921dec000810701861cec0028991001219747728569134a138c4cf4009935200043bd81070e7600144c885ff0822260c00381d9110e) (ReplayFast.packedGroup 2 0x24800d00060764013800500ee0024782800d0092000c0ec800500ee00240038001031607cc0648027006624744d48055133e15a482d888f0fd60412000c03313060034024800303b2001403b8009000e26a401389731032109c02a8001001602fc6ef4007804a000a002c027006601240068003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30268 : (runProg 6 (evenMask 217) (s30268,get4 s30268 0) p30268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h56 h60 h64 h78 h84 h87 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84) u120 120)
  have good : Claims4 f s30268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,(R (R Z5643 u56 56) u120 120),Z813,Z813⟩,⟨Z1509,Z6540,Z1509,Z1509⟩,⟨(R Z2294 u124 124),Z7406,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3756,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1083 87),Z5992,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1671,Z6789,Z1671,Z1671⟩,⟨(R u113 Z2511 113),(R Z7577 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,(R (R Z4879 u56 56) u120 120),Z372,Z372⟩,⟨(R u20 Z1212 20),Z6196,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z1924 109),Z6964,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2759 u62 62)⟩,⟨⟨(R u107 Z547 107),(R (R Z5143 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1358 u94 94),Z6362,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2088,(R Z7293 u16 16),Z2088,Z2088⟩,(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5713 u56 56) u120 120),Z926,Z926⟩,⟨(R (R u30 (R Z1544 u14 14) 30) u62 62),Z6610,(R (R u30 (R Z1544 u14 14) 30) u62 62),(R (R u30 (R Z1544 u14 14) 30) u62 62)⟩,⟨(R u109 Z2321 109),Z7430,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R u30 Z1110 30),(R Z6038 u16 16),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1774,Z6833,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R Z7632 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z394,Z4981,Z394,Z394⟩,⟨(R Z1279 u17 17),(R Z6244 u16 16),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1975,Z7012,Z1975,Z1975⟩,Z2830⟩,⟨⟨Z592,(R (R Z5177 u14 14) u78 78),Z592,Z592⟩,⟨Z1391,Z6402,Z1391,Z1391⟩,⟨Z2177,(R Z7312 u16 16),Z2177,Z2177⟩,(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z991 20),Z5773,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1602,(R Z6710 u64 64),Z1602,Z1602⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7469,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R Z1142 u94 94),Z6084,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1833 u97 97),Z6895,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2605 113),Z7693,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5072 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1306 u81 81),(R (R Z6292 u16 16) u64 64),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1995,(R Z7117 u64 64),Z1995,Z1995⟩,(R u60 Z2962 60)⟩,⟨⟨Z614,(R (R Z5264 u56 56) u120 120),Z614,Z614⟩,⟨(R u60 Z1420 60),(R Z6448 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2225 43),(R Z7336 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,⟨(R u20 Z1007 20),Z5954,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u87 Z1618 87),(R Z6763 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2480,Z7526,Z2480,Z2480⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4763 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),Z6150,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1876,Z6933,Z1876,Z1876⟩,(R u49 Z2682 49)⟩,⟨⟨Z499,(R (R Z5121 u14 14) u78 78),Z499,Z499⟩,⟨(R u30 Z1325 30),Z6328,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2051,(R Z7201 u64 64),Z2051,Z2051⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z749 u16 16),Z5444,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1451,Z6486,Z1451,Z1451⟩,⟨Z2242,(R Z7372 u16 16),Z2242,Z2242⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3464,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,(R (R Z5659 u56 56) u120 120),Z823,Z823⟩,⟨(R Z1515 u94 94),Z6548,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2306 45),Z7413,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1097 30),Z6005,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z1675 u94 94),Z6800,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2522,Z7593,Z2522,Z2522⟩⟩,⟨⟨Z381,(R (R Z4904 u14 14) u78 78),Z381,Z381⟩,⟨(R (R Z1225 u23 23) u56 56),Z6214,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 Z1936 109),Z6969,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u126 Z2777 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5149 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1362,Z6374,Z1362,Z1362⟩,⟨(R Z2098 u120 120),(R Z7297 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5728 u56 56) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1575,(R Z6628 u64 64),Z1575,Z1575⟩,⟨(R u109 Z2325 109),Z7438,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z270,Z3842,Z270,Z270⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨(R Z1780 u97 97),Z6843,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2556 113),Z7648,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,(R (R Z5025 u56 56) u120 120),Z398,Z398⟩,⟨Z1284,(R Z6252 u16 16),Z1284,Z1284⟩,⟨Z1982,(R Z7026 u64 64),Z1982,Z1982⟩,(R Z2834 u120 120)⟩,⟨⟨Z599,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),Z599,Z599⟩,⟨Z1395,Z6410,Z1395,Z1395⟩,⟨Z2201,(R Z7320 u16 16),Z2201,Z2201⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z995 20),(R (R Z5785 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u87 Z1606 87),Z6717,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7478 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R Z1147 u94 94),(R Z6100 u64 64),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1853,Z6905,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7728,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5092 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1310,Z6300,Z1310,Z1310⟩,⟨Z2018,(R Z7175 u16 16),Z2018,Z2018⟩,(R u126 Z2989 126)⟩,⟨⟨Z618,Z5276,Z618,Z618⟩,⟨Z1425,Z6456,Z1425,Z1425⟩,⟨(R u107 Z2229 107),(R Z7341 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3317⟩⟩,⟨⟨⟨Z159,Z3654,Z159,Z159⟩,⟨Z1042,(R Z5968 u16 16),Z1042,Z1042⟩,⟨(R u30 Z1627 30),(R Z6769 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2484,Z7552,Z2484,Z2484⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4809 u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),(R Z6168 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1882,Z6938,Z1882,Z1882⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z5127 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1336,Z6336,Z1336,Z1336⟩,⟨Z2058,Z7223,Z2058,Z2058⟩,(R u60 Z3067 60)⟩,⟨⟨Z755,(R (R Z5477 u56 56) u120 120),Z755,Z755⟩,⟨(R (R Z1464 u84 84) u124 124),Z6494,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2247 43),(R Z7383 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),Z5671,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1520 30),Z6556,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2312 45),Z7419,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,Z6010,Z1101,Z1101⟩,⟨(R Z1754 u33 33),Z6812,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2528 49),Z7608,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z385,(R (R Z4910 u14 14) u78 78),Z385,Z385⟩,⟨Z1241,Z6226,Z1241,Z1241⟩,⟨Z1955,Z6975,Z1955,Z1955⟩,Z2787⟩,⟨⟨Z565,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),Z565,Z565⟩,⟨Z1382,Z6384,Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7302 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3189 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z5739 u56 56) u120 120),Z936,Z936⟩,⟨Z1582,Z6662,Z1582,Z1582⟩,⟨Z2329,Z7448,Z2329,Z2329⟩⟩,⟨⟨Z277,Z3849,Z277,Z277⟩,⟨Z1125,Z6054,Z1125,Z1125⟩,⟨(R u43 Z1789 43),Z6869,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z7668,Z2575,Z2575⟩⟩,⟨⟨Z402,(R (R Z5060 u14 14) u78 78),Z402,Z402⟩,⟨Z1292,(R Z6266 u16 16),Z1292,Z1292⟩,⟨Z1987,(R Z7056 u16 16),Z1987,Z1987⟩,(R u113 Z2921 113)⟩,⟨⟨Z605,(R (R Z5243 u56 56) u120 120),Z605,Z605⟩,⟨Z1409,Z6422,Z1409,Z1409⟩,⟨Z2205,(R Z7325 u16 16),Z2205,Z2205⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z999 20),(R (R Z5819 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1610,Z6726,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7489,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨(R u87 Z1178 87),Z6110,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1861,(R Z6919 u16 16),Z1861,Z1861⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7764,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z475,(R (R Z5097 u14 14) u78 78),Z475,Z475⟩,⟨(R u30 Z1314 30),Z6308,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2038,(R Z7183 u16 16),Z2038,Z2038⟩,Z2999⟩,⟨⟨(R u109 Z660 109),Z5298,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u60 Z1429 60),Z6468,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2234 107),(R Z7349 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3324⟩⟩,⟨⟨⟨Z172,Z3684,Z172,Z172⟩,⟨(R Z1067 u17 17),Z5976,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1657,(R Z6775 u16 16),Z1657,Z1657⟩,⟨(R u49 Z2492 49),(R Z7560 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z356,Z4848,Z356,Z356⟩,⟨(R u87 Z1194 87),Z6176,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1887,(R Z6945 u64 64),Z1887,Z1887⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z5133 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1343,(R Z6346 u64 64),Z1343,Z1343⟩,⟨Z2067,Z7238,Z2067,Z2067⟩,(R u60 Z3076 60)⟩,⟨⟨Z774,Z5587,Z774,Z774⟩,⟨(R u30 Z1468 30),Z6506,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2251 43),(R Z7390 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z894 20),(R (R Z5698 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u30 (R Z1540 u14 14) 30),Z6564,(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u109 Z2316 109),Z7426,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R Z6026 u64 64),Z1105,Z1105⟩,⟨Z1769,Z6823,Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z7623,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z390,(R (R Z4915 u14 14) u78 78),Z390,Z390⟩,⟨Z1267,(R Z6236 u16 16),Z1267,Z1267⟩,⟨Z1964,Z6980,Z1964,Z1964⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1387,Z6394,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z981 87),Z5761,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1591,(R Z6686 u64 64),Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z7463,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z1133,Z6064,Z1133,Z1133⟩,⟨(R u107 Z1819 107),(R Z6873 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),Z7678,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,(R (R Z5065 u14 14) u78 78),Z406,Z406⟩,⟨(R Z1301 u81 81),(R Z6278 u16 16),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1991,Z7090,Z1991,Z1991⟩,Z2942⟩,⟨⟨Z610,Z5253,Z610,Z610⟩,⟨Z1413,Z6434,Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R Z7330 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1003 20),Z5838,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1614,Z6736,Z1614,Z1614⟩,⟨(R (R Z2458 u16 16) u64 64),Z7507,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z333,(R (R Z4755 u14 14) u78 78),Z333,Z333⟩,⟨(R u87 Z1182 87),Z6124,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1866,(R Z6926 u16 16),Z1866,Z1866⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7836 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z5116 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u30 Z1319 30),Z6320,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2047,Z7190,Z2047,Z2047⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z724,Z5432,Z724,Z724⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6478,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u107 Z2238 107),(R Z7358 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3353⟩⟩,⟨⟨⟨Z180,Z3721,Z180,Z180⟩,⟨(R u87 Z1072 87),Z5984,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1661,Z6783,Z1661,Z1661⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7572,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z363,Z4860,Z363,Z363⟩,⟨(R u87 Z1198 87),Z6186,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u45 Z1892 45),Z6959,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731⟩,⟨⟨(R u43 Z522 43),(R (R Z5139 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1353,Z6354,Z1353,Z1353⟩,⟨Z2080,Z7253,Z2080,Z2080⟩,(R u45 Z3121 45)⟩,⟨⟨Z809,Z5616,Z809,Z809⟩,⟨Z1503,Z6518,Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z7398,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z820,Z5653,Z820,Z820⟩,⟨Z1510,Z6542,Z1510,Z1510⟩,⟨(R u45 Z2299 45),(R Z7410 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3758,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1093 u81 81),Z5998,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1672 u94 94),(R Z6792 u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2512 113),Z7578,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4885 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1213 20),Z6202,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z1925 109),Z6965,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1359 u94 94),Z6364,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2090,(R Z7294 u16 16),Z2090,Z2090⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5716,Z927,Z927⟩,⟨(R (R u30 (R Z1545 u14 14) 30) u62 62),Z6612,(R (R u30 (R Z1545 u14 14) 30) u62 62),(R (R u30 (R Z1545 u14 14) 30) u62 62)⟩,⟨(R u109 Z2322 109),Z7432,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3823,Z263,Z263⟩,⟨Z1111,(R Z6040 u16 16),Z1111,Z1111⟩,⟨Z1775,(R Z6838 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z7639,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z4991,Z395,Z395⟩,⟨(R Z1280 u17 17),(R Z6246 u16 16),(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z1976,Z7018,Z1976,Z1976⟩,(R u87 Z2831 87)⟩,⟨⟨Z594,(R (R Z5178 u14 14) u78 78),Z594,Z594⟩,⟨Z1392,Z6404,Z1392,Z1392⟩,⟨Z2178,(R Z7313 u16 16),Z2178,Z2178⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z992 20),Z5774,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u87 Z1603 87),(R Z6712 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7470,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1143 u94 94),Z6086,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1837,(R Z6900 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z7695,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5089 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z6294,Z1307,Z1307⟩,⟨Z1996,(R Z7136 u64 64),Z1996,Z1996⟩,(R Z2971 u62 62)⟩,⟨⟨Z615,Z5267,Z615,Z615⟩,⟨(R u20 Z1421 20),Z6450,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u107 Z2226 107),(R Z7337 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨(R u20 Z1008 20),Z5956,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1621,(R Z6764 u16 16),Z1621,Z1621⟩,⟨Z2481,Z7527,Z2481,Z2481⟩⟩,⟨⟨(R u87 Z342 87),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1187 87),Z6152,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1877,Z6934,Z1877,Z1877⟩,(R u49 Z2688 49)⟩,⟨⟨Z500,(R (R Z5122 u14 14) u78 78),Z500,Z500⟩,⟨(R u30 Z1326 30),Z6330,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2053,Z7215,Z2053,Z2053⟩,(R u107 Z3044 107)⟩,⟨⟨Z750,Z5454,Z750,Z750⟩,⟨(R (R Z1461 u84 84) u124 124),Z6488,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),(R Z7373 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),Z5662,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1516 u94 94),Z6550,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2307 45),Z7415,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1098,Z6006,Z1098,Z1098⟩,⟨(R Z1677 u94 94),Z6801,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2525 49),Z7595,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z382,(R (R Z4906 u14 14) u78 78),Z382,Z382⟩,⟨(R u87 Z1229 87),Z6216,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z1939 u97 97),(R Z6970 u64 64),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z5150 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1365,Z6376,Z1365,Z1365⟩,⟨(R Z2099 u120 120),(R Z7299 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5734 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1576,Z6634,Z1576,Z1576⟩,⟨(R u109 Z2326 109),Z7442,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3845,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1115 30),Z6048,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z1781 u97 97),(R Z6847 u64 64),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2557 113),Z7662,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z399,Z5042,Z399,Z399⟩,⟨Z1286,(R Z6254 u16 16),Z1286,Z1286⟩,⟨Z1984,(R Z7030 u64 64),Z1984,Z1984⟩,Z2893⟩,⟨⟨Z602,(R (R Z5186 u14 14) u78 78),Z602,Z602⟩,⟨Z1397,Z6412,Z1397,Z1397⟩,⟨Z2202,(R Z7321 u16 16),Z2202,Z2202⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z996 20),(R (R Z5792 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u87 Z1607 87),Z6718,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7479,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z309,Z3882,Z309,Z309⟩,⟨(R u87 Z1175 87),Z6102,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1856,Z6913,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7754,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,(R (R Z5093 u14 14) u78 78),Z455,Z455⟩,⟨Z1311,Z6302,Z1311,Z1311⟩,⟨Z2020,(R Z7176 u16 16),Z2020,Z2020⟩,(R u126 Z2990 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5281 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1426 60),Z6462,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2230 107),(R Z7343 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3656,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1063 u17 17) u23 23),Z5970,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R u30 Z1636 30),(R Z6771 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2485,(R Z7556 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z348,Z4830,Z348,Z348⟩,⟨(R u87 Z1191 87),(R Z6170 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1884,Z6940,Z1884,Z1884⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z5129 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1337,Z6338,Z1337,Z1337⟩,⟨Z2060,Z7225,Z2060,Z2060⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z758,Z5482,Z758,Z758⟩,⟨(R (R Z1465 u84 84) u124 124),Z6496,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7384 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,Z5682,Z828,Z828⟩,⟨(R u30 Z1521 30),Z6558,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2313 109),(R Z7422 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,Z6012,Z1102,Z1102⟩,⟨(R Z1755 u33 33),(R Z6817 u64 64),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7611 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z386,(R (R Z4911 u14 14) u78 78),Z386,Z386⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z6230 u64 64),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1956,Z6976,Z1956,Z1956⟩,Z2801⟩,⟨⟨Z573,(R (R Z5164 u14 14) u78 78),Z573,Z573⟩,⟨Z1383,Z6386,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z962 u17 17) u23 23),(R (R Z5743 u56 56) u120 120),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1584,(R Z6672 u64 64),Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z7449,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z283,Z3854,Z283,Z283⟩,⟨Z1127,Z6056,Z1127,Z1127⟩,⟨(R Z1807 u33 33),Z6870,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2576 49),Z7669,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z403,(R (R Z5061 u14 14) u78 78),Z403,Z403⟩,⟨Z1293,(R Z6273 u16 16),Z1293,Z1293⟩,⟨Z1988,(R (R Z7067 u16 16) u64 64),Z1988,Z1988⟩,(R u113 Z2928 113)⟩,⟨⟨Z607,Z5247,Z607,Z607⟩,⟨Z1410,Z6426,Z1410,Z1410⟩,⟨Z2206,(R Z7326 u16 16),Z2206,Z2206⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1000 20),Z5823,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1611,Z6727,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7493,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3886,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1179 87),Z6112,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1862,(R Z6920 u16 16),Z1862,Z1862⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7802 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1316,Z6310,Z1316,Z1316⟩,⟨Z2043,(R Z7184 u16 16),Z2043,Z2043⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u109 Z663 109),(R (R Z5303 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u20 Z1430 20),Z6470,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2235 107),(R Z7351 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3326⟩⟩,⟨⟨⟨Z174,Z3688,Z174,Z174⟩,⟨(R (R Z1068 u17 17) u23 23),Z5978,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1658,Z6779,Z1658,Z1658⟩,⟨(R u49 Z2495 49),Z7567,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z357,Z4851,Z357,Z357⟩,⟨(R u87 Z1195 87),Z6178,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1888,Z6947,Z1888,Z1888⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z511 u78 78),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1347,(R Z6348 u64 64),Z1347,Z1347⟩,⟨Z2076,Z7244,Z2076,Z2076⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z775,(R (R Z5594 u56 56) u120 120),Z775,Z775⟩,⟨(R u30 Z1471 30),Z6510,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7391 u16 16) u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3500,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z898 20),Z5701,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z6566 u64 64),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2317 109),Z7427,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1106 30),(R Z6028 u64 64),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1770,Z6824,Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z7626 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z391,(R (R Z4916 u14 14) u78 78),Z391,Z391⟩,⟨(R Z1275 u17 17),(R Z6238 u16 16),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1970,(R Z6981 u64 64),Z1970,Z1970⟩,Z2827⟩,⟨⟨(R Z588 u16 16),(R (R Z5171 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1388,Z6396,Z1388,Z1388⟩,⟨Z2155,(R Z7307 u16 16),Z2155,Z2155⟩,(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R Z5764 u56 56) u120 120),Z982,Z982⟩,⟨Z1599,(R Z6688 u64 64),Z1599,Z1599⟩,⟨(R u109 Z2357 109),Z7464,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨Z1134,Z6074,Z1134,Z1134⟩,⟨(R u107 Z1827 107),(R Z6877 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z7681 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5066 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1302 u81 81),(R Z6280 u16 16),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1992,(R Z7094 u64 64),Z1992,Z1992⟩,Z2946⟩,⟨⟨Z611,(R (R Z5254 u56 56) u120 120),Z611,Z611⟩,⟨Z1416,Z6438,Z1416,Z1416⟩,⟨(R u43 Z2222 43),(R (R Z7331 u16 16) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1004 20),(R (R Z5843 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u87 Z1615 87),Z6742,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7508,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4756 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1183 87),Z6126,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1867,(R Z6928 u16 16),Z1867,Z1867⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z485 u14 14),(R (R Z5117 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u30 Z1320 30),Z6322,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2048,Z7191,Z2048,Z2048⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z746 u16 16),Z5433,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1440,Z6480,Z1440,Z1440⟩,⟨(R u107 Z2239 107),(R Z7360 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3372⟩⟩,⟨⟨⟨Z185,Z3722,Z185,Z185⟩,⟨Z1076,Z5986,Z1076,Z1076⟩,⟨Z1668,Z6786,Z1668,Z1668⟩,⟨(R u113 Z2506 113),Z7573,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,(R (R Z4864 u56 56) u120 120),Z365,Z365⟩,⟨(R u87 Z1199 87),Z6188,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 Z1898 45),Z6960,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2734⟩,⟨⟨(R u43 Z531 43),(R (R Z5140 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1354 u94 94),Z6356,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2082,Z7255,Z2082,Z2082⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z810,(R (R Z5621 u56 56) u120 120),Z810,Z810⟩,⟨Z1504,Z6522,Z1504,Z1504⟩,⟨(R u107 Z2273 107),Z7399,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z5656,Z821,Z821⟩,⟨(R Z1513 u94 94),Z6544,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2300 45),Z7411,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3759,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1095,Z6000,Z1095,Z1095⟩,⟨(R Z1673 u94 94),Z6794,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2515 113),Z7586,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4890 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,Z6206,Z1215,Z1215⟩,⟨(R u109 Z1930 109),Z6966,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u107 Z551 107),(R (R Z5147 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,Z6370,Z1360,Z1360⟩,⟨Z2093,(R Z7295 u16 16),Z2093,Z2093⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,(R (R Z5721 u56 56) u120 120),Z929,Z929⟩,⟨Z1572,Z6618,Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z7433 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3825,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u30 Z1112 30),Z6042,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1777,Z6840,Z1777,Z1777⟩,⟨(R u113 Z2554 113),Z7644,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z396,Z4992,Z396,Z396⟩,⟨Z1281,(R Z6248 u16 16),Z1281,Z1281⟩,⟨Z1979,Z7022,Z1979,Z1979⟩,(R u87 Z2832 87)⟩,⟨⟨Z596,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),Z596,Z596⟩,⟨Z1393,Z6406,Z1393,Z1393⟩,⟨Z2197,(R Z7314 u16 16),Z2197,Z2197⟩,Z3211⟩⟩,⟨⟨⟨Z87,Z3578,Z87,Z87⟩,⟨(R u20 Z993 20),Z5778,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1604,Z6713,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7474,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1145 u94 94),Z6090,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1849,(R Z6901 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z7718,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5090 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1308 30),Z6296,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2006,(R Z7166 u64 64),Z2006,Z2006⟩,(R u126 Z2978 126)⟩,⟨⟨Z616,Z5271,Z616,Z616⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6452,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u107 Z2227 107),(R Z7338 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3641,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1009 20),Z5962,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1625,(R Z6766 u16 16),Z1625,Z1625⟩,⟨Z2482,(R Z7530 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4767 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1188 87),Z6156,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1879,Z6935,Z1879,Z1879⟩,(R u49 Z2694 49)⟩,⟨⟨Z501,(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),Z501,Z501⟩,⟨Z1327,Z6332,Z1327,Z1327⟩,⟨Z2054,Z7216,Z2054,Z2054⟩,(R u107 Z3045 107)⟩,⟨⟨Z752,Z5456,Z752,Z752⟩,⟨(R Z1462 u124 124),(R Z6490 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7376 u16 16) u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3467,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z825 u78 78),Z5666,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1517 u94 94),Z6552,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),Z7417,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,Z6007,Z1099,Z1099⟩,⟨Z1731,(R Z6805 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7596 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z383,(R (R Z4908 u14 14) u78 78),Z383,Z383⟩,⟨(R u87 Z1230 87),Z6218,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1943,Z6972,Z1943,Z1943⟩,(R u126 Z2780 126)⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1371,Z6378,Z1371,Z1371⟩,⟨(R Z2100 u120 120),(R Z7300 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u126 Z3185 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5737,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1578,Z6638,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R Z7443 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3847,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1122,Z6050,Z1122,Z1122⟩,⟨(R Z1782 u97 97),Z6857,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2558 113),Z7663,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z400,(R (R Z5043 u56 56) u120 120),Z400,Z400⟩,⟨Z1287,(R Z6256 u16 16),Z1287,Z1287⟩,⟨Z1985,Z7032,Z1985,Z1985⟩,(R u49 Z2898 49)⟩,⟨⟨Z603,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),Z603,Z603⟩,⟨Z1407,Z6418,Z1407,Z1407⟩,⟨Z2203,(R Z7322 u16 16),Z2203,Z2203⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z997 20),(R (R Z5798 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1608,Z6719,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7482 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3883,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1176 87),(R Z6106 u16 16),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1858,(R Z6917 u16 16),Z1858,Z1858⟩,⟨Z2626,Z7759,Z2626,Z2626⟩⟩,⟨⟨Z459,(R (R Z5094 u14 14) u78 78),Z459,Z459⟩,⟨(R u30 Z1312 30),Z6304,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2021,(R Z7177 u16 16),Z2021,Z2021⟩,(R u126 Z2991 126)⟩,⟨⟨(R u109 Z657 109),Z5287,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u20 Z1427 20),Z6464,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u107 Z2232 107),(R Z7345 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3672,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1064 u17 17) u23 23),Z5972,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6773 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2486,Z7557,Z2486,Z2486⟩⟩,⟨⟨Z353,(R (R Z4834 u56 56) u120 120),Z353,Z353⟩,⟨(R u87 Z1192 87),(R Z6172 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1885,Z6941,Z1885,Z1885⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z5130 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1341,Z6342,Z1341,Z1341⟩,⟨Z2062,(R Z7226 u64 64),Z2062,Z2062⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z772,(R (R Z5484 u56 56) u120 120),Z772,Z772⟩,⟨Z1466,Z6502,Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R (R Z7387 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z5692,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1524 30),Z6560,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2314 109),Z7423,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1103 30),Z6014,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1756 u33 33),Z6819,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2530 49),(R Z7617 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z387,(R (R Z4912 u14 14) u78 78),Z387,Z387⟩,⟨Z1254,(R Z6232 u64 64),Z1254,Z1254⟩,⟨Z1961,Z6977,Z1961,Z1961⟩,Z2804⟩,⟨⟨Z579,(R (R Z5166 u14 14) u78 78),Z579,Z579⟩,⟨Z1384,Z6388,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7304 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z979 87),(R (R Z5749 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1585,Z6680,Z1585,Z1585⟩,⟨(R u45 Z2331 45),Z7451,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z285,Z3858,Z285,Z285⟩,⟨Z1128,Z6058,Z1128,Z1128⟩,⟨(R u107 Z1815 107),Z6871,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z7673,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z404,(R (R Z5062 u14 14) u78 78),Z404,Z404⟩,⟨Z1296,(R Z6274 u16 16),Z1296,Z1296⟩,⟨Z1989,Z7070,Z1989,Z1989⟩,(R u113 Z2934 113)⟩,⟨⟨Z608,Z5248,Z608,Z608⟩,⟨Z1411,Z6430,Z1411,Z1411⟩,⟨(R u43 Z2212 43),(R Z7327 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1001 20),(R (R Z5824 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u87 Z1612 87),(R Z6730 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2435,Z7496,Z2435,Z2435⟩⟩,⟨⟨Z331,(R (R Z4751 u14 14) u78 78),Z331,Z331⟩,⟨(R u87 Z1180 87),Z6114,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1863,(R Z6922 u16 16),Z1863,Z1863⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7826 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z5101 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1317,Z6312,Z1317,Z1317⟩,⟨Z2044,(R Z7186 u16 16),Z2044,Z2044⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u109 Z664 109),Z5306,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6472,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u107 Z2236 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3328⟩⟩,⟨⟨⟨Z176,Z3708,Z176,Z176⟩,⟨(R u87 Z1070 87),Z5980,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1659,Z6780,Z1659,Z1659⟩,⟨(R u49 Z2496 49),Z7568,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z359,(R (R Z4855 u56 56) u120 120),Z359,Z359⟩,⟨(R u87 Z1196 87),Z6180,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1889,Z6954,Z1889,Z1889⟩,(R u113 Z2725 113)⟩,⟨⟨Z512,(R (R Z5137 u14 14) u78 78),Z512,Z512⟩,⟨Z1348,Z6350,Z1348,Z1348⟩,⟨Z2077,Z7246,Z2077,Z2077⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z776,Z5600,Z776,Z776⟩,⟨(R u30 Z1473 30),Z6514,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2269 107),(R Z7393 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u20 Z899 20),Z5709,(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R (R u30 (R Z1542 u14 14) 30) u62 62),(R Z6568 u64 64),(R (R u30 (R Z1542 u14 14) 30) u62 62),(R (R u30 (R Z1542 u14 14) 30) u62 62)⟩,⟨(R u109 Z2319 109),Z7428,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,Z6032,Z1107,Z1107⟩,⟨Z1771,Z6825,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z7628,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z392,(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120),Z392,Z392⟩,⟨(R Z1276 u17 17),(R Z6240 u16 16),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1972,Z6997,Z1972,Z1972⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z590 u16 16),(R (R Z5173 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1389,(R Z6398 u64 64),Z1389,Z1389⟩,⟨Z2175,(R Z7308 u16 16),Z2175,Z2175⟩,(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5769,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u87 Z1600 87),Z6702,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7467 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z3862,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1137,Z6078,Z1137,Z1137⟩,⟨(R u107 Z1828 107),(R Z6885 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z7683,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5068 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1304 u81 81),(R Z6282 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1993,Z7112,Z1993,Z1993⟩,(R u60 Z2960 60)⟩,⟨⟨Z612,Z5257,Z612,Z612⟩,⟨(R u60 Z1417 60),Z6442,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2223 43),(R Z7332 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1005 20),Z5856,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u87 Z1616 87),(R Z6747 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7511 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z335,(R (R Z4757 u14 14) u78 78),Z335,Z335⟩,⟨(R u87 Z1184 87),Z6130,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1869,(R Z6930 u16 16),Z1869,Z1869⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z488,(R (R Z5118 u14 14) u78 78),Z488,Z488⟩,⟨Z1323,Z6324,Z1323,Z1323⟩,⟨Z2049,Z7192,Z2049,Z2049⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z747 u16 16),Z5435,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1442,Z6482,Z1442,Z1442⟩,⟨(R u107 Z2240 107),(R (R Z7361 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3373⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3735,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1077,Z5988,Z1077,Z1077⟩,⟨Z1669,Z6787,Z1669,Z1669⟩,⟨(R u113 Z2507 113),Z7574,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z4867,Z366,Z366⟩,⟨(R u87 Z1200 87),Z6190,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z1904 45),Z6961,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R u107 Z542 107),(R (R Z5141 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1355 u94 94),Z6358,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2084,Z7267,Z2084,Z2084⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z811,(R (R Z5628 u56 56) u120 120),Z811,Z811⟩,⟨Z1506,(R Z6532 u64 64),Z1506,Z1506⟩,⟨(R u107 Z2275 107),Z7401,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,Z5658,Z822,Z822⟩,⟨(R Z1514 u94 94),Z6546,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),Z7412,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,Z6002,Z1096,Z1096⟩,⟨(R Z1674 u94 94),Z6796,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7587 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z380,(R (R Z4894 u56 56) u120 120),Z380,Z380⟩,⟨(R u20 Z1218 20),Z6210,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z1931 109),Z6967,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u126 Z2769 126)⟩,⟨⟨(R u107 Z554 107),(R (R Z5148 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1361,Z6372,Z1361,Z1361⟩,⟨(R Z2096 u120 120),(R Z7296 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z5727,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1573,Z6622,Z1573,Z1573⟩,⟨(R u109 Z2324 109),Z7434,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3830,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1113 30),Z6044,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1778 u97 97),Z6842,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2555 113),Z7647,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z397,Z5002,Z397,Z397⟩,⟨Z1283,(R Z6250 u16 16),Z1283,Z1283⟩,⟨Z1981,Z7023,Z1981,Z1981⟩,(R u87 Z2833 87)⟩,⟨⟨Z597,(R (R Z5182 u14 14) u78 78),Z597,Z597⟩,⟨Z1394,Z6408,Z1394,Z1394⟩,⟨Z2199,(R Z7315 u16 16),Z2199,Z2199⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u20 Z994 20),(R (R Z5779 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1605,(R Z6715 u16 16),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7475,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3880,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1146 u94 94),Z6094,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1850,Z6904,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z7726 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5091 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z6298,Z1309,Z1309⟩,⟨Z2017,(R Z7173 u16 16),Z2017,Z2017⟩,(R u126 Z2979 126)⟩,⟨⟨Z617,(R (R Z5273 u56 56) u120 120),Z617,Z617⟩,⟨(R u60 Z1423 60),Z6454,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2228 107),(R Z7339 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3649,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1014 20),(R Z5966 u16 16),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u30 Z1626 30),(R Z6767 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2483,Z7547,Z2483,Z2483⟩⟩,⟨⟨(R u87 Z345 87),Z4805,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1189 87),Z6158,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1880,Z6936,Z1880,Z1880⟩,(R u113 Z2708 113)⟩,⟨⟨Z505,(R (R Z5126 u14 14) u78 78),Z505,Z505⟩,⟨Z1335,Z6334,Z1335,Z1335⟩,⟨Z2056,Z7217,Z2056,Z2056⟩,(R Z3047 u124 124)⟩,⟨⟨Z753,(R (R Z5460 u56 56) u120 120),Z753,Z753⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6492 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2246 43),(R Z7379 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),(R (R Z5668 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1518,Z6554,Z1518,Z1518⟩,⟨(R u45 Z2311 45),Z7418,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1100 30),Z6008,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1742,Z6806,Z1742,Z1742⟩,⟨(R u49 Z2527 49),Z7607,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z384,(R (R Z4909 u14 14) u78 78),Z384,Z384⟩,⟨(R u87 Z1235 87),Z6222,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1950,Z6974,Z1950,Z1950⟩,(R Z2783 u120 120)⟩,⟨⟨Z559,(R (R Z5159 u14 14) u78 78),Z559,Z559⟩,⟨Z1381,Z6382,Z1381,Z1381⟩,⟨(R Z2101 u120 120),(R Z7301 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 Z3186 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u81 81),Z5738,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1579,(R Z6652 u64 64),Z1579,Z1579⟩,⟨(R u109 Z2328 109),Z7445,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z276,Z3848,Z276,Z276⟩,⟨Z1124,Z6052,Z1124,Z1124⟩,⟨Z1784,Z6863,Z1784,Z1784⟩,⟨Z2574,Z7667,Z2574,Z2574⟩⟩,⟨⟨Z401,(R (R Z5058 u14 14) u78 78),Z401,Z401⟩,⟨Z1290,(R Z6264 u16 16),Z1290,Z1290⟩,⟨Z1986,(R Z7033 u64 64),Z1986,Z1986⟩,(R u49 Z2902 49)⟩,⟨⟨Z604,Z5214,Z604,Z604⟩,⟨Z1408,Z6420,Z1408,Z1408⟩,⟨Z2204,(R Z7324 u16 16),Z2204,Z2204⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z998 20),(R (R Z5807 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u87 Z1609 87),Z6725,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7485 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3884,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),(R Z6108 u16 16),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1859,(R Z6918 u16 16),Z1859,Z1859⟩,⟨Z2628,(R Z7762 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z463,(R (R Z5096 u14 14) u78 78),Z463,Z463⟩,⟨(R u30 Z1313 30),Z6306,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2032,(R Z7178 u16 16),Z2032,Z2032⟩,(R Z2996 u124 124)⟩,⟨⟨(R u109 Z659 109),Z5297,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6466,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2233 107),(R Z7348 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3322⟩⟩,⟨⟨⟨Z163,Z3680,Z163,Z163⟩,⟨(R (R Z1065 u17 17) u23 23),Z5974,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1656,(R Z6774 u16 16),Z1656,Z1656⟩,⟨(R u49 Z2491 49),Z7558,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z354,Z4838,Z354,Z354⟩,⟨(R u87 Z1193 87),Z6174,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1886,Z6942,Z1886,Z1886⟩,(R u113 Z2718 113)⟩,⟨⟨Z509,(R (R Z5132 u14 14) u78 78),Z509,Z509⟩,⟨Z1342,Z6344,Z1342,Z1342⟩,⟨Z2064,Z7234,Z2064,Z2064⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z773,Z5487,Z773,Z773⟩,⟨(R u30 Z1467 30),Z6504,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7388 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5693,Z883,Z883⟩,⟨(R u30 Z1530 30),Z6562,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2315 109),Z7424,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1104 30),Z6022,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1768,Z6822,Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z7622 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z388,(R (R Z4913 u14 14) u78 78),Z388,Z388⟩,⟨Z1255,(R Z6234 u16 16),Z1255,Z1255⟩,⟨Z1962,Z6978,Z1962,Z1962⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R Z586 u16 16),(R (R Z5167 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1385,Z6390,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z980 87),(R (R Z5757 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1588,Z6682,Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z7452 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z286,Z3859,Z286,Z286⟩,⟨Z1131,Z6062,Z1131,Z1131⟩,⟨(R u107 Z1818 107),Z6872,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z7674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z405,(R (R Z5064 u14 14) u78 78),Z405,Z405⟩,⟨Z1299,(R Z6276 u16 16),Z1299,Z1299⟩,⟨Z1990,(R Z7081 u64 64),Z1990,Z1990⟩,(R u113 Z2937 113)⟩,⟨⟨Z609,Z5251,Z609,Z609⟩,⟨Z1412,Z6432,Z1412,Z1412⟩,⟨(R u43 Z2213 43),(R Z7328 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1002 20),(R (R Z5828 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u87 Z1613 87),(R Z6732 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2457 u16 16),Z7502,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4753 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1181 87),Z6118,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1864,(R Z6925 u16 16),Z1864,Z1864⟩,⟨(R (R Z2677 u84 84) u120 120),Z7833,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z483,(R (R Z5115 u14 14) u78 78),Z483,Z483⟩,⟨(R u30 Z1318 30),Z6318,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2046,(R (R Z7187 u16 16) u64 64),Z2046,Z2046⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R Z665 u78 78),(R (R Z5309 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 Z1432 60),Z6476,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2237 107),(R Z7357 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3339⟩⟩,⟨⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R u87 Z1071 87),Z5982,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1660,Z6781,Z1660,Z1660⟩,⟨(R u49 Z2499 49),Z7571,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z360,Z4858,Z360,Z360⟩,⟨(R u87 Z1197 87),Z6182,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1890,(R Z6958 u64 64),Z1890,Z1890⟩,(R u113 Z2726 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z5138 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1349,Z6352,Z1349,Z1349⟩,⟨Z2079,(R Z7247 u64 64),Z2079,Z2079⟩,Z3105⟩,⟨⟨Z808,(R (R Z5604 u56 56) u120 120),Z808,Z808⟩,⟨Z1477,Z6516,Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z908 u17 17),Z5710,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R u30 (R Z1543 u14 14) 30) u62 62),Z6602,(R (R u30 (R Z1543 u14 14) 30) u62 62),(R (R u30 (R Z1543 u14 14) 30) u62 62)⟩,⟨(R u109 Z2320 109),Z7429,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨(R u30 Z1109 30),Z6034,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1772,(R Z6828 u64 64),Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z7629 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z393,(R (R Z4920 u14 14) u78 78),Z393,Z393⟩,⟨(R Z1278 u17 17),(R Z6242 u16 16),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1973,(R Z7000 u64 64),Z1973,Z1973⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1390,(R Z6400 u64 64),Z1390,Z1390⟩,⟨Z2176,(R Z7310 u16 16),Z2176,Z2176⟩,(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),(R (R Z5770 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1601,(R Z6708 u64 64),Z1601,Z1601⟩,⟨(R u109 Z2360 109),Z7468,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3863,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1140,Z6082,Z1140,Z1140⟩,⟨(R u107 Z1830 107),Z6889,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R Z7684 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1305 u81 81),(R Z6284 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1994,Z7114,Z1994,Z1994⟩,(R u60 Z2961 60)⟩,⟨⟨Z613,Z5258,Z613,Z613⟩,⟨(R u20 Z1418 20),(R Z6446 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u43 Z2224 43),(R Z7333 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),(R (R Z5865 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1617,Z6758,Z1617,Z1617⟩,⟨Z2478,Z7516,Z2478,Z2478⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4758 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),Z6132,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1875,(R (R Z6931 u16 16) u64 64),Z1875,Z1875⟩,Z2681⟩,⟨⟨Z489,(R (R Z5119 u14 14) u78 78),Z489,Z489⟩,⟨(R u30 Z1324 30),Z6326,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2050,Z7200,Z2050,Z2050⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z748 u16 16),(R (R Z5439 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1445,Z6484,Z1445,Z1445⟩,⟨(R u107 Z2241 107),(R Z7371 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3375⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3741,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1082 87),Z5990,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1670,Z6788,Z1670,Z1670⟩,⟨(R u113 Z2508 113),Z7576,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z369,(R (R Z4872 u56 56) u120 120),Z369,Z369⟩,⟨Z1201,Z6194,Z1201,Z1201⟩,⟨(R u109 Z1918 109),Z6963,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2757 u56 56)⟩,⟨⟨(R u107 Z545 107),(R (R Z5142 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1356 u94 94),Z6360,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2086,Z7288,Z2086,Z2086⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z812,(R (R Z5639 u56 56) u120 120),Z812,Z812⟩,⟨Z1507,Z6538,Z1507,Z1507⟩,⟨(R u107 Z2277 107),Z7405,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30268 ok30268)
